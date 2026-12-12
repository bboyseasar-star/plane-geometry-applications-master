/* 平面図形の活用：図（SVG）の部品。
 * 数学モデルの座標（y は上向き）を、viewBox 640×360 の SVG 座標（y は下向き）へ写してから描く。
 * 正答の計算には使わない（描画と検査だけ）。文字は線・点・ほかの文字と重ならない位置を探して置き、置けなければ図を作り直す。 */
(function () {
  'use strict';
  const VIEW_W = 640, VIEW_H = 360;
  const MARGIN = 46;        // 図の上下の余白（点の名前を置くため）
  const MARGIN_X = 70;      // 図の左右の余白（横書きの長さの文字を置くため）
  const LINE_GAP = 4;       // 文字と線の間隔（px）
  const LABEL_GAP = 5;      // 文字どうしの間隔（px）
  const NAME_VALUE_GAP = 8; // 点の名前と長さの文字の間隔（どの点の値か読み違えないように）
  const POINT_GAP = 24;     // 点どうしの距離（px）
  const DOT_R = 3.5;
  const FS_POINT = 20, FS_VALUE = 17;
  const D2R = Math.PI / 180;

  const pt = (x, y) => ({ x, y });
  const dist = (a, b) => Math.hypot(a.x - b.x, a.y - b.y);
  const mod360 = d => ((d % 360) + 360) % 360;
  // SVG 座標での向き（数学の向き＝反時計回り・度。y が下向きなので符号を反転）
  const dirOf = (a, b) => mod360(Math.atan2(-(b.y - a.y), b.x - a.x) / D2R);
  const polar = (c, r, deg) => pt(c.x + r * Math.cos(deg * D2R), c.y - r * Math.sin(deg * D2R));
  const lerp = (a, b, t) => pt(a.x + (b.x - a.x) * t, a.y + (b.y - a.y) * t);

  /* ---------- モデル座標 → SVG 座標 ---------- */
  // pts: モデルの点、circles: [{c, r}]（円も枠に入れる）
  function fitTransform(pts, circles) {
    let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
    const add = (x, y) => { x0 = Math.min(x0, x); y0 = Math.min(y0, y); x1 = Math.max(x1, x); y1 = Math.max(y1, y); };
    for (const p of pts) add(p.x, p.y);
    for (const c of circles || []) { add(c.c.x - c.r, c.c.y - c.r); add(c.c.x + c.r, c.c.y + c.r); }
    const w = Math.max(x1 - x0, 1e-9), h = Math.max(y1 - y0, 1e-9);
    const s = Math.min((VIEW_W - 2 * MARGIN_X) / w, (VIEW_H - 2 * MARGIN) / h);
    const ox = (VIEW_W - s * w) / 2 - s * x0, oy = (VIEW_H - s * h) / 2 + s * y1;
    return { s, map: p => pt(ox + s * p.x, oy - s * p.y), len: v => v * s };
  }

  /* ---------- 図の組み立て ---------- */
  function newFig() { return { items: [], strokes: [], dots: [], labels: [], fails: [], checks: { onCircle: [], parallel: [], perpendicular: [] }, center: null }; }
  function sampleArc(c, r, start, sweep) {
    const n = Math.max(4, Math.ceil(Math.abs(sweep) / 4)), out = [];
    for (let i = 0; i <= n; i++) out.push(polar(c, r, start + sweep * i / n));
    return out;
  }
  function addPolyline(fig, pts) { for (let i = 0; i + 1 < pts.length; i++) fig.strokes.push([pts[i], pts[i + 1]]); }
  // 線分。opts.dash（補助線・折り返す前の線）、opts.aux（ヒントで強調したときだけ描く）
  function seg(fig, key, a, b, opts) {
    opts = opts || {};
    fig.items.push({ t: 'seg', key, a, b, cls: opts.dash ? 'dash' : (opts.cls || ''), aux: opts.aux || '' });
    const s = [a, b]; s.line = true; // 長さのラベルの読み違えを調べる対象（円・印は除く）
    fig.strokes.push(s);
  }
  function circle(fig, key, c, r) { fig.items.push({ t: 'circle', key, c, r }); addPolyline(fig, sampleArc(c, r, 0, 360)); }
  function dot(fig, name, p) { fig.items.push({ t: 'dot', key: 'pt:' + name, p }); fig.dots.push({ name, p }); }
  // 塗り（面積の問題で強調する三角形など）。強調したときだけ、斜線と破線の縁で描く（色だけに頼らない）
  function region(fig, key, pts) { fig.items.push({ t: 'region', key, pts }); }
  // 頂点 V で、V→P1 と V→P2 のはさむ角（180° 以下の側）
  function wedge(V, P1, P2) {
    const d1 = dirOf(V, P1), d2 = dirOf(V, P2);
    let s = mod360(d2 - d1), start = d1;
    if (s > 180) { start = d2; s = 360 - s; }
    return { start, sweep: s };
  }
  // 直角の印
  function rightMark(fig, key, V, P1, P2, opts) {
    opts = opts || {};
    const L = opts.size || 12;
    const u1 = polar(V, L, dirOf(V, P1)), u2 = polar(V, L, dirOf(V, P2));
    const c = pt(u1.x + u2.x - V.x, u1.y + u2.y - V.y);
    fig.items.push({ t: 'poly', key, pts: [u1, c, u2], cls: 'rmark', aux: opts.aux || '' });
    addPolyline(fig, [u1, c, u2]);
    fig.checks.perpendicular.push({ key, V, P1, P2 });
  }
  // 等しい角の印（弧を count 本）
  function angleMark(fig, key, V, P1, P2, count, opts) {
    opts = opts || {};
    const w = wedge(V, P1, P2), r0 = opts.r || (w.sweep < 40 ? 26 : 19);
    for (let i = 0; i < (count || 1); i++) {
      const r = r0 + i * 5;
      fig.items.push({ t: 'amark', key, v: V, r, start: w.start, sweep: w.sweep, aux: opts.aux || '' });
      addPolyline(fig, sampleArc(V, r, w.start, w.sweep));
    }
    return w;
  }
  // 等しい長さの印（辺の中点に短い線を count 本）
  function tick(fig, key, a, b, count, opts) {
    opts = opts || {};
    const m = lerp(a, b, 0.5), d = dirOf(a, b), n = count || 1;
    for (let i = 0; i < n; i++) {
      const c = polar(m, (i - (n - 1) / 2) * 6, d);
      const p1 = polar(c, 7, d + 90), p2 = polar(c, 7, d - 90);
      fig.items.push({ t: 'seg', key, a: p1, b: p2, cls: 'tick', aux: opts.aux || '' });
      fig.strokes.push([p1, p2]);
    }
  }
  // 平行の印（線の途中に「>」を count 個。t は線上の位置 0〜1）
  function parallelMark(fig, key, a, b, count, t, opts) {
    opts = opts || {};
    const d = dirOf(a, b), n = count || 1, m = lerp(a, b, t == null ? 0.5 : t);
    for (let i = 0; i < n; i++) {
      const c = polar(m, (i - (n - 1) / 2) * 8, d);
      const tip = polar(c, 6, d), l1 = polar(tip, 10, d + 150), l2 = polar(tip, 10, d - 150);
      fig.items.push({ t: 'poly', key, pts: [l1, tip, l2], cls: 'mark', aux: opts.aux || '' });
      addPolyline(fig, [l1, tip, l2]);
    }
  }

  /* ---------- 文字の配置 ---------- */
  function textSize(text, fs) {
    let w = 0;
    for (const ch of String(text)) {
      if (ch === ' ') w += 0.3 * fs;
      else if (/[　-鿿]/.test(ch)) w += 1.0 * fs;
      else if (/[mw]/.test(ch)) w += 0.85 * fs;
      else w += 0.62 * fs;
    }
    return { w: w + 2, h: fs * 1.1 + 2 };
  }
  function rectOf(c, sz) { return { x0: c.x - sz.w / 2, y0: c.y - sz.h / 2, x1: c.x + sz.w / 2, y1: c.y + sz.h / 2 }; }
  function ptRect(p, R) { const dx = Math.max(R.x0 - p.x, 0, p.x - R.x1), dy = Math.max(R.y0 - p.y, 0, p.y - R.y1); return Math.hypot(dx, dy); }
  function ptSeg(p, a, b) {
    const vx = b.x - a.x, vy = b.y - a.y, L = vx * vx + vy * vy;
    let t = L ? ((p.x - a.x) * vx + (p.y - a.y) * vy) / L : 0; t = Math.max(0, Math.min(1, t));
    return Math.hypot(p.x - a.x - t * vx, p.y - a.y - t * vy);
  }
  function segsCross(p1, p2, p3, p4) {
    const o = (a, b, c) => (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x);
    const d1 = o(p3, p4, p1), d2 = o(p3, p4, p2), d3 = o(p1, p2, p3), d4 = o(p1, p2, p4);
    return ((d1 > 0) !== (d2 > 0)) && ((d3 > 0) !== (d4 > 0));
  }
  function rectSeg(R, a, b) {
    if (ptRect(a, R) === 0 || ptRect(b, R) === 0) return 0;
    const c = [pt(R.x0, R.y0), pt(R.x1, R.y0), pt(R.x1, R.y1), pt(R.x0, R.y1)];
    for (let i = 0; i < 4; i++) if (segsCross(a, b, c[i], c[(i + 1) % 4])) return 0;
    return Math.min(ptRect(a, R), ptRect(b, R), ...c.map(q => ptSeg(q, a, b)));
  }
  const rectsOverlap = (A, B, gap) => !(A.x1 + gap <= B.x0 || B.x1 + gap <= A.x0 || A.y1 + gap <= B.y0 || B.y1 + gap <= A.y0);
  const isName = key => /^lb:/.test(key);
  function labelGap(k1, k2) { return isName(k1) !== isName(k2) ? NAME_VALUE_GAP : LABEL_GAP; }
  function fits(fig, R, key) {
    if (R.x0 < 3 || R.y0 < 3 || R.x1 > VIEW_W - 3 || R.y1 > VIEW_H - 3) return false;
    for (const s of fig.strokes) if (rectSeg(R, s[0], s[1]) < LINE_GAP) return false;
    for (const d of fig.dots) if (ptRect(d.p, R) < LINE_GAP + DOT_R) return false;
    for (const l of fig.labels) if (rectsOverlap(R, l.rect, labelGap(key || '', l.key))) return false;
    return true;
  }
  function placeLabel(fig, key, text, fs, cands, opts) {
    const sz = textSize(text, fs);
    for (const c of cands(sz)) {
      const R = rectOf(c, sz);
      if (opts && opts.accept && !opts.accept(c, R)) continue;
      if (fits(fig, R, key)) {
        const lab = { key, text, fs, x: c.x, y: c.y, rect: R, italic: !!(opts && opts.italic), aux: (opts && opts.aux) || '', owner: (opts && opts.owner) || null };
        fig.labels.push(lab);
        return lab;
      }
    }
    fig.fails.push(key);
    return null;
  }
  function along(P, deg, d, sz) {
    const ux = Math.cos(deg * D2R), uy = -Math.sin(deg * D2R);
    const ext = Math.abs(ux) * sz.w / 2 + Math.abs(uy) * sz.h / 2;
    return pt(P.x + ux * (d + ext), P.y + uy * (d + ext));
  }
  // 点の名前：外向きの方向から順に、まわり16方向を探す。名前の中心は、ほかのどの点よりその点に近いこと
  function pointLabel(fig, name, p, prefer) {
    const accept = c => { const dv = dist(c, p); for (const d of fig.dots) if (d.p !== p && dist(c, d.p) <= dv) return false; return true; };
    return placeLabel(fig, 'lb:' + name, name, FS_POINT, sz => {
      const out = [];
      for (const d of [5, 8, 12, 17, 23]) for (let k = 0; k < 16; k++) {
        const s = (k % 2 ? 1 : -1) * Math.ceil(k / 2) * 22.5;
        out.push(along(p, prefer + s, d, sz));
      }
      return out;
    }, { accept });
  }
  // 線分の横に置く長さの文字。どの線分の値か分かるよう、文字の枠はその線分から 14px 以内
  const SIDE_LABEL_MAX = 14;
  // 読み違えを防ぐ決まり:
  //  ① 線分の途中に点があるとき（直径 AB 上の O・H など）は、どの区間の長さか分からないので「AB＝20 cm」と名前つきで書く。
  //  ② 名前なしの文字は、ほかの線分（円・印・同じ線上の部分線を除く）までの距離が、自分の線分までより 14px 以上遠い位置だけに置く。
  //     置けなければ名前つきに切りかえる。
  const SIDE_AMBIG_MARGIN = 14;
  const SIDE_NAMED_MAX = 40;
  const nameAt = (fig, p) => { for (const d of fig.dots) if (dist(d.p, p) < 0.5) return d.name; return null; };
  function hasInnerDot(fig, a, b) {
    return fig.dots.some(d => ptSeg(d.p, a, b) < 2 && dist(d.p, a) > 5 && dist(d.p, b) > 5);
  }
  function isOwnStroke(s, a, b) { return ptSeg(s[0], a, b) <= 10 && ptSeg(s[1], a, b) <= 10; }
  function sideLabel(fig, key, a, b, text, preferSide, opts) {
    const d = dirOf(a, b);
    const mk = offs => sz => {
      const out = [];
      for (const t of [0.5, 0.42, 0.58, 0.34, 0.66, 0.26, 0.74, 0.2, 0.8]) for (const side of [preferSide || 1, -(preferSide || 1)]) for (const off of offs) {
        out.push(along(lerp(a, b, t), d + 90 * side, off, sz));
      }
      return out;
    };
    const cands = mk([4, 7, 11]);
    // 名前つきの文字は読み違えないので、線分から少し離れてもよい（途中の点の名前をよけるため）
    const candsNamed = mk([4, 7, 11, 16, 22, 29, 36]);
    const near = (c, R) => rectSeg(R, a, b) <= SIDE_LABEL_MAX;
    const nearNamed = (c, R) => rectSeg(R, a, b) <= SIDE_NAMED_MAX;
    const unambiguous = (c, R) => {
      if (!near(c, R)) return false;
      const own = rectSeg(R, a, b);
      for (const s of fig.strokes) {
        if (!s.line || isOwnStroke(s, a, b)) continue;
        if (rectSeg(R, s[0], s[1]) < own + SIDE_AMBIG_MARGIN) return false;
      }
      return true;
    };
    const na = nameAt(fig, a), nb = nameAt(fig, b);
    const named = na && nb ? `${na}${nb}＝${text}` : null;
    const base = Object.assign({}, opts, { owner: { a, b } });
    if (!hasInnerDot(fig, a, b)) {
      const lab = tryPlace(fig, key, text, cands, Object.assign({}, base, { accept: unambiguous }));
      if (lab) return lab;
    }
    if (named) {
      const lab = tryPlace(fig, key, named, candsNamed, Object.assign({}, base, { accept: nearNamed }));
      if (lab) return lab;
    }
    fig.fails.push(key);
    return null;
  }
  // placeLabel と同じだが、置けなくても fails に積まない（次の案を試すため）
  function tryPlace(fig, key, text, cands, opts) {
    const n = fig.fails.length;
    const lab = placeLabel(fig, key, text, FS_VALUE, cands, opts);
    if (!lab) fig.fails.length = n;
    return lab;
  }
  function figOk(fig) {
    if (fig.fails.length) return false;
    for (let i = 0; i < fig.dots.length; i++) for (let j = i + 1; j < fig.dots.length; j++) if (dist(fig.dots[i].p, fig.dots[j].p) < POINT_GAP) return false;
    for (const s of fig.strokes) for (const p of s) if (p.x < 0 || p.y < 0 || p.x > VIEW_W || p.y > VIEW_H) return false;
    return true;
  }

  /* ---------- SVG ---------- */
  const escXml = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
  const f1 = v => Math.round(v * 10) / 10;
  function arcPath(c, r, start, sweep) {
    const p0 = polar(c, r, start), p1 = polar(c, r, start + sweep);
    return `M${f1(p0.x)} ${f1(p0.y)}A${f1(r)} ${f1(r)} 0 ${sweep > 180 ? 1 : 0} 0 ${f1(p1.x)} ${f1(p1.y)}`;
  }
  // hl は強調する部品の key の集合（強調は太さ＋破線＋色。塗りは斜線。色だけに頼らない）
  function toSvg(diagram, hl, idBase) {
    const H = new Set(hl || []), id = idBase || 'fig';
    const c = k => (H.has(k) ? ' hl' : '');
    const show = it => !it.aux || H.has(it.aux);
    const parts = [];
    // 塗り（いちばん下）
    for (const it of diagram.items) if (it.t === 'region' && H.has(it.key)) parts.push(`<polygon class="region" fill="url(#${id}-hatch)" points="${it.pts.map(p => f1(p.x) + ',' + f1(p.y)).join(' ')}"/>`);
    for (const it of diagram.items) {
      if (!show(it)) continue;
      const aux = it.aux ? ' aux' : '';
      if (it.t === 'seg') parts.push(`<line class="ln ${it.cls}${aux}${c(it.key)}" data-k="${escXml(it.key)}" x1="${f1(it.a.x)}" y1="${f1(it.a.y)}" x2="${f1(it.b.x)}" y2="${f1(it.b.y)}"/>`);
      else if (it.t === 'circle') parts.push(`<circle class="ln${c(it.key)}" data-k="${escXml(it.key)}" cx="${f1(it.c.x)}" cy="${f1(it.c.y)}" r="${f1(it.r)}" fill="none"/>`);
      else if (it.t === 'amark') parts.push(`<path class="amark${aux}${c(it.key)}" data-k="${escXml(it.key)}" d="${arcPath(it.v, it.r, it.start, it.sweep)}" fill="none"/>`);
      else if (it.t === 'poly') parts.push(`<polyline class="ln ${it.cls}${aux}${c(it.key)}" data-k="${escXml(it.key)}" points="${it.pts.map(p => f1(p.x) + ',' + f1(p.y)).join(' ')}" fill="none"/>`);
      else if (it.t === 'dot') parts.push(`<circle class="dot" cx="${f1(it.p.x)}" cy="${f1(it.p.y)}" r="${DOT_R}"/>`);
    }
    // 強調した三角形の縁（破線）
    for (const it of diagram.items) if (it.t === 'region' && H.has(it.key)) parts.push(`<polygon class="region-edge" points="${it.pts.map(p => f1(p.x) + ',' + f1(p.y)).join(' ')}" fill="none"/>`);
    for (const l of diagram.labels) {
      if (l.aux && !H.has(l.aux)) continue;
      const body = l.italic ? `<tspan font-style="italic">${escXml(l.text)}</tspan>` : escXml(l.text);
      parts.push(`<text class="lb${c(l.key)}" x="${f1(l.x)}" y="${f1(l.y)}" font-size="${l.fs}" text-anchor="middle" dominant-baseline="central">${body}</text>`);
    }
    const defs = `<defs><pattern id="${id}-hatch" width="9" height="9" patternUnits="userSpaceOnUse" patternTransform="rotate(45)"><rect width="9" height="9" class="hatch-bg"/><line x1="0" y1="0" x2="0" y2="9" class="hatch-line"/></pattern></defs>`;
    return `<svg class="fig" viewBox="0 0 ${VIEW_W} ${VIEW_H}" preserveAspectRatio="xMidYMid meet" role="img" aria-labelledby="${id}-t ${id}-d"><title id="${id}-t">${escXml(diagram.title)}</title><desc id="${id}-d">${escXml(diagram.desc)}</desc>${defs}${parts.join('')}</svg>`;
  }
  function exportFig(fig, title, desc) {
    return {
      items: fig.items, dots: fig.dots, strokes: fig.strokes, checks: fig.checks, center: fig.center, title, desc,
      labels: fig.labels.map(l => ({ key: l.key, text: l.text, fs: l.fs, x: l.x, y: l.y, rect: l.rect, italic: l.italic, aux: l.aux, owner: l.owner }))
    };
  }

  const api = {
    VIEW_W, VIEW_H, MARGIN, LINE_GAP, LABEL_GAP, NAME_VALUE_GAP, POINT_GAP, DOT_R, FS_POINT, FS_VALUE, SIDE_LABEL_MAX, SIDE_NAMED_MAX, SIDE_AMBIG_MARGIN, isOwnStroke,
    pt, dist, dirOf, polar, lerp, fitTransform, newFig, seg, circle, dot, region, rightMark, angleMark, tick, parallelMark,
    pointLabel, sideLabel, placeLabel, figOk, toSvg, exportFig, textSize, rectSeg, ptRect, ptSeg, labelGap, wedge
  };
  (typeof window !== 'undefined' ? window : globalThis).PlaneDiagram = api;
})();
