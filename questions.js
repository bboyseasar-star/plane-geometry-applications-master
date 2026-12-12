/* EX-PLANE 平面図形の活用：数学モデル → 問題文・正答・SVG・ヒント・解説 を同じデータ（generatedParams）から作る。
 * 1セット＝2つの図形場面×5問。場面1は円のグループ、場面2は相似・面積比のグループ。
 * 正答は整数・有理数・根号の厳密な値（数学モデル）だけから求める。SVG の座標は描画と検査にだけ使う。
 * 乱数は seed 付きの mulberry32（Math.random・eval・Function は使わない）。 */
(function () {
  'use strict';
  const GL = (typeof window !== 'undefined' ? window : globalThis);
  const D = GL.PlaneDiagram;
  const COURSE_ID = 'plane-geometry-applications';
  const RNG_VERSION = 'mulberry32-v1';
  const SCHEMA_VERSION = 2;
  const MAX_RETRY = 50;
  const SIM = 'plane.similarity', CIRC = 'plane.circle', PYTH = 'plane.pythagoras', AREA = 'plane.area_ratio';
  const COVERAGE_REQUIRED_GROUPS = [SIM, CIRC, PYTH, AREA];
  const D2R = Math.PI / 180;

  /* ---------- 乱数・seed（共通仕様§7） ---------- */
  function utf8(s) {
    const out = [];
    for (const ch of String(s)) {
      const c = ch.codePointAt(0);
      if (c < 0x80) out.push(c);
      else if (c < 0x800) out.push(0xC0 | c >> 6, 0x80 | c & 63);
      else if (c < 0x10000) out.push(0xE0 | c >> 12, 0x80 | (c >> 6) & 63, 0x80 | c & 63);
      else out.push(0xF0 | c >> 18, 0x80 | (c >> 12) & 63, 0x80 | (c >> 6) & 63, 0x80 | c & 63);
    }
    return out;
  }
  // FNV-1a 32bit。各要素を UTF-8 にし、長さ接頭辞（{byteLength}:{value}）を付けて連結する。数は符号なし10進
  function fnvParts() {
    let h = 2166136261;
    for (const p of arguments) {
      const v = typeof p === 'number' ? String(p >>> 0) : String(p);
      const b = utf8(v);
      for (const x of utf8(b.length + ':').concat(b)) h = Math.imul(h ^ x, 16777619);
    }
    return h >>> 0;
  }
  function mulberry32(seed) { let a = seed >>> 0; return () => { a |= 0; a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }
  const int = (r, lo, hi) => lo + Math.floor(r() * (hi - lo + 1));
  const pick = (r, a) => a[Math.floor(r() * a.length)];
  function perm4(r) { const a = [0, 1, 2, 3]; for (let i = 3; i > 0; i--) { const j = Math.floor(r() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; } return a; }
  function canonical(v) {
    if (Array.isArray(v)) return '[' + v.map(canonical).join(',') + ']';
    if (v && typeof v === 'object') return '{' + Object.keys(v).sort().map(k => JSON.stringify(k) + ':' + canonical(v[k])).join(',') + '}';
    return JSON.stringify(v);
  }

  /* ---------- 厳密な数：(p/q)√s（p,q は正の整数、s は平方因数をもたない） ---------- */
  function gcd(a, b) { a = Math.abs(a); b = Math.abs(b); while (b) { const t = a % b; a = b; b = t; } return a; }
  function rad(p, q, s) {
    q = q == null ? 1 : q; s = s == null ? 1 : s;
    if (!(p > 0) || !(q > 0) || !(s > 0) || ![p, q, s].every(Number.isInteger)) throw new Error('rad: 正の整数でない ' + [p, q, s]);
    for (let k = 2; k * k <= s; k++) while (s % (k * k) === 0) { p *= k; s /= k * k; }
    const g = gcd(p, q);
    return { p: p / g, q: q / g, s };
  }
  const R = (n, d) => rad(n, d || 1, 1);              // 有理数 n/d
  const RS = (n, d) => rad(1, d || 1, n * (d || 1));  // √(n/d)
  const rmul = (a, b) => rad(a.p * b.p, a.q * b.q, a.s * b.s);
  const rdiv = (a, b) => rad(a.p * b.q, a.q * b.p * b.s, a.s * b.s);
  const rsq = a => R(a.p * a.p * a.s, a.q * a.q);
  function rsub(a, b) { if (a.s !== b.s) throw new Error('rsub: 根号が違う'); return rad(a.p * b.q - b.p * a.q, a.q * b.q, a.s); }
  const rval = a => a.p / a.q * Math.sqrt(a.s);
  const req = (a, b) => a.p === b.p && a.q === b.q && a.s === b.s;
  function rlatex(a) {
    if (a.s === 1) return a.q === 1 ? String(a.p) : `\\frac{${a.p}}{${a.q}}`;
    const top = (a.p === 1 ? '' : String(a.p)) + `\\sqrt{${a.s}}`;
    return a.q === 1 ? top : `\\frac{${top}}{${a.q}}`;
  }
  // 比 x:y（正の整数）を最も簡単にする
  function rr(x, y) { const g = gcd(x, y); return [x / g, y / g]; }
  // 2つの量の比（有理数の比になるものだけ）を最も簡単な整数の比に
  function ratioOf(a, b) { const t = rdiv(a, b); if (t.s !== 1) throw new Error('ratioOf: 比が有理数でない'); return [t.p, t.q]; }

  /* ---------- 表示の小物 ---------- */
  const M = s => `\\(${s}\\)`;
  const nl = a => rlatex(a);
  const cmL = (name, a) => M(`${name}=${nl(a)}\\text{ cm}`);
  const ratioL = (x, y) => M(`${x}:${y}`);
  // 比の式：すでに最も簡単なら「x:y」だけ、そうでなければ「x:y=a:b」（LaTeX、M() の中で使う）
  const rch = (x, y) => { const [a, b] = rr(x, y); return a === x && b === y ? `${x}:${y}` : `${x}:${y}=${a}:${b}`; };
  // x×y÷z の式（LaTeX）。z が 1 なら分数にしない
  const fmul = (x, y, z) => (z === 1 ? `${x}\\times${y}` : `\\frac{${x}\\times${y}}{${z}}`);
  const lenText = n => `${n} cm`;
  // SVG：側の向き（線分 a→b の左右）のうち、点 q から遠いほう
  function awaySide(a, b, q) {
    const d = D.dirOf(a, b), n = D.polar({ x: 0, y: 0 }, 1, d + 90);
    const m = D.lerp(a, b, 0.5);
    return (n.x * (q.x - m.x) + n.y * (q.y - m.y)) > 0 ? -1 : 1;
  }
  function circumcenter(A, B, C) {
    const d = 2 * (A.x * (B.y - C.y) + B.x * (C.y - A.y) + C.x * (A.y - B.y));
    const a2 = A.x * A.x + A.y * A.y, b2 = B.x * B.x + B.y * B.y, c2 = C.x * C.x + C.y * C.y;
    return { x: (a2 * (B.y - C.y) + b2 * (C.y - A.y) + c2 * (A.y - B.y)) / d, y: (a2 * (C.x - B.x) + b2 * (A.x - C.x) + c2 * (B.x - A.x)) / d };
  }
  // 三角形の角（度、小さい順）。想定外の相似を見つけるために使う
  function triAngles(P, Q, S) {
    const ang = (V, X, Y) => { const ax = X.x - V.x, ay = X.y - V.y, bx = Y.x - V.x, by = Y.y - V.y; return Math.acos(Math.max(-1, Math.min(1, (ax * bx + ay * by) / Math.hypot(ax, ay) / Math.hypot(bx, by)))) / D2R; };
    return [ang(P, Q, S), ang(Q, P, S), ang(S, P, Q)].sort((x, y) => x - y);
  }
  const looksSimilar = (t1, t2) => t1.every((v, i) => Math.abs(v - t2[i]) < 3);
  function stage(model, circles) {
    const T = D.fitTransform(Object.values(model), circles);
    const P = {};
    for (const k of Object.keys(model)) P[k] = T.map(model[k]);
    return { T, P };
  }
  function names(fig, P, list, center, prefer) {
    for (const n of list) {
      const pref = prefer && prefer[n] != null ? prefer[n] : D.dirOf(center, P[n]);
      if (!D.pointLabel(fig, n, P[n], pref)) return false;
    }
    return true;
  }
  // ヒントで強調する部分線分（強調したときだけ描く）
  function sub(fig, key, a, b) { D.seg(fig, key, a, b, { aux: key }); }
  const svgPts = P => { const o = {}; for (const k of Object.keys(P)) o[k] = { x: P[k].x, y: P[k].y }; return o; };

  // 誤答の見立て
  const mv = (code, value, message, hl) => ({ code, value, message, hl: hl || [] });
  const mr = (code, x, y, message, hl) => ({ code, ratio: [x, y], message, hl: hl || [] });
  function choiceList(items, perm) { return perm.map(i => items[i]); }

  /* =====================================================================
   * 場面1（円のグループ）
   * ===================================================================== */

  /* ===== A 円内で2本の弦が交わる ===== */
  const T_CHORDS = {
    id: 'circle-chords', scene: 0, groups: [CIRC, SIM, SIM, SIM, AREA],
    safe: { a: 7, b: 8, c: 6, theta: 114, phi: 175, side: 'AP', p1: [3, 2, 0, 1], p2: [3, 2, 0, 1] },
    gen(r) {
      let a = 6, b = 4, c = 3;
      for (let i = 0; i < 400; i++) {
        a = int(r, 3, 10); b = int(r, 3, 10); c = int(r, 3, 10);
        if (this.valid(a, b, c)) break;
      }
      return { a, b, c, theta: r() < 0.5 ? int(r, 55, 75) : int(r, 105, 125), phi: int(r, 0, 359), side: pick(r, ['AP', 'PC', 'AC']), p1: perm4(r), p2: perm4(r) };
    },
    valid(a, b, c) {
      if (c === b || a === c) return false;
      const d = R(a * b, c);
      if (d.q > 3 || rval(d) < 2 || rval(d) > 14) return false;
      const [x, y] = rr(c, b);
      if (x > 9 || y > 9) return false;
      const L = [a, b, c, rval(d)];
      return Math.max(...L) / Math.min(...L) <= 3.5;
    },
    build(p) {
      const { a, b, c } = p;
      if (!this.valid(a, b, c)) return null;
      const dR = R(a * b, c), d = rval(dR);
      const th = p.theta * D2R, ph = p.phi * D2R;
      const u = { x: Math.cos(ph), y: Math.sin(ph) }, v = { x: Math.cos(ph + th), y: Math.sin(ph + th) };
      const m = { P: { x: 0, y: 0 }, A: { x: a * u.x, y: a * u.y }, B: { x: -b * u.x, y: -b * u.y }, C: { x: c * v.x, y: c * v.y }, D: { x: -d * v.x, y: -d * v.y } };
      const O = circumcenter(m.A, m.B, m.C), Rr = Math.hypot(m.A.x - O.x, m.A.y - O.y);
      if (Math.abs(Math.hypot(m.D.x - O.x, m.D.y - O.y) - Rr) > 1e-9 * Rr) return null; // 方べき PA・PB＝PC・PD から D も円周上
      // 想定外の相似：選択肢の三角形が △APC と相似に見えない
      const tAPC = triAngles(m.A, m.P, m.C);
      if (!looksSimilar(tAPC, triAngles(m.D, m.P, m.B))) return null;
      for (const t of [[m.A, m.P, m.D], [m.C, m.P, m.B], [m.A, m.C, m.D]]) if (looksSimilar(tAPC, triAngles(t[0], t[1], t[2]))) return null;
      if (tAPC[0] < 22) return null; // とがりすぎた三角形は図が読みにくい
      const { T, P } = stage(m, [{ c: O, r: Rr }]);
      const Oc = T.map(O);
      const fig = D.newFig();
      D.circle(fig, 'circle', Oc, T.len(Rr));
      for (const n of ['A', 'B', 'C', 'D']) fig.checks.onCircle.push({ c: Oc, r: T.len(Rr), p: P[n], name: n });
      D.seg(fig, 'AB', P.A, P.B); D.seg(fig, 'CD', P.C, P.D); D.seg(fig, 'AC', P.A, P.C); D.seg(fig, 'DB', P.D, P.B);
      for (const [k, X, Y] of [['PA', P.P, P.A], ['PB', P.P, P.B], ['PC', P.P, P.C], ['PD', P.P, P.D]]) sub(fig, k, X, Y);
      D.angleMark(fig, 'ang:A', P.A, P.C, P.P, 1, { aux: 'aux:arc' });
      D.angleMark(fig, 'ang:D', P.D, P.B, P.P, 1, { aux: 'aux:arc' });
      D.angleMark(fig, 'ang:P1', P.P, P.A, P.C, 2, { aux: 'aux:vert', r: 16 });
      D.angleMark(fig, 'ang:P2', P.P, P.D, P.B, 2, { aux: 'aux:vert', r: 16 });
      D.region(fig, 'tri:APC', [P.A, P.P, P.C]); D.region(fig, 'tri:DPB', [P.D, P.P, P.B]);
      for (const n of ['A', 'B', 'C', 'D', 'P']) D.dot(fig, n, P[n]);
      const bis = D.dirOf(P.P, D.lerp(D.lerp(P.P, P.A, 0.5), D.lerp(P.P, P.D, 0.5), 0.5));
      if (!names(fig, P, ['A', 'B', 'C', 'D', 'P'], Oc, { P: bis })) return null;
      if (!D.sideLabel(fig, 'len:PA', P.P, P.A, lenText(a), awaySide(P.P, P.A, P.C))) return null;
      if (!D.sideLabel(fig, 'len:PB', P.P, P.B, lenText(b), awaySide(P.P, P.B, P.D))) return null;
      if (!D.sideLabel(fig, 'len:PC', P.P, P.C, lenText(c), awaySide(P.P, P.C, P.A))) return null;
      if (!D.figOk(fig)) return null;

      const [ra, rb] = rr(c, b);
      const SIDES = { AP: ['DP', 'A と P', 'D と P'], PC: ['PB', 'P と C', 'P と B'], AC: ['DB', 'A と C', 'D と B'] }[p.side];
      const hlTri = ['tri:APC', 'tri:DPB'];
      const corr = 'A→D、P→P、C→B';
      const intro = `下の図のように、円の2つの弦 AB と CD が点 P で交わっています。PA＝${a} cm、PB＝${b} cm、PC＝${c} cm です。`;
      const steps = [
        {
          kind: 'choice', ask: '△APC と相似な三角形を、次から1つ選びなさい。',
          choices: choiceList([
            { label: '△DPB', ok: true },
            { label: '△APD', code: 'PLANE-CORRESPOND', msg: '△APD の ∠APD は、∠APC と等しくありません（となり合う角）。∠APC と等しい対頂角をもつ三角形を探そう。' },
            { label: '△CPB', code: 'PLANE-CORRESPOND', msg: '△CPB の ∠CPB は、∠APC と等しくありません（となり合う角）。∠APC と等しい対頂角をもつ三角形を探そう。' },
            { label: '△ACD', code: 'PLANE-CIRCLE', msg: '弧 BC に対する円周角（∠CAB と ∠CDB）が等しいことを使える三角形を探そう。' }
          ], p.p1),
          fact: '△APC∽△DPB',
          hints: ['弧 BC に対する円周角に注目しよう。∠CAP と等しい角はどこにあるかな？', '同じ弧 BC に対する円周角の組と、P にできる対頂角の組を書き出そう。'],
          hl: [['aux:arc', 'ang:A', 'ang:D'], ['aux:arc', 'aux:vert', 'ang:A', 'ang:D', 'ang:P1', 'ang:P2'], hlTri.concat(['aux:arc', 'aux:vert'])],
          solution: '△APC と △DPB で、<br>∠CAP＝∠BDP（弧 BC に対する円周角）<br>∠APC＝∠DPB（対頂角）<br>2組の角がそれぞれ等しいので、△APC∽△DPB<br>答え：△DPB',
          point: '円の中で弦が交わる図では、同じ弧に対する円周角と対頂角から相似な三角形を見つけよう。'
        },
        {
          kind: 'choice', ask: `△APC と △DPB は相似です。辺 ${p.side} に対応する辺を、次から1つ選びなさい。`,
          choices: choiceList([
            { label: '辺' + SIDES[0], ok: true },
            ...['DP', 'PB', 'DB', 'CD'].filter(s => s !== SIDES[0]).slice(0, 3).map(s => ({ label: '辺' + s, code: 'PLANE-CORRESPOND', msg: `等しい角の印から頂点の対応（${corr}）を確かめよう。` }))
          ], p.p2),
          fact: `対応は ${corr}`,
          hints: ['等しい角をもつ頂点どうしが対応します。∠CAP＝∠BDP、∠APC＝∠DPB だったね。', `対応する頂点：${corr}。辺 ${p.side} の両はしの点（${SIDES[1]}）に対応する点はどれかな？`],
          hl: [['aux:arc', 'aux:vert', 'ang:A', 'ang:D', 'ang:P1', 'ang:P2'], hlTri, hlTri.concat(['aux:arc', 'aux:vert'])],
          solution: `∠CAP＝∠BDP、∠APC＝∠DPB なので、頂点の対応は ${corr}。<br>辺 ${p.side} の両はし ${SIDES[1]} に対応するのは ${SIDES[2]}。<br>答え：辺${SIDES[0]}`,
          point: '相似な三角形では、等しい角の頂点どうしが対応します。'
        },
        {
          kind: 'ratio', ratioNames: ['△APC', '△DPB'], ask: '△APC と △DPB の相似比（△APC：△DPB）を、最も簡単な整数の比で求めなさい。',
          ratio: [ra, rb], fact: `相似比 △APC：△DPB＝${ratioL(ra, rb)}`,
          hints: ['長さがわかっている辺のうち、対応する辺の組を探そう。', '辺 PC に対応するのは辺 PB です。相似比は PC：PB'],
          hl: [['PC', 'PB', 'len:PC', 'len:PB'], ['PC', 'PB'], ['PC', 'PB']],
          solution: `辺 PC と辺 PB が対応するので、相似比は<br>${M(`PC:PB=${rch(c, b)}`)}<br>答え：${ratioL(ra, rb)}`,
          matchers: [mr('PLANE-CORRESPOND', a, b, 'PA と PB は対応する辺ではありません（PA に対応するのは PD）。', ['PA', 'PB']), mr('PLANE-CORRESPOND', a, c, 'PA と PC は同じ △APC の辺です。2つの三角形の対応する辺どうしで比をとろう。', ['PA', 'PC'])],
          point: '相似比は、対応する辺の長さの比です。'
        },
        {
          kind: 'length', ask: '線分 PD の長さを求めなさい。', value: dR, fact: cmL('PD', dR),
          hints: ['PD は △DPB の辺です。△APC のどの辺に対応するかな？', `PD に対応するのは AP。相似比から ${M(`AP:DP=${ra}:${rb}`)}`],
          hl: [['PD', 'PA'], ['PD', 'PA', 'len:PA'], ['PD', 'PA']],
          solution: `AP と DP が対応するので ${M(`AP:DP=${ra}:${rb}`)}<br>${M(`${a}:PD=${ra}:${rb}`)}<br>${M(`PD=${fmul(a, rb, ra)}=${nl(dR)}`)}<br>答え：${cmL('PD', dR)}`,
          matchers: [mv('PLANE-RATIO', R(a * c, b), '比の向きが逆になっていないかな。AP：DP＝△APC：△DPB の順だよ。', ['PD', 'PA']), mv('PLANE-CORRESPOND', R(b * c, a), 'PD に対応する辺は AP です。対応を確かめよう。', ['PD', 'PA'])],
          point: '比の式 a：b＝c：d は、対応する辺どうしを同じ順に並べて作ろう。'
        },
        {
          kind: 'ratio', ratioNames: ['△APC', '△DPB'], ask: '△APC と △DPB の面積の比（△APC：△DPB）を、最も簡単な整数の比で求めなさい。',
          ratio: [ra * ra, rb * rb], fact: '',
          hints: ['相似な図形の面積の比は、相似比とどんな関係があったかな？', `相似比が m：n のとき、面積の比は ${M('m^2:n^2')}`],
          hl: [hlTri, hlTri, hlTri],
          solution: `相似比は ${ratioL(ra, rb)} なので、面積の比は<br>${M(`${ra}^2:${rb}^2=${ra * ra}:${rb * rb}`)}<br>答え：${ratioL(ra * ra, rb * rb)}`,
          matchers: [mr('PLANE-AREA', ra, rb, '面積の比は相似比の2乗です。相似比のままになっていないかな。', hlTri)],
          point: '相似な図形の面積の比は、相似比の2乗。'
        }
      ];
      return {
        model: { type: 'chords', PA: a, PB: b, PC: c, PD: [dR.p, dR.q], theta: p.theta, ratio: [ra, rb] },
        diagram: Object.assign(D.exportFig(fig, '円の2つの弦 AB、CD が点 P で交わる図', `円周上に A、B、C、D。弦 AB と CD が P で交わり、AC と DB も結んである。PA は ${a} cm、PB は ${b} cm、PC は ${c} cm。`), { pts: svgPts(P) }),
        intro, steps
      };
    }
  };

  /* ===== B 直径と垂線 ===== */
  const TRIPLES = [[3, 4, 5], [5, 12, 13], [8, 15, 17], [7, 24, 25], [20, 21, 29]];
  const T_DIAMETER = {
    id: 'circle-diameter', scene: 0, groups: [CIRC, PYTH, SIM, SIM, AREA],
    safe: { t: 0, k: 2, swap: false, sub: 'ACH', flip: false },
    gen(r) {
      const t = int(r, 0, TRIPLES.length - 1), kmax = Math.min(4, Math.floor(30 / TRIPLES[t][2]));
      return { t, k: int(r, 1, kmax), swap: r() < 0.5, sub: pick(r, ['ACH', 'CBH']), flip: r() < 0.5 };
    },
    build(p) {
      const tr = TRIPLES[p.t]; if (!tr) return null;
      const L1 = (p.swap ? tr[1] : tr[0]) * p.k, L2 = (p.swap ? tr[0] : tr[1]) * p.k, H = tr[2] * p.k; // BC, AC, AB
      if (H > 30) return null;
      const Rm = H / 2, cosA = L2 / H, sinA = L1 / H, sx = p.flip ? -1 : 1;
      const m = { A: { x: -Rm * sx, y: 0 }, B: { x: Rm * sx, y: 0 }, O: { x: 0, y: 0 } };
      m.C = { x: m.A.x + sx * L2 * cosA, y: L2 * sinA };
      m.H = { x: m.A.x + sx * L2 * cosA, y: 0 };
      const { T, P } = stage(m, [{ c: m.O, r: Rm }]);
      const fig = D.newFig();
      D.circle(fig, 'circle', P.O, T.len(Rm));
      for (const n of ['A', 'B', 'C']) fig.checks.onCircle.push({ c: P.O, r: T.len(Rm), p: P[n], name: n });
      D.seg(fig, 'AB', P.A, P.B); D.seg(fig, 'AC', P.A, P.C); D.seg(fig, 'BC', P.B, P.C); D.seg(fig, 'CH', P.C, P.H);
      D.rightMark(fig, 'rm:H', P.H, P.B, P.C);
      D.rightMark(fig, 'rm:C', P.C, P.A, P.B, { aux: 'aux:C' });
      sub(fig, 'AH', P.A, P.H); sub(fig, 'BH', P.B, P.H);
      const isACH = p.sub === 'ACH';
      const X = isACH ? 'ACH' : 'CBH';
      D.region(fig, 'tri:X', isACH ? [P.A, P.C, P.H] : [P.C, P.B, P.H]); D.region(fig, 'tri:ABC', [P.A, P.B, P.C]);
      for (const n of ['A', 'B', 'C', 'H', 'O']) D.dot(fig, n, P[n]);
      if (!names(fig, P, ['A', 'B', 'C', 'H', 'O'], P.O, { A: p.flip ? 0 : 180, B: p.flip ? 180 : 0, C: 90, H: 270, O: 270 })) return null;
      if (!D.sideLabel(fig, 'len:BC', P.B, P.C, lenText(L1), awaySide(P.B, P.C, P.A))) return null;
      if (!D.sideLabel(fig, 'len:AB', P.A, P.B, lenText(H), awaySide(P.A, P.B, P.C))) return null;
      if (!D.figOk(fig)) return null;

      const AC = R(L2), CH = R(L1 * L2, H);
      const side = isACH ? L2 : L1, [ra, rb] = rr(side, H);
      const s1 = isACH ? 'AC' : 'CB', corr = isACH ? 'A→A、C→B、H→C' : 'C→A、B→B、H→C';
      const shared = isACH ? '∠A（∠CAH＝∠BAC）' : '∠B（∠CBH＝∠ABC）';
      const chCorr = isACH ? 'BC' : 'AC', chCorrLen = isACH ? R(L1) : AC;
      const hlX = ['tri:X', 'tri:ABC'];
      const intro = `下の図で、線分 AB は円 O の直径、点 C は円周上の点です。点 H は、C から AB にひいた垂線と AB との交点です。AB＝${H} cm、BC＝${L1} cm です。`;
      const steps = [
        {
          kind: 'angle', ask: '∠ACB の大きさを求めなさい。', value: R(90), fact: M('\\angle ACB=90^\\circ'),
          hints: ['∠ACB は、弧 AB（半円の弧）に対する円周角です。この弧に対する中心角 ∠AOB は何度かな？', 'AB は直径なので、中心角 ∠AOB は一直線の角。円周角は中心角の半分です。'],
          hl: [['AB'], ['AB'], ['aux:C', 'rm:C']],
          solution: `AB は直径なので、中心角 ∠AOB＝180°。<br>∠ACB は同じ弧に対する円周角なので ${M('180^\\circ\\div2=90^\\circ')}<br>答え：${M('90^\\circ')}`,
          matchers: [mv('PLANE-CIRCLE', R(180), '180° は中心角 ∠AOB です。円周角はその半分です。'), mv('PLANE-CIRCLE', R(45), '直径に対する円周角は、中心角 180° の半分です。')],
          point: '直径に対する円周角は 90°。'
        },
        {
          kind: 'length', ask: '辺 AC の長さを求めなさい。', value: AC, fact: cmL('AC', AC),
          hints: ['△ABC は ∠ACB＝90° の直角三角形です。斜辺（直角の向かいの辺）はどれかな？', `三平方の定理：${M('AC^2+BC^2=AB^2')}`],
          hl: [['aux:C', 'rm:C', 'AB'], ['aux:C', 'rm:C', 'AB', 'AC', 'BC'], ['aux:C', 'rm:C']],
          solution: `△ABC は ∠ACB＝90° の直角三角形で、斜辺は AB。<br>${M(`AC^2=AB^2-BC^2=${H}^2-${L1}^2=${H * H - L1 * L1}`)}<br>AC＞0 より ${M(`AC=${L2}`)}<br>答え：${cmL('AC', AC)}`,
          matchers: [mv('PLANE-PYTH', RS(H * H + L1 * L1), '斜辺は直角の向かいの AB です。AB² に BC² をたしていないかな。', ['AB']), mv('PLANE-PYTH', R(H * H - L1 * L1), 'AC² の値のままです。最後に平方根をとろう。'), mv('PLANE-PYTH', R(H - L1), '長さをそのまま引き算しても求められません。三平方の定理を使おう。')],
          point: '直角三角形の斜辺は、直角の向かいの辺。'
        },
        {
          kind: 'ratio', ratioNames: ['△' + X, '△ABC'], ask: `△${X} と △ABC は相似です。相似比（△${X}：△ABC）を、最も簡単な整数の比で求めなさい。`,
          ratio: [ra, rb], fact: `△${X}∽△ABC、相似比 ${ratioL(ra, rb)}`,
          hints: [`${shared} が共通で、∠CHA＝∠ACB＝90° です。頂点の対応は ${corr}`, `長さがわかっている対応する辺は ${s1} と AB。相似比は ${s1}：AB`],
          hl: [hlX.concat(['rm:H', 'aux:C', 'rm:C']), [s1 === 'AC' ? 'AC' : 'BC', 'AB'], hlX],
          solution: `△${X} と △ABC で、${shared} が共通、${isACH ? '∠AHC' : '∠CHB'}＝∠ACB＝90°。対応は ${corr}。<br>${s1} と AB が対応するので ${M(`${s1}:AB=${rch(side, H)}`)}<br>答え：${ratioL(ra, rb)}`,
          matchers: [mr('PLANE-CORRESPOND', side, isACH ? L1 : L2, 'AC と BC は対応する辺ではありません。直角の向かいの辺（斜辺）どうしなどで確かめよう。')],
          point: '直角三角形の中に垂線をひくと、もとの三角形と相似な三角形ができます。'
        },
        {
          kind: 'length', ask: '線分 CH の長さを求めなさい。', value: CH, fact: cmL('CH', CH),
          hints: [`CH は △${X} の辺です。△ABC で対応する辺はどれかな？（${corr}）`, `CH に対応するのは ${chCorr}。${M(`CH:${chCorr}=${ra}:${rb}`)}`],
          hl: [['CH', chCorr === 'BC' ? 'BC' : 'AC'], ['CH', chCorr === 'BC' ? 'BC' : 'AC'], hlX],
          solution: `CH と ${chCorr} が対応するので ${M(`CH:${chCorr}=${ra}:${rb}`)}<br>${M(`CH=${nl(chCorrLen)}\\times\\frac{${ra}}{${rb}}=${nl(CH)}`)}<br>答え：${cmL('CH', CH)}`,
          matchers: [mv('PLANE-RATIO', rdiv(rmul(chCorrLen, R(rb)), R(ra)), '比の向きが逆になっていないかな。CH は小さいほうの三角形の辺です。', ['CH']), mv('PLANE-CORRESPOND', R(L2 * L2, H), 'それは AH の長さです。CH に対応する辺を確かめよう。', ['AH']), mv('PLANE-CORRESPOND', R(L1 * L1, H), 'それは BH の長さです。CH に対応する辺を確かめよう。', ['BH'])],
          point: '求める辺に対応する辺を見つけ、相似比を使おう。'
        },
        {
          kind: 'ratio', ratioNames: ['△' + X, '△ABC'], ask: `△${X} と △ABC の面積の比（△${X}：△ABC）を、最も簡単な整数の比で求めなさい。`,
          ratio: [ra * ra, rb * rb], fact: '',
          hints: ['相似な図形の面積の比は、相似比とどんな関係があったかな？', `相似比が m：n のとき、面積の比は ${M('m^2:n^2')}`],
          hl: [hlX, hlX, hlX],
          solution: `相似比は ${ratioL(ra, rb)} なので、面積の比は ${M(`${ra}^2:${rb}^2=${ra * ra}:${rb * rb}`)}<br>答え：${ratioL(ra * ra, rb * rb)}`,
          matchers: [mr('PLANE-AREA', ra, rb, '面積の比は相似比の2乗です。', hlX)],
          point: '相似な図形の面積の比は、相似比の2乗。'
        }
      ];
      return {
        model: { type: 'diameter', AB: H, BC: L1, AC: L2, sub: p.sub },
        diagram: Object.assign(D.exportFig(fig, '直径 AB をもつ円 O と、円周上の点 C、C から AB への垂線 CH の図', `AB は直径で ${H} cm、BC は ${L1} cm。CH は AB に垂直で、H に直角の印がある。`), { pts: svgPts(P) }),
        intro, steps
      };
    }
  };

  /* ===== E 接線と半径 ===== */
  const AREA_MAX = { p: 100, q: 25, s: 30 };
  const T_TANGENT = {
    id: 'circle-tangent', scene: 0, groups: [CIRC, PYTH, SIM, SIM, AREA],
    safe: { r: 6, d: 15, flipX: false, flipY: true, p3: [1, 0, 3, 2] },
    gen(r) {
      let rr0 = 3, d = 5;
      for (let i = 0; i < 400; i++) { rr0 = int(r, 2, 10); d = int(r, rr0 + 1, Math.min(30, Math.floor(rr0 * 4.1))); if (this.valid(rr0, d)) break; }
      return { r: rr0, d, flipX: r() < 0.5, flipY: r() < 0.5, p3: perm4(r) };
    },
    valid(r, d) {
      if (!(d > r && r >= 2)) return false;
      const beta = Math.acos(r / d) / D2R;
      if (beta < 38 || beta > 76 || Math.abs(beta - 60) <= 4) return false;
      const PA = RS(d * d - r * r), S = rmul(rmul(PA, R(r, 2)), R(r * r, d * d));
      // 面積の答えは大きすぎない数に（分母 ≤ 25、根号の中 ≤ 30、分子の係数 ≤ 100）
      return S.p <= AREA_MAX.p && S.q <= AREA_MAX.q && S.s <= AREA_MAX.s && R(r * r, d).q <= 16;
    },
    build(p) {
      const { r, d } = p;
      if (!this.valid(r, d)) return null;
      const beta = Math.acos(r / d), sx = p.flipX ? -1 : 1, sy = p.flipY ? -1 : 1;
      const m = { O: { x: 0, y: 0 }, P: { x: d * sx, y: 0 }, A: { x: r * Math.cos(beta) * sx, y: r * Math.sin(beta) * sy }, H: { x: r * r / d * sx, y: 0 }, Q: { x: r * sx, y: 0 } };
      const { T, P } = stage(m, [{ c: m.O, r }]);
      const fig = D.newFig();
      D.circle(fig, 'circle', P.O, T.len(r));
      fig.checks.onCircle.push({ c: P.O, r: T.len(r), p: P.A, name: 'A' }, { c: P.O, r: T.len(r), p: P.Q, name: 'Q' });
      const ext = D.lerp(P.P, P.A, 1.25);
      D.seg(fig, 'PA', P.P, ext); D.seg(fig, 'OA', P.O, P.A); D.seg(fig, 'OP', P.O, P.P); D.seg(fig, 'AH', P.A, P.H); D.seg(fig, 'AQ', P.A, P.Q);
      sub(fig, 'OH', P.O, P.H); sub(fig, 'PAs', P.P, P.A);
      D.rightMark(fig, 'rm:H', P.H, P.P, P.A);
      D.rightMark(fig, 'rm:A', P.A, P.O, P.P, { aux: 'aux:A' });
      D.region(fig, 'tri:OAP', [P.O, P.A, P.P]); D.region(fig, 'tri:OHA', [P.O, P.H, P.A]);
      for (const n of ['O', 'A', 'P', 'H', 'Q']) D.dot(fig, n, P[n]);
      const down = p.flipY ? 90 : 270;
      if (!names(fig, P, ['A', 'O', 'P', 'H', 'Q'], P.O, { O: down, H: down, Q: down, P: p.flipX ? 180 : 0 })) return null;
      if (!D.sideLabel(fig, 'len:OA', P.O, P.A, lenText(r), awaySide(P.O, P.A, P.P))) return null;
      if (!D.sideLabel(fig, 'len:OP', P.O, P.P, lenText(d), awaySide(P.O, P.P, P.A))) return null;
      if (!D.figOk(fig)) return null;
      // 選択肢の三角形が △OAP と相似に見えない（△OHA だけが相似）
      const tO = triAngles(m.O, m.A, m.P);
      if (!looksSimilar(tO, triAngles(m.O, m.H, m.A))) return null;
      for (const t of [[m.O, m.A, m.Q], [m.A, m.Q, m.P], [m.A, m.H, m.Q]]) if (looksSimilar(tO, triAngles(t[0], t[1], t[2]))) return null;

      const PA = RS(d * d - r * r), OH = R(r * r, d), SOAP = rmul(PA, R(r, 2)), SOHA = rmul(SOAP, R(r * r, d * d));
      const hlT = ['tri:OAP', 'tri:OHA'];
      const intro = `下の図で、直線 PA は点 A で円 O に接しています。点 H は A から線分 OP にひいた垂線と OP との交点、点 Q は線分 OP と円 O との交点です。OA＝${r} cm、OP＝${d} cm です。`;
      const steps = [
        {
          kind: 'angle', ask: '∠OAP の大きさを求めなさい。', value: R(90), fact: M('\\angle OAP=90^\\circ'),
          hints: ['円の接線と、接点を通る半径には、どんな関係があったかな？', '接線 PA と、接点 A を通る半径 OA の位置関係に注目しよう。'],
          hl: [['PA', 'OA'], ['PA', 'OA'], ['aux:A', 'rm:A']],
          solution: `円の接線は、接点を通る半径に垂直です。<br>PA は A で円に接し、OA は半径なので ${M('\\angle OAP=90^\\circ')}<br>答え：${M('90^\\circ')}`,
          matchers: [mv('PLANE-CIRCLE', R(180), '接線と半径は垂直に交わります。'), mv('PLANE-CIRCLE', R(45), '接線と半径は垂直に交わります。')],
          point: '接線は、接点を通る半径に垂直。'
        },
        {
          kind: 'length', ask: '線分 PA の長さを求めなさい。', value: PA, fact: cmL('PA', PA),
          hints: ['△OAP は ∠OAP＝90° の直角三角形です。斜辺はどれかな？', `三平方の定理：${M('OA^2+PA^2=OP^2')}`],
          hl: [['aux:A', 'rm:A', 'OP'], ['aux:A', 'rm:A', 'OP', 'OA', 'PAs'], ['aux:A', 'rm:A']],
          solution: `△OAP は ∠OAP＝90° の直角三角形で、斜辺は OP。<br>${M(`PA^2=OP^2-OA^2=${d}^2-${r}^2=${d * d - r * r}`)}<br>PA＞0 より ${M(`PA=${nl(PA)}`)}<br>答え：${cmL('PA', PA)}`,
          matchers: [mv('PLANE-PYTH', RS(d * d + r * r), '斜辺は直角の向かいの OP です。OP² に OA² をたしていないかな。', ['OP']), mv('PLANE-PYTH', R(d * d - r * r), 'PA² の値のままです。最後に平方根をとろう。'), mv('PLANE-PYTH', R(d - r), '長さをそのまま引き算しても求められません。三平方の定理を使おう。')],
          point: '直角三角形の斜辺は、直角の向かいの辺。根号はできるだけ簡単に。'
        },
        {
          kind: 'choice', ask: '△OAP と相似な三角形を、次から1つ選びなさい。',
          choices: choiceList([
            { label: '△OHA', ok: true },
            { label: '△OAQ', code: 'PLANE-CORRESPOND', msg: '△OAQ は OA＝OQ の二等辺三角形で、直角をもちません。' },
            { label: '△AQP', code: 'PLANE-CORRESPOND', msg: '△AQP は直角をもちません。△OAP と同じ大きさの角を2組もつ三角形を探そう。' },
            { label: '△AHQ', code: 'PLANE-CORRESPOND', msg: '△AHQ は直角をもちますが、∠AOP と等しい角をもちません。' }
          ], p.p3),
          fact: '△OAP∽△OHA（O→O、A→H、P→A）',
          hints: ['△OAP は直角三角形です。図の中で、ほかに直角をもつ三角形を探そう。', '直角の印がある三角形のうち、∠AOP を共通にもつものは？'],
          hl: [['rm:H', 'aux:A', 'rm:A'], ['rm:H', 'aux:A', 'rm:A', 'tri:OAP'], hlT],
          solution: '△OAP と △OHA で、<br>∠AOP＝∠HOA（共通）<br>∠OAP＝∠OHA＝90°<br>2組の角がそれぞれ等しいので、△OAP∽△OHA<br>答え：△OHA',
          point: '直角三角形の直角の頂点から斜辺へ垂線をひくと、相似な三角形ができます。'
        },
        {
          kind: 'length', ask: '線分 OH の長さを求めなさい。', value: OH, fact: cmL('OH', OH),
          hints: ['△OAP∽△OHA（O→O、A→H、P→A）から、OH に対応する辺を探そう。', `OH に対応するのは OA、OA に対応するのは OP。${M('OH:OA=OA:OP')}`],
          hl: [['OH', 'OA'], ['OH', 'OA', 'OP'], hlT],
          solution: `OH と OA、OA と OP が対応するので ${M('OH:OA=OA:OP')}<br>${M(`OH:${r}=${r}:${d}`)}<br>${M(`OH=\\frac{${r}\\times${r}}{${d}}=${nl(OH)}`)}<br>答え：${cmL('OH', OH)}`,
          matchers: [mv('PLANE-RATIO', R(d * d, r), '比の向きが逆になっていないかな。OH は小さいほうの三角形の辺です。', ['OH']), mv('PLANE-CORRESPOND', R(d - r), 'それは QP の長さです。OH を求めよう。', ['OH']), mv('PLANE-CORRESPOND', R(r), 'それは OQ（半径）の長さです。H は Q と別の点です。', ['OH'])],
          point: '相似な三角形の対応する辺で、比の式をつくろう。'
        },
        {
          kind: 'area', ask: '△OHA の面積を求めなさい。', value: SOHA, fact: '',
          hints: ['△OHA∽△OAP なので、面積の比は相似比の2乗です。まず △OAP の面積を求めよう。', `△OAP の面積＝OA×PA÷2、相似比 △OHA：△OAP＝${ratioL(...rr(r, d))}`],
          hl: [hlT, ['tri:OAP'], hlT],
          solution: `△OAP の面積は ${M(`${r}\\times${nl(PA)}\\div2=${nl(SOAP)}`)}<br>相似比 △OHA：△OAP＝${ratioL(...rr(r, d))} なので、面積の比は ${ratioL(...rr(r * r, d * d))}<br>${M(`${nl(SOAP)}\\times\\frac{${rr(r * r, d * d)[0]}}{${rr(r * r, d * d)[1]}}=${nl(SOHA)}`)}<br>答え：${M(`${nl(SOHA)}\\text{ cm}^2`)}`,
          matchers: [mv('PLANE-AREA', rmul(SOAP, R(r, d)), '面積の比は相似比の2乗です。相似比をそのままかけていないかな。', hlT), mv('PLANE-CHAIN', SOAP, 'それは △OAP の面積です。△OHA の面積を求めよう。', ['tri:OAP'])],
          point: '相似な図形の面積は、面積の比（相似比の2乗）を使って求められる。'
        }
      ];
      return {
        model: { type: 'tangent', OA: r, OP: d },
        diagram: Object.assign(D.exportFig(fig, '円 O と、点 A で接する直線 PA の図', `OA は ${r} cm、OP は ${d} cm。A から OP にひいた垂線の足が H で、直角の印がある。OP と円の交点が Q。`), { pts: svgPts(P) }),
        intro, steps
      };
    }
  };

  /* ===== G 正三角形・正方形と円 ===== */
  const T_REGULAR = {
    id: 'circle-regular', scene: 0, groups: [CIRC, PYTH, CIRC, PYTH, AREA],
    safe: { shape: 'tri', s: 6, q1: 'AOB', q5: 'a' },
    gen(r) { const shape = pick(r, ['tri', 'sq']); return { shape, s: shape === 'tri' ? int(r, 2, 12) : int(r, 2, 10), q1: pick(r, ['AOB', 'ADB']), q5: pick(r, ['a', 'b']) }; },
    build(p) { return p.shape === 'tri' ? this.tri(p) : this.sq(p); },
    tri(p) {
      const s = p.s; if (!(s >= 2 && s <= 12)) return null;
      const Rm = s / Math.sqrt(3);
      const at = deg => ({ x: Rm * Math.cos(deg * D2R), y: Rm * Math.sin(deg * D2R) });
      const m = { O: { x: 0, y: 0 }, A: at(90), B: at(210), C: at(330) };
      m.H = { x: 0, y: m.B.y };
      const { T, P } = stage(m, [{ c: m.O, r: Rm }]);
      const fig = D.newFig();
      D.circle(fig, 'circle', P.O, T.len(Rm));
      for (const n of ['A', 'B', 'C']) fig.checks.onCircle.push({ c: P.O, r: T.len(Rm), p: P[n], name: n });
      D.seg(fig, 'AB', P.A, P.B); D.seg(fig, 'BC', P.B, P.C); D.seg(fig, 'CA', P.C, P.A); D.seg(fig, 'OB', P.O, P.B); D.seg(fig, 'OC', P.O, P.C);
      D.seg(fig, 'AH', P.A, P.H, { dash: true });
      sub(fig, 'OA', P.O, P.A); sub(fig, 'OH', P.O, P.H); sub(fig, 'BH', P.B, P.H);
      D.rightMark(fig, 'rm:H', P.H, P.C, P.A, { aux: 'aux:H' });
      D.angleMark(fig, 'ang:O', P.O, P.B, P.C, 1, { aux: 'aux:O', r: 16 });
      D.angleMark(fig, 'ang:A', P.A, P.B, P.C, 1, { aux: 'aux:O', r: 26 });
      const smallKey = p.q5 === 'a' ? 'OBC' : 'OBH';
      D.region(fig, 'tri:small', p.q5 === 'a' ? [P.O, P.B, P.C] : [P.O, P.B, P.H]); D.region(fig, 'tri:ABC', [P.A, P.B, P.C]);
      for (const n of ['A', 'B', 'C', 'O', 'H']) D.dot(fig, n, P[n]);
      if (!names(fig, P, ['A', 'B', 'C', 'H', 'O'], P.O, { H: 270, O: 20 })) return null;
      // 正三角形は3辺が等しい。BC の上下は H の名前や線でこみ合うので、長さは辺 AB の外側に書く
      if (!D.sideLabel(fig, 'len:AB', P.A, P.B, lenText(s), awaySide(P.A, P.B, P.C))) return null;
      if (!D.figOk(fig)) return null;
      const AH = rmul(RS(3), R(s, 2)), OA = rmul(RS(3), R(s, 3)), OH = rmul(RS(3), R(s, 6));
      const q5 = p.q5 === 'a' ? { name: '△OBC', r: [1, 3] } : { name: '△OBH', r: [1, 6] };
      const intro = `下の図のように、1辺が ${s} cm の正三角形 ABC が円 O に内接しています。点 H は辺 BC の中点で、A、O、H は一直線上にあります。`;
      const steps = [
        {
          kind: 'angle', ask: '∠BOC の大きさを求めなさい。', value: R(120), fact: M('\\angle BOC=120^\\circ'),
          hints: ['∠BAC と ∠BOC は、どちらも弧 BC に対する角です。∠BAC は何度かな？', '正三角形の角は 60°。中心角は、同じ弧に対する円周角の2倍です。'],
          hl: [['aux:O', 'ang:O', 'ang:A'], ['aux:O', 'ang:O', 'ang:A'], ['aux:O', 'ang:O', 'ang:A']],
          solution: `∠BAC＝60°（正三角形の角）。∠BOC は同じ弧 BC に対する中心角なので ${M('60^\\circ\\times2=120^\\circ')}<br>答え：${M('120^\\circ')}`,
          matchers: [mv('PLANE-CIRCLE', R(60), '60° は円周角 ∠BAC です。中心角は円周角の2倍です。'), mv('PLANE-CIRCLE', R(30), '中心角は円周角の2倍です（半分ではありません）。')],
          point: '中心角は、同じ弧に対する円周角の2倍。'
        },
        {
          kind: 'length', ask: '線分 AH の長さを求めなさい。', value: AH, fact: cmL('AH', AH),
          hints: ['H は BC の中点なので、AH⊥BC。△ABH は ∠AHB＝90° の直角三角形です。', `三平方の定理：${M('AH^2=AB^2-BH^2')}`],
          hl: [['aux:H', 'rm:H', 'AH', 'AB', 'BH'], ['aux:H', 'rm:H', 'AH', 'AB', 'BH'], ['aux:H', 'rm:H']],
          solution: `△ABH は ∠AHB＝90°、AB＝${s} cm、BH＝${M(nl(R(s, 2)))} cm の直角三角形。<br>${M(`AH^2=${s}^2-\\left(${nl(R(s, 2))}\\right)^2=${nl(R(3 * s * s, 4))}`)}<br>${M(`AH=${nl(AH)}`)}<br>答え：${cmL('AH', AH)}`,
          matchers: [mv('PLANE-PYTH', rmul(RS(5), R(s, 2)), '斜辺は直角の向かいの AB です。AB² から BH² をひこう。', ['AB']), mv('PLANE-PYTH', R(3 * s * s, 4), 'AH² の値のままです。最後に平方根をとろう。'), mv('PLANE-PYTH', R(s, 2), 'それは BH の長さです。', ['BH'])],
          point: '正三角形の高さは、半分に分けた直角三角形で三平方の定理を使う。'
        },
        {
          kind: 'length', ask: '円 O の半径 OA の長さを求めなさい。', value: OA, fact: cmL('OA', OA),
          hints: ['O は円の中心なので OA＝OB。△OBH（∠OHB＝90°）に注目しよう。', '∠BOC＝120°、OB＝OC なので ∠OBH＝30°。△OBH は 30°・60°・90° の直角三角形で、辺の比は BH：OB＝√3：2（1：2：√3）。'],
          hl: [['OA', 'OB', 'aux:H', 'rm:H'], ['OB', 'OH', 'BH', 'aux:H', 'rm:H', 'aux:O', 'ang:O'], ['OB', 'OH', 'BH', 'aux:H', 'rm:H']],
          solution: `OA＝OB＝x とすると、OH＝AH－x。△OBH で三平方の定理より<br>${M(`x^2=\\left(${nl(AH)}-x\\right)^2+\\left(${nl(R(s, 2))}\\right)^2`)}<br>${M(`2\\times${nl(AH)}\\,x=${nl(R(3 * s * s, 4))}+${nl(R(s * s, 4))}=${s * s}`)}<br>${M(`x=\\frac{${s * s}}{${nl(rmul(AH, R(2)))}}=${nl(OA)}`)}<br>（別の考え方：△OBH は 30°・60°・90° の直角三角形なので ${M(`OB=BH\\times\\frac{2}{\\sqrt{3}}`)}）<br>答え：${cmL('OA', OA)}`,
          matchers: [mv('PLANE-CHAIN', rmul(RS(3), R(s, 4)), 'O は AH のまん中ではありません。OA＝OB を使って式を立てよう。', ['OA', 'OH']), mv('PLANE-CIRCLE', R(s, 2), '半径は辺の半分ではありません。OA＝OB を使って式を立てよう。')],
          point: '円の中心は、各頂点から等しい距離にある（OA＝OB＝OC）。'
        },
        {
          kind: 'length', ask: '線分 OH の長さを求めなさい。', value: OH, fact: '',
          hints: ['O は線分 AH の上にあります。', `${M('OH=AH-OA')}（または △OBH で三平方の定理）`],
          hl: [['AH', 'OA', 'OH'], ['OA', 'OH'], ['OH']],
          solution: `${M(`OH=AH-OA=${nl(AH)}-${nl(OA)}=${nl(OH)}`)}<br>答え：${cmL('OH', OH)}`,
          matchers: [mv('PLANE-CHAIN', OA, 'それは OA（半径）です。OH＝AH－OA。', ['OA']), mv('PLANE-CHAIN', rmul(RS(3), R(s, 4)), 'O は AH のまん中ではありません。', ['OH'])],
          point: '前の問で求めた長さを組み合わせよう。'
        },
        {
          kind: 'ratio', ratioNames: [q5.name, '△ABC'], ask: `${q5.name} と △ABC の面積の比（${q5.name}：△ABC）を、最も簡単な整数の比で求めなさい。`,
          ratio: q5.r, fact: '',
          hints: [p.q5 === 'a' ? '△OBC と △ABC は底辺 BC が共通です。面積の比は高さの比です。' : '△OBH の底辺 BH は BC の半分です。高さは OH と AH。', p.q5 === 'a' ? `高さは OH と AH。${M('OH:AH')}` : `△OBH＝${M('\\frac{1}{2}\\times BH\\times OH')}、△ABC＝${M('\\frac{1}{2}\\times BC\\times AH')}`],
          hl: [['tri:small', 'tri:ABC'], ['tri:small', 'OH', 'AH'], ['tri:small', 'tri:ABC']],
          solution: p.q5 === 'a'
            ? `底辺 BC が共通なので、面積の比は高さの比 OH：AH。<br>${M(`OH:AH=${nl(OH)}:${nl(AH)}=1:3`)}<br>答え：${ratioL(1, 3)}`
            : `BH：BC＝1：2、OH：AH＝1：3 なので、面積の比は ${M('1\\times1:2\\times3=1:6')}<br>答え：${ratioL(1, 6)}`,
          matchers: p.q5 === 'a'
            ? [mr('PLANE-AREA', 1, 9, '2つの三角形は相似ではありません。底辺が同じなので、面積の比は高さの比です。'), mr('PLANE-CHAIN', 1, 2, 'O は AH のまん中ではありません。OH：AH を確かめよう。')]
            : [mr('PLANE-CHAIN', 1, 3, '△OBH の底辺は BC の半分です。'), mr('PLANE-AREA', 1, 9, '2つの三角形は相似ではありません。底辺と高さの比を使おう。')],
          point: '底辺（または高さ）が同じ三角形の面積の比は、高さ（または底辺）の比。'
        }
      ];
      return {
        model: { type: 'regular-tri', s, q5: p.q5 },
        diagram: Object.assign(D.exportFig(fig, '円 O に内接する正三角形 ABC の図', `正三角形 ABC の1辺は ${s} cm。O は円の中心、H は BC の中点で、A から H へ破線がある。`), { pts: svgPts(P) }),
        intro, steps
      };
    },
    sq(p) {
      const s = p.s; if (!(s >= 2 && s <= 10)) return null;
      const Rm = s / Math.sqrt(2);
      const at = deg => ({ x: Rm * Math.cos(deg * D2R), y: Rm * Math.sin(deg * D2R) });
      const m = { O: { x: 0, y: 0 }, A: at(135), B: at(225), C: at(315), D: at(45) };
      m.M = { x: m.A.x, y: 0 };
      const { T, P } = stage(m, [{ c: m.O, r: Rm }]);
      const fig = D.newFig();
      D.circle(fig, 'circle', P.O, T.len(Rm));
      for (const n of ['A', 'B', 'C', 'D']) fig.checks.onCircle.push({ c: P.O, r: T.len(Rm), p: P[n], name: n });
      D.seg(fig, 'AB', P.A, P.B); D.seg(fig, 'BC', P.B, P.C); D.seg(fig, 'CD', P.C, P.D); D.seg(fig, 'DA', P.D, P.A);
      D.seg(fig, 'AC', P.A, P.C); D.seg(fig, 'BD', P.B, P.D); D.seg(fig, 'OM', P.O, P.M, { dash: true });
      sub(fig, 'OA', P.O, P.A); sub(fig, 'OB', P.O, P.B); sub(fig, 'AM', P.A, P.M);
      D.rightMark(fig, 'rm:M', P.M, P.A, P.O, { aux: 'aux:M' });
      D.rightMark(fig, 'rm:B', P.B, P.A, P.C, { aux: 'aux:B' });
      if (p.q1 === 'AOB') D.angleMark(fig, 'ang:Q1', P.O, P.A, P.B, 1, { aux: 'aux:Q1', r: 16 });
      else D.angleMark(fig, 'ang:Q1', P.D, P.A, P.B, 1, { aux: 'aux:Q1', r: 26 });
      const small = p.q5 === 'a' ? { name: '△OAB', r: [1, 4], pts: [P.O, P.A, P.B] } : { name: '△OAM', r: [1, 8], pts: [P.O, P.A, P.M] };
      D.region(fig, 'tri:small', small.pts); D.region(fig, 'sq', [P.A, P.B, P.C, P.D]);
      for (const n of ['A', 'B', 'C', 'D', 'O', 'M']) D.dot(fig, n, P[n]);
      if (!names(fig, P, ['A', 'B', 'C', 'D', 'O', 'M'], P.O, { O: 0, M: 0 })) return null;
      if (!D.sideLabel(fig, 'len:BC', P.B, P.C, lenText(s), awaySide(P.B, P.C, P.A))) return null;
      if (!D.figOk(fig)) return null;
      const AC = rmul(RS(2), R(s)), OA = rmul(RS(2), R(s, 2)), OM = R(s, 2);
      const q1v = p.q1 === 'AOB' ? 90 : 45;
      const intro = `下の図のように、1辺が ${s} cm の正方形 ABCD が円 O に内接しています。対角線 AC、BD は O で交わり、点 M は辺 AB の中点です。`;
      const steps = [
        {
          kind: 'angle', ask: `∠${p.q1} の大きさを求めなさい。`, value: R(q1v), fact: M(`\\angle ${p.q1}=${q1v}^\\circ`),
          hints: p.q1 === 'AOB' ? ['円の中心 O のまわりの角は 360°。正方形の4つの頂点で、円周は4つの等しい弧に分かれます。', '∠AOB は弧 AB に対する中心角です。'] : ['∠ADB は弧 AB に対する円周角です。同じ弧に対する中心角 ∠AOB は何度かな？', '中心のまわり 360° を4等分した角が ∠AOB。円周角は中心角の半分です。'],
          hl: [['aux:Q1', 'ang:Q1'], ['aux:Q1', 'ang:Q1', 'OA', 'OB'], ['aux:Q1', 'ang:Q1']],
          solution: p.q1 === 'AOB' ? `正方形の4つの頂点で円周は4等分されるので、${M('\\angle AOB=360^\\circ\\div4=90^\\circ')}<br>答え：${M('90^\\circ')}` : `${M('\\angle AOB=360^\\circ\\div4=90^\\circ')}。∠ADB は同じ弧 AB に対する円周角なので ${M('90^\\circ\\div2=45^\\circ')}<br>答え：${M('45^\\circ')}`,
          matchers: p.q1 === 'AOB' ? [mv('PLANE-CIRCLE', R(45), '45° は円周角です。中心角 ∠AOB は円周角の2倍です。')] : [mv('PLANE-CIRCLE', R(90), '90° は中心角 ∠AOB です。円周角はその半分です。')],
          point: '中心角は、同じ弧に対する円周角の2倍。'
        },
        {
          kind: 'length', ask: '対角線 AC の長さを求めなさい。', value: AC, fact: cmL('AC', AC),
          hints: ['△ABC は ∠ABC＝90° の直角二等辺三角形です。', `三平方の定理：${M('AC^2=AB^2+BC^2')}`],
          hl: [['aux:B', 'rm:B', 'AC'], ['aux:B', 'rm:B', 'AC'], ['aux:B', 'rm:B']],
          solution: `${M(`AC^2=${s}^2+${s}^2=${2 * s * s}`)}<br>${M(`AC=${nl(AC)}`)}<br>答え：${cmL('AC', AC)}`,
          matchers: [mv('PLANE-PYTH', R(2 * s * s), 'AC² の値のままです。最後に平方根をとろう。'), mv('PLANE-PYTH', R(2 * s), '2辺をそのままたしても対角線になりません。三平方の定理を使おう。')],
          point: '正方形の対角線は、1辺の √2 倍。'
        },
        {
          kind: 'length', ask: '円 O の半径 OA の長さを求めなさい。', value: OA, fact: cmL('OA', OA),
          hints: ['正方形の対角線は、たがいに他を2等分します。O は対角線 AC のどこにあるかな？', 'O は AC の中点なので、OA は AC の半分です。'],
          hl: [['AC', 'BD'], ['AC', 'OA'], ['OA']],
          solution: `正方形の対角線はたがいに他を2等分するので、O は AC の中点（AC は円 O の直径）。<br>${M(`OA=${nl(AC)}\\div2=${nl(OA)}`)}<br>答え：${cmL('OA', OA)}`,
          matchers: [mv('PLANE-CHAIN', AC, 'それは直径 AC です。半径はその半分です。', ['AC']), mv('PLANE-CIRCLE', R(s, 2), 'それは OM の長さです。半径は中心から円周上の点 A までの長さです。', ['OM'])],
          point: '90° の円周角に対する弦は直径。'
        },
        {
          kind: 'length', ask: '線分 OM の長さを求めなさい。', value: OM, fact: '',
          hints: ['△OAM は ∠OMA＝90° の直角三角形です（OA＝OB の二等辺三角形で、M は AB の中点）。', `三平方の定理：${M('OM^2=OA^2-AM^2')}`],
          hl: [['aux:M', 'rm:M', 'OA', 'AM'], ['aux:M', 'rm:M', 'OA', 'AM'], ['aux:M', 'rm:M']],
          solution: `${M(`OM^2=OA^2-AM^2=\\left(${nl(OA)}\\right)^2-\\left(${nl(R(s, 2))}\\right)^2=${nl(R(s * s, 4))}`)}<br>${M(`OM=${nl(OM)}`)}<br>答え：${cmL('OM', OM)}`,
          matchers: [mv('PLANE-CHAIN', OA, 'それは半径 OA です。', ['OA']), mv('PLANE-PYTH', R(s * s, 4), 'OM² の値のままです。最後に平方根をとろう。')],
          point: '中心から弦へひいた垂線は、弦を2等分する。'
        },
        {
          kind: 'ratio', ratioNames: [small.name, '正方形ABCD'], ask: `${small.name} と正方形 ABCD の面積の比（${small.name}：正方形ABCD）を、最も簡単な整数の比で求めなさい。`,
          ratio: small.r, fact: '',
          hints: ['正方形は2本の対角線で、合同な4つの三角形に分かれます。', p.q5 === 'a' ? '正方形の面積を4つの合同な三角形で表すと？' : '△OAM は △OAB を OM で2等分したものです。'],
          hl: [['tri:small', 'sq'], ['tri:small'], ['tri:small']],
          solution: p.q5 === 'a' ? `2本の対角線で正方形は合同な4つの三角形に分かれ、△OAB はその1つ。<br>答え：${ratioL(1, 4)}` : `△OAB は正方形の ${M('\\frac{1}{4}')}、△OAM は △OAB の半分なので正方形の ${M('\\frac{1}{8}')}。<br>答え：${ratioL(1, 8)}`,
          matchers: p.q5 === 'a' ? [mr('PLANE-CHAIN', 1, 2, '△OAB は正方形の半分ではありません。対角線は2本あります。')] : [mr('PLANE-CHAIN', 1, 4, 'それは △OAB と正方形の比です。△OAM はその半分です。')],
          point: '図形を合同な部分に分けて面積の比を考えよう。'
        }
      ];
      return {
        model: { type: 'regular-sq', s, q1: p.q1, q5: p.q5 },
        diagram: Object.assign(D.exportFig(fig, '円 O に内接する正方形 ABCD の図', `正方形 ABCD の1辺は ${s} cm。対角線 AC と BD が中心 O で交わり、O から辺 AB の中点 M へ破線がある。`), { pts: svgPts(P) }),
        intro, steps
      };
    }
  };

  /* =====================================================================
   * 場面2（相似・面積比のグループ）
   * ===================================================================== */

  /* ===== C 平行線と線分比（台形・ピラミッド形） ===== */
  const T_PARALLEL = {
    id: 'sim-parallel', scene: 1, groups: [SIM, SIM, SIM, SIM, AREA],
    safe: { shape: 'trap', side: 0, q5: 'b', p1: [3, 0, 1, 2], a: 1, b: 2, w: 3, ao: 2, bd: 2 },
    gen(r) {
      const shape = pick(r, ['trap', 'pyr']);
      const o = { shape, side: int(r, 0, 2), q5: pick(r, ['a', 'b']), p1: perm4(r) };
      if (shape === 'trap') {
        for (let i = 0; i < 400; i++) {
          Object.assign(o, { a: int(r, 1, 5), b: int(r, 2, 6), w: int(r, 1, 3), ao: int(r, 1, 3), bd: int(r, 1, 3) });
          if (this.trapGeom(o)) break;
        }
      } else {
        for (let i = 0; i < 400; i++) {
          Object.assign(o, { p: int(r, 1, 4), q: int(r, 1, 4), u: int(r, 2, 5), v: int(r, 2, 5), w: int(r, 2, 5) });
          if (this.pyrGeom(o) && (o.p !== o.q || r() < 0.2)) break; // D が AB の中点になる値は少なめに
        }
      }
      return o;
    },
    build(p) { return p.shape === 'trap' ? this.trap(p) : this.pyr(p); },
    trapGeom(p) {
      const { a, b, w, ao, bd } = p;
      if (!(a >= 1 && b > a && gcd(a, b) === 1 && a / b >= 0.3 && a / b <= 0.75 && b * w <= 18)) return null;
      const AD = a * w, BC = b * w, AC = (a + b) * ao, BD = (a + b) * bd;
      const xA = ((BD * BD - AC * AC) / (AD + BC) + BC - AD) / 2, h2 = AC * AC - (BC - xA) * (BC - xA);
      if (!(h2 > 0)) return null;
      const h = Math.sqrt(h2);
      if (h < 0.4 * BC || h > 1.1 * BC || xA < -0.25 * BC || xA + AD > 1.25 * BC) return null;
      return { AD, BC, AC, BD, xA, h };
    },
    trap(p) {
      const g = this.trapGeom(p); if (!g) return null;
      const { a, b } = p, AO = p.ao * a, OC = p.ao * b, OD = p.bd * a;
      const m = { B: { x: 0, y: 0 }, C: { x: g.BC, y: 0 }, A: { x: g.xA, y: g.h }, D: { x: g.xA + g.AD, y: g.h } };
      m.O = { x: m.A.x + (m.C.x - m.A.x) * a / (a + b), y: m.A.y + (m.C.y - m.A.y) * a / (a + b) };
      const { P } = stage(m, []);
      const fig = D.newFig();
      for (const [k, X, Y] of [['AD', 'A', 'D'], ['BC', 'B', 'C'], ['AB', 'A', 'B'], ['CD', 'C', 'D'], ['AC', 'A', 'C'], ['BD', 'B', 'D']]) D.seg(fig, k, P[X], P[Y]);
      for (const [k, X, Y] of [['AO', 'A', 'O'], ['OC', 'O', 'C'], ['OD', 'O', 'D'], ['OB', 'O', 'B']]) sub(fig, k, P[X], P[Y]);
      D.parallelMark(fig, 'par', P.A, P.D, 1, 0.5); D.parallelMark(fig, 'par', P.B, P.C, 1, 0.5);
      fig.checks.parallel.push([[P.A, P.D], [P.B, P.C]]);
      D.region(fig, 'tri:AOD', [P.A, P.O, P.D]); D.region(fig, 'tri:COB', [P.C, P.O, P.B]); D.region(fig, 'tri:AOB', [P.A, P.O, P.B]); D.region(fig, 'quad:ABCD', [P.A, P.B, P.C, P.D]);
      for (const n of ['A', 'B', 'C', 'D', 'O']) D.dot(fig, n, P[n]);
      const cen = D.lerp(D.lerp(P.A, P.C, 0.5), D.lerp(P.B, P.D, 0.5), 0.5);
      if (!names(fig, P, ['A', 'B', 'C', 'D', 'O'], cen, { O: D.dirOf(P.O, D.lerp(P.A, P.B, 0.5)) })) return null;
      if (!D.sideLabel(fig, 'len:AD', P.A, P.D, lenText(g.AD), awaySide(P.A, P.D, P.B))) return null;
      if (!D.sideLabel(fig, 'len:BC', P.B, P.C, lenText(g.BC), awaySide(P.B, P.C, P.A))) return null;
      if (!D.sideLabel(fig, 'len:AO', P.A, P.O, lenText(AO), awaySide(P.A, P.O, P.B))) return null;
      if (!D.sideLabel(fig, 'len:BD', P.B, P.D, lenText(g.BD), awaySide(P.B, P.D, P.C))) return null;
      if (!D.figOk(fig)) return null;
      const SIDE = [['AD', 'CB'], ['OA', 'OC'], ['OD', 'OB']][p.side];
      const corr = 'A→C、O→O、D→B';
      const hlT = ['tri:AOD', 'tri:COB'];
      const q5a = p.q5 === 'a';
      const intro = `下の図の四角形 ABCD で、AD∥BC です。対角線 AC と BD の交点を O とします。AD＝${g.AD} cm、BC＝${g.BC} cm、AO＝${AO} cm、BD＝${g.BD} cm です。`;
      const steps = [
        {
          kind: 'choice', ask: `AD∥BC から、△AOD と相似な三角形があります。△AOD の辺 ${SIDE[0]} に対応する辺を、次から1つ選びなさい。`,
          choices: choiceList([{ label: '辺' + SIDE[1], ok: true }, ...['CB', 'OC', 'OB', 'AB'].filter(s => s !== SIDE[1]).slice(0, 3).map(s => ({ label: '辺' + s, code: 'PLANE-CORRESPOND', msg: `△AOD∽△COB（${corr}）。等しい角（錯角・対頂角）の頂点どうしが対応します。` }))], p.p1),
          fact: `△AOD∽△COB（${corr}）`,
          hints: ['AD∥BC なので、錯角が等しくなります。∠DAO と等しい角はどれかな？', '∠DAO＝∠BCO（錯角）、∠AOD＝∠COB（対頂角）。だから △AOD と △COB が相似です。'],
          hl: [['par', 'AD', 'BC', 'AC'], hlT, hlT],
          solution: `AD∥BC より ∠DAO＝∠BCO、∠ADO＝∠CBO（錯角）。よって △AOD∽△COB で、対応は ${corr}。<br>辺 ${SIDE[0]} に対応する辺は ${SIDE[1]}。<br>答え：辺${SIDE[1]}`,
          point: '平行線があると錯角が等しくなり、相似な三角形ができます。'
        },
        {
          kind: 'ratio', ratioNames: ['△AOD', '△COB'], ask: '△AOD と △COB の相似比（△AOD：△COB）を、最も簡単な整数の比で求めなさい。',
          ratio: [a, b], fact: `相似比 △AOD：△COB＝${ratioL(a, b)}`,
          hints: ['長さがわかっている対応する辺の組を探そう。', '辺 AD と辺 CB が対応します。相似比は AD：CB'],
          hl: [['AD', 'BC'], ['AD', 'BC'], hlT],
          solution: `${M(`AD:CB=${rch(g.AD, g.BC)}`)}<br>答え：${ratioL(a, b)}`,
          matchers: [mr('PLANE-CORRESPOND', AO, g.BC, 'AO と CB は対応する辺ではありません。'), mr('PLANE-CHAIN', a, a + b, 'それは AO：AC の比です。△AOD と △COB の対応する辺で比べよう。')],
          point: '相似比は、対応する辺の長さの比。'
        },
        {
          kind: 'length', ask: '線分 OC の長さを求めなさい。', value: R(OC), fact: cmL('OC', R(OC)),
          hints: ['OC は △COB の辺です。△AOD で対応する辺はどれかな？', `OC に対応するのは OA。${M(`AO:CO=${a}:${b}`)}`],
          hl: [['OC', 'AO'], ['OC', 'AO', 'len:AO'], ['OC', 'AO']],
          solution: `${M(`AO:CO=${a}:${b}`)} より ${M(`${AO}:CO=${a}:${b}`)}<br>${M(`CO=${fmul(AO, b, a)}=${OC}`)}<br>答え：${cmL('OC', R(OC))}`,
          matchers: [mv('PLANE-RATIO', R(AO * a, b), '比の向きが逆になっていないかな。OC は大きいほうの △COB の辺です。', ['OC'])],
          point: '対応する辺の比は、相似比と同じ。'
        },
        {
          kind: 'length', ask: '線分 OD の長さを求めなさい。', value: R(OD), fact: '',
          hints: [`OD：OB は相似比と同じ ${ratioL(a, b)}。BD 全体は何等分になっているかな？`, `${M(`OD:BD=${a}:(${a}+${b})`)}`],
          hl: [['OD', 'OB'], ['OD', 'OB'], ['OD']],
          solution: `${M(`OD:OB=${a}:${b}`)} なので ${M(`OD:BD=${a}:${a + b}`)}<br>${M(`OD=${g.BD}\\times\\frac{${a}}{${a + b}}=${OD}`)}<br>答え：${cmL('OD', R(OD))}`,
          matchers: [mv('PLANE-CHAIN', R(g.BD * a, b), 'OD：OB＝' + a + '：' + b + ' です。BD 全体は OD＋OB なので、OD：BD＝' + a + '：' + (a + b) + '。', ['OD', 'OB']), mv('PLANE-CORRESPOND', R(p.bd * b), 'それは OB の長さです。', ['OB']), mv('PLANE-CHAIN', R(g.BD, 2), 'O は BD のまん中ではありません。', ['OD'])],
          point: '全体を比で分けるときは、比の和を全体にあてよう。'
        },
        {
          kind: 'ratio', ratioNames: ['△AOD', q5a ? '△COB' : '四角形ABCD'], ask: q5a ? '△AOD と △COB の面積の比（△AOD：△COB）を、最も簡単な整数の比で求めなさい。' : '△AOD と四角形 ABCD の面積の比（△AOD：四角形ABCD）を、最も簡単な整数の比で求めなさい。',
          ratio: q5a ? [a * a, b * b] : [a * a, (a + b) * (a + b)], fact: '',
          hints: q5a ? ['相似な図形の面積の比は、相似比とどんな関係があったかな？', `相似比が m：n のとき、面積の比は ${M('m^2:n^2')}`] : ['四角形 ABCD は、対角線で4つの三角形に分かれます。△AOD と △AOB は、底辺を OD・OB と見ると高さが同じ三角形です。', `△AOD の面積を ${M(String(a * a))} とすると、△COB は ${M(String(b * b))}（相似比の2乗）。△AOB と △COD はそれぞれいくつかな？`],
          hl: q5a ? [hlT, hlT, hlT] : [['tri:AOD', 'tri:AOB', 'OD', 'OB'], ['tri:AOD', 'tri:COB', 'tri:AOB'], ['tri:AOD', 'quad:ABCD']],
          solution: q5a ? `相似比 ${ratioL(a, b)} なので、面積の比は ${M(`${a}^2:${b}^2=${a * a}:${b * b}`)}<br>答え：${ratioL(a * a, b * b)}` : `△AOD の面積を ${M(String(a * a))} とすると、△COB は ${M(String(b * b))}（相似比 ${ratioL(a, b)} の2乗）。<br>△AOB は △AOD と高さが同じで、底辺の比 ${M(`OD:OB=${a}:${b}`)} なので ${M(String(a * b))}。同じように △COD も ${M(String(a * b))}。<br>四角形 ABCD は ${M(`${a * a}+${a * b}+${a * b}+${b * b}=${(a + b) * (a + b)}`)}<br>答え：${ratioL(a * a, (a + b) * (a + b))}`,
          matchers: q5a ? [mr('PLANE-AREA', a, b, '面積の比は相似比の2乗です。', hlT)] : [mr('PLANE-CHAIN', a * a, b * b, 'それは △AOD：△COB です。四角形 ABCD は4つの三角形を合わせたものです。', ['quad:ABCD']), mr('PLANE-CHAIN', a * a, a * a + b * b, '△AOB と △COD をわすれていないかな。四角形 ABCD は4つの三角形に分かれます。', ['tri:AOB']), mr('PLANE-AREA', a, a + b, '面積の比は、辺の比のままではありません。△AOD を基準に4つの三角形の面積を求めよう。')],
          point: q5a ? '相似な図形の面積の比は、相似比の2乗。' : '高さが同じ三角形の面積の比は底辺の比。相似比の2乗と組み合わせよう。'
        }
      ];
      return {
        model: { type: 'trapezoid', a, b, AD: g.AD, BC: g.BC, AO, BD: g.BD, q5: p.q5 },
        diagram: Object.assign(D.exportFig(fig, 'AD と BC が平行な四角形 ABCD と、対角線の交点 O の図', `AD は ${g.AD} cm、BC は ${g.BC} cm で、平行の印がある。対角線 AC と BD が O で交わる。AO は ${AO} cm、BD は ${g.BD} cm。`), { pts: svgPts(P) }),
        intro, steps
      };
    },
    pyrGeom(p) {
      const { p: pp, q, u, v, w } = p, n = pp + q;
      if (!(pp >= 1 && q >= 1 && pp / n >= 0.3 && pp / n <= 0.7)) return null;
      if (u === v && v === w) return null;
      const AB = n * u, AC = n * v, BC = n * w;
      if (Math.max(AB, AC, BC) > 22) return null;
      const xA = (AB * AB - AC * AC + BC * BC) / (2 * BC), h2 = AB * AB - xA * xA;
      if (!(h2 > 0)) return null;
      const tri = triAngles({ x: 0, y: 0 }, { x: BC, y: 0 }, { x: xA, y: Math.sqrt(h2) });
      if (tri[0] < 38 || tri[2] > 100) return null;
      return { AB, AC, BC, xA, h: Math.sqrt(h2) };
    },
    pyr(p) {
      const g = this.pyrGeom(p); if (!g) return null;
      const pp = p.p, q = p.q, n = pp + q;
      const AD = pp * p.u, DB = q * p.u, DE = pp * p.w, AE = pp * p.v, EC = q * p.v;
      const m = { B: { x: 0, y: 0 }, C: { x: g.BC, y: 0 }, A: { x: g.xA, y: g.h } };
      m.D = { x: m.A.x + (m.B.x - m.A.x) * pp / n, y: m.A.y + (m.B.y - m.A.y) * pp / n };
      m.E = { x: m.A.x + (m.C.x - m.A.x) * pp / n, y: m.A.y + (m.C.y - m.A.y) * pp / n };
      const { P } = stage(m, []);
      const fig = D.newFig();
      for (const [k, X, Y] of [['AB', 'A', 'B'], ['BC', 'B', 'C'], ['CA', 'C', 'A'], ['DE', 'D', 'E']]) D.seg(fig, k, P[X], P[Y]);
      for (const [k, X, Y] of [['AD', 'A', 'D'], ['DB', 'D', 'B'], ['AE', 'A', 'E'], ['EC', 'E', 'C']]) sub(fig, k, P[X], P[Y]);
      D.parallelMark(fig, 'par', P.D, P.E, 1, 0.5); D.parallelMark(fig, 'par', P.B, P.C, 1, 0.5);
      fig.checks.parallel.push([[P.D, P.E], [P.B, P.C]]);
      D.region(fig, 'tri:ADE', [P.A, P.D, P.E]); D.region(fig, 'tri:ABC', [P.A, P.B, P.C]); D.region(fig, 'quad', [P.D, P.B, P.C, P.E]);
      for (const n2 of ['A', 'B', 'C', 'D', 'E']) D.dot(fig, n2, P[n2]);
      const cen = { x: (P.A.x + P.B.x + P.C.x) / 3, y: (P.A.y + P.B.y + P.C.y) / 3 };
      if (!names(fig, P, ['A', 'B', 'C', 'D', 'E'], cen)) return null;
      if (!D.sideLabel(fig, 'len:AD', P.A, P.D, lenText(AD), awaySide(P.A, P.D, P.C))) return null;
      if (!D.sideLabel(fig, 'len:DB', P.D, P.B, lenText(DB), awaySide(P.D, P.B, P.C))) return null;
      if (!D.sideLabel(fig, 'len:AE', P.A, P.E, lenText(AE), awaySide(P.A, P.E, P.B))) return null;
      if (!D.sideLabel(fig, 'len:DE', P.D, P.E, lenText(DE), awaySide(P.D, P.E, P.A) * -1)) return null;
      if (!D.figOk(fig)) return null;
      const SIDE = [['DE', 'BC'], ['AD', 'AB'], ['AE', 'AC']][p.side];
      const corr = 'A→A、D→B、E→C';
      const hlT = ['tri:ADE', 'tri:ABC'];
      const q5a = p.q5 === 'a';
      const [sa, sb] = rr(pp, n);
      const intro = `下の図の △ABC で、点 D、E はそれぞれ辺 AB、AC 上の点で、DE∥BC です。AD＝${AD} cm、DB＝${DB} cm、DE＝${DE} cm、AE＝${AE} cm です。`;
      const steps = [
        {
          kind: 'choice', ask: `DE∥BC から、△ADE と相似な三角形があります。△ADE の辺 ${SIDE[0]} に対応する辺を、次から1つ選びなさい。`,
          choices: choiceList([{ label: '辺' + SIDE[1], ok: true }, ...['BC', 'AB', 'AC', 'DB'].filter(s => s !== SIDE[1]).slice(0, 3).map(s => ({ label: '辺' + s, code: 'PLANE-CORRESPOND', msg: `△ADE∽△ABC（${corr}）。等しい角（同位角）の頂点どうしが対応します。` }))], p.p1),
          fact: `△ADE∽△ABC（${corr}）`,
          hints: ['DE∥BC なので、同位角が等しくなります。∠ADE と等しい角はどれかな？', '∠ADE＝∠ABC、∠AED＝∠ACB（同位角）。だから △ADE と △ABC が相似です。'],
          hl: [['par', 'DE', 'BC'], hlT, hlT],
          solution: `DE∥BC より ∠ADE＝∠ABC、∠AED＝∠ACB（同位角）。よって △ADE∽△ABC で、対応は ${corr}。<br>辺 ${SIDE[0]} に対応する辺は ${SIDE[1]}。<br>答え：辺${SIDE[1]}`,
          point: '平行線があると同位角が等しくなり、相似な三角形ができます。'
        },
        {
          kind: 'ratio', ratioNames: ['△ADE', '△ABC'], ask: '△ADE と △ABC の相似比（△ADE：△ABC）を、最も簡単な整数の比で求めなさい。',
          ratio: [sa, sb], fact: `相似比 △ADE：△ABC＝${ratioL(sa, sb)}`,
          hints: ['長さがわかっている対応する辺の組を探そう。AD に対応するのは AB です。', `${M(`AB=AD+DB`)}。相似比は AD：AB`],
          hl: [['AD', 'AB'], ['AD', 'DB'], hlT],
          solution: `${M(`AB=${AD}+${DB}=${AD + DB}`)}<br>${M(`AD:AB=${rch(AD, AD + DB)}`)}<br>答え：${ratioL(sa, sb)}`,
          matchers: [mr('PLANE-CHAIN', pp, q, 'それは AD：DB です。AD に対応するのは AB（＝AD＋DB）です。', ['AD', 'DB'])],
          point: '相似比は、対応する辺どうしの比。AB は AD と DB の和。'
        },
        {
          kind: 'length', ask: '辺 BC の長さを求めなさい。', value: R(n * p.w), fact: cmL('BC', R(n * p.w)),
          hints: ['BC に対応する辺は DE です。', `${M(`DE:BC=${sa}:${sb}`)}`],
          hl: [['DE', 'BC'], ['DE', 'BC'], ['DE', 'BC']],
          solution: `${M(`DE:BC=${sa}:${sb}`)} より ${M(`${DE}:BC=${sa}:${sb}`)}<br>${M(`BC=${fmul(DE, sb, sa)}=${n * p.w}`)}<br>答え：${cmL('BC', R(n * p.w))}`,
          matchers: [mv('PLANE-CHAIN', R(DE * q, pp), 'AD：DB の比を使っていませんか。DE と BC の比は AD：AB です。', ['DE', 'BC']), mv('PLANE-RATIO', R(DE * pp, n), '比の向きが逆になっていないかな。BC は大きいほうの三角形の辺です。', ['BC'])],
          point: '求める辺と、それに対応する辺の比は、相似比と同じ。'
        },
        {
          kind: 'length', ask: '線分 EC の長さを求めなさい。', value: R(EC), fact: '',
          hints: ['DE∥BC のとき、AD：DB と AE：EC には、どんな関係があったかな？', `${M('AD:DB=AE:EC')}`],
          hl: [['AD', 'DB', 'AE', 'EC'], ['AD', 'DB', 'AE', 'EC'], ['AE', 'EC']],
          solution: `DE∥BC なので ${M('AD:DB=AE:EC')}<br>${M(`${AD}:${DB}=${AE}:EC`)}<br>${M(`EC=\\frac{${DB}\\times${AE}}{${AD}}=${EC}`)}<br>答え：${cmL('EC', R(EC))}`,
          matchers: [mv('PLANE-CHAIN', R(n * p.v), 'それは AC 全体の長さです。EC＝AC－AE。', ['AE', 'EC']), mv('PLANE-RATIO', R(AE * pp, q), '比の向きが逆になっていないかな。AD：DB＝AE：EC の順だよ。', ['EC'])],
          point: '平行線と線分の比：AD：DB＝AE：EC。'
        },
        {
          kind: 'ratio', ratioNames: ['△ADE', q5a ? '△ABC' : '四角形DBCE'], ask: q5a ? '△ADE と △ABC の面積の比（△ADE：△ABC）を、最も簡単な整数の比で求めなさい。' : '△ADE と四角形 DBCE の面積の比（△ADE：四角形DBCE）を、最も簡単な整数の比で求めなさい。',
          ratio: q5a ? [sa * sa, sb * sb] : rr(pp * pp, n * n - pp * pp), fact: '',
          hints: ['相似な図形の面積の比は、相似比の2乗です。', q5a ? `相似比 ${ratioL(sa, sb)} なので ${M(`${sa}^2:${sb}^2`)}` : `△ADE：△ABC＝${M(`${sa}^2:${sb}^2`)}。四角形 DBCE＝△ABC－△ADE`],
          hl: q5a ? [hlT, hlT, hlT] : [hlT, ['tri:ADE', 'quad'], ['tri:ADE', 'quad']],
          solution: q5a ? `相似比 ${ratioL(sa, sb)} なので、面積の比は ${M(`${sa}^2:${sb}^2=${sa * sa}:${sb * sb}`)}<br>答え：${ratioL(sa * sa, sb * sb)}` : `△ADE：△ABC＝${M(`${sa * sa}:${sb * sb}`)}。四角形 DBCE は ${M(`${sb * sb}-${sa * sa}=${sb * sb - sa * sa}`)} にあたる。<br>答え：${ratioL(...rr(pp * pp, n * n - pp * pp))}`,
          matchers: q5a ? [mr('PLANE-AREA', sa, sb, '面積の比は相似比の2乗です。', hlT)] : [mr('PLANE-CHAIN', sa * sa, sb * sb, 'それは △ADE：△ABC です。四角形 DBCE は △ABC から △ADE をのぞいた部分です。', ['quad']), mr('PLANE-AREA', pp, q, '面積の比は相似比の2乗を使って考えよう。')],
          point: '相似な図形の面積の比は、相似比の2乗。'
        }
      ];
      return {
        model: { type: 'pyramid', p: pp, q, u: p.u, v: p.v, w: p.w, AD, DB, DE, AE, EC, q5: p.q5 },
        diagram: Object.assign(D.exportFig(fig, '△ABC と、BC に平行な線分 DE の図', `D は AB 上、E は AC 上。DE と BC に平行の印がある。AD は ${AD} cm、DB は ${DB} cm、DE は ${DE} cm、AE は ${AE} cm。`), { pts: svgPts(P) }),
        intro, steps
      };
    }
  };

  /* ===== D 長方形の折り返し ===== */
  const T_FOLD = {
    id: 'sim-fold', scene: 1, groups: [SIM, PYTH, PYTH, SIM, AREA],
    safe: { t: 0, k: 2, swap: true, q1: 'DE', p1: [0, 1, 2, 3] },
    gen(r) {
      let o = this.safe;
      for (let i = 0; i < 200; i++) {
        const t = int(r, 0, TRIPLES.length - 1), kmax = Math.max(1, Math.min(4, Math.floor(26 / TRIPLES[t][2])));
        o = { t, k: int(r, 1, kmax), swap: r() < 0.5, q1: pick(r, ['DE', 'AD']), p1: perm4(r) };
        if (this.vals(o)) break;
      }
      return o;
    },
    vals(p) {
      const tr = TRIPLES[p.t]; if (!tr) return null;
      const H = (p.swap ? tr[1] : tr[0]) * p.k, BF = (p.swap ? tr[0] : tr[1]) * p.k, W = tr[2] * p.k, FC = W - BF;
      if (W > 26 || FC < 0.15 * W || FC > 0.85 * H) return null;
      const x = R(H * H + FC * FC, 2 * H), EC = R(H * H - FC * FC, 2 * H);
      if (req(x, R(FC)) || req(EC, R(FC)) || x.q > 12) return null;
      return { H, BF, W, FC, x, EC };
    },
    build(p) {
      const v = this.vals(p); if (!v) return null;
      const { H, BF, W, FC, x, EC } = v, xv = rval(x);
      const m = { A: { x: 0, y: H }, B: { x: 0, y: 0 }, C: { x: W, y: 0 }, D: { x: W, y: H }, F: { x: BF, y: 0 }, E: { x: W, y: H - xv } };
      const { P } = stage(m, []);
      const fig = D.newFig();
      D.seg(fig, 'AB', P.A, P.B); D.seg(fig, 'BF', P.B, P.F); D.seg(fig, 'FC', P.F, P.C); D.seg(fig, 'CE', P.C, P.E);
      D.seg(fig, 'ED', P.E, P.D, { dash: true }); D.seg(fig, 'DA', P.D, P.A, { dash: true });
      D.seg(fig, 'AE', P.A, P.E); D.seg(fig, 'AF', P.A, P.F); D.seg(fig, 'FE', P.F, P.E);
      D.rightMark(fig, 'rm:B', P.B, P.A, P.C); D.rightMark(fig, 'rm:C', P.C, P.B, P.D);
      D.rightMark(fig, 'rm:F', P.F, P.A, P.E, { aux: 'aux:F' });
      D.angleMark(fig, 'ang:BAF', P.A, P.B, P.F, 1, { aux: 'aux:ang', r: 30 });
      D.angleMark(fig, 'ang:CFE', P.F, P.C, P.E, 1, { aux: 'aux:ang', r: 22 });
      D.region(fig, 'tri:ABF', [P.A, P.B, P.F]); D.region(fig, 'tri:FCE', [P.F, P.C, P.E]); D.region(fig, 'tri:AED', [P.A, P.E, P.D]); D.region(fig, 'tri:AEF', [P.A, P.E, P.F]);
      for (const n of ['A', 'B', 'C', 'D', 'E', 'F']) D.dot(fig, n, P[n]);
      const cen = D.lerp(P.A, P.C, 0.5);
      if (!names(fig, P, ['A', 'B', 'C', 'D', 'E', 'F'], cen, { F: 270, E: 0 })) return null;
      if (!D.sideLabel(fig, 'len:AB', P.A, P.B, lenText(H), awaySide(P.A, P.B, P.C))) return null;
      if (!D.sideLabel(fig, 'len:AD', P.A, P.D, lenText(W), awaySide(P.A, P.D, P.B))) return null;
      if (!D.figOk(fig)) return null;
      const [ra, rb] = rr(H, FC);
      const times = R(FC * FC, H * H);
      const hlT = ['tri:ABF', 'tri:FCE'];
      const q1DE = p.q1 === 'DE';
      const intro = `下の図のように、長方形 ABCD を線分 AE を折り目として折り返したところ、頂点 D が辺 BC 上の点 F に重なりました。AB＝${H} cm、AD＝${W} cm です。`;
      const steps = [
        {
          kind: 'choice', ask: `線分 ${q1DE ? 'DE' : 'AD'} と長さが等しい線分を、次から1つ選びなさい。`,
          choices: choiceList(q1DE
            ? [{ label: '線分EF', ok: true }, { label: '線分EC', code: 'PLANE-CORRESPOND', msg: 'EC は折り返していない部分です。D が重なった点 F に注目しよう。' }, { label: '線分FC', code: 'PLANE-CORRESPOND', msg: 'FC は折り返しで重なる線分ではありません。' }, { label: '線分AE', code: 'PLANE-CORRESPOND', msg: 'AE は折り目です。D が重なった点 F に注目しよう。' }]
            : [{ label: '線分AF', ok: true }, { label: '線分AB', code: 'PLANE-CORRESPOND', msg: 'AB は長方形のもう一方の辺です。D が重なった点 F に注目しよう。' }, { label: '線分BF', code: 'PLANE-CORRESPOND', msg: 'BF は折り返しで重なる線分ではありません。' }, { label: '線分AE', code: 'PLANE-CORRESPOND', msg: 'AE は折り目です。D が重なった点 F に注目しよう。' }], p.p1),
          fact: '折り返しなので △AED≡△AEF（AF＝AD、EF＝ED）',
          hints: ['折り返した図形は、もとの図形と合同です。', '折り返す前と後で重なる点の組を書き出そう（D→？）。'],
          hl: [['tri:AED', 'tri:AEF'], ['tri:AED', 'tri:AEF'], ['tri:AED', 'tri:AEF']],
          solution: `折り返しなので △AED≡△AEF。D が F に重なるので、${q1DE ? 'DE＝FE' : 'AD＝AF'}。<br>答え：${q1DE ? '線分EF' : '線分AF'}`,
          point: '折り返しの問題では、重なる図形が合同。等しい辺・角を見つけよう。'
        },
        {
          kind: 'length', ask: '線分 BF の長さを求めなさい。', value: R(BF), fact: cmL('BF', R(BF)),
          hints: [`AF＝AD＝${W} cm です。△ABF は ∠B＝90° の直角三角形。`, `三平方の定理：${M('BF^2=AF^2-AB^2')}`],
          hl: [['tri:ABF', 'rm:B'], ['AF', 'AB'], ['tri:ABF']],
          solution: `AF＝AD＝${W} cm。△ABF は ∠B＝90° の直角三角形なので<br>${M(`BF^2=${W}^2-${H}^2=${BF * BF}`)}<br>${M(`BF=${BF}`)}<br>答え：${cmL('BF', R(BF))}`,
          matchers: [mv('PLANE-PYTH', RS(W * W + H * H), '斜辺は直角の向かいの AF です。AF² から AB² をひこう。', ['AF']), mv('PLANE-PYTH', R(W * W - H * H), 'BF² の値のままです。最後に平方根をとろう。'), mv('PLANE-PYTH', R(W - H), '長さをそのまま引き算しても求められません。三平方の定理を使おう。')],
          point: '折り返しで等しくなる長さ（AF＝AD）を三平方の定理に使おう。'
        },
        {
          kind: 'length', ask: '線分 DE の長さを求めなさい。', value: x, fact: cmL('DE', x),
          hints: [`DE＝x cm とすると、EF＝x cm、EC＝(${H}－x) cm。FC＝BC－BF です。`, `△EFC で三平方の定理：${M(`x^2=(${H}-x)^2+FC^2`)}`],
          hl: [['tri:FCE', 'rm:C'], ['tri:FCE', 'rm:C'], ['tri:FCE']],
          solution: `FC＝${W}－${BF}＝${FC}。DE＝EF＝x とすると EC＝${H}－x。△EFC で<br>${M(`x^2=(${H}-x)^2+${FC}^2`)}<br>${M(`${2 * H}x=${H * H}+${FC * FC}=${H * H + FC * FC}`)}<br>${M(`x=${nl(x)}`)}<br>答え：${cmL('DE', x)}`,
          matchers: [mv('PLANE-CORRESPOND', EC, 'それは EC の長さです。DE＝EF を求めよう。', ['CE']), mv('PLANE-CHAIN', R(H, 2), 'E は CD のまん中ではありません。三平方の定理で式を立てよう。'), mv('PLANE-CHAIN', R(FC), 'それは FC の長さです。')],
          point: '折り返しで等しい長さを x とおき、三平方の定理で方程式をつくろう。'
        },
        {
          kind: 'ratio', ratioNames: ['△ABF', '△FCE'], ask: '△ABF と △FCE は相似です。相似比（△ABF：△FCE）を、最も簡単な整数の比で求めなさい。',
          ratio: [ra, rb], fact: `相似比 △ABF：△FCE＝${ratioL(ra, rb)}`,
          hints: ['∠B＝∠C＝90°。∠AFE＝90° なので、∠BAF＝∠CFE です。対応は A→F、B→C、F→E。', '対応する辺 AB と FC の長さで比をとろう。FC＝BC－BF'],
          hl: [['aux:ang', 'ang:BAF', 'ang:CFE', 'aux:F', 'rm:F'], hlT, hlT],
          solution: `∠B＝∠C＝90°、∠BAF＝90°－∠AFB＝∠CFE なので △ABF∽△FCE（A→F、B→C、F→E）。<br>${M(ra === H ? `AB:FC=${H}:${FC}` : `AB:FC=${H}:${FC}=${ra}:${rb}`)}<br>答え：${ratioL(ra, rb)}`,
          matchers: [mr('PLANE-CORRESPOND', H, BF, 'AB と BF は同じ △ABF の辺です。対応する辺どうしで比べよう。'), mr('PLANE-CORRESPOND', R(H), EC, 'AB に対応するのは FC です（EC ではありません）。')],
          point: '直角が2つある図では、残りの角の関係から相似を見つけよう。'
        },
        {
          kind: 'times', ask: '△FCE の面積は、△ABF の面積の何倍ですか。', value: times, fact: '',
          hints: ['相似な図形の面積の比は、相似比の2乗です。', `△ABF：△FCE＝${M(`${ra}^2:${rb}^2`)}`],
          hl: [hlT, hlT, hlT],
          solution: `相似比 ${ratioL(ra, rb)} なので、面積の比は ${M(`${ra * ra}:${rb * rb}`)}。<br>△FCE は △ABF の ${M(`\\frac{${rb * rb}}{${ra * ra}}`)} 倍${(rb * rb) % (ra * ra) === 0 || gcd(rb * rb, ra * ra) > 1 ? `＝${M(nl(times))} 倍` : ''}。<br>答え：${M(nl(times))} 倍`,
          matchers: [mv('PLANE-AREA', R(FC, H), '面積の比は相似比の2乗です。', hlT), mv('PLANE-RATIO', R(H * H, FC * FC), '向きが逆です。△FCE が △ABF の何倍か、を求めよう。', hlT), mv('PLANE-RATIO', R(H, FC), '向きが逆で、2乗もしていません。', hlT)],
          point: '「A は B の何倍」は A÷B。面積なら相似比の2乗。'
        }
      ];
      return {
        model: { type: 'fold', AB: H, AD: W, BF, FC, x: [x.p, x.q] },
        diagram: Object.assign(D.exportFig(fig, '長方形 ABCD を AE で折り返した図', `長方形の AB は ${H} cm、AD は ${W} cm。D が BC 上の点 F に重なり、折り返す前の辺 AD、DE は破線。B と C に直角の印がある。`), { pts: svgPts(P) }),
        intro, steps
      };
    }
  };

  /* ===== F 中点連結定理と面積比 ===== */
  const T_MIDPOINT = {
    id: 'sim-midpoint', scene: 1, groups: [SIM, SIM, SIM, AREA, AREA],
    safe: { bc: 10, given: 'BC', angB: 62, angC: 55, q1: 'AMN', q3: 'BG', q4: 'GMN', q5: 'MBCN', p1: [0, 1, 2, 3] },
    gen(r) {
      const o = { bc: 2 * int(r, 3, 10), given: pick(r, ['BC', 'MN']), angB: int(r, 45, 78), angC: int(r, 45, 78), q1: pick(r, ['AMN', 'GMN']) };
      for (let i = 0; i < 100; i++) {
        Object.assign(o, { q3: pick(r, ['BG', 'CG', 'GN', 'CM']), q4: pick(r, ['GMN', 'AMN', 'GMNABC', 'AMNQ']), q5: pick(r, ['MBCN', 'GBC', 'GMN']) });
        if (this.combo(o)) break;
      }
      o.p1 = perm4(r);
      return o;
    },
    // 問3〜5の組み合わせ：同じ答えが2回出ない・前の問の解説に後の問の答えが出ない
    combo(p) {
      if (p.q4 === 'GMNABC' && p.q5 !== 'MBCN') return false;   // 問4の解説で △GBC＝⅓△ABC・△GMN＝1/12△ABC を使う
      if (p.q4 === 'AMNQ' && p.q5 !== 'GMN') return false;      // 1：3 と 3倍・⅓倍 は同じ数になる
      if (p.q4 === 'AMNQ' && p.q3 === 'GN') return false;       // 1：3 が2回
      return true;
    },
    build(p) {
      const bc = p.bc, mn = bc / 2;
      if (!(bc >= 6 && bc <= 20 && bc % 2 === 0)) return null;
      const q1v = p.q1 || 'AMN';
      if (!['AMN', 'GMN'].includes(q1v) || !this.combo(p)) return null;
      const tB = Math.tan(p.angB * D2R), tC = Math.tan(p.angC * D2R);
      const xA = bc * tC / (tB + tC), h = xA * tB;
      const m = { B: { x: 0, y: 0 }, C: { x: bc, y: 0 }, A: { x: xA, y: h } };
      m.M = { x: xA / 2, y: h / 2 }; m.N = { x: (xA + bc) / 2, y: h / 2 }; m.G = { x: (xA + bc) / 3, y: h / 3 };
      const tAMN = triAngles(m.A, m.M, m.N);
      if (tAMN[2] > 100) return null;
      for (const t of [[m.G, m.C, m.B], [m.M, m.B, m.C], [m.N, m.B, m.C]]) if (looksSimilar(tAMN, triAngles(t[0], t[1], t[2]))) return null;
      const { P } = stage(m, []);
      const fig = D.newFig();
      for (const [k, X, Y] of [['AB', 'A', 'B'], ['BC', 'B', 'C'], ['CA', 'C', 'A'], ['MN', 'M', 'N'], ['BN', 'B', 'N'], ['CM', 'C', 'M']]) D.seg(fig, k, P[X], P[Y]);
      for (const [k, X, Y] of [['BG', 'B', 'G'], ['GN', 'G', 'N'], ['CG', 'C', 'G'], ['GM', 'G', 'M']]) sub(fig, k, P[X], P[Y]);
      D.tick(fig, 'tk:AM', P.A, P.M, 1); D.tick(fig, 'tk:MB', P.M, P.B, 1);
      D.tick(fig, 'tk:AN', P.A, P.N, 2); D.tick(fig, 'tk:NC', P.N, P.C, 2);
      D.parallelMark(fig, 'par', P.M, P.N, 1, 0.5, { aux: 'aux:par' }); D.parallelMark(fig, 'par', P.B, P.C, 1, 0.5, { aux: 'aux:par' });
      fig.checks.parallel.push([[P.M, P.N], [P.B, P.C]]);
      D.region(fig, 'tri:AMN', [P.A, P.M, P.N]); D.region(fig, 'tri:ABC', [P.A, P.B, P.C]); D.region(fig, 'tri:GMN', [P.G, P.M, P.N]); D.region(fig, 'tri:GCB', [P.G, P.C, P.B]); D.region(fig, 'quad', [P.M, P.B, P.C, P.N]);
      for (const n of ['A', 'B', 'C', 'M', 'N', 'G']) D.dot(fig, n, P[n]);
      const cen = { x: (P.A.x + P.B.x + P.C.x) / 3, y: (P.A.y + P.B.y + P.C.y) / 3 };
      if (!names(fig, P, ['A', 'B', 'C', 'M', 'N', 'G'], cen, { G: 270, M: D.dirOf(P.B, P.A) + 90, N: D.dirOf(P.A, P.C) + 90 })) return null;
      if (p.given === 'BC') { if (!D.sideLabel(fig, 'len:BC', P.B, P.C, lenText(bc), awaySide(P.B, P.C, P.A))) return null; }
      else if (!D.sideLabel(fig, 'len:MN', P.M, P.N, lenText(mn), awaySide(P.M, P.N, P.B))) return null;
      if (!D.figOk(fig)) return null;
      const hlA = ['tri:AMN', 'tri:ABC'];
      const ask2 = p.given === 'BC' ? 'MN' : 'BC', val2 = p.given === 'BC' ? mn : bc;
      const gmCorr = 'G→G、M→C、N→B';
      const Q3 = {
        BG: { ask: 'BG：GN', s: ['BG', 'GN'], r: [2, 1], hl: ['BG', 'GN'], sol: 'GN：GB＝1：2 なので BG：GN＝2：1', m: [mr('PLANE-CHAIN', 1, 1, 'G は BN のまん中ではありません。△GMN と △GCB の相似を使おう。'), mr('PLANE-RATIO', 1, 2, '向きが逆です。BG：GN の順に書こう。')] },
        CG: { ask: 'CG：GM', s: ['CG', 'GM'], r: [2, 1], hl: ['CG', 'GM'], sol: 'GM：GC＝1：2 なので CG：GM＝2：1', m: [mr('PLANE-CHAIN', 1, 1, 'G は CM のまん中ではありません。△GMN と △GCB の相似を使おう。'), mr('PLANE-RATIO', 1, 2, '向きが逆です。CG：GM の順に書こう。')] },
        GN: { ask: 'GN：BN', s: ['GN', 'BN'], r: [1, 3], hl: ['GN', 'BN'], sol: 'GN：GB＝1：2 なので GN：BN＝1：(1＋2)＝1：3', m: [mr('PLANE-CHAIN', 1, 2, 'それは GN：GB です。BN 全体は GN＋GB です。', ['GN', 'BG']), mr('PLANE-RATIO', 2, 3, 'それは BG：BN です。GN と BN をくらべよう。')] },
        CM: { ask: 'CG：CM', s: ['CG', 'CM'], r: [2, 3], hl: ['CG', 'CM'], sol: 'CG：GM＝2：1 なので CG：CM＝2：(2＋1)＝2：3', m: [mr('PLANE-CHAIN', 2, 1, 'それは CG：GM です。CM 全体は CG＋GM です。', ['CG', 'GM']), mr('PLANE-RATIO', 1, 3, 'それは GM：CM です。CG と CM をくらべよう。')] }
      }[p.q3];
      if (!Q3) return null;
      const Q4 = {
        GMN: { a: '△GMN', b: '△GCB', r: [1, 4], hl: ['tri:GMN', 'tri:GCB'], h: [`△GMN∽△GCB で、相似比は ${M('MN:CB=1:2')} です。`, `相似比が m：n のとき、面積の比は ${M('m^2:n^2')}`], sol: `△GMN∽△GCB、相似比 ${M('1:2')} なので、面積の比は ${M('1^2:2^2=1:4')}`, m: [mr('PLANE-AREA', 1, 2, '面積の比は相似比の2乗です。', ['tri:GMN', 'tri:GCB'])] },
        AMN: { a: '△AMN', b: '△ABC', r: [1, 4], hl: hlA, h: [`△AMN∽△ABC で、相似比は ${M('1:2')} です。`, `相似比が m：n のとき、面積の比は ${M('m^2:n^2')}`], sol: `△AMN∽△ABC、相似比 ${M('1:2')} なので、面積の比は ${M('1^2:2^2=1:4')}`, m: [mr('PLANE-AREA', 1, 2, '面積の比は相似比の2乗です。', hlA)] },
        AMNQ: { a: '△AMN', b: '四角形MBCN', r: [1, 3], hl: ['tri:AMN', 'quad'], h: [`△AMN∽△ABC で、相似比は ${M('1:2')}。まず △AMN：△ABC を求めよう。`, '四角形 MBCN＝△ABC－△AMN'], sol: `△AMN：△ABC＝${M('1^2:2^2=1:4')}。四角形 MBCN は ${M('4-1=3')} にあたるので ${M('1:3')}`, m: [mr('PLANE-CHAIN', 1, 4, 'それは △AMN：△ABC です。四角形 MBCN は △ABC から △AMN をのぞいた部分です。', ['quad']), mr('PLANE-AREA', 1, 1, '面積の比は相似比の2乗を使って考えよう。')] },
        GMNABC: { a: '△GMN', b: '△ABC', r: [1, 12], hl: ['tri:GMN', 'tri:ABC'], h: ['△GMN と △ABC は相似ではありません。△GCB を通して考えよう（△GMN：△GCB はいくつかな）。', `△NBC は △ABC の半分（N は AC の中点）。BG：BN＝2：3 なので、△GBC は △NBC の ${M('\\frac{2}{3}')}`], sol: `△GMN：△GCB＝${M('1:4')}。△NBC＝${M('\\frac{1}{2}')}△ABC、△GBC＝${M('\\frac{2}{3}')}△NBC なので、△GBC は △ABC の ${M('\\frac{1}{2}\\times\\frac{2}{3}')}。<br>よって △GMN：△ABC＝${M('1:4\\times3=1:12')}`, m: [mr('PLANE-AREA', 1, 16, '△GMN と △ABC は相似ではありません。△GCB を通して考えよう。', ['tri:GMN', 'tri:ABC']), mr('PLANE-CHAIN', 1, 4, 'それは △GMN：△GCB です。△GCB は △ABC の何分のいくつかな。', ['tri:GMN', 'tri:GCB']), mr('PLANE-CHAIN', 1, 8, '△GCB は △ABC の半分ではありません。BG：BN＝2：3 も使おう。')] }
      }[p.q4];
      if (!Q4) return null;
      const Q5 = {
        MBCN: { ask: '四角形 MBCN の面積は、△AMN の面積の何倍ですか。', v: R(3), hl: ['quad', 'tri:AMN'], h2: `△AMN：△ABC＝${M('1:4')}。四角形 MBCN＝△ABC－△AMN`, sol: `△AMN：△ABC＝1：4 なので、四角形 MBCN は ${M('4-1=3')} にあたる。<br>答え：${M('3')} 倍`, m: [mv('PLANE-CHAIN', R(4), 'それは △ABC が △AMN の何倍か、です。四角形 MBCN は △ABC から △AMN をのぞいた部分です。'), mv('PLANE-AREA', R(1), '面積の比は相似比の2乗です。'), mv('PLANE-RATIO', R(1, 3), '向きが逆です。四角形 MBCN が △AMN の何倍か、を求めよう。')] },
        GBC: { ask: '△GBC の面積は、△ABC の面積の何倍ですか。', v: R(1, 3), hl: ['tri:GCB', 'tri:ABC'], h2: '△NBC は △ABC の半分（N は AC の中点）。BG：BN＝2：3', sol: `△NBC＝${M('\\frac{1}{2}')}△ABC（底辺 NC＝${M('\\frac{1}{2}')}AC）。BG：BN＝2：3 なので △GBC＝${M('\\frac{2}{3}')}△NBC。<br>${M('\\frac{1}{2}\\times\\frac{2}{3}=\\frac{1}{3}')}<br>答え：${M('\\frac{1}{3}')} 倍`, m: [mv('PLANE-CHAIN', R(1, 2), 'それは △NBC が △ABC の何倍か、です。G は BN 上で BG：GN＝2：1 の点です。'), mv('PLANE-AREA', R(1, 4), '△GBC と △ABC は相似ではありません。底辺と高さの比で考えよう。'), mv('PLANE-RATIO', R(3), '向きが逆です。△GBC が △ABC の何倍か、を求めよう。')] },
        GMN: { ask: '△GMN の面積は、△ABC の面積の何倍ですか。', v: R(1, 12), hl: ['tri:GMN', 'tri:ABC'], h2: `△GMN：△GCB＝1：4、△GBC は △ABC の ${M('\\frac{1}{3}')}`, sol: `△GBC は △ABC の ${M('\\frac{1}{3}')}（△NBC＝${M('\\frac{1}{2}')}△ABC、BG：BN＝2：3）。△GMN：△GCB＝1：4 なので<br>${M('\\frac{1}{3}\\times\\frac{1}{4}=\\frac{1}{12}')}<br>答え：${M('\\frac{1}{12}')} 倍`, m: [mv('PLANE-AREA', R(1, 16), '△GMN と △ABC は相似ではありません。△GBC を経由して考えよう。'), mv('PLANE-CHAIN', R(1, 4), 'それは △GMN が △GCB の何倍か、です。△GCB は △ABC の何倍かな。'), mv('PLANE-RATIO', R(12), '向きが逆です。△GMN が △ABC の何倍か、を求めよう。')] }
      }[p.q5];
      const intro = `下の図の △ABC で、点 M、N はそれぞれ辺 AB、AC の中点です。線分 BN と CM の交点を G とします。${p.given === 'BC' ? `BC＝${bc} cm` : `MN＝${mn} cm`} です。`;
      const steps = [
        q1v === 'AMN' ? {
          kind: 'choice', ask: '△AMN と相似な三角形を、次から1つ選びなさい。',
          choices: choiceList([
            { label: '△ABC', ok: true },
            { label: '△GCB', code: 'PLANE-CORRESPOND', msg: '∠A を共通にもつ三角形を探そう。' },
            { label: '△MBC', code: 'PLANE-CORRESPOND', msg: '△MBC は △AMN と等しい角を2組もちません。' },
            { label: '△NBC', code: 'PLANE-CORRESPOND', msg: '△NBC は △AMN と等しい角を2組もちません。' }
          ], p.p1),
          fact: `△AMN∽△ABC（相似比 ${ratioL(1, 2)}）`,
          hints: ['M、N は中点です。AM：AB と AN：AC は、それぞれいくつかな？', 'AM：AB＝AN：AC＝1：2 で、∠A が共通です。'],
          hl: [['tk:AM', 'tk:MB', 'tk:AN', 'tk:NC'], hlA, hlA],
          solution: '△AMN と △ABC で、AM：AB＝AN：AC＝1：2、∠A は共通。<br>2組の辺の比とその間の角がそれぞれ等しいので、△AMN∽△ABC<br>答え：△ABC',
          point: '中点を結ぶと、もとの三角形と相似比 1：2 の三角形ができます。'
        } : {
          kind: 'choice', ask: '中点連結定理より MN∥BC です。△GMN と相似な三角形を、次から1つ選びなさい。',
          choices: choiceList([
            { label: '△GCB', ok: true },
            { label: '△AMN', code: 'PLANE-CORRESPOND', msg: '△AMN は G を頂点にもたず、△GMN と等しい角を2組もちません。MN∥BC からできる錯角に注目しよう。' },
            { label: '△MBC', code: 'PLANE-CORRESPOND', msg: '△MBC は △GMN と等しい角を2組もちません。錯角と対頂角に注目しよう。' },
            { label: '△NBC', code: 'PLANE-CORRESPOND', msg: '△NBC は △GMN と等しい角を2組もちません。錯角と対頂角に注目しよう。' }
          ], p.p1),
          fact: `△GMN∽△GCB（${gmCorr}）`,
          hints: ['MN∥BC なので、錯角が等しくなります。∠GMN と等しい角はどこにあるかな？', 'G で交わる2本の線分 BN、CM にできる対頂角にも注目しよう。'],
          hl: [['MN', 'BC', 'aux:par', 'par'], ['BN', 'CM'], ['tri:GMN', 'tri:GCB']],
          solution: `MN∥BC より ∠GMN＝∠GCB、∠GNM＝∠GBC（錯角）。<br>2組の角がそれぞれ等しいので、△GMN∽△GCB（${gmCorr}）<br>答え：△GCB`,
          point: '平行線をはさんだ「ちょうちょ形」の2つの三角形は相似です。'
        },
        {
          kind: 'length', ask: `線分 ${ask2} の長さを求めなさい。`, value: R(val2), fact: `MN∥BC、${cmL(ask2, R(val2))}`,
          hints: ['中点連結定理を思い出そう。', `中点連結定理：${M('MN\\parallel BC')}、${M('MN=\\frac{1}{2}BC')}`],
          hl: [['MN', 'BC'], ['MN', 'BC', 'aux:par', 'par'], ['MN', 'BC', 'aux:par', 'par']],
          solution: p.given === 'BC' ? `中点連結定理より ${M(`MN=\\frac{1}{2}BC=\\frac{1}{2}\\times${bc}=${mn}`)}<br>答え：${cmL('MN', R(mn))}` : `中点連結定理より ${M('MN=\\frac{1}{2}BC')} なので ${M(`BC=2\\times${mn}=${bc}`)}<br>答え：${cmL('BC', R(bc))}`,
          matchers: p.given === 'BC' ? [mv('PLANE-CHAIN', R(bc), 'MN は BC の半分です。'), mv('PLANE-RATIO', R(2 * bc), 'MN は BC の2倍ではなく、半分です。'), mv('PLANE-CHAIN', R(bc, 4), 'MN は BC の半分です。')] : [mv('PLANE-RATIO', R(mn, 2), 'BC は MN の2倍です。'), mv('PLANE-CHAIN', R(mn), 'BC は MN の2倍です。')],
          point: '中点連結定理：MN∥BC、MN＝½BC。'
        },
        {
          kind: 'ratio', ratioNames: Q3.s, ask: `${Q3.ask} を、最も簡単な整数の比で求めなさい。`,
          ratio: Q3.r, fact: `${Q3.ask}＝${ratioL(Q3.r[0], Q3.r[1])}`,
          hints: [q1v === 'GMN' ? '△GMN∽△GCB でした。対応する辺の比は相似比と同じです。' : `MN∥BC なので、△GMN と △GCB は相似です（${gmCorr}）。`, '相似比 △GMN：△GCB は MN：CB'],
          hl: [['tri:GMN', 'tri:GCB'], ['tri:GMN', 'tri:GCB', 'MN', 'BC'], Q3.hl],
          solution: `MN∥BC より △GMN∽△GCB（錯角が等しい）。相似比は ${M('MN:CB=1:2')}。<br>${Q3.sol}<br>答え：${ratioL(Q3.r[0], Q3.r[1])}`,
          matchers: Q3.m,
          point: '平行線でできる相似（ちょうちょ形）で、線分の比を求めよう。全体との比は、比の和を使う。'
        },
        {
          kind: 'ratio', ratioNames: [Q4.a, Q4.b], ask: `${Q4.a} と ${Q4.b.replace('四角形', '四角形 ')} の面積の比（${Q4.a}：${Q4.b}）を、最も簡単な整数の比で求めなさい。`,
          ratio: Q4.r, fact: `${Q4.a}：${Q4.b}＝${ratioL(Q4.r[0], Q4.r[1])}`,
          hints: Q4.h,
          hl: [Q4.hl, Q4.hl, Q4.hl],
          solution: `${Q4.sol}<br>答え：${ratioL(Q4.r[0], Q4.r[1])}`,
          matchers: Q4.m,
          point: p.q4 === 'GMNABC' ? '相似でない三角形の面積は、高さが同じ三角形や相似な三角形を順につないで比べよう。' : '相似な図形の面積の比は、相似比の2乗。'
        },
        {
          kind: 'times', ask: Q5.ask, value: Q5.v, fact: '',
          hints: ['わかっている面積の比を組み合わせよう。', Q5.h2],
          hl: [Q5.hl, Q5.hl, Q5.hl],
          solution: Q5.sol, matchers: Q5.m,
          point: '「A は B の何倍」は A÷B。面積の比を順につなげよう。'
        }
      ];
      return {
        model: { type: 'midpoint', BC: bc, MN: mn, given: p.given, q1: q1v, q3: p.q3, q4: p.q4, q5: p.q5 },
        diagram: Object.assign(D.exportFig(fig, '△ABC と、辺 AB、AC の中点 M、N、BN と CM の交点 G の図', `AM と MB に同じ印1本、AN と NC に同じ印2本。${p.given === 'BC' ? `BC は ${bc} cm` : `MN は ${mn} cm`}。`), { pts: svgPts(P) }),
        intro, steps
      };
    }
  };

  /* ---------- 問題の組み立て ---------- */
  const TEMPLATES = [T_CHORDS, T_DIAMETER, T_TANGENT, T_REGULAR, T_PARALLEL, T_FOLD, T_MIDPOINT];
  const BY_ID = Object.fromEntries(TEMPLATES.map(t => [t.id, t]));
  const SCENE1 = TEMPLATES.filter(t => t.scene === 0).map(t => t.id), SCENE2 = TEMPLATES.filter(t => t.scene === 1).map(t => t.id);
  const UNIT = { length: 'cm', area: 'cm²', angle: '°', times: '倍', ratio: '', choice: '' };
  const DIFF = [1, 1, 2, 2, 3];

  function answerHtml(st) {
    if (st.kind === 'ratio') return ratioL(st.ratio[0], st.ratio[1]);
    if (st.kind === 'choice') return st.choices.find(c => c.ok).label;
    const l = nl(st.value);
    if (st.kind === 'length') return M(`${l}\\text{ cm}`);
    if (st.kind === 'area') return M(`${l}\\text{ cm}^2`);
    if (st.kind === 'angle') return M(`${l}^\\circ`);
    return M(l) + ' 倍';
  }
  function makeQ(tpl, params, built, k, seeds) {
    const st = built.steps[k];
    const carry = built.steps.slice(0, k).map(s => s.fact).filter(Boolean);
    const prompt = `<p class="intro">${built.intro}</p>`
      + (carry.length ? `<p class="carry"><b>わかっていること</b>　${carry.join('　／　')}</p>` : '')
      + `<p class="ask"><span class="qno">問${k + 1}</span> ${st.ask}</p>`;
    const q = {
      templateId: tpl.id, courseId: COURSE_ID, trackId: null, sceneIndex: tpl.scene, step: k + 1,
      subskillTag: `plane.${tpl.id}.q${k + 1}`, coverageGroup: [tpl.groups[k]], group: tpl.groups[k],
      responseMode: 'chain', difficulty: DIFF[k], templateSeed: seeds.tSeed, questionSeed: seeds.qSeed, retry: seeds.retry, seed: seeds.qSeed,
      generatedParams: params, fingerprint: `${tpl.id}:q${k + 1}:` + canonical(params),
      promptParts: [{ type: 'html', value: built.intro }, { type: 'html', value: carry.join('　／　') }, { type: 'html', value: st.ask }],
      prompt, intro: built.intro, ask: st.ask, carry,
      diagramModel: built.model, diagram: built.diagram,
      answerKind: st.kind, unit: UNIT[st.kind], answer: answerHtml(st),
      hints: [st.hints[0], st.hints[1], st.solution], hintHighlights: st.hl, hintScope: 'question',
      solution: st.solution, workedSolution: st.solution, generalPoint: st.point,
      eligibleBlueprintYears: ['R02', 'R03', 'R04', 'R05', 'R06', 'R07', 'R08'],
      provenance: { rngVersion: RNG_VERSION, origin: 'original', note: '沖縄県入試の出題構造だけを参考にした独自生成' }
    };
    let matchers = [];
    if (st.kind === 'ratio') {
      const [a, b] = st.ratio;
      q.answerRatio = [a, b]; q.answerLatex = `${a}:${b}`; q.ratioNames = st.ratioNames;
      const seen = new Set([`${a}/${b}`]);
      for (const m of st.matchers || []) {
        const x = typeof m.ratio[0] === 'number' ? R(m.ratio[0]) : m.ratio[0], y = typeof m.ratio[1] === 'number' ? R(m.ratio[1]) : m.ratio[1];
        let rv; try { rv = ratioOf(x, y); } catch (e) { continue; }
        const key = `${rv[0]}/${rv[1]}`;
        if (seen.has(key)) continue; seen.add(key);
        matchers.push({ code: m.code, ratio: rv, message: m.message, hl: m.hl });
      }
      q.answerSpec = { kind: 'ratio', canonicalValue: { a, b }, formPolicy: { simplestIntegerRatio: true, order: 'fixed' }, acceptedForms: [], unit: null };
    } else if (st.kind === 'choice') {
      q.choices = st.choices.map(c => c.label);
      q.correctChoice = st.choices.find(c => c.ok).label; q.answerLatex = '';
      matchers = st.choices.filter(c => !c.ok).map(c => ({ code: c.code, choice: c.label, message: c.msg, hl: [] }));
      q.answerSpec = { kind: 'choice', canonicalValue: q.correctChoice, formPolicy: {}, acceptedForms: [], unit: null };
    } else {
      q.answerLatex = nl(st.value); q.answerValue = st.value;
      const seen = new Set([canonical(st.value)]);
      for (const m of st.matchers || []) {
        if (!m.value || seen.has(canonical(m.value))) continue;
        seen.add(canonical(m.value));
        matchers.push({ code: m.code, value: nl(m.value), message: m.message, hl: m.hl });
      }
      q.answerSpec = { kind: st.value.s === 1 ? 'rational' : 'radical', canonicalValue: st.value, formPolicy: { requireReducedFraction: true, simplestRadical: true, rationalizedDenominator: true, numericEquivalence: true }, acceptedForms: [], unit: UNIT[st.kind] ? { symbol: UNIT[st.kind], required: false } : null };
    }
    q.diagnosticMatchers = matchers;
    q.misconceptionCodes = Array.from(new Set(matchers.map(m => m.code).concat(['PLANE-CHAIN'])));
    return q;
  }
  // build が例外を出したら、その値は使わない（作り直す）
  function tryBuild(tpl, params) { try { return tpl.build(params); } catch (e) { return null; } }
  // 1つの場面（5問）を作る。onlyStep（1〜5）を渡すと、その問の fingerprint だけで除外を判定する
  function makeScene(templateId, tSeed, excluded, onlyStep) {
    const tpl = BY_ID[templateId];
    if (!tpl) throw new Error('知らないテンプレート: ' + templateId);
    const steps = onlyStep ? [onlyStep - 1] : [0, 1, 2, 3, 4];
    for (let retry = 0; retry < MAX_RETRY; retry++) {
      const qSeed = fnvParts(tSeed >>> 0, templateId, retry);
      const params = tpl.gen(mulberry32(qSeed));
      const built = tryBuild(tpl, params);
      if (!built) continue;
      const qs = built.steps.map((s, k) => makeQ(tpl, params, built, k, { tSeed, qSeed, retry }));
      if (excluded && steps.some(k => excluded.has(qs[k].fingerprint))) continue;
      return qs;
    }
    // 予備：検証済みの固定の値
    const built = tpl.build(tpl.safe);
    return built.steps.map((s, k) => makeQ(tpl, tpl.safe, built, k, { tSeed, qSeed: 0, retry: MAX_RETRY }));
  }
  function covers(ids) { const s = new Set(); ids.forEach(id => BY_ID[id].groups.forEach(g => s.add(g))); return COVERAGE_REQUIRED_GROUPS.every(g => s.has(g)); }
  // 場面1は円のグループ、場面2は相似・面積比のグループから選び、4つの網羅グループがそろうまで選び直す
  function planSession(seed, mode) {
    const r = mulberry32(fnvParts(seed >>> 0, mode, 'plan', COURSE_ID, RNG_VERSION));
    for (let i = 0; i < MAX_RETRY; i++) {
      const ids = [pick(r, SCENE1), pick(r, SCENE2)];
      if (covers(ids)) return ids;
    }
    return ['circle-diameter', 'sim-fold'];
  }
  function templateSeed(seed, mode, slot) { return fnvParts(seed >>> 0, mode, slot, COURSE_ID); }
  // slots を省くと通常の10問。復習では [{templateId, step}] と、出題済みの fingerprint を渡す（その問だけを別数値で出す）
  function makeSession(seed, slots, excludedFingerprints, mode) {
    const m = mode || (slots ? 'review' : 'normal');
    const excluded = new Set(excludedFingerprints || []);
    const out = [];
    if (!slots) {
      planSession(seed, m).forEach((id, i) => { for (const q of makeScene(id, templateSeed(seed, m, i), excluded)) out.push(q); });
    } else {
      slots.forEach((s, i) => {
        const q = makeScene(s.templateId, templateSeed(seed, m, i), excluded, s.step)[s.step - 1];
        excluded.add(q.fingerprint);
        out.push(q);
      });
    }
    out.forEach((q, i) => { q.slot = i; q.replayId = fnvParts(q.fingerprint).toString(36); });
    return out;
  }

  GL.PlaneQuestions = {
    COURSE_ID, RNG_VERSION, SCHEMA_VERSION, COVERAGE_REQUIRED_GROUPS, TEMPLATES, BY_ID, SCENE1, SCENE2, AREA_MAX,
    planSession, makeScene, makeSession, covers, toSvg: D.toSvg, fnvParts, mulberry32,
    rad, R, RS, rmul, rdiv, rlatex, rval, gcd, rr
  };
})();

// ===== 採点（DOM に触らない。回帰テストからも呼ぶ） =====
// gradeAnswer(question, raws) → { status, kind, reason, message, studentLatex, code?, diagnosis?, hl? }
//   status: correct / notReduced / negDenominator / wrong / unreadable / empty（empty・unreadable は採点しない・消費しない）
//   比（answerKind 'ratio'）は raws に2欄、選択（'choice'）は raws[0] に選んだ選択肢の文字、それ以外は raws[0] に1欄。
var PLANE_UNITS = {
  angle: ['^{\\circ}', '^\\circ', '\\degree', '°', '^{°}', '^°', '度'],
  length: ['cm'],
  area: ['\\mathrm{cm}^{2}', '\\mathrm{cm}^2', '\\text{cm}^{2}', '\\text{cm}^2', '\\textrm{cm}^{2}', '\\textrm{cm}^2', '\\operatorname{cm}^{2}', '\\operatorname{cm}^2', 'cm^{2}', 'cm^2'],
  times: ['倍', '\\text{倍}']
};
var PLANE_UNIT_RE = {
  volume: /(?:\\(?:text|mathrm|textrm|operatorname)\{\s*cm\s*\}|cm)\s*(?:\^\s*\{?\s*3\s*\}?|³)\s*$/,
  area: /(?:\\(?:text|mathrm|textrm|operatorname)\{\s*cm\s*\}|cm)\s*(?:\^\s*\{?\s*2\s*\}?|²)\s*$/,
  length: /(?:\\(?:text|mathrm|textrm|operatorname)\{\s*cm\s*\}|cm)\s*$/,
  meter: /(?:\\(?:text|mathrm|textrm|operatorname)\{\s*m\s*\}|(?<![A-Za-z\\{])m)\s*$/,
  angle: /(?:\^\s*\{?\s*(?:\\circ|°)\s*\}?|\\degree|°|度|\\text\{\s*度\s*\})\s*$/,
  times: /(?:\\text\{\s*倍\s*\}|倍)\s*$/
};
var PLANE_MESSAGES = {
  empty: '答えを入力してから決定しよう。',
  command: '使えない入力が入っているよ。数・分数・√ のボタンで答えを入力しよう。',
  choiceEmpty: '答えを1つ選んでから決定しよう。',
  ratioEmpty: '「：」の左と右の両方の欄に数を入れてから決定しよう。',
  ratioColon: '比は「：」の左と右の欄に、数を1つずつ入れよう。',
  ratioRead: '比の欄には数（整数）を入れよう。',
  ratioSimplest: 'あと一歩：最も簡単な整数の比にしよう',
  ratioReverse: '比の順番が逆になっていないかな。前の三角形（図形）の値を左に書こう。'
};
function planeNormalize(raw) {
  var s = String(raw == null ? '' : raw);
  s = s.replace(/[！-～]/g, function (c) { return String.fromCharCode(c.charCodeAt(0) - 0xFEE0); }).replace(/　/g, ' ');
  // 指数の記号なしの cm2（末尾）を cm^{2} として読む
  s = s.replace(/\\(text|mathrm|textrm|operatorname)\{\s*cm\s*2\s*\}/g, function (all, cmd) { return '\\' + cmd + '{cm}^{2}'; });
  s = s.replace(/((?:\\(?:text|mathrm|textrm|operatorname)\{\s*cm\s*\})|cm)\s*2\s*$/, function (all, u) { return u + '^{2}'; });
  // かっこに入れた単位 (cm)・(cm^2)・(度) を外す
  s = s.replace(/(?:\\left\s*\(|\()\s*((?:\\(?:text|mathrm|textrm|operatorname)\{\s*cm\s*\}|cm)\s*(?:\^\s*\{?\s*2\s*\}?|²)?|度|倍)\s*(?:\\right\s*\)|\))\s*(\^\s*\{?\s*2\s*\}?)?\s*$/, function (all, u, pw) { return ' ' + u + (pw || ''); });
  return s;
}
function planeDetectUnit(raw) {
  var s = String(raw).replace(/\\[,;:! ]/g, ' ').replace(/\s+$/, '');
  var order = ['volume', 'area', 'length', 'meter', 'angle', 'times'];
  for (var i = 0; i < order.length; i++) if (PLANE_UNIT_RE[order[i]].test(s)) return order[i];
  return null;
}
function planeUnitOnly(raw) {
  var s = String(raw).replace(/\\[,;:! ]/g, ' ').replace(/\s+$/, '');
  var u = planeDetectUnit(s);
  return !!u && NyushiCore.isBlank(s.replace(PLANE_UNIT_RE[u], ''));
}
function planeOut(r, extra) {
  var o = { status: r.status, kind: r.kind || (r.status === 'empty' || r.status === 'unreadable' ? 'incomplete' : r.status), reason: r.reason || '', message: r.message || '', studentLatex: r.studentLatex || '', code: '', diagnosis: '', hl: [] };
  if (extra) for (var k in extra) o[k] = extra[k];
  return o;
}
function planeBig(n) { return typeof n === 'bigint' ? n : BigInt(n); }
// 比の1欄を有理数として読む。{ok, n, d, plainInt, latex} か {ok:false, status, message}
function planeReadRatioPart(raw) {
  var s = planeNormalize(raw);
  if (NyushiCore.isBlank(s)) return { ok: false, status: 'empty', message: PLANE_MESSAGES.ratioEmpty };
  if (/[:：]|\\colon|\\ratio/.test(s)) return { ok: false, status: 'unreadable', message: PLANE_MESSAGES.ratioColon };
  var p;
  try { p = NyushiCore.parse(s, {}); }
  catch (e) { return { ok: false, status: 'unreadable', message: (e && e.message && !/\\/.test(e.message)) ? e.message : PLANE_MESSAGES.ratioRead }; }
  var keys = Object.keys(p.value);
  if (keys.length > 1 || (keys.length === 1 && keys[0] !== '1|')) return { ok: false, status: 'wrongValue', latex: NyushiCore.toLatex(p.ast) };
  var v = keys.length ? p.value['1|'] : { n: 0n, d: 1n };
  var node = p.ast;
  var plainInt = node && node.k === 'num' && /^[1-9][0-9]*$/.test(String(node.raw || ''));
  return { ok: true, n: planeBig(v.n), d: planeBig(v.d), plainInt: plainInt, latex: NyushiCore.toLatex(p.ast) };
}
function gradeRatio(question, raws) {
  var a = Array.isArray(raws) ? raws : [raws];
  var L = planeReadRatioPart(a[0]), Rt = planeReadRatioPart(a[1]);
  // 片方でも空欄・読めないなら採点しない（読めないほうを優先して一言を出す）
  var bad = [L, Rt].filter(function (x) { return !x.ok && x.status !== 'wrongValue'; });
  if (bad.length) {
    var b = bad.filter(function (x) { return x.status === 'unreadable'; })[0] || bad[0];
    return planeOut({ status: b.status, kind: 'incomplete', reason: b.status === 'empty' ? 'empty' : 'RATIO_READ', message: b.message });
  }
  var shown = (L.latex || '?') + ':' + (Rt.latex || '?');
  if (!L.ok || !Rt.ok) return planeOut({ status: 'wrong', kind: 'wrong', reason: 'value', studentLatex: shown });
  if (L.n <= 0n || Rt.n <= 0n) return planeOut({ status: 'wrong', kind: 'wrong', reason: 'value', studentLatex: shown });
  // 生徒の比の値 = (Ln/Ld) / (Rn/Rd)
  var sn = L.n * Rt.d, sd = L.d * Rt.n;
  var ea = BigInt(question.answerRatio[0]), eb = BigInt(question.answerRatio[1]);
  var same = function (x, y) { return sn * y === sd * x; };
  if (same(ea, eb)) {
    var g = function (x, y) { x = x < 0n ? -x : x; y = y < 0n ? -y : y; while (y) { var t = x % y; x = y; y = t; } return x; };
    if (L.plainInt && Rt.plainInt && g(L.n, Rt.n) === 1n) return planeOut({ status: 'correct', kind: 'correct', studentLatex: shown });
    return planeOut({ status: 'notReduced', kind: 'unfinished', reason: 'RATIO_NOT_SIMPLEST', message: PLANE_MESSAGES.ratioSimplest, studentLatex: shown });
  }
  var extra = { studentLatex: shown };
  if (same(eb, ea)) { extra.code = 'PLANE-RATIO'; extra.diagnosis = PLANE_MESSAGES.ratioReverse; }
  else if (question.diagnosticMatchers) {
    for (var i = 0; i < question.diagnosticMatchers.length; i++) {
      var m = question.diagnosticMatchers[i];
      if (m.ratio && same(BigInt(m.ratio[0]), BigInt(m.ratio[1]))) { extra.code = m.code; extra.diagnosis = m.message; extra.hl = m.hl || []; break; }
    }
  }
  return planeOut({ status: 'wrong', kind: 'wrong', reason: 'value' }, extra);
}
function gradeChoice(question, raws) {
  var raw = Array.isArray(raws) ? raws[0] : raws;
  var s = String(raw == null ? '' : raw).trim();
  if (!s) return planeOut({ status: 'empty', kind: 'incomplete', reason: 'empty', message: PLANE_MESSAGES.choiceEmpty });
  if (question.choices.indexOf(s) < 0) return planeOut({ status: 'unreadable', kind: 'incomplete', reason: 'UNKNOWN_CHOICE', message: PLANE_MESSAGES.choiceEmpty });
  if (s === question.correctChoice) return planeOut({ status: 'correct', kind: 'correct', studentLatex: '' });
  var extra = {};
  for (var i = 0; i < (question.diagnosticMatchers || []).length; i++) {
    var m = question.diagnosticMatchers[i];
    if (m.choice === s) { extra.code = m.code; extra.diagnosis = m.message; extra.hl = m.hl || []; break; }
  }
  return planeOut({ status: 'wrong', kind: 'wrong', reason: 'value' }, extra);
}
function gradeAnswer(question, raws) {
  if (!question || !question.answerKind) throw new Error('gradeAnswer: 問題に answerKind がありません');
  if (question.answerKind === 'ratio') return gradeRatio(question, raws);
  if (question.answerKind === 'choice') return gradeChoice(question, raws);
  if (!question.answerLatex) throw new Error('gradeAnswer: 問題に answerLatex がありません');
  var raw = Array.isArray(raws) ? (raws[0] == null ? '' : String(raws[0])) : (raws == null ? '' : String(raws));
  if (NyushiCore.isBlank(raw)) return planeOut({ status: 'empty', kind: 'incomplete', reason: 'empty', message: PLANE_MESSAGES.empty });
  raw = planeNormalize(raw);
  if (planeUnitOnly(raw)) return planeOut({ status: 'empty', kind: 'incomplete', reason: 'unitOnly', message: PLANE_MESSAGES.empty });
  var kind = question.answerKind;
  var opts = { units: PLANE_UNITS[kind] || [] };
  // 単位：問題の単位なら書いても書かなくても○。ほかの単位を書いたら、値を読んだうえで×（単位ちがい）
  var wrote = planeDetectUnit(raw);
  if (wrote && wrote !== kind) {
    var stripped = String(raw).replace(/\\[,;:! ]/g, ' ').replace(/\s+$/, '').replace(PLANE_UNIT_RE[wrote], '');
    var rw = NyushiCore.gradeValue(stripped, question.answerLatex, { units: [] });
    if (!NyushiCore.consumes(rw)) return planeOut(rw, { message: /\\/.test(rw.message || '') ? PLANE_MESSAGES.command : rw.message });
    var unitName = { length: 'cm', area: 'cm²', angle: '°（度）', times: '倍' }[kind];
    return planeOut({ status: 'wrong', kind: 'wrong', reason: 'unit', message: kind === 'times' ? '「何倍か」の答えは数で書こう。単位はいりません。' : '単位を確かめよう。この問題の答えの単位は ' + unitName + ' です。', studentLatex: rw.studentLatex });
  }
  var r = NyushiCore.gradeValue(raw, question.answerLatex, opts);
  if (r.status === 'unreadable' || r.status === 'empty') {
    var msg = r.message || '';
    if (/\\/.test(msg)) msg = PLANE_MESSAGES.command;
    return planeOut(r, { message: msg || PLANE_MESSAGES.empty });
  }
  var extra = {};
  if (r.status === 'wrong' && r.reason === 'value' && question.diagnosticMatchers) {
    for (var i = 0; i < question.diagnosticMatchers.length; i++) {
      var m = question.diagnosticMatchers[i];
      if (!m.value) continue;
      var mm;
      try { mm = NyushiCore.gradeValue(raw, m.value, opts); } catch (e) { continue; }
      if (mm && mm.status !== 'wrong' && NyushiCore.consumes(mm)) { extra.code = m.code; extra.diagnosis = m.message; extra.hl = m.hl || []; break; }
    }
  }
  return planeOut(r, extra);
}
