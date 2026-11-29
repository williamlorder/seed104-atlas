// Zoomable civilisation atlas: label-free base images + live level-of-detail labels on a canvas.
// Scale s = screen px per map px of the 8192x4096 base (desktop fit ~0.14, 1.0 = native resolution).
(() => {
"use strict";
const $ = id => document.getElementById(id);
const W = 8192, H = 4096, SMAX = 2.4;
const PLATES = {
  parchment: {src: "tiles/civ_parchment_base/o.webp", tile: "civ_parchment_base", note: "羊皮卷：城堡是首都，木筋屋和村落是城镇，码头和灯塔是港口，小教堂是小镇；朱红遗迹是四个古国的起源地。红褐色虚线是陆路，蓝色虚线是海路。"},
  terrain: {src: "tiles/civ_realistic_base/o.webp", tile: "civ_realistic_base", note: "地形图：浅色拼布田块是农田，灰褐色斑块是城镇建成区；浅色实线是道路，白色虚线是海路。"},
  time: {src: "tiles/realistic/o.webp", tile: "realistic", note: "文明进程：颜色越暖越浓，人口越密；黄点是当年腹地人口最多的城市。拖动滑块或点播放，看第 250 年到第 8000 年的变化。"}
};
const HINT = " 地名随缩放变化：远看是大洲和大洋，放大后出现河流、山脉、城市，再放大能看到支流、小湖和小镇。鼠标移到地名或图标上（手机上点一下）可以看详情。";
let focusF = null;                                                        // feature chosen in the gazetteer: drawn first and highlighted
let plate = "parchment", D = null, F = [], OBS = {}, ICON = {}, eraIdx = 31, playing = null;
const viewer = $("viewer"), stage = $("stage"), img = $("mapimg"), era = $("eraimg"), cv = $("lab"), tip = $("tip");
const ctx = cv.getContext("2d");
let s = 0.14, tx = 0, ty = 0;
const vw = () => viewer.clientWidth, vh = () => viewer.clientHeight;
const fitS = () => Math.min(vw() / W, vh() / H);
const ix = lon => ((lon % 360) + 360) % 360 / 360 * W, iy = lat => (90 - lat) / 180 * H;
const toScr = (lon, lat) => [tx + s * ix(lon), ty + s * iy(lat)];
const cl = (v, a, b) => Math.max(a, Math.min(b, v));

// ---------------- view transform
function clampView() { s = cl(s, fitS() * 0.95, SMAX); const Wd = W * s, Hd = H * s;
  tx = Wd < vw() ? (vw() - Wd) / 2 : Math.min(0, Math.max(vw() - Wd, tx)); ty = Hd < vh() ? (vh() - Hd) / 2 : Math.min(0, Math.max(vh() - Hd, ty)); }
let raf = 0;
// tile pyramid (tiles/manifest.json, frame px = 8192-wide map): o.webp always (f=0.5); f=1 2048-px tiles and, for the
// 16384 renders, f=2 1024-px tiles, only those on screen; finer tiles replace coarser ones once they have loaded.
let TMAN = {}; const TILES = new Map();
fetch("tiles/manifest.json").then(r => r.json()).then(m => { TMAN = m; apply(); }).catch(() => {});
function updateTilesFor(name, host, before) {
  const m = TMAN[name], want = new Map();
  if (m) {
    const need = s * Math.min(window.devicePixelRatio || 1, 2); let lv = null;
    for (const L of m.levels) if (L.f >= 1 && need > L.f * 0.55) lv = L;
    if (lv) { const cov = lv.T / lv.f;
      for (let j = 0; j < lv.ny; j++) for (let i = 0; i < lv.nx; i++) {
        const x0 = tx + s * i * cov, y0 = ty + s * j * cov;
        if (x0 + s * cov > 0 && y0 + s * cov > 0 && x0 < vw() && y0 < vh()) want.set(`${name}/${lv.f}/${i}_${j}`, [lv, i, j]); } }
  }
  let pending = false; for (const key of want.keys()) { const el = TILES.get(key); if (!el || !el.complete) pending = true; }
  for (const [key, el] of TILES) if (!want.has(key) && (!pending || !key.startsWith(name + "/"))) { el.removeAttribute("src"); el.remove(); TILES.delete(key); }
  for (const [key, [L, i, j]] of want) if (!TILES.has(key)) {
    const cov = L.T / L.f, el = new Image(); el.draggable = false; el.alt = ""; el.decoding = "async";
    el.style.cssText = `position:absolute;left:${i * cov}px;top:${j * cov}px;width:${Math.min(cov, m.w - i * cov)}px;height:${Math.min(cov, m.h - j * cov)}px;max-width:none`;
    el.onload = el.onerror = () => apply();
    el.src = `tiles/${key}.webp`; before ? host.insertBefore(el, before) : host.append(el); TILES.set(key, el); }
}
function updateTiles() { updateTilesFor(PLATES[plate].tile, stage, era); }
function apply() { clampView(); stage.style.transform = `translate(${tx}px,${ty}px) scale(${s})`; if (!raf) raf = requestAnimationFrame(() => { raf = 0; updateTiles(); draw(); }); }
function zoomAt(f, cx, cy) { const ns = cl(s * f, fitS() * 0.95, SMAX), k = ns / s; tx = cx - (cx - tx) * k; ty = cy - (cy - ty) * k; s = ns; apply(); }
function fit() { s = fitS(); tx = (vw() - W * s) / 2; ty = (vh() - H * s) / 2; apply(); }
function flyTo(lon, lat, ts, after) {
  ts = cl(ts, fitS(), SMAX); const x1 = ix(lon), y1 = iy(lat), s0 = s, x0 = (vw() / 2 - tx) / s, y0 = (vh() / 2 - ty) / s;
  const reduce = matchMedia("(prefers-reduced-motion: reduce)").matches, t0 = performance.now(), dur = reduce ? 0 : 750;
  const step = now => { const u = dur ? Math.min(1, (now - t0) / dur) : 1, e = u < .5 ? 2 * u * u : 1 - (-2 * u + 2) ** 2 / 2;
    s = Math.exp(Math.log(s0) + (Math.log(ts) - Math.log(s0)) * e);            // log-scale zoom, centre glides in image space
    const cx = x0 + (x1 - x0) * e, cy = y0 + (y1 - y0) * e; tx = vw() / 2 - s * cx; ty = vh() / 2 - s * cy;
    apply(); if (u < 1) requestAnimationFrame(step); else if (after) setTimeout(after, 60); };
  requestAnimationFrame(step); viewer.scrollIntoView({block: "nearest", behavior: reduce ? "auto" : "smooth"});
}

// ---------------- styles
const FR = '"IM Fell English", Georgia, serif', FSC = '"IM Fell English SC", "IM Fell English", Georgia, serif';
const ST = {
  parchment: {ink: "#3a2516", red: "#8a2a1a", blue: "#284462", halo: "rgba(240,227,194,0.94)", cont: "rgba(58,37,22,0.40)", sea: "#284462",
    icon: "#3a2516", iconHalo: "rgba(240,227,194,0.96)", reg: {mountains: "#3a2516", plateau: "#5a4230", plain: "#5a4618", desert: "#7e4f18",
    forest: "#284f26", ice: "#3f5368", island: "#3a2516", lake: "#284462"}, scale: "#3a2516"},
  terrain: {ink: "#fffaf0", red: "#ffc2ad", blue: "#d8ebff", halo: "rgba(18,14,10,0.80)", cont: "rgba(255,248,230,0.55)", sea: "#cfe1f3",
    icon: "#fffaf0", iconHalo: "rgba(18,14,10,0.85)", reg: {mountains: "#f4ead6", plateau: "#f4ead6", plain: "#f7efc8", desert: "#ffe0b5",
    forest: "#dff0cf", ice: "#eef5ff", island: "#f4ead6", lake: "#d8ebff"}, scale: "#fffaf0"}
};
ST.time = ST.terrain;
const ZOOM_G = () => cl(Math.pow(s / 0.14, 0.24), 0.82, 1.6);            // text grows slowly with zoom
const ICON_G = () => cl(Math.pow(s / 0.14, 0.26), 0.8, 1.65);
const UPPER = new Set(["mountains", "plateau", "plain", "desert", "forest", "ice"]);
function spec(f) {
  const g = ZOOM_G(), st = ST[plate];
  switch (f.kind) {
    case "continent": return {font: `${Math.min(64, 26 * Math.pow(s / 0.14, 0.55)).toFixed(1)}px ${FSC}`, sp: 0.5, upper: true, fill: st.cont, halo: null};
    case "sea": return {font: `italic ${((f.s0 === 0 ? 15.5 : 13.5) * g).toFixed(1)}px ${FR}`, sp: 0.22, fill: st.sea, halo: st.halo, hw: 3};
    case "gulf": return {font: `italic ${(12 * g).toFixed(1)}px ${FR}`, sp: 0.08, fill: st.sea, halo: st.halo, hw: 3};
    case "city": return f.capital ? {font: `${(15.5 * g).toFixed(1)}px ${FSC}`, sp: 0.02, fill: st.ink, halo: st.halo, hw: 3.5}
                                  : {font: `${((f.rank <= 24 ? 13.5 : 12.5) * g).toFixed(1)}px ${FR}`, sp: 0, fill: st.ink, halo: st.halo, hw: 3};
    case "town": return {font: `${(11.5 * g).toFixed(1)}px ${FR}`, sp: 0, fill: st.ink, halo: st.halo, hw: 3};
    case "realm": return {font: `italic ${(13.5 * g).toFixed(1)}px ${FR}`, sp: 0, fill: st.red, halo: st.halo, hw: 3};
    case "river": return {font: `italic ${((f.s0 <= 0.3 ? 13.5 : 12) * g).toFixed(1)}px ${FR}`, sp: 0.04, fill: st.blue, halo: st.halo, hw: 3};
    case "peak": return {font: `${(11 * g).toFixed(1)}px ${FR}`, sp: 0, fill: st.ink, halo: st.halo, hw: 3};
    case "lake": return {font: `italic ${(12.5 * g).toFixed(1)}px ${FR}`, sp: 0.05, fill: st.reg.lake, halo: st.halo, hw: 3};
    case "island": return {font: `${(12 * g).toFixed(1)}px ${FR}`, sp: 0.05, fill: st.reg.island, halo: st.halo, hw: 3};
    default: { const big = f.s0 < 0.3; return {font: `${((big ? 13.5 : 12) * g).toFixed(1)}px ${FSC}`, sp: big ? 0.32 : 0.16, upper: true, fill: st.reg[f.kind] || st.ink, halo: st.halo, hw: 3}; }
  }
}
const fontPx = font => parseFloat(font.match(/([\d.]+)px/)[1]);

// ---------------- text helpers (manual letter spacing works in every browser)
const wcache = new Map();
function cw(font, ch) { const k = font + "\u0001" + ch; let w = wcache.get(k); if (w === undefined) { ctx.font = font; w = ctx.measureText(ch).width; wcache.set(k, w); } return w; }
function layout(txt, font, spEm) { const sp = spEm * fontPx(font), chars = [...txt], ws = chars.map(c => cw(font, c));
  return {chars, ws, sp, tot: ws.reduce((a, b) => a + b, 0) + sp * Math.max(0, chars.length - 1)}; }
function drawText(L, font, x, y, ang, fill, halo, hw, alpha = 1) {
  ctx.save(); ctx.globalAlpha = alpha; ctx.translate(x, y); if (ang) ctx.rotate(ang);
  ctx.font = font; ctx.textBaseline = "middle"; ctx.textAlign = "left"; ctx.lineJoin = "round"; ctx.miterLimit = 2;
  for (const pass of [0, 1]) {
    if (pass === 0 && !halo) continue;
    let cx = -L.tot / 2;
    if (L.sp === 0) { if (pass === 0) { ctx.strokeStyle = halo; ctx.lineWidth = hw; ctx.strokeText(L.chars.join(""), cx, 0); } else { ctx.fillStyle = fill; ctx.fillText(L.chars.join(""), cx, 0); } continue; }
    L.chars.forEach((c, i) => { if (pass === 0) { ctx.strokeStyle = halo; ctx.lineWidth = hw; ctx.strokeText(c, cx, 0); } else { ctx.fillStyle = fill; ctx.fillText(c, cx, 0); } cx += L.ws[i] + L.sp; });
  }
  ctx.restore();
}
function rotBox(x, y, w, h, ang) { const c = Math.abs(Math.cos(ang)), sn = Math.abs(Math.sin(ang)), hw = (w * c + h * sn) / 2, hh = (w * sn + h * c) / 2; return [x - hw, y - hh, x + hw, y + hh]; }

// ---------------- collision grid
const CELL = 64; let grid = new Map(), hits = [];
function gkeys(b) { const out = []; for (let gx = Math.floor(b[0] / CELL); gx <= Math.floor(b[2] / CELL); gx++) for (let gy = Math.floor(b[1] / CELL); gy <= Math.floor(b[3] / CELL); gy++) out.push(gx * 100003 + gy); return out; }
function free(b, pad = 3) { for (const k of gkeys(b)) { const arr = grid.get(k); if (arr) for (const o of arr) if (!(b[2] + pad < o[0] || b[0] - pad > o[2] || b[3] + pad < o[1] || b[1] - pad > o[3])) return false; } return true; }
function occupy(b) { for (const k of gkeys(b)) { let arr = grid.get(k); if (!arr) grid.set(k, arr = []); arr.push(b); } }

// ---------------- icons
const P2D = {};
function icon(name, x, y, size, fill, halo) {
  const p = P2D[name]; if (!p) return; const k = size / 512;
  ctx.save(); ctx.translate(x - size / 2, y - size / 2); ctx.scale(k, k);
  if (halo) { ctx.strokeStyle = halo; ctx.lineWidth = 3.2 / k; ctx.lineJoin = "round"; ctx.stroke(p); }
  ctx.fillStyle = fill; ctx.fill(p); ctx.restore();
}
function iconSize(f) { const g = ICON_G(); return (f.kind === "city" ? (f.capital ? 25 : f.rank <= 24 ? 18 : 16) : f.kind === "town" ? 13 : f.kind === "realm" ? 18 : 15) * g; }

// ---------------- river geometry (image px, unwrapped, smoothed, with arc length)
function prepRiver(f) {
  let px = [], py = [], prev = null;
  f.path.forEach(([la, lo]) => { let x = ix(lo); if (prev !== null) { while (x - prev > W / 2) x -= W; while (prev - x > W / 2) x += W; } px.push(x); py.push(iy(la)); prev = x; });
  for (let it = 0; it < 2; it++) { const qx = px.slice(), qy = py.slice(); for (let i = 1; i < px.length - 1; i++) { qx[i] = (px[i - 1] + 2 * px[i] + px[i + 1]) / 4; qy[i] = (py[i - 1] + 2 * py[i] + py[i + 1]) / 4; } px = qx; py = qy; }
  const arc = [0]; for (let i = 1; i < px.length; i++) arc.push(arc[i - 1] + Math.hypot(px[i] - px[i - 1], py[i] - py[i - 1]));
  // prefix count of 'ok' (visibly drawn, outside lakes) for O(1) range checks
  const okc = [0]; f.ok.forEach(v => okc.push(okc[okc.length - 1] + (v ? 1 : 0)));
  Object.assign(f, {px, py, arc, okc});
}
function idxAt(f, t) { let lo = 0, hi = f.arc.length - 1; while (hi - lo > 1) { const m = (lo + hi) >> 1; if (f.arc[m] <= t) lo = m; else hi = m; } return lo; }
function ptAt(f, t) { t = cl(t, 0, f.arc[f.arc.length - 1]); const i = idxAt(f, t), j = Math.min(i + 1, f.arc.length - 1), seg = (f.arc[j] - f.arc[i]) || 1, u = (t - f.arc[i]) / seg;
  return [tx + s * (f.px[i] + (f.px[j] - f.px[i]) * u), ty + s * (f.py[i] + (f.py[j] - f.py[i]) * u)]; }
function placeRiver(f, sp, st) {
  const L = layout(f.name, sp.font, sp.sp), need = (L.tot + 10) / s, total = f.arc[f.arc.length - 1], fs = fontPx(sp.font);
  if (total < need * 1.15) return;
  const reps = Math.max(1, Math.min(4, Math.floor(total * s / 950))), seg = total / reps; let placedAny = false;
  for (let r = 0; r < reps; r++) {
    const base = (r + 0.5) * seg, stepA = Math.max(need / 4, 6 / s), cands = [];
    for (let c = r * seg + need / 2; c <= (r + 1) * seg - need / 2 + 1e-6; c += stepA) cands.push(c);
    if (!cands.length && reps === 1) cands.push(total / 2);
    cands.sort((u, v) => Math.abs(u - base) - Math.abs(v - base));
    for (const c of cands.slice(0, 60)) {
      const a = c - need / 2, b = c + need / 2; if (a < 0 || b > total) continue;
      const ia = idxAt(f, a), ib = Math.min(idxAt(f, b) + 1, f.arc.length - 1), n = ib - ia + 1;
      if (f.okc[ib + 1] - f.okc[ia] < n - Math.floor(n / 6)) continue;            // only where the river is drawn, never across a lake
      const A = ptAt(f, a), B = ptAt(f, b);
      if (A[0] < 0 || B[0] < 0 || A[0] > vw() || B[0] > vw() || A[1] < 0 || B[1] < 0 || A[1] > vh() || B[1] > vh()) continue;
      if (Math.hypot(B[0] - A[0], B[1] - A[1]) < 0.72 * need * s) continue;          // too curly for a legible label
      const rev = B[0] < A[0]; let x0 = 0; const glyphs = []; let okc = true, prevAng = null;
      for (let i = 0; i < L.chars.length; i++) {
        const mid = x0 + L.ws[i] / 2, t = rev ? b - 5 / s - mid / s : a + 5 / s + mid / s, d = Math.max(L.ws[i], fs * 1.1) / s;
        const p = ptAt(f, t), p1 = ptAt(f, t - d), p2 = ptAt(f, t + d); let ang = Math.atan2(p2[1] - p1[1], p2[0] - p1[0]); if (rev) ang += Math.PI;
        if (prevAng !== null) { let dd = Math.abs(ang - prevAng); dd = Math.min(dd, 2 * Math.PI - dd); if (dd > 0.7) { okc = false; break; } }
        prevAng = ang; glyphs.push({c: L.chars[i], p, ang, w: L.ws[i]}); x0 += L.ws[i] + L.sp;
      }
      if (!okc) continue;
      const boxes = glyphs.map(g => [g.p[0] - fs * 0.5, g.p[1] - fs * 0.55, g.p[0] + fs * 0.5, g.p[1] + fs * 0.55]);
      if (!boxes.every(bx => bx[0] > 2 && bx[1] > 2 && bx[2] < vw() - 2 && bx[3] < vh() - 2 && free(bx, 1))) continue;
      ctx.save(); ctx.font = sp.font; ctx.textBaseline = "middle"; ctx.textAlign = "center"; ctx.lineJoin = "round";
      for (const pass of [0, 1]) for (const g of glyphs) { ctx.save(); ctx.translate(g.p[0], g.p[1]); ctx.rotate(g.ang);
        if (pass === 0) { ctx.strokeStyle = sp.halo; ctx.lineWidth = sp.hw; ctx.strokeText(g.c, 0, 0); } else { ctx.fillStyle = sp.fill; ctx.fillText(g.c, 0, 0); } ctx.restore(); }
      ctx.restore();
      boxes.forEach(occupy); const u = boxes.reduce((m, bx) => [Math.min(m[0], bx[0]), Math.min(m[1], bx[1]), Math.max(m[2], bx[2]), Math.max(m[3], bx[3])], [1e9, 1e9, -1e9, -1e9]);
      hits.push({b: u, f}); placedAny = true; break;
    }
  }
  return placedAny;
}

// ---------------- main draw
const OFFS = (w, h, r) => [[r + w / 2 + 2, 0], [0, -r - h / 2 - 1], [-r - w / 2 - 2, 0], [0, r + h / 2 + 1], [r * 0.7 + w / 2, -r * 0.7 - h / 2 + 2], [r * 0.7 + w / 2, r * 0.7 + h / 2 - 2], [-r * 0.7 - w / 2, -r * 0.7 - h / 2 + 2], [-r * 0.7 - w / 2, r * 0.7 + h / 2 - 2]];
function kindOn(f) { return plate !== "time" || !(f.kind === "city" || f.kind === "town" || f.kind === "realm"); }
function draw() {
  const dpr = window.devicePixelRatio || 1, cwd = vw(), chh = vh();
  if (cv.width !== Math.round(cwd * dpr) || cv.height !== Math.round(chh * dpr)) { cv.width = Math.round(cwd * dpr); cv.height = Math.round(chh * dpr); }
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0); ctx.clearRect(0, 0, cwd, chh);
  grid = new Map(); hits = [];
  if (!F.length) return;
  const st = ST[plate], M = 120;
  // reserved: scale bar, zoom buttons, baked decorations
  occupy([8, chh - 40, 190, chh - 4]); occupy([cwd - 56, 0, cwd, 140]);
  (OBS[plate] || []).forEach(b => { const cx = (b[0] + b[2]) / 2, cy = (b[1] + b[3]) / 2, hw = (b[2] - b[0]) * 0.36, hh = (b[3] - b[1]) * 0.36;
    occupy([tx + s * (cx - hw), ty + s * (cy - hh), tx + s * (cx + hw), ty + s * (cy + hh)]); });
  const contBoxes = [];
  // continents first, faint and non-blocking
  for (const f of F) if (f.kind === "continent" && s < f.s1) {
    const sp = spec(f), a = cl((f.s1 - s) / (f.s1 * 0.45), 0, 1); if (a <= 0) continue;
    let [x, y] = toScr(f.lon, f.lat); const L = layout(f.name.toUpperCase(), sp.font, sp.sp);
    x = cl(x, tx + L.tot / 2 + 10, tx + W * s - L.tot / 2 - 10); const fh = fontPx(sp.font);
    let b = null;                                                          // continents avoid each other (only)
    for (const dy of [0, -fh * 1.2, fh * 1.2, -fh * 2.4, fh * 2.4]) { const c = [x - L.tot / 2, y + dy - fh / 2, x + L.tot / 2, y + dy + fh / 2];
      if (contBoxes.every(o => c[2] < o[0] || c[0] > o[2] || c[3] < o[1] || c[1] > o[3])) { b = c; break; } }
    if (!b) continue; contBoxes.push(b);
    drawText(L, sp.font, x, (b[1] + b[3]) / 2, 0, sp.fill, null, 0, a); hits.push({b, f, weak: true});
  }
  if (plate === "parchment" && s < 0.32) {                              // title cartouche at world scale
    const a = cl((0.32 - s) / 0.1, 0, 1), y = ty + s * 150, f1 = `${(20 * ZOOM_G()).toFixed(1)}px ${FSC}`, f2 = `italic ${(11.5 * ZOOM_G()).toFixed(1)}px ${FR}`;
    const L1 = layout("THE KNOWN WORLD", f1, 0.12), L2 = layout("as it stood in the eight-thousandth year of the plough", f2, 0);
    if (y > -20) { drawText(L1, f1, tx + s * W / 2, y, 0, st.ink, st.halo, 4, a); drawText(L2, f2, tx + s * W / 2, y + fontPx(f1) * 0.95, 0, st.ink, st.halo, 3, a);
      occupy([tx + s * W / 2 - L2.tot / 2, y - 14, tx + s * W / 2 + L2.tot / 2, y + fontPx(f1) + 10]); }
  }
  // era cities on the time plate
  if (plate === "time" && D) {
    const e = D.era[eraIdx], mx = Math.max(...e.cities.map(c => c.h), 1);
    e.cities.forEach((c, i) => { const [x, y] = toScr(c.lon, c.lat), r = (2.2 + 2.2 * Math.sqrt(c.h / mx)) * cl(Math.pow(s / 0.14, 0.25), 1, 1.8);
      ctx.beginPath(); ctx.arc(x, y, r, 0, 2 * Math.PI); ctx.fillStyle = "#ffd23f"; ctx.fill(); ctx.lineWidth = 1; ctx.strokeStyle = "#1b1208"; ctx.stroke();
      const b = [x - r - 2, y - r - 2, x + r + 2, y + r + 2]; occupy(b); hits.push({b, era: {c, i, year: e.year}}); });
  }
  if (focusF && focusF.kind === "river") {                                   // highlight the chosen river's course
    ctx.save(); ctx.strokeStyle = "rgba(255,196,40,0.55)"; ctx.lineWidth = 6; ctx.lineJoin = ctx.lineCap = "round"; ctx.beginPath();
    focusF.px.forEach((x, i) => { const X = tx + s * x, Y = ty + s * focusF.py[i]; i ? ctx.lineTo(X, Y) : ctx.moveTo(X, Y); }); ctx.stroke(); ctx.restore();
  }
  const order = focusF && kindOn(focusF) && focusF.kind !== "continent" ? [focusF, ...F.filter(f => f !== focusF)] : F;
  for (const f of order) {
    if (f.kind === "continent" || !kindOn(f)) continue;
    const foc = f === focusF;
    const showIcon = f.icon && (s >= f.si || foc), showLab = foc || (s >= f.s0 && (!f.s1 || s < f.s1));
    if (!showIcon && !showLab) continue;
    const sp = spec(f);
    if (f.kind === "river") { if (showLab) placeRiver(f, sp, st); continue; }
    const [x, y] = toScr(f.lon, f.lat);
    if (x < -M || y < -M || x > cwd + M || y > chh + M) continue;
    if (foc) { ctx.save(); ctx.beginPath(); ctx.arc(x, y, (f.icon ? iconSize(f) / 2 : 6) + 7, 0, 2 * Math.PI); ctx.strokeStyle = "rgba(255,196,40,0.9)"; ctx.lineWidth = 3; ctx.stroke(); ctx.restore(); }
    let r = 0, ib = null;
    if (showIcon) {
      const sz = iconSize(f); r = sz / 2; ib = [x - r, y - r, x + r, y + r];
      if (!free(ib, 1) && !f.capital) continue;
    }
    const txt = sp.upper ? f.name.toUpperCase() : f.name, L = layout(txt, sp.font, sp.sp), h = fontPx(sp.font) * 1.15;
    const drawIcon = () => { icon(f.icon, x, y, r * 2, f.kind === "realm" ? st.red : st.icon, st.iconHalo); occupy(ib); hits.push({b: ib, f}); };
    if (ib && !showLab) { drawIcon(); continue; }
    if (ib) occupy(ib);                                                   // reserve the icon while trying label spots
    let ang = 0;
    if (!ib && f.angle !== undefined && f.span_km && f.minor_km && f.span_km > 1.8 * f.minor_km && L.tot < f.span_km / (40000 / W) * s * 1.6) ang = cl(f.angle, -50, 50) * Math.PI / 180;
    const tries = ib ? OFFS(L.tot, h, r + 2) : (f.kind === "sea" || f.kind === "gulf")
      ? [[0, 0], [0, -h * 1.3], [0, h * 1.3], [0, -h * 2.6], [0, h * 2.6], [L.tot * 0.45, -h], [-L.tot * 0.45, h], [L.tot * 0.6, h * 2], [-L.tot * 0.6, -h * 2]]
      : [[0, 0], [0, -h * 1.1], [0, h * 1.1], [L.tot * 0.35, 0], [-L.tot * 0.35, 0]];
    let placedLab = false;
    for (const [dx, dy] of tries) {
      const cx = x + dx, cy = y + dy, b = ang ? rotBox(cx, cy, L.tot, h, ang) : [cx - L.tot / 2, cy - h / 2, cx + L.tot / 2, cy + h / 2];
      if (b[0] < Math.max(2, tx + 8) || b[1] < Math.max(2, ty + 8) || b[2] > Math.min(cwd - 2, tx + W * s - 8) || b[3] > Math.min(chh - 2, ty + H * s - 8)) continue;
      if (!free(b)) continue;
      drawText(L, sp.font, cx, cy, ang, sp.fill, sp.halo, sp.hw); occupy(b); hits.push({b, f}); placedLab = true; break;
    }
    if (ib && (placedLab || f.kind !== "town")) { icon(f.icon, x, y, r * 2, f.kind === "realm" ? st.red : st.icon, st.iconHalo); hits.push({b: ib, f}); }
  }
  drawScale(st);
}
function drawScale(st) {
  const kmpp = 40000 / (W * s), nice = [10, 20, 50, 100, 200, 300, 500, 1000, 2000, 3000, 5000], target = 120 * kmpp;
  const km = nice.reduce((a, b) => (b <= target ? b : a), nice[0]), px = km / kmpp, x0 = 14, y0 = vh() - 16;
  ctx.save(); ctx.lineCap = "round";
  for (const pass of [0, 1]) { ctx.strokeStyle = pass ? st.scale : st.halo; ctx.lineWidth = pass ? 2 : 5;
    ctx.beginPath(); ctx.moveTo(x0, y0 - 5); ctx.lineTo(x0, y0); ctx.lineTo(x0 + px, y0); ctx.lineTo(x0 + px, y0 - 5); ctx.stroke(); }
  ctx.font = `12px ${FR}`; ctx.textBaseline = "bottom"; ctx.lineJoin = "round"; ctx.strokeStyle = st.halo; ctx.lineWidth = 3; const t = `${km.toLocaleString()} km（赤道）`;
  ctx.strokeText(t, x0 + 2, y0 - 6); ctx.fillStyle = st.scale; ctx.fillText(t, x0 + 2, y0 - 6); ctx.restore();
}

// ---------------- plates
function setPlate(id) {
  const keep = img.naturalWidth ? {cx: (vw() / 2 - tx) / s, cy: (vh() / 2 - ty) / s, s} : null;
  plate = id; ["parchment", "terrain", "time"].forEach(k => $("p-" + k).setAttribute("aria-pressed", String(k === id)));
  $("pnote").textContent = PLATES[id].note + HINT; $("timeui").hidden = id !== "time"; era.hidden = id !== "time"; if (id !== "time") stopPlay();
  stage.style.width = W + "px"; stage.style.height = H + "px"; img.width = W; img.height = H; era.width = W; era.height = H;
  $("loading").hidden = false; tip.hidden = true;
  img.onload = () => { $("loading").hidden = true; if (keep) { s = keep.s; tx = vw() / 2 - s * keep.cx; ty = vh() / 2 - s * keep.cy; apply(); } else fit(); };
  if (img.getAttribute("src") !== PLATES[id].src) img.src = PLATES[id].src; else img.onload();
  if (id === "time") setEra(eraIdx);
  apply(); try { history.replaceState(null, "", "#" + id); } catch (e) {}
}
["parchment", "terrain", "time"].forEach(k => $("p-" + k).onclick = () => setPlate(k));

// ---------------- time plate
function setEra(i) {
  if (!D) return; eraIdx = i; const e = D.era[i]; $("slider").value = i; $("yearlab").textContent = `第 ${e.year} 年`;
  era.src = `img/era/y${String(e.year).padStart(4, "0")}.png`;
  $("timestats").textContent = `人口 ${(e.pop / 1e6).toFixed(0)} 百万 · 农业化 ${(100 * e.farm).toFixed(0)}% · 腹地人口最多的城市 ${e.cities.length} 座`;
  apply();
}
$("slider").addEventListener("input", e => setEra(+e.target.value));
function stopPlay() { if (playing) { clearInterval(playing); playing = null; $("play").textContent = "▶ 播放"; } }
$("play").onclick = () => { if (playing) return stopPlay(); if (eraIdx >= 31) setEra(0); $("play").textContent = "❚❚ 暂停";
  playing = setInterval(() => { if (eraIdx >= 31) return stopPlay(); setEra(eraIdx + 1); }, 520); };

// ---------------- tooltip & hit testing
function hitAt(x, y) { let best = null;
  for (const h of hits) if (x >= h.b[0] - 3 && x <= h.b[2] + 3 && y >= h.b[1] - 3 && y <= h.b[3] + 3) { if (!best || (best.weak && !h.weak)) best = h; }
  return best; }
function tipFor(h) {
  if (h.era) { const c = h.era.c, nm = F.find(g => g.kind === "city" && Math.abs(g.lat - c.lat) < 1.5 && Math.abs(g.lon - c.lon) < 1.5);
    return {k: `第 ${h.era.year} 年 · 城市`, n: nm ? nm.name : "无名城镇", i: `腹地人口约 ${Math.round(c.h / 1e3).toLocaleString()} 千人 · 当年排名第 ${h.era.i + 1}`}; }
  return {k: h.f.kind_zh, n: h.f.name, i: h.f.info || ""};
}
function showTip(h, x, y) {
  const t = tipFor(h); tip.innerHTML = ""; const k = document.createElement("div"); k.className = "k"; k.textContent = t.k;
  const n = document.createElement("div"); n.className = "n"; n.textContent = t.n; const i = document.createElement("div"); i.textContent = t.i;
  tip.append(k, n, i); tip.hidden = false; const tw = tip.offsetWidth, th = tip.offsetHeight;
  tip.style.left = cl(x + 14, 8, vw() - tw - 8) + "px"; tip.style.top = cl(y - th - 12, 8, vh() - th - 8) + "px";
}

// ---------------- pan / zoom / click
const ptrs = new Map(); let last = null, pinch0 = null, down = null;
viewer.addEventListener("pointerdown", e => { if (e.target.closest(".ctrl")) return; viewer.setPointerCapture(e.pointerId); const r = viewer.getBoundingClientRect();
  ptrs.set(e.pointerId, [e.clientX - r.left, e.clientY - r.top]); viewer.classList.add("dragging"); last = [e.clientX, e.clientY]; down = [e.clientX, e.clientY];
  if (ptrs.size === 2) { const [a, b] = [...ptrs.values()]; pinch0 = {d: Math.hypot(a[0] - b[0], a[1] - b[1]), s}; } });
viewer.addEventListener("pointermove", e => { const r = viewer.getBoundingClientRect(), x = e.clientX - r.left, y = e.clientY - r.top;
  if (!ptrs.has(e.pointerId)) { if (e.pointerType === "mouse") { const h = hitAt(x, y); viewer.style.cursor = h ? "pointer" : ""; if (h) showTip(h, x, y); else tip.hidden = true; } return; }
  ptrs.set(e.pointerId, [x, y]);
  if (ptrs.size === 2 && pinch0) { const [a, b] = [...ptrs.values()], d = Math.hypot(a[0] - b[0], a[1] - b[1]); zoomAt(pinch0.s * d / pinch0.d / s, (a[0] + b[0]) / 2, (a[1] + b[1]) / 2); return; }
  if (Math.hypot(e.clientX - down[0], e.clientY - down[1]) > 4) tip.hidden = true;
  tx += e.clientX - last[0]; ty += e.clientY - last[1]; last = [e.clientX, e.clientY]; apply(); });
const up = e => {
  if (down && ptrs.size === 1 && e.type === "pointerup" && Math.hypot(e.clientX - down[0], e.clientY - down[1]) < 5) {
    const r = viewer.getBoundingClientRect(), x = e.clientX - r.left, y = e.clientY - r.top, h = hitAt(x, y); if (h) showTip(h, x, y); else { tip.hidden = true; if (focusF) { focusF = null; apply(); } } }
  ptrs.delete(e.pointerId); if (ptrs.size < 2) pinch0 = null; if (!ptrs.size) { viewer.classList.remove("dragging"); down = null; } };
viewer.addEventListener("pointerup", up); viewer.addEventListener("pointercancel", up);
viewer.addEventListener("pointerleave", () => { if (!ptrs.size) tip.hidden = true; });
viewer.addEventListener("wheel", e => { e.preventDefault(); tip.hidden = true; const r = viewer.getBoundingClientRect(); zoomAt(Math.exp(-e.deltaY * 0.0015), e.clientX - r.left, e.clientY - r.top); }, {passive: false});
viewer.addEventListener("dblclick", e => { const r = viewer.getBoundingClientRect(); zoomAt(2, e.clientX - r.left, e.clientY - r.top); });
$("zin").onclick = () => zoomAt(1.6, vw() / 2, vh() / 2); $("zout").onclick = () => zoomAt(1 / 1.6, vw() / 2, vh() / 2); $("zfit").onclick = fit;
addEventListener("resize", () => apply());

// ---------------- gazetteer
const ORDER = [["continent", "大陆"], ["sea", "海洋"], ["gulf", "海湾"], ["city", "城市"], ["realm", "古国起源地"], ["town", "小镇"], ["river", "河流"],
  ["mountains", "山脉"], ["peak", "高峰"], ["plain", "平原"], ["plateau", "高原"], ["desert", "沙漠"], ["lake", "湖泊"], ["forest", "雨林"], ["ice", "冰盖"], ["island", "岛屿"]];
const OPEN = new Set(["continent", "sea", "city", "realm"]);
function targetScale(f) {
  if (f.kind === "continent") return Math.min(f.s1 * 0.5, Math.max(fitS() * 1.6, 0.17));
  return cl(Math.max(f.s0 || 0, f.si || 0) * 1.3 + 0.06, fitS() * 1.4, f.s1 ? f.s1 * 0.7 : SMAX);
}
function goTo(f) {
  if (plate === "time" && (f.kind === "city" || f.kind === "town" || f.kind === "realm")) setPlate("parchment");
  const p = f.kind === "river" ? f.path[Math.floor(f.path.length / 2)] : [f.lat, f.lon];
  focusF = f; flyTo(p[1], p[0], targetScale(f), () => { const [x, y] = toScr(p[1], p[0]); const h = hits.find(q => q.f === f) || {f}; showTip(h, x, y); });
}
function buildGaz(q = "") {
  const box = $("gazlist"); box.textContent = ""; const ql = q.trim().toLowerCase();
  ORDER.forEach(([k, zh]) => {
    const items = F.filter(g => g.kind === k && (!ql || g.name.toLowerCase().includes(ql) || zh.includes(q.trim()) || (g.info || "").includes(q.trim())));
    if (!items.length) return;
    const det = document.createElement("details"); det.className = "grp"; det.open = !!ql || OPEN.has(k);
    const sm = document.createElement("summary"); sm.innerHTML = `<h3 style="display:inline">${zh} · ${items.length}</h3>`; det.append(sm);
    items.forEach(g => { const b = document.createElement("button"); b.className = "entry";
      const nm = document.createElement("span"); nm.className = "nm"; nm.textContent = g.name;
      const kd = document.createElement("span"); kd.className = "kd"; kd.textContent = g.kind_zh;
      const inf = document.createElement("span"); inf.className = "in"; inf.textContent = g.info || "";
      b.append(nm, kd, inf); b.onclick = () => goTo(g); det.append(b); });
    box.append(det);
  });
  if (!box.children.length) box.innerHTML = '<p class="muted">没有找到匹配的地名。试试英文名的一部分，例如 "mere" 或 "River"。</p>';
}
$("q").addEventListener("input", e => buildGaz(e.target.value));

// ---------------- annals & facts
function buildAnnals() {
  const a = $("annals"); a.textContent = "";
  D.events.forEach(ev => { const b = document.createElement("button"); b.className = "ann " + ev.kind;
    const y = document.createElement("span"); y.className = "y"; y.textContent = `第 ${ev.year} 年`; const t = document.createElement("span"); t.textContent = ev.text;
    b.append(y, t);
    b.onclick = () => { let i = D.era.findIndex(e => e.year >= Math.max(ev.year, 250)); if (i < 0) i = 31; setPlate("time"); setEra(i);
      if (ev.lat !== undefined) setTimeout(() => flyTo(ev.lon, ev.lat, 0.42), 150); };
    a.append(b); });
  const e = D.era[31], caps = F.filter(c => c.kind === "city" && c.capital).map(c => c.name);
  const cnt = k => F.filter(f => f.kind === k).length;
  $("facts").innerHTML = [["起源地", "4"], ["航海出现", "第 " + D.events.find(x => x.kind === "nav").year + " 年"], ["第 8000 年人口", (e.pop / 1e6).toFixed(0) + " 百万"],
    ["农业化", (100 * e.farm).toFixed(0) + "%"], ["命名地点", String(F.length)], ["城市与小镇", String(cnt("city") + cnt("town"))], ["河流", String(cnt("river"))],
    ["首都", caps.slice(0, 3).join("、") + " 等"]].map(([k, v]) => `<span class="fact">${k} <b>${v}</b></span>`).join("");
}

// ---------------- boot
const h0 = location.hash.slice(1);
const fontsReady = Promise.all(['16px "IM Fell English"', 'italic 16px "IM Fell English"', '16px "IM Fell English SC"'].map(f => document.fonts.load(f))).catch(() => {});
Promise.all([fetch("img/civ_data.json").then(r => r.json()), fetch("img/lod.json").then(r => r.json()), fetch("img/icons.json").then(r => r.json())])
  .then(([cd, lod, ic]) => {
    D = cd; F = lod.features; OBS = lod.obstacles || {}; ICON = ic;
    for (const [k, d] of Object.entries(ICON)) P2D[k] = new Path2D(d);
    F.forEach(f => { if (f.kind === "river") prepRiver(f); if (f.si !== undefined) f.s0 = Math.min(f.s0, f.si); });
    buildGaz(); buildAnnals(); setPlate(PLATES[h0] ? h0 : "parchment");
    fontsReady.then(() => { wcache.clear(); apply(); });
  })
  .catch(err => { console.error(err); $("gazlist").textContent = "数据加载失败，请刷新页面。"; setPlate("parchment"); });
window.__civ = {get s() { return s; }, get hits() { return hits; }, flyTo, F: () => F, setS(v) { const c = [(vw() / 2 - tx) / s, (vh() / 2 - ty) / s]; s = v; tx = vw() / 2 - s * c[0]; ty = vh() / 2 - s * c[1]; apply(); }, center(lon, lat) { tx = vw() / 2 - s * ix(lon); ty = vh() / 2 - s * iy(lat); apply(); }};
addEventListener("hashchange", () => { const h = location.hash.slice(1); if (PLATES[h] && h !== plate) setPlate(h); });
})();
