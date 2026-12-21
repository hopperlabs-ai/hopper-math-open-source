// Exercise the released model with a controlled animation clock and its CPU canvas fallback.
import assert from "node:assert/strict";
import test from "node:test";
import {readFileSync} from "node:fs";
import {runInNewContext} from "node:vm";

const code = readFileSync(new URL("./scene.js", import.meta.url), "utf8");

for (const reduced of [true, false]) {
  test("an early first frame reaches all six chapters and replay, reduced motion " + reduced, () => {
    const canvas = new Proxy({measureText: word => ({width: word.length * 8})}, {
      get: (ctx, key) => ctx[key] ?? (() => {}),
    });
    const elements = new Map();
    function element(key) {
      if (!elements.has(key)) elements.set(key, {
        querySelector: element, getContext: kind => kind === "webgl" ? null : canvas,
        addEventListener() {}, append() {}, replaceChildren() {}, add() {}, setAttribute() {},
        getBoundingClientRect: () => ({top: 40}), clientWidth: 640, clientHeight: 360,
      });
      return elements.get(key);
    }
    let now = 10000, next, seq = 0;
    const page = {
      document: {querySelector: element, createElement: () => ({})},
      window: {devicePixelRatio: 1}, innerHeight: 900, matchMedia: () => ({matches: reduced}),
      performance: {now: () => now}, Option: class {}, ResizeObserver: class {observe() {}},
      requestAnimationFrame(callback) { next = callback; return ++seq; },
      cancelAnimationFrame() { next = undefined; },
    };
    runInNewContext(code, page, {timeout: 2000});
    const play = element("[data-tour]");
    play.onclick();
    const chapters = new Set();
    for (const ms of [-12, 0, 7000, 14000, 21000, 28000, 35000, 41999]) {
      now = 10000 + ms;
      assert.equal(typeof next, "function");
      next(now);
      assert.equal(element("#bw-progress").value, Math.max(0,ms / 1000));
      chapters.add(element("#bw-cue").textContent);
    }
    assert.equal(chapters.size, 6);
    next(52000);
    assert.equal(play.textContent, "Replay tour · 42 s");
    assert.equal(next, undefined);
    now = 60000;
    play.onclick();
    next(59994);
    assert.equal(element("#bw-cue").textContent, "Two crews, five jobs");
    assert.equal(element("#bw-schedule").textContent, "Schedule " + (reduced ? "3" : "1") + " of 8");
  });
}
