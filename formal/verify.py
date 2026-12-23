#!/usr/bin/env python3
"""Check the finite message and price inequalities, independent signatures and controls."""
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ENV = dict(os.environ, LEAN_NUM_THREADS="1")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

# Vary one proposition per test. Keep its proof term unchanged.
HEADER = """import Decoding
import Prices
open Decoding Bounds
"""
DECODE = [
    ("slotPresent", """example {α : Type} (d : Scheme α) (p : α) (e i : Nat) :
    (slot d p e i).isSome = (hidden d p i && earlierExtra d p i) :=
    slotPresent d p e i""",
     "hidden d p i && earlierExtra d p i", "hidden d p i || earlierExtra d p i"),
    ("fullPacket", """example {α : Type} (d : Scheme α) (p : α) (e : Nat)
    (large : 7 ≤ d.target p) :
    message d p e = ⟨e, none, none, none⟩ := fullPacket d p e large""",
     "⟨e, none, none, none⟩", "⟨0, none, none, none⟩"),
    ("slotTrue", """example {α : Type} (d : Scheme α) (p : α) (e i : Nat) :
    slot d p e i = some true ↔ hidden d p i = true ∧
      earlierExtra d p i = true ∧ e = i := slotTrue d p e i""",
     "some true", "some false"),
    ("hiddenHit", """example {α : Type} (d : Scheme α) (p q : α) (e : Nat)
    (hq : q ∈ d.vertices) (lt : d.rank q < d.rank p)
    (hide : hidden d p e = true) (hit : d.value p e q ≠ 0) :
    slot d p e e = some true := hiddenHit d p q e hq lt hide hit""",
     "some true", "none"),
    ("readEarlier", """example {α : Type} (d : Scheme α) (p q : α) (e : Nat)
    (hq : q ∈ d.vertices) (lt : d.rank q < d.rank p) :
    d.value p (message d p e).read q = d.value p e q := readEarlier d p q e hq lt""",
     "(message d p e).read", "(message d p e).main"),
    ("equalEarlier", """example {α : Type} (d : Scheme α) (p q : α) (e f : Nat)
    (hq : q ∈ d.vertices) (lt : d.rank q < d.rank p)
    (same : message d p e = message d p f) :
    d.value p e q = d.value p f q := equalEarlier d p q e f hq lt same""",
     "message d p e = message d p f", "(message d p e).main = (message d p f).main"),
    ("contextExact", """example {α : Type} (d : Scheme α) (p : α) (fixedLater : Nat)
    (x : α → Nat) (m : α → Packet) (hp : p ∈ d.vertices)
    (received : ∀ q ∈ d.vertices, d.rank p < d.rank q → m q = message d q (x q)) :
    context d p fixedLater m =
      fixedLater + (d.vertices.map fun q =>
        if d.rank p < d.rank q then d.value q (x q) p else 0).sum :=
    contextExact d p fixedLater x m hp received""",
     "if d.rank p < d.rank q", "if d.rank q < d.rank p"),
    ("decodeCorrect", """example {α : Type} (d : Scheme α) (fixed x : α → Nat)
    (m : α → Packet) (sol : Solves d fixed x)
    (received : ∀ q ∈ d.vertices, m q = message d q (x q)) :
    ∀ t p, p ∈ d.vertices → d.rank p < t → decode d fixed m t p = x p :=
    decodeCorrect d fixed x m sol received""",
     "d.rank p < t", "d.rank p ≤ t"),
    ("unique", """example {α : Type} (d : Scheme α) (fixed x y : α → Nat)
    (sx : Solves d fixed x) (sy : Solves d fixed y)
    (same : ∀ q ∈ d.vertices, message d q (x q) = message d q (y q)) :
    ∀ p ∈ d.vertices, x p = y p := Decoding.unique d fixed x y sx sy same""",
     "message d q (x q) = message d q (y q)",
     "(message d q (x q)).main = (message d q (y q)).main"),
    ("overflowNecessary", """example :
    Solves sample (fun _ => 0) middle ∧ Solves sample (fun _ => 0) ends ∧
    (∀ p ∈ sample.vertices, (message sample p (middle p)).main =
      (message sample p (ends p)).main) ∧
    (message sample 1 (middle 1)).one = some true ∧
    (message sample 1 (ends 1)).one = some false ∧ middle 1 ≠ ends 1 :=
    overflowNecessary""",
     "middle 1 ≠ ends 1", "middle 1 = ends 1"),
]

ARITH = [
    ("ofCheck", """example (xs : List Row) (h : check xs = true) :
     ∀ x ∈ xs, price x := ofCheck xs h""",
     "∀ x ∈ xs, price x", "∀ x ∈ xs, ¬price x"),
    ("overflow", """example (i d : Nat) (h : i ≤ d) :
     4*i ≤ (1+i)*(1+d) := overflow i d h""",
     "4*i ≤", "5*i ≤"),
    ("aggregate", """example (L A B V C M S R E D Extra H : Nat)
    (hPrice : 3020*C + 980*M + 32*S ≤ 311*A + 1370*V + 32*R)
    (hBack : R ≤ S + B + E)
    (hExtra : Extra ≤ 245*B)
    (hCodes : 4000*H ≤ 3020*C + 980*M + Extra)
    (hHeight : A + B ≤ L + D)
    (hExponent : 2*V ≤ L) :
    4000*H ≤ 996*L + 311*D + 32*E :=
    aggregate L A B V C M S R E D Extra H hPrice hBack hExtra hCodes hHeight hExponent""",
     "996*L", "995*L")
]
TESTS = DECODE + ARITH

def run(tmp, args):
    return sp.run(args, cwd=tmp, env=ENV, text=True, timeout=360,
                  stdout=sp.PIPE, stderr=sp.STDOUT)


def lean(tmp, name, build=False):
    args = ["lean", "-j1", "-s65536", "-DwarningAsError=true"]
    if build:
        args += ["-o", name + ".olean"]
    return run(tmp, args + [name + ".lean"])


def check(tmp):
    modules = ["Decoding", "Bounds", "Prices"]
    for module in modules:
        shutil.copyfile(ROOT / (module+".lean"), tmp / (module+".lean"))
        result = lean(tmp, module, True)
        if result.returncode:
            raise SystemExit(result.stdout)
        print(f"PASS {module}.lean compiled")
    names = ["Decoding."+name for name, *_ in DECODE]
    names += ["Bounds."+name for name, *_ in ARITH]
    blocks = re.findall(r"^theorem (r[0-9]+b[0-9]+_bound) ",
                        (tmp/"Prices.lean").read_text(encoding="utf-8"), re.M)
    if len(blocks) != 45 or len(set(blocks)) != 45:
        raise SystemExit("Incorrect set of price blocks")
    names += ["Prices."+name for name in blocks]
    reports = "".join("#print axioms " + n + "\n" for n in names)
    claims = HEADER + "\n\n".join(test[1] for test in TESTS)
    (tmp / "Audit.lean").write_text(claims + "\n" + reports, encoding="utf-8")
    result = lean(tmp, "Audit", True)
    print(result.stdout, end="")
    if result.returncode:
        raise SystemExit("Positive controls or witnesses failed")
    rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout)
    rows += [(n, "") for n in re.findall(
        r"'([^']+)' does not depend on any axioms", result.stdout)]
    if sorted(n for n, _ in rows) != sorted(names):
        raise SystemExit("Unexpected or missing axiom reports")
    for n, deps in rows:
        if deps and not {x.strip() for x in deps.split(",")} <= ALLOWED:
            raise SystemExit("Unexpected axioms in " + n)
    print(f"PASS {len(TESTS)} signatures, {len(blocks)} price blocks, "
          f"{len(rows)} axiom reports")
    altered = HEADER
    bounds = []
    for name, block, old, new in TESTS:
        if block.count(old) != 1:
            raise SystemExit("Missing or repeated control anchor in " + name)
        first = 1 + altered.count("\n")
        changed = block.replace(old, new)
        bounds.append((first, first + changed.count("\n")))
        altered += changed + "\n\n"
    (tmp / "Altered.lean").write_text(altered, encoding="utf-8")
    result = lean(tmp, "Altered")
    errors = re.findall(r"^Altered\.lean:(\d+):\d+: error: (?:Application )?[Tt]ype mismatch\b",
                        result.stdout, re.M)
    if "--show-controls" in sys.argv:
        print(result.stdout)
    if (not result.returncode or len(errors) != len(bounds)
            or result.stdout.count(": error:") != len(bounds)
            or any(not any(lo <= int(n) <= hi for n in errors) for lo, hi in bounds)):
        print(result.stdout)
        raise SystemExit("Expected one type mismatch in each altered claim")
    print(f"PASS {len(errors)} altered statements rejected")
    for module in modules + ["Audit"]:
        replay = run(tmp, ["leanchecker", "-v", "--fresh", module])
        print(replay.stdout, end="")
        if replay.returncode or f"replaying {module} with --fresh" not in replay.stdout:
            raise SystemExit("Fresh replay failed for " + module)
        print(f"PASS fresh replay for {module}")


def main():
    version = sp.check_output(["lean", "--version"], env=ENV, text=True, cwd=ROOT).strip()
    if "version 4.36.0," not in version:
        raise SystemExit("Need Lean 4.36.0")
    print(version)
    with tempfile.TemporaryDirectory(prefix=".prices-", dir=ROOT) as folder:
        tmp = Path(folder)
        ENV["LEAN_PATH"] = str(tmp)
        # Keep the pin available when both binaries are elan shims.
        shutil.copyfile(ROOT / "lean-toolchain", tmp / "lean-toolchain")
        check(tmp)


if __name__ == "__main__":
    main()
