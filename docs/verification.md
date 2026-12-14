# Verify from source

Use a fresh checkout with the pinned Lean 4 versions available, a POSIX shell and `shasum`. Neither proof requires Lake or Mathlib. With Elan, the local `lean-toolchain` selects the version when you run Lean **from the proof directory**.

A manifest check verifies source bytes. Running Lean checks the formal statements as encoded. Comparing those statements to the published conjectures is a separate mathematical check; see the source links on each result page.

## Fishbone

Lean **4.3.0** is the version pinned in this bundle. From the repository root:

```sh
(
  cd problems/fishbone/lean-r10
  shasum -a 256 -c SOURCES.sha256
  lean --version
  lean -j2 -DwarningAsError=true FiniteWidthFishbone.lean
)
```

Look for `finiteWidthFishbone` and the three axiom reports. They should list only `Classical.choice`, `Quot.sound`, and `propext`. See the [Fishbone result](../results/fishbone.md) for scope and the [bundle notes](../problems/fishbone/lean-r10/README.md) for the statement.

## Odd labelled chip-firing

The bundle requires Lean **4.19.0**. From the repository root:

```sh
(
  cd problems/chip-firing/lean-v8
  lean --version
  sh REBUILD.sh
)
```

The script checks the source manifest and compiles the 89 modules in order. It writes local `.olean` files, so use the fresh checkout rather than a working proof directory. The last axiom report, for `PaidSharp.exact_maximum`, should list only `propext`, `Classical.choice`, and `Quot.sound`. See the [chip-firing result](../results/odd-chip-firing.md) for scope and the [bundle notes](../problems/chip-firing/lean-v8/README.md) for the statement.

## Earlier finite calculations

These commands reproduce historical finite checks; they are not how the general theorem is verified.

```sh
python3 problems/chip-firing/enumerate.py 3 5 7 9
node problems/chip-firing/check-sorted-deletion.cjs
```
