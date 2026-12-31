# Euclidean Projection onto Linear Constraints with Tolerance

This repository accompanies the paper *Euclidean Projection onto Linear Constraints with
Tolerance* by Howard Heaton (Typal Academy). The paper gives a formula for the point
closest to `x` in the set

```
C = { u : ‖A u - b‖ ≤ ε }
```

The [`lean/`](lean/) folder has a proof of that formula that a computer has checked line
by line, written in the language [Lean](https://lean-lang.org). It follows the paper step
by step, so you can read the two side by side.

**New to Lean?** Start with the [step-by-step guide](lean/README.md). It covers installing
Lean, checking the proof, and reading it.
