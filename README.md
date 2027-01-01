# Euclidean Projection onto Linear Constraints with Tolerance

This repository accompanies the paper [*Euclidean Projection onto Linear Constraints with
Tolerance*](https://arxiv.org/abs/2407.16998) by Howard Heaton (Typal
Academy). The paper gives a formula for the point closest to `x` in the set

```
C = { u : ‖A u - b‖ ≤ ε }
```

The [`lean/`](lean/) folder has a proof of that formula that a computer has checked line
by line, written in the language [Lean](https://lean-lang.org). It follows the paper step
by step, so you can read the two side by side.

**New to Lean?** Start with the [step-by-step guide](lean/README.md). It covers installing
Lean, checking the proof, and reading it.

The [`examples/`](examples/) folder has two short Python scripts that use the projection on
basis pursuit and basis pursuit denoising.

## Citation

```bibtex
@misc{heaton2026euclidean,
  title         = {Euclidean Projection onto Linear Constraints with Tolerance},
  author        = {Howard Heaton},
  year          = {2026},
  eprint        = {2407.16998},
  archivePrefix = {arXiv},
  primaryClass  = {math.OC},
  url           = {https://arxiv.org/abs/2407.16998}
}
```
