"""Basis pursuit denoising:  minimize ||x||_1  subject to  ||Ax - b|| <= eps."""

from pathlib import Path

from shared.benchmark import benchmark

from .problem import make_problem

benchmark(
    "Basis pursuit denoising",
    make_problem,
    iters=1000,
    violation_label=r"max($\|Ax-b\| - \varepsilon$, 0) $/\, \varepsilon$",
    output=Path(__file__).parent / "convergence.png",
)
