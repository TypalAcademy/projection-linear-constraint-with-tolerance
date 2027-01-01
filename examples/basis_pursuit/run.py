"""Basis pursuit:  minimize ||x||_1  subject to  Ax = b."""

from pathlib import Path

from shared.benchmark import benchmark

from .problem import make_problem

benchmark(
    "Basis pursuit",
    make_problem,
    iters=1200,
    violation_label=r"max($\|Ax-b\| - \varepsilon$, 0) $/\, \|b\|$",
    output=Path(__file__).parent / "convergence.png",
)
