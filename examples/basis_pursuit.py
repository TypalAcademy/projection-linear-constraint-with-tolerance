"""Basis pursuit:  minimize ||x||_1  subject to  Ax = b."""

from benchmark import benchmark
from problems import basis_pursuit

benchmark(
    "Basis pursuit",
    basis_pursuit,
    iters=1200,
    violation_label=r"max($\|Ax-b\| - \varepsilon$, 0) $/\, \|b\|$",
    filename="bp.png",
)
