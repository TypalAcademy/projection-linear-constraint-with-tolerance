"""Basis pursuit denoising:  minimize ||x||_1  subject to  ||Ax - b|| <= eps."""

from benchmark import benchmark
from problems import basis_pursuit_denoising

benchmark(
    "Basis pursuit denoising",
    basis_pursuit_denoising,
    iters=1000,
    violation_label=r"max($\|Ax-b\| - \varepsilon$, 0) $/\, \varepsilon$",
    filename="bpdn.png",
)
