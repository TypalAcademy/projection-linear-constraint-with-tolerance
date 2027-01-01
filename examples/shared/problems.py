"""Random test problems: recover a sparse signal from m = 500 measurements of n = 2000."""

from dataclasses import dataclass

import numpy as np

ROWS, COLUMNS, DENSITY = 500, 2000, 0.05


@dataclass(frozen=True)
class Problem:
    """minimize ||x||_1 subject to ||Ax - b|| <= eps."""

    A: np.ndarray
    b: np.ndarray
    eps: float
    violation_scale: float  # the constraint violation is reported relative to this


def gaussian_measurements(seed):
    """A Gaussian A, the measurements A @ signal of a sparse signal, and the generator."""
    rng = np.random.default_rng(seed)
    A = rng.standard_normal((ROWS, COLUMNS)) / np.sqrt(ROWS)
    signal = rng.standard_normal(COLUMNS) * (rng.random(COLUMNS) < DENSITY)
    return A, A @ signal, rng
