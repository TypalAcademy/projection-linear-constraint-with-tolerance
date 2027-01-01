"""Random test problems: recover a sparse signal from m = 500 measurements of n = 2000."""

from dataclasses import dataclass

import numpy as np

ROWS, COLUMNS, DENSITY, NOISE = 500, 2000, 0.05, 0.01


@dataclass(frozen=True)
class Problem:
    """minimize ||x||_1 subject to ||Ax - b|| <= eps."""

    A: np.ndarray
    b: np.ndarray
    eps: float
    violation_scale: float  # the constraint violation is reported relative to this


def _gaussian_measurements(seed):
    rng = np.random.default_rng(seed)
    A = rng.standard_normal((ROWS, COLUMNS)) / np.sqrt(ROWS)
    signal = rng.standard_normal(COLUMNS) * (rng.random(COLUMNS) < DENSITY)
    return A, A @ signal, rng


def basis_pursuit(seed):
    """Exact measurements, so eps = 0. The violation is reported relative to ||b||."""
    A, b, _ = _gaussian_measurements(seed)
    return Problem(A, b, eps=0.0, violation_scale=np.linalg.norm(b))


def basis_pursuit_denoising(seed):
    """Noisy measurements (1% noise), with eps equal to the size of the noise."""
    A, clean, rng = _gaussian_measurements(seed)
    noise = rng.standard_normal(ROWS)
    noise *= NOISE * np.linalg.norm(clean) / np.linalg.norm(noise)
    eps = np.linalg.norm(noise)
    return Problem(A, clean + noise, eps=eps, violation_scale=eps)
