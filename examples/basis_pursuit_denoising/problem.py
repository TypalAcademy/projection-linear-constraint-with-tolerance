"""minimize ||x||_1  subject to  ||Ax - b|| <= eps."""

import numpy as np

from shared.problems import ROWS, Problem, gaussian_measurements

NOISE = 0.01  # size of the noise relative to the clean measurements


def make_problem(seed):
    """Noisy measurements (1% noise), with eps equal to the size of the noise."""
    A, clean, rng = gaussian_measurements(seed)
    noise = rng.standard_normal(ROWS)
    noise *= NOISE * np.linalg.norm(clean) / np.linalg.norm(noise)
    eps = np.linalg.norm(noise)
    return Problem(A, clean + noise, eps=eps, violation_scale=eps)
