"""minimize ||x||_1  subject to  Ax = b."""

import numpy as np

from shared.problems import Problem, gaussian_measurements


def make_problem(seed):
    """Exact measurements, so eps = 0. The violation is reported relative to ||b||."""
    A, b, _ = gaussian_measurements(seed)
    return Problem(A, b, eps=0.0, violation_scale=np.linalg.norm(b))
