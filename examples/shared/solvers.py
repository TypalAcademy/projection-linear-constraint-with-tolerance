"""The three solvers, and the settings each one is tuned over (12 apiece).

Every solver has the form  solve(problem, iters, record, **setting)  and calls
record(x) once per step, where x is its current estimate of the solution.
"""

import logging
from dataclasses import dataclass
from itertools import product
from typing import Callable

import numpy as np
from spgl1 import spgl1

from .projection import Projection

# SPGL1 warns whenever its line search has to retry. That is normal here.
logging.getLogger("spgl1").setLevel(logging.ERROR)


def shrink(x, threshold):
    """Proximal operator of threshold * ||x||_1 (soft thresholding)."""
    return np.sign(x) * np.maximum(np.abs(x) - threshold, 0)


def drs(problem, iters, record, alpha, rho):
    """Douglas-Rachford splitting. Every x is a projection, so it is feasible.

    alpha is the step size. rho in (0, 2) is the over-relaxation factor.
    """
    project = Projection(problem.A, problem.b, problem.eps)
    z = np.zeros(problem.A.shape[1])
    for _ in range(iters):
        x = project(z)
        z = z + rho * (shrink(2 * x - z, alpha) - x)
        record(x)


def pdhg(problem, iters, record, ratio, rho):
    """Primal-dual hybrid gradient. Feasibility is reached only in the limit.

    ratio is the primal step size divided by the dual one. rho in (0, 2) is the
    over-relaxation factor, as in DRS.
    """
    A, b, eps = problem.A, problem.b, problem.eps
    L = np.linalg.norm(A, 2) ** 2
    primal_step = np.sqrt(0.99 * ratio / L)
    dual_step = np.sqrt(0.99 / (ratio * L))
    x = np.zeros(A.shape[1])
    v = np.zeros(A.shape[0])
    for _ in range(iters):
        x_new = shrink(x - primal_step * (A.T @ v), primal_step)
        w = v + dual_step * (A @ (2 * x_new - x) - b)
        # Proximal step for the dual variable: shrink the norm of w.
        v_new = w * max(1 - dual_step * eps / max(np.linalg.norm(w), 1e-300), 0)
        x = x + rho * (x_new - x)
        v = v + rho * (v_new - v)
        record(x_new)


def spgl(problem, iters, record, dec_tol, history):
    """SPGL1 (van den Berg and Friedlander), a solver built for these problems.

    dec_tol controls how often it updates its bound on ||x||_1, and history is
    the number of past values used by its line search.
    """
    calls = 0

    # SPGL1 has no callback, but it evaluates this norm once before the first
    # step and once after every step, so we record its estimates from here.
    def norm(x, weights):
        nonlocal calls
        if calls > 0:
            record(x)
        calls += 1
        return np.abs(x * weights).sum()

    spgl1(
        problem.A,
        problem.b,
        sigma=problem.eps,
        iter_lim=iters,
        dec_tol=dec_tol,
        n_prev_vals=history,
        # The default tolerances stop long before the accuracies compared here.
        opt_tol=1e-12,
        bp_tol=1e-12,
        ls_tol=1e-12,
        primal_norm=norm,
    )


def _grid(**values):
    """Every combination of the given values, as a list of settings."""
    return [dict(zip(values, combination)) for combination in product(*values.values())]


@dataclass(frozen=True)
class Solver:
    """A solver with the settings it is tuned over and how it is drawn."""

    name: str
    solve: Callable
    settings: list
    uses_projection: bool
    color: str


SOLVERS = [
    Solver(
        "DRS",
        drs,
        _grid(alpha=[0.01, 0.02, 0.04, 0.08, 0.16, 0.32], rho=[1.0, 1.8]),
        uses_projection=True,
        color="#257de0",
    ),
    Solver(
        "PDHG",
        pdhg,
        _grid(ratio=[3e-4, 1e-3, 3e-3, 1e-2], rho=[1.0, 1.4, 1.8]),
        uses_projection=False,
        color="#f47230",
    ),
    Solver(
        "SPGL1",
        spgl,
        _grid(dec_tol=[1e-5, 1e-4, 1e-3, 1e-2], history=[1, 3, 10]),
        uses_projection=False,
        color="#00b894",
    ),
]
