"""How each run is measured: relative errors, timing, and the cost to reach a tolerance."""

from time import perf_counter

import numpy as np

from .solvers import drs


def reference_optimum(problem, iters=5000):
    """Estimate p* = min ||x||_1 with a DRS run much longer than the compared ones."""
    norms = [0.0]
    drs(problem, iters, lambda x: norms.append(np.abs(x).sum()), alpha=0.02, rho=1.0)
    return norms[-1]


def errors(solver, setting, problem, optimum, iters):
    """Relative constraint violation and relative objective error after every step."""
    violation, objective = [], []

    def record(x):
        excess = np.linalg.norm(problem.A @ x - problem.b) - problem.eps
        violation.append(max(excess, 0) / problem.violation_scale)
        objective.append(np.abs(x).sum())

    solver.solve(problem, iters, record, **setting)
    # An infeasible x can have a norm below p*, hence the absolute value.
    return np.array(violation), np.abs(np.array(objective) - optimum) / optimum


def step_times(solver, setting, problem, iters):
    """Seconds elapsed, setup included, after every step of a run with no bookkeeping."""
    seconds = []
    start = perf_counter()
    solver.solve(problem, iters, lambda x: seconds.append(perf_counter() - start), **setting)
    return np.array(seconds)


def steps_to_reach(tolerance, violation, error):
    """First step from which both errors stay at or below tolerance (inf if never)."""
    above = np.nonzero((violation > tolerance) | (error > tolerance))[0]
    first = above[-1] + 1 if above.size else 0
    return first + 1 if first < len(error) else np.inf
