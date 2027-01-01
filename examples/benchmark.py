"""Tune every solver, compare them on fresh problems, then plot the medians."""

from dataclasses import dataclass

import numpy as np

from metrics import errors, reference_optimum, step_times, steps_to_reach
from plotting import plot
from solvers import SOLVERS
from tuning import TUNING_SEEDS, tune

TEST_SEEDS = range(1, 31)
TOLERANCES = [1e-4, 1e-6, 1e-10]


@dataclass
class Summary:
    """One solver's results, as medians over the test problems."""

    violation: np.ndarray  # after every step
    error: np.ndarray  # after every step
    costs: list  # for each tolerance: (median steps, median seconds, problems reached)


def _median_curve(curves):
    """Step-by-step median. A run that stopped early keeps its last value."""
    length = max(len(curve) for curve in curves)
    held = [np.pad(curve, (0, length - len(curve)), mode="edge") for curve in curves]
    return np.median(held, axis=0)


def _summarize(runs):
    """runs holds one (violation, error, seconds) triple per test problem."""
    costs = []
    for tolerance in TOLERANCES:
        steps = [steps_to_reach(tolerance, violation, error) for violation, error, _ in runs]
        times = [s[int(k) - 1] if np.isfinite(k) else np.inf for k, (_, _, s) in zip(steps, runs)]
        reached = int(np.isfinite(steps).sum())
        costs.append((np.median(steps), np.median(times), reached))
    violations, objective_errors, _ = zip(*runs)
    return Summary(_median_curve(violations), _median_curve(objective_errors), costs)


def _tune_all(make_problem, iters):
    problems = [make_problem(seed) for seed in TUNING_SEEDS]
    optima = [reference_optimum(problem) for problem in problems]
    chosen = {}
    for solver in SOLVERS:
        chosen[solver.name] = tune(solver, problems, optima, iters)
        print(f"tuned {solver.name}: {chosen[solver.name]}", flush=True)
    return chosen


def _test_all(make_problem, settings, iters):
    runs = {solver.name: [] for solver in SOLVERS}
    for seed in TEST_SEEDS:
        problem = make_problem(seed)
        optimum = reference_optimum(problem)
        for solver in SOLVERS:
            setting = settings[solver.name]
            violation, error = errors(solver, setting, problem, optimum, iters)
            seconds = step_times(solver, setting, problem, iters)
            runs[solver.name].append((violation, error, seconds))
        print(f"tested seed {seed}", flush=True)
    return {name: _summarize(results) for name, results in runs.items()}


def benchmark(title, make_problem, iters, violation_label, filename):
    """make_problem(seed) returns a Problem; iters is the length of every run."""
    settings = _tune_all(make_problem, iters)
    summaries = _test_all(make_problem, settings, iters)
    for name, summary in summaries.items():
        for tolerance, (steps, seconds, reached) in zip(TOLERANCES, summary.costs):
            print(
                f"{name:5s} {tolerance:.0e}: median {steps:g} steps, {seconds:.3f} s, "
                f"reached on {reached}/{len(TEST_SEEDS)}"
            )
    plot(
        f"{title}: medians over {len(TEST_SEEDS)} random problems",
        violation_label,
        SOLVERS,
        summaries,
        TOLERANCES,
        len(TEST_SEEDS),
        filename,
    )
