"""Choose each solver's setting on problems that are not used for the comparison."""

import numpy as np

from .metrics import errors, steps_to_reach

TUNING_SEEDS = range(101, 106)
TARGET, STRICT_TARGET = 1e-6, 1e-10


def tune(solver, problems, optima, iters):
    """Return the setting with the fewest median steps to reach TARGET.

    Ties, including settings that never reach it, go to STRICT_TARGET.
    """

    def score(setting):
        runs = [errors(solver, setting, p, o, iters) for p, o in zip(problems, optima)]
        return tuple(
            np.median([steps_to_reach(tolerance, *run) for run in runs])
            for tolerance in (TARGET, STRICT_TARGET)
        )

    scores = [score(setting) for setting in solver.settings]
    best = min(range(len(scores)), key=scores.__getitem__)
    if not np.isfinite(scores[best][0]):
        raise RuntimeError(f"No {solver.name} setting reaches {TARGET} on the tuning problems")
    return solver.settings[best]
