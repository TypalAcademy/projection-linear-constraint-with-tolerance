# Numerical examples

Two small illustrations of the projection in action. These are not part of the paper.

| Folder | Problem |
| --- | --- |
| [`basis_pursuit/`](basis_pursuit/) | minimize ‖x‖₁ subject to Ax = b |
| [`basis_pursuit_denoising/`](basis_pursuit_denoising/) | minimize ‖x‖₁ subject to ‖Ax − b‖ ≤ ε |

Each folder's README states its problem, gives the formulas for all three algorithms and
shows the results.

## Run

From the repository root:

```bash
python3 -m venv .venv
source .venv/bin/activate
pip install -r examples/requirements.txt
cd examples
python -m basis_pursuit.run
python -m basis_pursuit_denoising.run
```

Each script tunes the solvers, runs the comparison, prints the results and saves
`convergence.png` in its folder. Expect a few minutes per script, almost all of it spent
repeating runs.

## Layout

Each problem folder holds `problem.py` (the random test problems) and `run.py` (the entry
point). Everything they share is in `shared/`. Start with `shared/projection.py`, which is
Proposition 1 as code.

| File in `shared/` | Contents |
| --- | --- |
| `projection.py` | the projection |
| `solvers.py` | the three solvers and the settings each is tuned over |
| `problems.py` | what the two problems have in common |
| `metrics.py` | relative errors, timing and the reference optimum `p*` |
| `tuning.py` | choosing each solver's setting |
| `benchmark.py` | tune, test and summarize |
| `plotting.py` | the figure and its table |

## How the comparison works

1. **Tune.** Each solver tries 12 settings on 5 problems (seeds 101–105) and keeps the one
   with the fewest median steps to reach `1e-6`.
2. **Test.** The chosen settings run on 30 new problems (seeds 1–30). Plots show the median
   at every step, and a solver that stops early keeps its last value.

A tolerance is reached once **both** the relative constraint violation and the relative
objective error stay at or below it. The objective error is `|‖x‖₁ − p*| / p*`, where `p*`
is estimated by a DRS run of 5000 steps. Each folder's README defines the violation.

Times include setup and depend on your machine. One SPGL1 step may use several
multiplications by `A` and `Aᵀ`, so compare times rather than step counts. These are two
problem families at one size, so treat the results as illustrations rather than a general
benchmark.
