# Numerical examples

Two small illustrations of the projection in action. A random matrix `A` with 500 rows
and 2000 columns measures a sparse signal, and we look for the solution with the smallest
1-norm. These examples are not part of the paper.

| Script | Problem |
| --- | --- |
| `basis_pursuit.py` | minimize ‖x‖₁ subject to Ax = b |
| `bpdn.py` | minimize ‖x‖₁ subject to ‖Ax − b‖ ≤ ε, with 1% noise in b |

## Run

From the repository root:

```bash
python3 -m venv .venv
source .venv/bin/activate
pip install -r examples/requirements.txt
python examples/basis_pursuit.py
python examples/bpdn.py
```

Each script tunes the solvers, runs the comparison, prints the results and saves a plot in
`examples/plots/`. Expect a few minutes per script, almost all of it spent repeating runs.

## Files

Start with `projection.py`, which is Proposition 1 as code. It factors `AAᵀ` once, and then
each projection costs two matrix-vector products plus a few steps of safeguarded Newton
for `τ`.

| File | Contents |
| --- | --- |
| `projection.py` | the projection |
| `solvers.py` | the three solvers and the settings each is tuned over |
| `problems.py` | the random test problems |
| `metrics.py` | relative errors, timing and the reference optimum `p*` |
| `tuning.py` | choosing each solver's setting |
| `benchmark.py` | tune, test and summarize |
| `plotting.py` | the figure and its table |

## The three solvers

- **Douglas-Rachford splitting (DRS)** calls the projection at every step, so every `x`
  satisfies the constraint up to roundoff.
- **Primal-dual hybrid gradient (PDHG)** never projects onto the constraint set. It only
  multiplies by `A` and `Aᵀ`, and satisfies the constraint in the limit.
- **[SPGL1](https://pypi.org/project/spgl1/)** is a solver built for these problems. It also
  never projects onto the constraint set. One of its steps may use several multiplications
  by `A` and `Aᵀ`, so compare times rather than step counts.

## How the comparison works

1. **Tune.** Each solver tries 12 settings on 5 problems (seeds 101–105) and keeps the one
   with the fewest median steps to reach `1e-6`. DRS varies its step size `α` and
   over-relaxation factor `ρ`, PDHG its step ratio and `ρ`, and SPGL1 how often it updates
   its bound (`dec_tol`) and its line-search history.
2. **Test.** The chosen settings run on 30 new problems (seeds 1–30). Plots show the median
   at every step, and a solver that stops early keeps its last value.

A tolerance is reached once **both** the relative constraint violation and the relative
error to `p*` stay at or below it. The violation is `max(‖Ax − b‖ − ε, 0)`, divided by `ε`
for BPDN and by `‖b‖` for basis pursuit, where `ε = 0`. The value `p*` is estimated by a
DRS run of 5000 steps. Times include setup and depend on your machine.

## Results

![Basis pursuit](plots/bp.png)

![Basis pursuit denoising](plots/bpdn.png)

These are two problem families at one size, so treat them as illustrations rather than a
general benchmark.
