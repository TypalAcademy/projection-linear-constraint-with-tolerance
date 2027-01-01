# Basis pursuit denoising

Find a sparse vector from fewer measurements than unknowns:

```math
\min_{x \in \mathbb{R}^n} \; \|x\|_1 \quad \text{subject to} \quad \|A x - b\| \le \varepsilon.
```

In the paper's notation, the constraint set is $`\mathcal{C} = \{u : \|Au - b\| \le \varepsilon\}`$ and $`\mathcal{P}_{\mathcal{C}}`$ is the projection onto it.

## Test problems

- $`A \in \mathbb{R}^{500 \times 2000}`$ has independent Gaussian entries with variance $`1/500`$.
- The signal $`x_{\text{true}}`$ has each entry nonzero with probability 0.05, with standard Gaussian values.
- $`b = Ax_{\text{true}} + \eta`$, where the Gaussian noise $`\eta`$ is scaled so that $`\|\eta\| = 0.01\,\|Ax_{\text{true}}\|`$.
- The tolerance is the size of the noise, $`\varepsilon = \|\eta\|`$.

## Algorithms

All three start from zero. The first two use soft thresholding, applied to each entry:

```math
S_\alpha(y) = \text{sign}(y)\,\max(|y| - \alpha,\, 0).
```

### DRS: Douglas-Rachford splitting (uses the projection)

With step size $`\alpha > 0`$ and relaxation $`\rho \in (0, 2)`$,

```math
\begin{aligned}
x^k &= \mathcal{P}_{\mathcal{C}}(z^k), \\
z^{k+1} &= z^k + \rho\,\big(S_\alpha(2x^k - z^k) - x^k\big).
\end{aligned}
```

By Proposition 1, with $`r = Az - b`$,

```math
\mathcal{P}_{\mathcal{C}}(z) =
\begin{cases}
z & \text{if } \|r\| \le \varepsilon, \\
z - A^\top (AA^\top + \varepsilon\tau I)^{-1} r & \text{otherwise,}
\end{cases}
```

where $`\tau > 0`$ is the unique solution of $`\tau\,\|(AA^\top + \varepsilon\tau I)^{-1} r\| = 1`$.
The code finds it by safeguarded Newton's method.

Every $`x^k`$ is a projection, so it satisfies the constraint up to roundoff.

### PDHG: primal-dual hybrid gradient (no projection)

With $`L = \|A\|_2^2`$, a step ratio $`\gamma > 0`$ and relaxation $`\rho \in (0, 2)`$, the primal
and dual step sizes are $`\alpha = \sqrt{0.99\,\gamma/L}`$ and $`\beta = \sqrt{0.99/(\gamma L)}`$. Then

```math
\tilde{x} = S_\alpha(x^k - \alpha A^\top v^k),
```

```math
\begin{aligned}
w &= v^k + \beta\,\big(A(2\tilde{x} - x^k) - b\big), \\
\tilde{v} &= \max\!\Big(1 - \frac{\beta\varepsilon}{\|w\|},\, 0\Big)\, w,
\end{aligned}
```

```math
\begin{aligned}
x^{k+1} &= x^k + \rho\,(\tilde{x} - x^k), \\
v^{k+1} &= v^k + \rho\,(\tilde{v} - v^k).
\end{aligned}
```

The reported estimate is $`\tilde{x}`$. It satisfies the constraint only in the limit.

### SPGL1 (no projection onto the constraint set)

[SPGL1](https://pypi.org/project/spgl1/), by van den Berg and Friedlander, is built for these
problems. It looks at the related problem with a bound $`t`$ on the 1-norm,

```math
\psi(t) = \min_x \|Ax - b\| \quad \text{subject to} \quad \|x\|_1 \le t,
```

and searches for the $`t`$ with $`\psi(t) = \varepsilon`$. It updates $`t`$ by Newton's method and
solves each inner problem approximately by a spectral projected-gradient method, projecting
onto the 1-norm ball. We use the package as published, with tighter stopping tolerances.

## Settings

Each solver tried 12 settings on 5 tuning problems. The committed results use these.

| Solver | Tried | Chosen |
| --- | --- | --- |
| DRS | $`\alpha \in \{0.01, 0.02, 0.04, 0.08, 0.16, 0.32\}`$, $`\rho \in \{1, 1.8\}`$ | $`\alpha = 0.02`$, $`\rho = 1.8`$ |
| PDHG | $`\gamma \in \{0.0003, 0.001, 0.003, 0.01\}`$, $`\rho \in \{1, 1.4, 1.8\}`$ | $`\gamma = 0.001`$, $`\rho = 1.8`$ |
| SPGL1 | `dec_tol` in {1e-5, 1e-4, 1e-3, 1e-2}, line-search history in {1, 3, 10} | `dec_tol` = 1e-4, history = 3 |

`dec_tol` controls how often SPGL1 updates $`t`$.

## Results

The relative constraint violation is $`\max(\|Ax - b\| - \varepsilon,\, 0) / \varepsilon`$.

![Convergence plots and cost table](convergence.png)

## Run

From the `examples/` folder, after [installing the requirements](../README.md#run):

```bash
python -m basis_pursuit_denoising.run
```
