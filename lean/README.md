# Lean proof

Lean is a programming language for writing mathematical proofs. When you build this
project, Lean checks every step of the proof. If a step were wrong or missing, the build
would report it. So "running" the proof means building it.

You don't need to know Lean to follow this guide.

1. [Install Lean](#1-install-lean)
2. [Check the proof](#2-check-the-proof)
3. [Read the proof](#3-read-the-proof)
4. [Match it to the paper](#4-match-it-to-the-paper)
5. [If something goes wrong](#5-if-something-goes-wrong)

## 1. Install Lean

You need about 10 GB of free disk space, mostly for
[Mathlib](https://leanprover-community.github.io), Lean's library of mathematics.

Follow the [official instructions](https://lean-lang.org/install/). They have you install
the VS Code editor and its Lean 4 extension, whose setup guide installs everything else,
including Git.

To test the installation, open a new terminal and run:

```bash
elan --version
```

It should print a version number. `elan` downloads the version of Lean that a project needs.

## 2. Check the proof

Run these commands in a terminal, one at a time.

Download this repository and go to the `lean` folder:

```bash
git clone https://github.com/TypalAcademy/projection-linear-constraint-with-tolerance.git
cd projection-linear-constraint-with-tolerance/lean
```

Download a prebuilt copy of Mathlib using `lake`, Lean's build tool. This is the slow step,
and you only do it once:

```bash
lake exe cache get
```

Check the proof, which takes a few minutes at most:

```bash
lake build
```

If the last line says `Build completed successfully`, Lean has accepted every step.

To see what the main results rest on, run:

```bash
lake env lean Check.lean
```

It should print:

```
'ProjectionTolerance.lemma1' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProjectionTolerance.proposition1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These three are the standard axioms used throughout Mathlib. A proof with a gap would list
`sorryAx` instead.

## 3. Read the proof

In VS Code, choose **File > Open Folder...** and pick the `lean` folder itself, not the
folder above it. Then open `ProjectionTolerance/Projection.lean`.

Click anywhere inside a proof. The **Lean InfoView** panel shows what is known at that
point and, after the symbol `⊢`, what is left to prove. Move the cursor down a line at a
time to watch the proof progress. If the panel is hidden, click the `∀` symbol at the top
right to find it.

A good order is `case1_feasible` (two lines), then `case2_boundary`, `case3_strictTube`,
and finally `lemma1_existence` and `lemma1_uniqueness`.

These words cover most of what you will see:

| Lean | Meaning |
| --- | --- |
| `theorem name (hypotheses) : claim := by` | states a result; the proof follows |
| `have h : claim := ...` | proves a smaller fact and names it `h` |
| `set y := ...` | introduces notation, like "let y = ..." |
| `obtain ⟨τ, hτ⟩ := ...` | takes a `τ` that is known to exist |
| `by_cases h : claim` | splits into two cases |
| `rw [h]` | rewrites the goal using the equation `h` |
| `calc` | a chain of equalities or inequalities |
| `linarith`, `field_simp`, `ring` | do routine algebra |
| `exact h` | finishes the goal with `h` |
| `-- text` | a comment; here, usually the matching step in the paper |

**Try breaking it.** In the statement of `lemma1`, change `σmax A ^ 2` to `σmax A`. Lean
marks an error, because the proof no longer gives the claimed bound. Undo the change to fix
it.

To learn more, try [Mathematics in
Lean](https://leanprover-community.github.io/mathematics_in_lean/) or the [Natural Number
Game](https://adam.math.hhu.de/), which runs in your browser.

## 4. Match it to the paper

There are two proof files:

- [`Projection.lean`](ProjectionTolerance/Projection.lean) follows the paper in order.
- [`Background.lean`](ProjectionTolerance/Background.lean) has the definitions and the
  standard facts that the paper uses without proof.

| In the paper | In `Projection.lean` |
| --- | --- |
| Lemma 1 | `lemma1` |
| Lemma 1, existence and bound | `lemma1_existence` |
| Lemma 1, uniqueness | `lemma1_uniqueness` |
| Proposition 1 | `proposition1` |
| Case 1, feasible query | `case1_feasible` |
| Case 2, affine boundary | `case2_boundary` |
| Case 3, strict tube | `case3_strictTube` |
| `C` is affine when `ε = εmin` | `constraint_set_affine` |

The notation is close to the paper's:

| Lean | Meaning |
| --- | --- |
| `E`, `F` | finite-dimensional real inner product spaces, such as `ℝⁿ` and `ℝᵐ` |
| `⟪v, w⟫` | the inner product `vᵀ w` |
| `Aᵀ` | the transpose of `A` |
| `Ap`, with `IsMoorePenrose A Ap` | the pseudoinverse `A†`, defined by the four Penrose conditions |
| `IsProj A b ε x u` | `u` is in `C` and is strictly closer to `x` than every other point of `C` |
| `εmin A b` | the smallest residual `‖A v - b‖` |
| `σmax A` | the largest singular value of `A`, defined as its operator norm |
| `shiftedInv A ε τ` | `(A Aᵀ + ε τ I)⁻¹` |
| `U A i`, `lam A i` | the eigenvectors `uⁱ` and eigenvalues `λᵢ` of `A Aᵀ` |

## 5. If something goes wrong

- **`command not found`**: open a new terminal. If that doesn't help, repeat step 1.
- **`no default toolchain configured`, or `no configuration file`**: you are probably not in
  the `lean` folder. Go there with `cd` and try again.
- **`lake build` is building thousands of Mathlib files**: stop it with Ctrl+C, run
  `lake exe cache get`, then try again.
- **VS Code marks the `import` lines as errors**: check that you opened the `lean` folder
  itself, and that `lake build` finished.
- **Lean or Mathlib versions**: don't run `lake update`. This project is pinned to Lean and
  Mathlib 4.24.0, and Lean downloads the right version for you.
