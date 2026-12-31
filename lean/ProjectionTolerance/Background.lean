/-
Background: facts the paper uses without proof.

You can read `Projection.lean` first and come back here when you need a definition.

Contents
  1. What "the projection of `x`" means
  2. Eigenvalues and eigenvectors of `A Aᵀ`
  3. The inverse `(A Aᵀ + ε τ I)⁻¹`
  4. The pseudoinverse `A†`
  5. The smallest residual `εmin`
-/
import Mathlib

-- turn off a style warning about unused assumptions
set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace

namespace ProjectionTolerance

-- `E` plays the role of `ℝⁿ` and `F` the role of `ℝᵐ`.
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable (A : E →ₗ[ℝ] F) (b : F) (ε : ℝ)

-- `LinearMap.adjoint A` is the transpose of the matrix `A`.
local notation "Aᵀ" => LinearMap.adjoint A

/-! ### 1. The projection -/

/-- `u` is the projection of `x` onto `C = {v | ‖A v - b‖ ≤ ε}`: it lies in `C`, and it is
strictly closer to `x` than every other point of `C`. This is the paper's
`u = argmin over v in C of ½‖v - x‖²`. -/
def IsProj (x u : E) : Prop :=
  ‖A u - b‖ ≤ ε ∧
    ∀ v, ‖A v - b‖ ≤ ε → v ≠ u → ‖u - x‖ < ‖v - x‖

/-- To show that `u` is the projection, it is enough that `u ∈ C` and
`‖v - u‖² + ‖u - x‖² ≤ ‖v - x‖²` for every `v ∈ C`. -/
theorem isProj_of_sq_le {x u : E} (hu : ‖A u - b‖ ≤ ε)
    (h : ∀ v, ‖A v - b‖ ≤ ε → ‖v - u‖ ^ 2 + ‖u - x‖ ^ 2 ≤ ‖v - x‖ ^ 2) :
    IsProj A b ε x u := by
  refine ⟨hu, fun v hv hne => ?_⟩
  -- `v ≠ u`, so the term `‖v - u‖²` is positive
  have hpos : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hlt : ‖u - x‖ ^ 2 < ‖v - x‖ ^ 2 := by
    nlinarith [h v hv, mul_pos hpos hpos]
  -- take square roots
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hlt

/-! ### 2. Eigenvalues and eigenvectors of `A Aᵀ`

The paper writes `A Aᵀ = U diag(λ₁, …, λₘ) Uᵀ`. Here `U A i` is `uⁱ`, the `i`-th column
of `U`, and `lam A i` is `λᵢ`. (The letter `λ` is reserved in Lean.) -/

/-- `A Aᵀ` is symmetric. -/
theorem isSymmetric_AAt : (A ∘ₗ Aᵀ).IsSymmetric := fun u v => by
  simp only [LinearMap.comp_apply]
  rw [← LinearMap.adjoint_inner_right A, ← LinearMap.adjoint_inner_left A]

/-- The columns of `U`: an orthonormal basis of eigenvectors of `A Aᵀ`. -/
noncomputable def U : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F :=
  (isSymmetric_AAt A).eigenvectorBasis rfl

/-- The eigenvalues `λᵢ` of `A Aᵀ`. -/
noncomputable def lam (i : Fin (Module.finrank ℝ F)) : ℝ :=
  (isSymmetric_AAt A).eigenvalues rfl i

/-- `A Aᵀ uⁱ = λᵢ uⁱ`. -/
theorem AAt_U (i) : A (Aᵀ (U A i)) = lam A i • U A i :=
  (isSymmetric_AAt A).apply_eigenvectorBasis rfl i

/-- `‖Aᵀ uⁱ‖² = λᵢ`. -/
theorem norm_sq_At_U (i) : ‖Aᵀ (U A i)‖ ^ 2 = lam A i := by
  rw [← real_inner_self_eq_norm_sq, LinearMap.adjoint_inner_left, AAt_U,
    real_inner_smul_right, real_inner_self_eq_norm_sq, (U A).orthonormal.1 i]
  ring

/-- The eigenvalues are nonnegative. -/
theorem lam_nonneg (i) : 0 ≤ lam A i :=
  norm_sq_At_U A i ▸ sq_nonneg _

/-- The largest singular value of `A`, which is the operator norm of `A`. -/
noncomputable def σmax : ℝ := ‖A.toContinuousLinearMap‖

/-- `λᵢ ≤ σmax²`. -/
theorem lam_le (i) : lam A i ≤ σmax A ^ 2 := by
  have h1 : lam A i ≤ ‖A (Aᵀ (U A i))‖ := by
    rw [AAt_U, norm_smul, (U A).orthonormal.1 i, mul_one,
      Real.norm_of_nonneg (lam_nonneg A i)]
  have h2 : ‖A (Aᵀ (U A i))‖ ≤ σmax A * ‖Aᵀ (U A i)‖ := A.toContinuousLinearMap.le_opNorm _
  have h3 := norm_sq_At_U A i
  nlinarith [norm_nonneg (Aᵀ (U A i)), sq_nonneg (σmax A - ‖Aᵀ (U A i)‖), lam_nonneg A i]

/-- `‖v‖² = ‖Uᵀ v‖²`, since `U` is orthogonal. -/
theorem norm_sq_eq_sum (v : F) : ‖v‖ ^ 2 = ∑ i, ⟪U A i, v⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← (U A).sum_inner_mul_inner v v]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm v (U A i), sq]

/-! ### 3. The inverse `(A Aᵀ + ε τ I)⁻¹` -/

/-- The matrix `A Aᵀ + ε τ I`. -/
noncomputable def shifted (τ : ℝ) : Module.End ℝ F := A ∘ₗ Aᵀ + (ε * τ) • 1

/-- The inverse `(A Aᵀ + ε τ I)⁻¹`. -/
noncomputable def shiftedInv (τ : ℝ) : Module.End ℝ F := Ring.inverse (shifted A ε τ)

/-- `A Aᵀ + ε τ I` is invertible when `ε τ > 0`. -/
theorem isUnit_shifted {τ : ℝ} (h : 0 < ε * τ) : IsUnit (shifted A ε τ) := by
  -- it is enough to show that only `v = 0` is sent to `0`
  have hinj : Function.Injective (shifted A ε τ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    -- take the inner product of `(A Aᵀ + ε τ I) v = 0` with `v`
    have h0 := congrArg (fun w => ⟪v, w⟫) hv
    have h1 : ⟪v, A (Aᵀ v)⟫ = ‖Aᵀ v‖ ^ 2 := by
      rw [← LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    simp only [shifted, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      Module.End.one_apply, inner_add_right, real_inner_smul_right, inner_zero_right, h1,
      real_inner_self_eq_norm_sq] at h0
    -- so `‖Aᵀ v‖² + ε τ ‖v‖² = 0`, which forces `v = 0`
    have h2 : ‖v‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖Aᵀ v‖, sq_nonneg ‖v‖]
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
  exact (Module.End.isUnit_iff _).mpr ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- `(A Aᵀ + ε τ I)` applied to `(A Aᵀ + ε τ I)⁻¹ r` gives back `r`. -/
theorem shifted_shiftedInv {τ : ℝ} (h : 0 < ε * τ) (r : F) :
    A (Aᵀ (shiftedInv A ε τ r)) + (ε * τ) • shiftedInv A ε τ r = r := by
  change shifted A ε τ (shiftedInv A ε τ r) = r
  rw [shiftedInv, ← Module.End.mul_apply, Ring.mul_inverse_cancel _ (isUnit_shifted A ε h),
    Module.End.one_apply]

/-! ### 4. The pseudoinverse `A†` -/

/-- The four Penrose conditions, which determine the pseudoinverse `A†`. -/
structure IsMoorePenrose (Ap : F →ₗ[ℝ] E) : Prop where
  AApA : ∀ x, A (Ap (A x)) = A x
  ApAAp : ∀ y, Ap (A (Ap y)) = Ap y
  symm_AAp : (A ∘ₗ Ap).IsSymmetric
  symm_ApA : (Ap ∘ₗ A).IsSymmetric

/-- Every matrix has a pseudoinverse. It inverts `A` from the range of `A` back to the
orthogonal complement of the kernel. -/
theorem exists_moorePenrose : ∃ Ap : F →ₗ[ℝ] E, IsMoorePenrose A Ap := by
  set K := (LinearMap.ker A)ᗮ with hK
  set R := LinearMap.range A with hR
  -- `A` only sees the part of `x` in `K`
  have hker : ∀ x, A (K.starProjection x) = A x := fun x => by
    have h : x - K.starProjection x ∈ LinearMap.ker A := by
      have := K.sub_starProjection_mem_orthogonal x
      rwa [show Kᗮ = LinearMap.ker A from Submodule.orthogonal_orthogonal _] at this
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h
    exact h.symm
  -- so `A` is a bijection from `K` to its range `R`
  let f : K →ₗ[ℝ] R := (A.domRestrict K).codRestrict R fun k => LinearMap.mem_range_self A (k : E)
  have hf : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro k hk
      have h0 : (k : E) ∈ LinearMap.ker A := congrArg Subtype.val hk
      have : (k : E) ∈ LinearMap.ker A ⊓ (LinearMap.ker A)ᗮ := ⟨h0, k.2⟩
      rw [Submodule.inf_orthogonal_eq_bot] at this
      exact Subtype.ext this
    · rintro ⟨y, x, rfl⟩
      exact ⟨⟨K.starProjection x, K.starProjection_apply_mem x⟩, Subtype.ext (hker x)⟩
  -- `A†` projects onto `R`, then applies the inverse of that bijection
  let g := LinearEquiv.ofBijective f hf
  let Ap : F →ₗ[ℝ] E := K.subtype ∘ₗ g.symm.toLinearMap ∘ₗ R.orthogonalProjection.toLinearMap
  have h1 : ∀ y, A (Ap y) = R.starProjection y := fun y =>
    congrArg Subtype.val (g.apply_symm_apply (R.orthogonalProjection y))
  have h2 : ∀ x, Ap (A x) = K.starProjection x := fun x => by
    have hx : R.orthogonalProjection (A x) = g (K.orthogonalProjection x) := by
      apply Subtype.ext
      change R.starProjection (A x) = A (K.starProjection x)
      rw [hker, Submodule.starProjection_eq_self_iff]
      exact LinearMap.mem_range_self A x
    change ((g.symm (R.orthogonalProjection (A x)) : K) : E) = _
    rw [hx, g.symm_apply_apply]
    rfl
  -- check the four conditions
  refine ⟨Ap, fun x => ?_, fun y => ?_, fun u v => ?_, fun u v => ?_⟩
  · rw [h1, Submodule.starProjection_eq_self_iff]
    exact LinearMap.mem_range_self A x
  · rw [h2, Submodule.starProjection_eq_self_iff]
    exact (g.symm (R.orthogonalProjection y)).2
  · simp only [LinearMap.comp_apply, h1]
    exact R.starProjection_isSymmetric u v
  · simp only [LinearMap.comp_apply, h2]
    exact K.starProjection_isSymmetric u v

/-! ### 5. The smallest residual `εmin` -/

/-- The residual `A A† b - b` is orthogonal to the range of `A`. -/
theorem residual_orthogonal {Ap : F →ₗ[ℝ] E} (hAp : IsMoorePenrose A Ap) (d : E) :
    ⟪A (Ap b) - b, A d⟫ = 0 := by
  have hsym : ⟪A (Ap b), A d⟫ = ⟪b, A (Ap (A d))⟫ := hAp.symm_AAp b (A d)
  rw [inner_sub_left, hsym, hAp.AApA, sub_self]

/-- Pythagoras: every residual splits into the one at `A† b` plus an orthogonal part. -/
theorem norm_sq_residual {Ap : F →ₗ[ℝ] E} (hAp : IsMoorePenrose A Ap) (v : E) :
    ‖A v - b‖ ^ 2 = ‖A (Ap b) - b‖ ^ 2 + ‖A v - A (Ap b)‖ ^ 2 := by
  have h : A v - b = (A (Ap b) - b) + A (v - Ap b) := by rw [map_sub A v]; abel
  rw [h, norm_add_sq_real, residual_orthogonal A b hAp, map_sub A v]; ring

/-- The smallest attainable residual. -/
noncomputable def εmin : ℝ := ⨅ v, ‖A v - b‖

theorem εmin_nonneg : 0 ≤ εmin A b := le_ciInf fun _ => norm_nonneg _

theorem εmin_le (v : E) : εmin A b ≤ ‖A v - b‖ :=
  ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ v

/-- `εmin` is attained at `A† b`. -/
theorem εmin_eq {Ap : F →ₗ[ℝ] E} (hAp : IsMoorePenrose A Ap) :
    εmin A b = ‖A (Ap b) - b‖ := by
  refine le_antisymm (εmin_le A b (Ap b)) (le_ciInf fun v => ?_)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_sq_residual A b hAp v]
  exact le_add_of_nonneg_right (sq_nonneg _)

end ProjectionTolerance
