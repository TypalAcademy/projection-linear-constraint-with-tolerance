/-
Euclidean projection onto `C = {u | ‖A u - b‖ ≤ ε}`.

This file follows the paper in order:
  * the function `φ`
  * Lemma 1: existence and bound, then uniqueness
  * Proposition 1: Case 1 (feasible), Case 2 (affine boundary), Case 3 (strict tube)

Definitions and standard facts are in `Background.lean`.

Notation
  paper            Lean
  `ℝⁿ`, `ℝᵐ`      `E`, `F`
  `Aᵀ`             `Aᵀ` (that is, `LinearMap.adjoint A`)
  `vᵀ w`           `⟪v, w⟫`
  `uⁱ`             `U A i` (the `i`-th column of `U`)
  `Uᵀ r`, `cᵢ`     `c i = ⟪U A i, r⟫`
  `λᵢ`             `lam A i`
  `τ₊`             `τplus`
  `A†`             `Ap`
-/
import ProjectionTolerance.Background

open scoped RealInnerProductSpace Topology
open Filter

namespace ProjectionTolerance

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable (A : E →ₗ[ℝ] F) (b : F) (ε : ℝ)

local notation "Aᵀ" => LinearMap.adjoint A

/-! ## The function `φ` -/

/-- `φ(τ) = ‖τ (A Aᵀ + ε τ I)⁻¹ r‖²`. Lemma 1 is about solving `φ(τ) = 1`. -/
noncomputable def φ (r : F) (τ : ℝ) : ℝ := ‖τ • shiftedInv A ε τ r‖ ^ 2

/-- `φ(τ) = ∑ᵢ (τ / (λᵢ + ε τ))² cᵢ²`. -/
theorem φ_eq_sum (hε : 0 < ε) (r : F) {τ : ℝ} (hτ : 0 < τ) :
    φ A ε r τ = ∑ i, (τ / (lam A i + ε * τ)) ^ 2 * ⟪U A i, r⟫ ^ 2 := by
  set z := shiftedInv A ε τ r with hz
  -- the coefficients of `z` satisfy `(λᵢ + ε τ) ⟪uⁱ, z⟫ = cᵢ`
  have hcoef : ∀ i, ⟪U A i, z⟫ = ⟪U A i, r⟫ / (lam A i + ε * τ) := by
    intro i
    have hden : 0 < lam A i + ε * τ :=
      add_pos_of_nonneg_of_pos (lam_nonneg A i) (mul_pos hε hτ)
    have h := congrArg (fun v => ⟪U A i, v⟫) (shifted_shiftedInv A ε (mul_pos hε hτ) r)
    have hsym : ⟪U A i, A (Aᵀ z)⟫ = ⟪A (Aᵀ (U A i)), z⟫ := (isSymmetric_AAt A (U A i) z).symm
    simp only [inner_add_right, real_inner_smul_right, ← hz] at h
    rw [hsym, AAt_U, real_inner_smul_left] at h
    rw [eq_div_iff hden.ne']
    linear_combination h
  -- now expand the norm in the basis `U`
  rw [φ, ← hz, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sq_eq_sum A z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcoef]; ring

/-- Equation (τ ‖(A Aᵀ + ε τ I)⁻¹ r‖ = 1) is the same as `φ(τ) = 1`. -/
theorem φ_eq_one_iff (r : F) {τ : ℝ} (hτ : 0 < τ) :
    φ A ε r τ = 1 ↔ τ * ‖shiftedInv A ε τ r‖ = 1 := by
  rw [φ, norm_smul, Real.norm_of_nonneg hτ.le]
  exact pow_eq_one_iff_of_nonneg (mul_nonneg hτ.le (norm_nonneg _)) two_ne_zero

/-! ## Lemma 1 -/

/-- Lemma 1, existence and bound. -/
theorem lemma1_existence {x : E} (hεmin : εmin A b < ε) (hx : ε < ‖A x - b‖) :
    ∃ τ, 0 < τ ∧ τ ≤ σmax A ^ 2 / (‖A x - b‖ - ε) ∧ φ A ε (A x - b) τ = 1 := by
  -- set `r = A x - b` and `cᵢ = ⟪uⁱ, r⟫`, and note that `ε > εmin ≥ 0`
  set r := A x - b with hr
  set c := fun i => ⟪U A i, r⟫ with hc
  have hε : 0 < ε := (εmin_nonneg A b).trans_lt hεmin
  -- `q = A A† b - b` is the residual of smallest norm
  obtain ⟨Ap, hAp⟩ := exists_moorePenrose A
  set q := A (Ap b) - b with hq
  have hqnorm : ‖q‖ = εmin A b := (εmin_eq A b hAp).symm
  have hrq : r = A (x - Ap b) + q := by rw [hr, hq, map_sub]; abel

  -- Step 1. As `τ → 0⁺`, `φ(τ) → εmin² / ε²`.
  have hlim : Tendsto (φ A ε r) (𝓝[>] 0) (𝓝 (‖q‖ ^ 2 / ε ^ 2)) := by
    have hsum : ‖q‖ ^ 2 / ε ^ 2 = ∑ i, ⟪U A i, q⟫ ^ 2 / ε ^ 2 := by
      rw [norm_sq_eq_sum A q, Finset.sum_div]
    have heq : (fun τ => ∑ i, (τ / (lam A i + ε * τ)) ^ 2 * c i ^ 2) =ᶠ[𝓝[>] 0] φ A ε r :=
      eventually_nhdsWithin_of_forall fun τ hτ => (φ_eq_sum A ε hε r hτ).symm
    rw [hsum]
    refine Tendsto.congr' heq (tendsto_finset_sum _ fun i _ => ?_)
    by_cases hi : lam A i = 0
    · -- if `λᵢ = 0`, the term is the constant `cᵢ² / ε²`, and `cᵢ = ⟪uⁱ, q⟫`
      have hAt : Aᵀ (U A i) = 0 := by
        have h := norm_sq_At_U A i
        rw [hi] at h
        exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
      have hci : c i = ⟪U A i, q⟫ := by
        simp only [hc]
        rw [hrq, inner_add_right, ← LinearMap.adjoint_inner_left, hAt, inner_zero_left, zero_add]
      refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun τ hτ => ?_)
      have hτ0 : τ ≠ 0 := ne_of_gt hτ
      dsimp only
      rw [hi, zero_add, hci]
      field_simp
    · -- if `λᵢ > 0`, the term tends to `0`, and `⟪uⁱ, q⟫ = 0`
      have hUq : ⟪U A i, q⟫ = 0 := by
        have h : ⟪q, A (Aᵀ (U A i))⟫ = 0 := residual_orthogonal A b hAp _
        rw [AAt_U, real_inner_smul_right, real_inner_comm] at h
        exact (mul_eq_zero.mp h).resolve_left hi
      have hcont : ContinuousAt (fun τ => (τ / (lam A i + ε * τ)) ^ 2 * c i ^ 2) 0 := by
        refine ((continuousAt_id.div (continuousAt_const.add
          (continuousAt_const.mul continuousAt_id)) ?_).pow 2).mul continuousAt_const
        simpa using hi
      have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [hUq] using h0

  -- Step 2. The limit is below `1`, because `εmin < ε`.
  have hlim1 : ‖q‖ ^ 2 / ε ^ 2 < 1 := by
    rw [div_lt_one (pow_pos hε 2), hqnorm]
    exact pow_lt_pow_left₀ hεmin (εmin_nonneg A b) two_ne_zero

  -- Step 3. Define `τ₊ = σmax² / (‖r‖ - ε)`. It is positive since `A ≠ 0`.
  have hgap : 0 < ‖r‖ - ε := sub_pos.mpr hx
  have hσ : 0 < σmax A := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    -- if `A = 0`, then `‖r‖ = εmin`
    have hA : A.toContinuousLinearMap = 0 := norm_eq_zero.mp h.symm
    have hA0 : ∀ v, A v = 0 := fun v => by
      simpa using congrArg (fun f : E →L[ℝ] F => f v) hA
    have hrq' : r = q := by rw [hr, hq, hA0, hA0]
    rw [hrq', hqnorm] at hx
    exact lt_asymm hx hεmin
  set τplus := σmax A ^ 2 / (‖r‖ - ε) with hτplus
  have hτpos : 0 < τplus := div_pos (pow_pos hσ 2) hgap

  -- Step 4. `φ(τ₊) ≥ 1`.
  have hr0 : 0 < ‖r‖ := hε.trans hx
  have hbig : 1 ≤ φ A ε r τplus := by
    -- every eigenvalue satisfies `λᵢ + ε τ₊ ≤ τ₊ ‖r‖`
    have hkey : ∀ i, lam A i + ε * τplus ≤ τplus * ‖r‖ := fun i => by
      have h : σmax A ^ 2 = τplus * (‖r‖ - ε) := by rw [hτplus, div_mul_cancel₀ _ hgap.ne']
      nlinarith [lam_le A i]
    -- so each term is at least `cᵢ² / ‖r‖²`
    have hterm : ∀ i, c i ^ 2 / ‖r‖ ^ 2 ≤ (τplus / (lam A i + ε * τplus)) ^ 2 * c i ^ 2 := by
      intro i
      have hden : 0 < lam A i + ε * τplus :=
        add_pos_of_nonneg_of_pos (lam_nonneg A i) (mul_pos hε hτpos)
      have h : 1 / ‖r‖ ≤ τplus / (lam A i + ε * τplus) := by
        rw [div_le_div_iff₀ hr0 hden, one_mul]
        exact hkey i
      have h2 := pow_le_pow_left₀ (by positivity) h 2
      calc c i ^ 2 / ‖r‖ ^ 2 = (1 / ‖r‖) ^ 2 * c i ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    -- and the terms `cᵢ² / ‖r‖²` add up to `1`
    have hsum : ∑ i, c i ^ 2 / ‖r‖ ^ 2 = 1 := by
      rw [← Finset.sum_div, ← norm_sq_eq_sum A r, div_self (pow_pos hr0 2).ne']
    rw [φ_eq_sum A ε hε r hτpos, ← hsum]
    exact Finset.sum_le_sum fun i _ => hterm i

  -- Step 5. By the intermediate value theorem, `φ(τ) = 1` for some `τ ∈ (0, τ₊]`.
  -- First pick `δ` near `0` with `φ(δ) < 1`.
  obtain ⟨δ, hδ1, hδ⟩ : ∃ δ, φ A ε r δ < 1 ∧ δ ∈ Set.Ioo 0 τplus :=
    ((hlim.eventually_lt_const hlim1).and (Ioo_mem_nhdsGT hτpos)).exists
  have hcont : ContinuousOn (φ A ε r) (Set.Icc δ τplus) := by
    have hpos : ∀ τ ∈ Set.Icc δ τplus, 0 < τ := fun τ hτ => hδ.1.trans_le hτ.1
    refine ContinuousOn.congr ?_ fun τ hτ => φ_eq_sum A ε hε r (hpos τ hτ)
    refine continuousOn_finset_sum _ fun i _ => ((continuousOn_id.div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun τ hτ => ?_).pow 2).mul continuousOn_const
    exact (add_pos_of_nonneg_of_pos (lam_nonneg A i) (mul_pos hε (hpos τ hτ))).ne'
  obtain ⟨τ, hτ, hτ1⟩ := intermediate_value_Icc hδ.2.le hcont ⟨hδ1.le, hbig⟩
  exact ⟨τ, hδ.1.trans_le hτ.1, hτ.2, hτ1⟩

/-- Lemma 1, uniqueness. -/
theorem lemma1_uniqueness {r : F} (hε : 0 < ε) (hr : ε < ‖r‖) {τ₁ τ₂ : ℝ}
    (h1 : 0 < τ₁) (h2 : 0 < τ₂) (e1 : φ A ε r τ₁ = 1) (e2 : φ A ε r τ₂ = 1) :
    τ₁ = τ₂ := by
  set c := fun i => ⟪U A i, r⟫ with hc
  -- Case `λᵢ cᵢ = 0` for all `i`: then `φ ≡ ‖r‖² / ε² > 1`, contradicting `φ(τ₁) = 1`.
  have hsome : ∃ l, lam A l ≠ 0 ∧ c l ≠ 0 := by
    by_contra h
    have hterm : ∀ i, (τ₁ / (lam A i + ε * τ₁)) ^ 2 * c i ^ 2 = c i ^ 2 / ε ^ 2 := by
      intro i
      by_cases hi : lam A i = 0
      · have hτ0 : τ₁ ≠ 0 := h1.ne'
        rw [hi, zero_add]; field_simp
      · have hci : c i = 0 := by
          by_contra hci; exact h ⟨i, hi, hci⟩
        simp [hci]
    have hφ : φ A ε r τ₁ = ‖r‖ ^ 2 / ε ^ 2 := by
      rw [φ_eq_sum A ε hε r h1, norm_sq_eq_sum A r, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => hterm i
    have hgt : 1 < ‖r‖ ^ 2 / ε ^ 2 := by
      rw [one_lt_div (pow_pos hε 2)]
      exact pow_lt_pow_left₀ hr hε.le two_ne_zero
    linarith
  -- Otherwise `λₗ cₗ ≠ 0` for some `l`, and `φ` is strictly increasing on `(0, ∞)`.
  have hmono : StrictMonoOn (φ A ε r) (Set.Ioi 0) := by
    intro s hs t ht hst
    simp only [Set.mem_Ioi] at hs ht
    have hden : ∀ τ, 0 < τ → ∀ i, 0 < lam A i + ε * τ := fun τ hτ i =>
      add_pos_of_nonneg_of_pos (lam_nonneg A i) (mul_pos hε hτ)
    -- write `τ / (λ + ε τ) = 1 / (λ / τ + ε)`
    have hratio : ∀ τ, 0 < τ → ∀ i, τ / (lam A i + ε * τ) = 1 / (lam A i / τ + ε) := by
      intro τ hτ i
      have hτ0 : τ ≠ 0 := hτ.ne'
      have := (hden τ hτ i).ne'
      field_simp
    have hden' : ∀ τ, 0 < τ → ∀ i, 0 < lam A i / τ + ε := fun τ hτ i =>
      add_pos_of_nonneg_of_pos (div_nonneg (lam_nonneg A i) hτ.le) hε
    -- so no ratio decreases
    have hle : ∀ i, s / (lam A i + ε * s) ≤ t / (lam A i + ε * t) := by
      intro i
      rw [hratio s hs, hratio t ht]
      refine one_div_le_one_div_of_le (hden' t ht i) (add_le_add_right ?_ ε)
      exact div_le_div_of_nonneg_left (lam_nonneg A i) hs hst.le
    have hpos : ∀ i, 0 ≤ s / (lam A i + ε * s) := fun i => div_nonneg hs.le (hden s hs i).le
    -- and the ratio with `λₗ > 0` strictly increases
    obtain ⟨l, hl, hcl⟩ := hsome
    have hlpos : 0 < lam A l := lt_of_le_of_ne (lam_nonneg A l) (Ne.symm hl)
    have hlt : s / (lam A l + ε * s) < t / (lam A l + ε * t) := by
      rw [hratio s hs, hratio t ht]
      refine one_div_lt_one_div_of_lt (hden' t ht l) (add_lt_add_right ?_ ε)
      exact div_lt_div_of_pos_left hlpos hs hst
    rw [φ_eq_sum A ε hε r hs, φ_eq_sum A ε hε r ht]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨l, Finset.mem_univ l, ?_⟩
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hpos i) (hle i) 2) (sq_nonneg _)
    · exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt (hpos l) two_ne_zero)
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hcl)))
  -- a strictly increasing function takes the value `1` at most once
  exact hmono.injOn h1 h2 (e1.trans e2.symm)

/-- **Lemma 1.** There is a unique `τ > 0` with `τ ‖(A Aᵀ + ε τ I)⁻¹ (A x - b)‖ = 1`,
and it satisfies `τ ≤ σmax² / (‖A x - b‖ - ε)`. -/
theorem lemma1 {x : E} (hεmin : εmin A b < ε) (hx : ε < ‖A x - b‖) :
    ∃ τ, 0 < τ ∧
      τ * ‖shiftedInv A ε τ (A x - b)‖ = 1 ∧
      (∀ τ', 0 < τ' → τ' * ‖shiftedInv A ε τ' (A x - b)‖ = 1 → τ' = τ) ∧
      τ ≤ σmax A ^ 2 / (‖A x - b‖ - ε) := by
  have hε : 0 < ε := (εmin_nonneg A b).trans_lt hεmin
  -- existence and bound
  obtain ⟨τ, hτ, hbound, h1⟩ := lemma1_existence A b ε hεmin hx
  refine ⟨τ, hτ, (φ_eq_one_iff A ε _ hτ).mp h1, fun τ' hτ' h' => ?_, hbound⟩
  -- uniqueness
  exact lemma1_uniqueness A ε hε hx hτ' hτ ((φ_eq_one_iff A ε _ hτ').mpr h') h1

/-! ## Proposition 1 -/

/-- **Case 1** (feasible query). If `‖A x - b‖ ≤ ε`, the projection of `x` is `x`. -/
theorem case1_feasible {x : E} (hx : ‖A x - b‖ ≤ ε) : IsProj A b ε x x := by
  refine isProj_of_sq_le A b ε hx fun v _ => ?_
  simp

/-- When `ε = εmin`, the set `C` is affine: `C = {u | A u = A A† b}`. -/
theorem constraint_set_affine {Ap : F →ₗ[ℝ] E} (hAp : IsMoorePenrose A Ap)
    (hε : ε = εmin A b) (u : E) :
    ‖A u - b‖ ≤ ε ↔ A u = A (Ap b) := by
  -- `ε` is the residual at `A† b`
  have hε0 : ε = ‖A (Ap b) - b‖ := hε.trans (εmin_eq A b hAp)
  constructor
  · intro hu
    have hle : ‖A u - b‖ ^ 2 ≤ ‖A (Ap b) - b‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hε0 ▸ hu) 2
    have h0 : ‖A u - A (Ap b)‖ ^ 2 = 0 :=
      le_antisymm (by linarith [norm_sq_residual A b hAp u]) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0))
  · intro hu
    rw [hu, hε0]

/-- **Case 2** (affine boundary). If `‖A x - b‖ > ε = εmin`, the projection of `x` is
`x - A† (A x - b)`. -/
theorem case2_boundary {Ap : F →ₗ[ℝ] E} (hAp : IsMoorePenrose A Ap) {x : E}
    (hε : ε = εmin A b) : IsProj A b ε x (x - Ap (A x - b)) := by
  set u := x - Ap (A x - b) with hu
  -- `z` is in `C` exactly when `A z = A A† b` (`constraint_set_affine`), and `u` satisfies
  -- this, since `A A† A = A`
  have hAu : A u = A (Ap b) := by
    rw [hu, map_sub A x, map_sub Ap, map_sub A (Ap (A x)), hAp.AApA]; abel
  have huC : ‖A u - b‖ ≤ ε := (constraint_set_affine A b ε hAp hε u).mpr hAu
  refine isProj_of_sq_le A b ε huC fun v hv => ?_
  -- for `v` in `C`, the step `v - u` is in `ker A`
  have h0 : A (v - u) = 0 := by
    rw [map_sub, (constraint_set_affine A b ε hAp hε v).mp hv, hAu, sub_self]
  -- and `u - x = -A† (A x - b)` is in `range A†`, which is orthogonal to `ker A`
  have horth : ⟪u - x, v - u⟫ = 0 := by
    have hux : u - x = -(Ap (A x - b)) := by rw [hu]; abel
    have hsym : ⟪Ap (A (Ap (A x - b))), v - u⟫ = ⟪Ap (A x - b), Ap (A (v - u))⟫ :=
      hAp.symm_ApA (Ap (A x - b)) (v - u)
    rw [hAp.ApAAp, h0, map_zero, inner_zero_right] at hsym
    rw [hux, inner_neg_left, hsym, neg_zero]
  -- Pythagoras
  have hsplit : v - x = (v - u) + (u - x) := by abel
  rw [hsplit, norm_add_sq_real, real_inner_comm, horth]
  linarith

/-- **Case 3** (strict tube). If `‖A x - b‖ > ε > εmin` and `τ` solves the equation of
Lemma 1, the projection of `x` is `x - Aᵀ (A Aᵀ + ε τ I)⁻¹ (A x - b)`. -/
theorem case3_strictTube {x : E} {τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (h1 : τ * ‖shiftedInv A ε τ (A x - b)‖ = 1) :
    IsProj A b ε x (x - Aᵀ (shiftedInv A ε τ (A x - b))) := by
  -- set `y = -(A Aᵀ + ε τ I)⁻¹ (A x - b)`, so that `τ ‖y‖ = 1`
  set y := -(shiftedInv A ε τ (A x - b)) with hy
  have hτy : τ * ‖y‖ = 1 := by rw [hy, norm_neg]; exact h1
  -- let `u = x + Aᵀ y`
  have hxu : x - Aᵀ (shiftedInv A ε τ (A x - b)) = x + Aᵀ y := by
    rw [hy, map_neg, sub_eq_add_neg]
  rw [hxu]
  set u := x + Aᵀ y with hu
  -- rearranging the definition of `y` gives `(A Aᵀ + ε τ I) y = -(A x - b)`
  have hyeq : A (Aᵀ y) + (ε * τ) • y = -(A x - b) := by
    have h := congrArg Neg.neg (shifted_shiftedInv A ε (mul_pos hε hτ) (A x - b))
    rw [hy, map_neg, map_neg, smul_neg, ← neg_add]
    exact h
  -- hence `A u - b = -ε τ y`
  have hres : A u - b = -((ε * τ) • y) := by
    have h : A (Aᵀ y) = -(A x - b) - (ε * τ) • y := eq_sub_of_add_eq hyeq
    rw [hu, map_add, h]; abel
  -- taking norms, `‖A u - b‖ = ε`, so `u` is in `C`
  have hnorm : ‖A u - b‖ = ε := by
    rw [hres, norm_neg, norm_smul, Real.norm_of_nonneg (mul_nonneg hε.le hτ.le),
      mul_assoc, hτy, mul_one]
  refine isProj_of_sq_le A b ε hnorm.le fun v hv => ?_
  -- for each `v` in `C`, expand the square
  have hux : u - x = Aᵀ y := by rw [hu]; abel
  have hAvu : A (v - u) = (A v - b) - (A u - b) := by rw [map_sub]; abel
  have hty : ε * τ * ‖y‖ ^ 2 = ε * ‖y‖ := by
    calc ε * τ * ‖y‖ ^ 2 = ε * ‖y‖ * (τ * ‖y‖) := by ring
      _ = ε * ‖y‖ := by rw [hτy, mul_one]
  -- the Cauchy–Schwarz inequality
  have hcs : -(‖y‖ * ‖A v - b‖) ≤ ⟪y, A v - b⟫ :=
    (abs_le.mp (abs_real_inner_le_norm y (A v - b))).1
  calc ‖v - u‖ ^ 2 + ‖u - x‖ ^ 2
      -- since `v ∈ C`
      ≤ ‖v - u‖ ^ 2 + ‖u - x‖ ^ 2 + 2 * ‖y‖ * (ε - ‖A v - b‖) := by
        have := mul_nonneg (norm_nonneg y) (sub_nonneg.mpr hv)
        linarith
    -- Cauchy–Schwarz, `A u - b = -ε τ y`, and `τ ‖y‖ = 1`
    _ ≤ ‖v - u‖ ^ 2 + ‖u - x‖ ^ 2 + 2 * ⟪y, (A v - b) - (A u - b)⟫ := by
        rw [inner_sub_right, hres, inner_neg_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hty]
        linarith
    -- since `u - x = Aᵀ y`
    _ = ‖v - u‖ ^ 2 + ‖u - x‖ ^ 2 + 2 * ⟪u - x, v - u⟫ := by
        rw [hux, LinearMap.adjoint_inner_left, hAvu]
    _ = ‖v - x‖ ^ 2 := by
        have hsplit : v - x = (v - u) + (u - x) := by abel
        rw [hsplit, norm_add_sq_real, real_inner_comm (u - x)]; ring

/-- **Proposition 1** (linear residual tube projection). If `ε ≥ εmin`, then `A† b` is in
`C`, so `C` is nonempty. The other three parts are the cases: feasible, `ε = εmin`, and
`ε > εmin`. -/
theorem proposition1 {Ap : F →ₗ[ℝ] E} (hAp : IsMoorePenrose A Ap)
    (hge : εmin A b ≤ ε) (x : E) :
    ‖A (Ap b) - b‖ ≤ ε ∧
    (‖A x - b‖ ≤ ε → IsProj A b ε x x) ∧
    (ε = εmin A b →
      (∀ u, ‖A u - b‖ ≤ ε ↔ A u = A (Ap b)) ∧
      (ε < ‖A x - b‖ → IsProj A b ε x (x - Ap (A x - b)))) ∧
    (εmin A b < ε → ε < ‖A x - b‖ →
      ∃ τ, 0 < τ ∧
        τ * ‖shiftedInv A ε τ (A x - b)‖ = 1 ∧
        (∀ τ', 0 < τ' → τ' * ‖shiftedInv A ε τ' (A x - b)‖ = 1 → τ' = τ) ∧
        τ ≤ σmax A ^ 2 / (‖A x - b‖ - ε) ∧
        IsProj A b ε x (x - Aᵀ (shiftedInv A ε τ (A x - b)))) := by
  -- `C` is nonempty
  refine ⟨εmin_eq A b hAp ▸ hge, ?_, ?_, ?_⟩
  · -- Case 1
    exact case1_feasible A b ε
  · -- Case 2
    exact fun hε => ⟨constraint_set_affine A b ε hAp hε, fun _ => case2_boundary A b ε hAp hε⟩
  · -- Case 3, with `τ` from Lemma 1
    intro hεmin hx
    have hε : 0 < ε := (εmin_nonneg A b).trans_lt hεmin
    obtain ⟨τ, hτ, h1, huniq, hbound⟩ := lemma1 A b ε hεmin hx
    exact ⟨τ, hτ, h1, huniq, hbound, case3_strictTube A b ε hε hτ h1⟩

end ProjectionTolerance
