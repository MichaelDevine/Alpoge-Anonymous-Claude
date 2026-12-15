module
public import Proofs.AbelianHeights.CorollariesCardZmod

@[expose] public section

namespace Corollaries.AbelianHeightsNs170

open Polynomial IsDedekindDomain NumberField IsLocalRing
open WeierstrassCurve Rat.HeightOneSpectrum

local instance (v : HeightOneSpectrum (𝓞 ℚ)) : Fact (primesEquiv v : ℕ).Prime :=
  ⟨(primesEquiv v).2⟩

variable (v : HeightOneSpectrum (𝓞 ℚ))

private lemma abelian_heights_exists_lem_158 {x : v.adicCompletion ℚ} (hx : x ∈ v.adicCompletionIntegers ℚ)
    (h0 : x ≠ 0) :
    ∃ (ε : v.adicCompletion ℚ) (k : ℕ), ε ∈ v.adicCompletionIntegers ℚ ∧
      ε⁻¹ ∈ v.adicCompletionIntegers ℚ ∧ x = ε * ((primesEquiv v : ℕ) : v.adicCompletion ℚ) ^ k := by
  obtain ⟨e⟩ : Nonempty (v.adicCompletionIntegers ℚ ≃+* ℤ_[primesEquiv v]) :=
    ⟨(adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv⟩
  have hy : e ⟨x, hx⟩ ≠ 0 := by
    intro h
    exact h0 (congrArg Subtype.val (e.injective (h.trans (map_zero e).symm)))
  refine ⟨(e.symm (PadicInt.unitCoeff hy) : v.adicCompletion ℚ), (e ⟨x, hx⟩).valuation,
    (e.symm _).2, ?_, ?_⟩
  · have h1 : e.symm (PadicInt.unitCoeff hy : ℤ_[primesEquiv v]) *
        e.symm (((PadicInt.unitCoeff hy)⁻¹ : Units ℤ_[primesEquiv v]) : ℤ_[primesEquiv v]) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [inv_eq_of_mul_eq_one_right (congrArg Subtype.val h1)]
    exact (e.symm _).2
  · have h2 : (⟨x, hx⟩ : v.adicCompletionIntegers ℚ) = e.symm (PadicInt.unitCoeff hy) *
        ((primesEquiv v : ℕ) : v.adicCompletionIntegers ℚ) ^ (e ⟨x, hx⟩).valuation := by
      apply e.injective
      rw [map_mul, map_pow, map_natCast, RingEquiv.apply_symm_apply]
      exact PadicInt.unitCoeff_spec hy
    simpa using congrArg Subtype.val h2

private lemma abelian_heights_exists_lem_20 {y : v.adicCompletion ℚ} (hy : y ∈ v.adicCompletionIntegers ℚ)
    (n : ℕ) : ∃ (m : ℕ) (z : v.adicCompletion ℚ), z ∈ v.adicCompletionIntegers ℚ ∧
      y - m = ((primesEquiv v : ℕ) : v.adicCompletion ℚ) ^ n * z := by
  obtain ⟨e⟩ : Nonempty (v.adicCompletionIntegers ℚ ≃+* ℤ_[primesEquiv v]) :=
    ⟨(adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n (e ⟨y, hy⟩))
  refine ⟨PadicInt.appr (e ⟨y, hy⟩) n, e.symm c, (e.symm c).2, ?_⟩
  have h : (⟨y, hy⟩ : v.adicCompletionIntegers ℚ) - (PadicInt.appr (e ⟨y, hy⟩) n : ℕ) =
      ((primesEquiv v : ℕ) : v.adicCompletionIntegers ℚ) ^ n * e.symm c := by
    apply e.injective
    rw [map_sub, map_natCast, map_mul, map_pow, map_natCast, RingEquiv.apply_symm_apply]
    exact hc
  simpa using congrArg Subtype.val h

private lemma abelian_heights_dvd_lem_28 {z : ℤ} {M : ℕ} {w : v.adicCompletion ℚ}
    (hw : w ∈ v.adicCompletionIntegers ℚ)
    (h : (z : v.adicCompletion ℚ) = ((primesEquiv v : ℕ) : v.adicCompletion ℚ) ^ M * w) :
    ((primesEquiv v : ℕ) : ℤ) ^ M ∣ z := by
  obtain ⟨e⟩ : Nonempty (v.adicCompletionIntegers ℚ ≃+* ℤ_[primesEquiv v]) :=
    ⟨(adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv⟩
  have h' : (z : v.adicCompletionIntegers ℚ) =
      ((primesEquiv v : ℕ) : v.adicCompletionIntegers ℚ) ^ M * ⟨w, hw⟩ :=
    Subtype.ext (by simpa using h)
  have h'' := congrArg e h'
  rw [map_intCast, map_mul, map_pow, map_natCast] at h''
  exact (PadicInt.pow_p_dvd_int_iff M z).1 ⟨_, h''⟩

private lemma polynomial_rings_ne_zero_lem_6 : ((primesEquiv v : ℕ) : v.adicCompletion ℚ) ≠ 0 := by
  rw [← map_natCast (algebraMap ℚ (v.adicCompletion ℚ))]
  exact (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 (primesEquiv v).2.ne_zero)

private lemma witt_subspace_le_of_matrix_zmod_lem (x : v.adicCompletion ℚ) (n : ℕ) :
    ∃ (a : ℤ) (N : ℕ) (z : v.adicCompletion ℚ), z ∈ v.adicCompletionIntegers ℚ ∧
      algebraMap ℚ (v.adicCompletion ℚ) (a * (((primesEquiv v : ℕ) : ℚ)⁻¹) ^ N) - x =
        ((primesEquiv v : ℕ) : v.adicCompletion ℚ) ^ n * z := by
  have hp := polynomial_rings_ne_zero_lem_6 v
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ((primesEquiv v : ℕ) : v.adicCompletion ℚ) ^ N * x ∈
      v.adicCompletionIntegers ℚ := by
    rcases (v.adicCompletionIntegers ℚ).mem_or_inv_mem x with h | h
    · exact ⟨0, by simpa using h⟩
    · by_cases h0 : x = 0
      · exact ⟨0, by simp [h0]⟩
      obtain ⟨ε, k, -, hε', hk⟩ := abelian_heights_exists_lem_158 v h (inv_ne_zero h0)
      have hε0 : ε ≠ 0 := by
        rintro rfl
        exact inv_ne_zero h0 (by simpa using hk)
      refine ⟨k, ?_⟩
      rw [← inv_inv x, hk, mul_inv, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero k hp), mul_one]
      exact hε'
  obtain ⟨m, z, hz, h_norm_le_hyp_160⟩ := abelian_heights_exists_lem_20 v hN (N + n)
  refine ⟨m, N, -z, neg_mem hz, ?_⟩
  have hq : ((primesEquiv v : ℕ) : v.adicCompletion ℚ) ^ N *
      (((primesEquiv v : ℕ) : v.adicCompletion ℚ)⁻¹) ^ N = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hp, one_pow]
  simp only [map_mul, map_pow, map_inv₀, map_natCast, Int.cast_natCast]
  linear_combination (-(((primesEquiv v : ℕ) : v.adicCompletion ℚ)⁻¹) ^ N) * h_norm_le_hyp_160 +
    (x - ((primesEquiv v : ℕ) : v.adicCompletion ℚ) ^ n * z) * hq

private lemma abelian_heights_exists_lem_52 {p : ℕ} {q : ℚ}
    (hq : q ∈ Subring.closure {((p : ℚ))⁻¹}) : ∃ (M : ℕ) (z : ℤ), q * (p : ℚ) ^ M = z := by
  induction hq using Subring.closure_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx]
    by_cases hp : (p : ℚ) = 0
    · exact ⟨0, 0, by simp [hp]⟩
    · exact ⟨1, 1, by field_simp; simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨0, 1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨M, a, ha⟩ := hx
    obtain ⟨N, b, hb⟩ := hy
    refine ⟨M + N, a * (p : ℤ) ^ N + b * (p : ℤ) ^ M, ?_⟩
    push_cast
    rw [pow_add]
    linear_combination ((p : ℚ) ^ N) * ha + ((p : ℚ) ^ M) * hb
  | neg x _ hx =>
    obtain ⟨M, a, ha⟩ := hx
    exact ⟨M, -a, by push_cast; linear_combination -ha⟩
  | mul x y _ _ hx hy =>
    obtain ⟨M, a, ha⟩ := hx
    obtain ⟨N, b, hb⟩ := hy
    refine ⟨M + N, a * b, ?_⟩
    push_cast
    rw [pow_add]
    linear_combination (y * (p : ℚ) ^ N) * ha + (a : ℚ) * hb

private lemma abelian_heights_eq_lem_810 {q : ℚ} (hq : q ∈ Subring.closure {((primesEquiv v : ℕ) : ℚ)⁻¹})
    (hR : algebraMap ℚ (v.adicCompletion ℚ) q ∈ v.adicCompletionIntegers ℚ) : ∃ z : ℤ, q = z := by
  obtain ⟨M, z, hz⟩ := abelian_heights_exists_lem_52 hq
  have hp : ((primesEquiv v : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (primesEquiv v).2.ne_zero
  obtain ⟨c, rfl⟩ := abelian_heights_dvd_lem_28 v hR (z := z) (M := M) (by
    rw [← map_intCast (algebraMap ℚ (v.adicCompletion ℚ)), ← hz, map_mul, map_pow, map_natCast,
      mul_comm])
  refine ⟨c, mul_right_cancel₀ (pow_ne_zero M hp) ?_⟩
  push_cast at hz
  rw [hz]
  ring

private lemma abelian_heights_prop_lem_546 {W' : WeierstrassCurve ℚ}
    (hS : W'.a₁ ∈ Subring.closure {((primesEquiv v : ℕ) : ℚ)⁻¹} ∧
      W'.a₂ ∈ Subring.closure {((primesEquiv v : ℕ) : ℚ)⁻¹} ∧
      W'.a₃ ∈ Subring.closure {((primesEquiv v : ℕ) : ℚ)⁻¹} ∧
      W'.a₄ ∈ Subring.closure {((primesEquiv v : ℕ) : ℚ)⁻¹} ∧
      W'.a₆ ∈ Subring.closure {((primesEquiv v : ℕ) : ℚ)⁻¹})
    (W₂ : WeierstrassCurve (v.adicCompletionIntegers ℚ))
    (h : W'.baseChange (v.adicCompletion ℚ) = W₂.baseChange (v.adicCompletion ℚ)) :
    ∃ W'' : WeierstrassCurve ℤ, W''.baseChange ℚ = W' := by
  have key : ∀ q ∈ Subring.closure {((primesEquiv v : ℕ) : ℚ)⁻¹},
      ∀ w : v.adicCompletionIntegers ℚ, algebraMap ℚ (v.adicCompletion ℚ) q = w →
        ∃ z : ℤ, q = z := fun q hq w hw => abelian_heights_eq_lem_810 v hq (hw ▸ w.2)
  obtain ⟨z₁, h₁⟩ := key _ hS.1 W₂.a₁ (congrArg a₁ h)
  obtain ⟨z₂, h₂⟩ := key _ hS.2.1 W₂.a₂ (congrArg a₂ h)
  obtain ⟨z₃, h₃⟩ := key _ hS.2.2.1 W₂.a₃ (congrArg a₃ h)
  obtain ⟨h_le_hyp_1426, h₄⟩ := key _ hS.2.2.2.1 W₂.a₄ (congrArg a₄ h)
  obtain ⟨h_step_hyp_12990, h₆⟩ := key _ hS.2.2.2.2 W₂.a₆ (congrArg a₆ h)
  refine ⟨⟨z₁, z₂, z₃, h_le_hyp_1426, h_step_hyp_12990⟩, ?_⟩
  ext <;> simp [baseChange, h₁, h₂, h₃, h₄, h₆]

variable {v}

private lemma abelian_heights_mem_lem_50 {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W)
    (C : VariableChange (v.adicCompletion ℚ))
    (hC : IsIntegral (v.adicCompletionIntegers ℚ)
      (C • (W.baseChange ℚ).baseChange (v.adicCompletion ℚ))) :
    ((C.u⁻¹ : (v.adicCompletion ℚ)ˣ) : v.adicCompletion ℚ) ∈ v.adicCompletionIntegers ℚ := by
  by_contra hu
  have hp := polynomial_rings_ne_zero_lem_6 v
  have hpQ : ((primesEquiv v : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (primesEquiv v).2.ne_zero
  have hu' : (C.u : v.adicCompletion ℚ) ∈ v.adicCompletionIntegers ℚ := by
    rcases (v.adicCompletionIntegers ℚ).mem_or_inv_mem (C.u : v.adicCompletion ℚ) with h | h
    · exact h
    · exact absurd (by simpa [Units.val_inv_eq_inv_val] using h) hu
  obtain ⟨ε, k, hε, hε', h_step_hyp_13926⟩ := abelian_heights_exists_lem_158 v hu' C.u.ne_zero
  have hε0 : ε ≠ 0 := by
    rintro rfl
    exact C.u.ne_zero (by simp [h_step_hyp_13926])
  have h_step_hyp_15482 : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε0
  have hk : k ≠ 0 := by
    rintro rfl
    apply hu
    rw [Units.val_inv_eq_inv_val, h_step_hyp_13926, pow_zero, mul_one]
    exact hε'
  obtain ⟨W₁, hW₁⟩ := hC.integral
  obtain ⟨card_iff_lem_18, ArtinGaloisNs2082, wr, hwr, hr⟩ := witt_subspace_le_of_matrix_zmod_lem v C.r (2 * k)
  obtain ⟨IsSchemesCurvesNeZeroPred10, PolynomialRingsNs1864, ws, hws, hs⟩ := witt_subspace_le_of_matrix_zmod_lem v C.s k
  obtain ⟨hasDerivDef_8, PolynomialRingsNs1072, wt, hwt, ht⟩ := witt_subspace_le_of_matrix_zmod_lem v (C.t + wr * ε⁻¹ ^ 2 * C.s * C.u ^ 2) (3 * k)
  let h_eq_hyp_4886 : (v.adicCompletionIntegers ℚ)ˣ :=
    ⟨⟨ε⁻¹, hε'⟩, ⟨ε, hε⟩, Subtype.ext (inv_mul_cancel₀ hε0), Subtype.ext h_step_hyp_15482⟩
  let E : VariableChange (v.adicCompletionIntegers ℚ) :=
    ⟨h_eq_hyp_4886, ⟨wr * ε⁻¹ ^ 2, mul_mem hwr (pow_mem hε' 2)⟩, ⟨ws * ε⁻¹, mul_mem hws hε'⟩,
      ⟨wt * ε⁻¹ ^ 3, mul_mem hwt (pow_mem hε' 3)⟩⟩
  let C' : VariableChange ℚ :=
    ⟨Units.mk0 (((primesEquiv v : ℕ) : ℚ) ^ k) (pow_ne_zero k hpQ),
      card_iff_lem_18 * (((primesEquiv v : ℕ) : ℚ)⁻¹) ^ ArtinGaloisNs2082, IsSchemesCurvesNeZeroPred10 * (((primesEquiv v : ℕ) : ℚ)⁻¹) ^ PolynomialRingsNs1864,
      hasDerivDef_8 * (((primesEquiv v : ℕ) : ℚ)⁻¹) ^ PolynomialRingsNs1072⟩
  have hCE : C'.baseChange (v.adicCompletion ℚ) = E.baseChange (v.adicCompletion ℚ) * C := by
    refine VariableChange.ext (Units.ext ?_) ?_ ?_ ?_
    · show algebraMap ℚ (v.adicCompletion ℚ) (((primesEquiv v : ℕ) : ℚ) ^ k) = ε⁻¹ * (C.u : _)
      rw [map_pow, map_natCast, h_step_hyp_13926, ← mul_assoc, inv_mul_cancel₀ hε0, one_mul]
    · show algebraMap ℚ (v.adicCompletion ℚ) (card_iff_lem_18 * (((primesEquiv v : ℕ) : ℚ)⁻¹) ^ ArtinGaloisNs2082) =
        wr * ε⁻¹ ^ 2 * (C.u : v.adicCompletion ℚ) ^ 2 + C.r
      rw [h_step_hyp_13926]
      linear_combination hr + (-((primesEquiv v : ℕ) : v.adicCompletion ℚ) ^ (2 * k) * wr *
        (ε * ε⁻¹ + 1)) * h_step_hyp_15482
    · show algebraMap ℚ (v.adicCompletion ℚ) (IsSchemesCurvesNeZeroPred10 * (((primesEquiv v : ℕ) : ℚ)⁻¹) ^ PolynomialRingsNs1864) =
        (C.u : v.adicCompletion ℚ) * (ws * ε⁻¹) + C.s
      rw [h_step_hyp_13926]
      linear_combination hs + (-((primesEquiv v : ℕ) : v.adicCompletion ℚ) ^ k * ws) * h_step_hyp_15482
    · show algebraMap ℚ (v.adicCompletion ℚ) (hasDerivDef_8 * (((primesEquiv v : ℕ) : ℚ)⁻¹) ^ PolynomialRingsNs1072) =
        wt * ε⁻¹ ^ 3 * (C.u : v.adicCompletion ℚ) ^ 3 +
          wr * ε⁻¹ ^ 2 * C.s * (C.u : v.adicCompletion ℚ) ^ 2 + C.t
      rw [h_step_hyp_13926] at ht ⊢
      linear_combination ht + (-((primesEquiv v : ℕ) : v.adicCompletion ℚ) ^ (3 * k) * wt *
        (1 + ε * ε⁻¹ + (ε * ε⁻¹) ^ 2)) * h_step_hyp_15482
  have h_step_hyp_7706 : (C' • W.baseChange ℚ).baseChange (v.adicCompletion ℚ) =
      (E • W₁).baseChange (v.adicCompletion ℚ) :=
    calc (C' • W.baseChange ℚ).baseChange (v.adicCompletion ℚ)
        = C'.baseChange (v.adicCompletion ℚ) •
            (W.baseChange ℚ).baseChange (v.adicCompletion ℚ) :=
          (map_variableChange _ _ _).symm
      _ = E.baseChange (v.adicCompletion ℚ) • W₁.baseChange (v.adicCompletion ℚ) := by
          rw [hCE, mul_smul, hW₁]
      _ = (E • W₁).baseChange (v.adicCompletion ℚ) := map_variableChange _ _ _
  have hpS : ((primesEquiv v : ℕ) : ℚ)⁻¹ ∈ Subring.closure {((primesEquiv v : ℕ) : ℚ)⁻¹} :=
    Subring.subset_closure rfl
  have h_mem_hyp_2486 : ∀ (z : ℤ) (N : ℕ), (z : ℚ) * (((primesEquiv v : ℕ) : ℚ)⁻¹) ^ N ∈
      Subring.closure {((primesEquiv v : ℕ) : ℚ)⁻¹} :=
    fun z N => mul_mem (intCast_mem _ z) (pow_mem hpS N)
  have h_step_hyp_39884 : ((C'.u⁻¹ : ℚˣ) : ℚ) ∈ Subring.closure {((primesEquiv v : ℕ) : ℚ)⁻¹} := by
    show (((primesEquiv v : ℕ) : ℚ) ^ k)⁻¹ ∈ _
    rw [← inv_pow]
    exact pow_mem hpS k
  have h_step_hyp_60128 : ∀ z : ℤ, algebraMap ℤ ℚ z ∈ Subring.closure {((primesEquiv v : ℕ) : ℚ)⁻¹} :=
    fun z => by rw [eq_intCast]; exact intCast_mem _ z
  have h₁ := h_step_hyp_60128 W.a₁
  have h₂ := h_step_hyp_60128 W.a₂
  have h₃ := h_step_hyp_60128 W.a₃
  have h₄ := h_step_hyp_60128 W.a₄
  have h₆ := h_step_hyp_60128 W.a₆
  have hr' := h_mem_hyp_2486 card_iff_lem_18 ArtinGaloisNs2082
  have hs' := h_mem_hyp_2486 IsSchemesCurvesNeZeroPred10 PolynomialRingsNs1864
  have ht' := h_mem_hyp_2486 hasDerivDef_8 PolynomialRingsNs1072
  obtain ⟨W'', h_step_hyp_40918⟩ := abelian_heights_prop_lem_546 v (W' := C' • W.baseChange ℚ) (by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆] <;>
    repeat' first
      | exact h_step_hyp_39884 | exact h₁ | exact h₂ | exact h₃ | exact h₄ | exact h₆ | exact hr' | exact hs'
      | exact ht' | exact ofNat_mem _ _ | exact one_mem _
      | apply mul_mem | apply add_mem | apply sub_mem | apply pow_mem) (E • W₁)
    h_step_hyp_7706
  have hle := hW C' W'' h_step_hyp_40918
  have h_ne_zero_hyp_1198 : ((W''.Δ * ((primesEquiv v : ℕ) : ℤ) ^ (12 * k) : ℤ) : ℚ) = W.Δ := by
    have h := congrArg WeierstrassCurve.Δ h_step_hyp_40918
    have e1 : (W''.baseChange ℚ).Δ = algebraMap ℤ ℚ W''.Δ := map_Δ _ _
    have e2 : (W.baseChange ℚ).Δ = algebraMap ℤ ℚ W.Δ := map_Δ _ _
    have matrix_linear_eq_lem_9940 : ((C'.u⁻¹ : ℚˣ) : ℚ) = (((primesEquiv v : ℕ) : ℚ) ^ k)⁻¹ := rfl
    rw [variableChange_Δ, e1, e2, matrix_linear_eq_lem_9940, eq_intCast, eq_intCast] at h
    push_cast
    rw [h]
    field_simp
    ring
  have h_eq_hyp_662 : W''.Δ * ((primesEquiv v : ℕ) : ℤ) ^ (12 * k) = W.Δ := by exact_mod_cast h_ne_zero_hyp_1198
  have h0 : W''.Δ ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at h_eq_hyp_662
    exact hΔ h_eq_hyp_662.symm
  have hp2 : (2 : ℤ) ≤ ((primesEquiv v : ℕ) : ℤ) ^ (12 * k) := by
    have h2 : (2 : ℤ) ≤ ((primesEquiv v : ℕ) : ℤ) := by exact_mod_cast (primesEquiv v).2.two_le
    exact h2.trans (le_self_pow₀ (by omega) (by omega))
  have habs : |W.Δ| = |W''.Δ| * ((primesEquiv v : ℕ) : ℤ) ^ (12 * k) := by
    rw [← h_eq_hyp_662, abs_mul, abs_of_nonneg (a := ((primesEquiv v : ℕ) : ℤ) ^ (12 * k)) (by positivity)]
  have hpos : 0 < |W''.Δ| := abs_pos.2 h0
  nlinarith

theorem abelian_heights_prop_of_prime_spectrum_lem_54 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hW : IsGloballyMinimal W) (v : HeightOneSpectrum (𝓞 ℚ)) :
    WeierstrassCurve.IsMinimal (v.adicCompletionIntegers ℚ)
      ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)) := by
  have hint : IsIntegral (v.adicCompletionIntegers ℚ)
      ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)) := by
    refine ⟨⟨W.map (Int.castRingHom _), ?_⟩⟩
    ext <;> simp [baseChange]
  refine ⟨⟨by simpa using hint, fun C hC _ => ?_⟩⟩
  have hu := abelian_heights_mem_lem_50 hΔ hW C hC
  have : IsIntegral (v.adicCompletionIntegers ℚ)
      (C • (W.baseChange ℚ).baseChange (v.adicCompletion ℚ)) := hC
  rw [← Subtype.coe_le_coe]
  dsimp only
  rw [one_smul, valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral,
    variableChange_Δ, map_mul, map_pow]
  refine mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le ?_)
  have h : ((C.u⁻¹ : (v.adicCompletion ℚ)ˣ) : v.adicCompletion ℚ) =
      algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ) ⟨_, hu⟩ := rfl
  rw [h]
  exact HeightOneSpectrum.valuation_le_one _ _

end Corollaries.AbelianHeightsNs170
