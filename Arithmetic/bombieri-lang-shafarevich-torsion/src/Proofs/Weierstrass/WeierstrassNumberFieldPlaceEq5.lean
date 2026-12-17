module

public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank2
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.NumberTheory.NumberField.ProductFormula

public section

namespace AuxNs3019

open IsDedekindDomain NumberField Real Module WeierstrassCurve

section Local

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma exp_eq_lem_109 {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-aux_sym_7900 v x) := by
  rw [aux_sym_7900, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

private lemma aux_iff_lem_1659 {x : F} (hx : x ≠ 0) (n : ℕ) :
    DivAtInternal v x n ↔ (n : ℤ) ≤ aux_sym_7900 v x := by
  rw [DivAtInternal, exp_eq_lem_109 v hx, WithZero.exp_le_exp, neg_le_neg_iff]

private lemma aux_eq_lem_13931 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_7900 v (x * y) = aux_sym_7900 v x + aux_sym_7900 v y := by
  simp only [aux_sym_7900, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma aux_eq_lem_11676 (x : F) (k : ℕ) : aux_sym_7900 v (x ^ k) = k * aux_sym_7900 v x := by
  simp only [aux_sym_7900, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma aux_eq_lem_13693 (x : F) (k : ℤ) : aux_sym_7900 v (x ^ k) = k * aux_sym_7900 v x := by
  simp only [aux_sym_7900, map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private lemma aux_eq_lem_13771 (x : F) : aux_sym_7900 v x⁻¹ = -aux_sym_7900 v x := by
  simp only [aux_sym_7900, map_inv₀, WithZero.log_inv]

private lemma aux_eq_lem_10642 (x : F) : aux_sym_7900 v (-x) = aux_sym_7900 v x := by
  simp only [aux_sym_7900, Valuation.map_neg]

private lemma aux_le_lem_1106 (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ aux_sym_7900 v (k : F) := by
  have h : v.valuation F (k : F) ≤ 1 := by
    simpa using v.valuation_le_one (K := F) (k : 𝓞 F)
  rw [exp_eq_lem_109 v hk, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  omega

private lemma aux_le_lem_6143 : 0 ≤ aux_sym_7900 v (6 : F) := by
  simpa using aux_le_lem_1106 v 6 (by norm_num)

private lemma aux_le_lem_9166 (k m : ℕ) (h : (k : F) * m = 6 ^ 12) :
    aux_sym_7900 v (k : F) ≤ 12 * aux_sym_7900 v (6 : F) := by
  have aux_sym_10106 : (6 : F) ^ 12 ≠ 0 := by norm_num
  rw [← h] at aux_sym_10106
  have hk : (k : F) ≠ 0 := left_ne_zero_of_mul aux_sym_10106
  have hm : (m : F) ≠ 0 := right_ne_zero_of_mul aux_sym_10106
  have e := congrArg (aux_sym_7900 v) h
  rw [aux_eq_lem_13931 v hk hm, aux_eq_lem_11676] at e
  have := aux_le_lem_1106 v m hm
  push_cast at e
  linarith

private lemma aux_iff_lem_265 (x : F) : DivAtInternal v x 0 ↔ x ∈ (v.valuation F).integer := by
  simp [DivAtInternal, Valuation.mem_integer_iff]

private lemma of_weierstrass_lem_7 {W : WeierstrassCurve F} (h : AuxNs5239 v W) :
    DivAtInternal v W.c₄ 0 ∧ DivAtInternal v W.Δ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  rw [aux_iff_lem_265] at h₁ h₂ h₃ h₄ h₆
  rw [aux_iff_lem_265, aux_iff_lem_265]
  let W₀ : WeierstrassCurve (v.valuation F).integer :=
    ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₆⟩⟩
  have hW : W₀.map (v.valuation F).integer.subtype = W := by
    ext <;> rfl
  rw [← hW, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  exact ⟨W₀.c₄.2, W₀.Δ.2⟩

private lemma le_of_weierstrass_lem_18 {W W' : WeierstrassCurve F} (hW' : IsModelAtInternal v W W')
    (h_step_49070 : W'.Δ ≠ 0) (h0 : 0 ≤ aux_sym_7900 v W'.Δ) : (aux_sym_708 v W : ℤ) ≤ aux_sym_7900 v W'.Δ := by
  have hmem : (aux_sym_7900 v W'.Δ).toNat ∈
      {n : ℕ | ∃ W'', IsModelAtInternal v W W'' ∧ ¬ DivAtInternal v W''.Δ (n + 1)} := by
    refine ⟨W', hW', ?_⟩
    rw [aux_iff_lem_1659 v h_step_49070]
    omega
  have := Nat.sInf_le hmem
  rw [← aux_sym_708] at this
  omega

end Local


private lemma of_weierstrass_lem_44 {K : Type*} [Field K] (W : WeierstrassCurve K) (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {c : K} (hc : c ≠ 0) :
    let C : VariableChange K := ⟨(Units.mk0 c hc)⁻¹, 0, 0, 0⟩
    (C • W).a₁ = 0 ∧ (C • W).a₂ = 0 ∧ (C • W).a₃ = 0 ∧ (C • W).a₄ = c ^ 4 * W.a₄ ∧
      (C • W).a₆ = c ^ 6 * W.a₆ ∧ (C • W).Δ = c ^ 12 * W.Δ := by
  intro C
  simp [C, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, variableChange_Δ, h₁, h₂, h₃]

section Model

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma ne_zero_of_weierstrass_lem_21 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : W.c₄ = 0 ∨ W.c₆ = 0) :
    ∃ W', IsModelAtInternal v W W' ∧ W'.Δ ≠ 0 ∧ 0 ≤ aux_sym_7900 v W'.Δ ∧
      aux_sym_7900 v W'.Δ ≤ 10 + 12 * aux_sym_7900 v (6 : F) := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let _ : Invertible (3 : F) := invertibleOfNonzero three_ne_zero
  obtain ⟨C₀, hC₀⟩ := W.exists_variableChange_isShortNF
  obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer F
  have h_step_47700 : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have h_step_44170 : aux_sym_7900 v ϖ = 1 := by simp [aux_sym_7900, hϖ]
  have h_step_22970 : ((C₀.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have h_step_46560 : (C₀ • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ h_step_22970) hΔ
  have e₄ : (C₀ • W).c₄ = -48 * (C₀ • W).a₄ := c₄_of_isShortNF (W := C₀ • W)
  have e₆ : (C₀ • W).c₆ = -864 * (C₀ • W).a₆ := c₆_of_isShortNF (W := C₀ • W)
  have h_step_30130 : (C₀ • W).Δ = -16 * (4 * (C₀ • W).a₄ ^ 3 + 27 * (C₀ • W).a₆ ^ 2) :=
    Δ_of_isShortNF (W := C₀ • W)
  have f₄ : (C₀ • W).c₄ = ((C₀.u⁻¹ : Fˣ) : F) ^ 4 * W.c₄ := variableChange_c₄ W C₀
  have f₆ : (C₀ • W).c₆ = ((C₀.u⁻¹ : Fˣ) : F) ^ 6 * W.c₆ := variableChange_c₆ W C₀
  obtain ⟨h₁, h₂, h₃⟩ := hC₀
  have hc : ∀ m : ℤ, (ϖ ^ m)⁻¹ ≠ 0 := fun m => inv_ne_zero (zpow_ne_zero m h_step_47700)
  have h_step_46450 : ∀ m : ℤ, aux_sym_7900 v (ϖ ^ m)⁻¹ = -m := by
    intro m
    rw [aux_eq_lem_13771, aux_eq_lem_13693, h_step_44170, mul_one]
  have h_step_6774 : ∀ m : ℤ, IsModelAtInternal v W
      ((⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W) ↔
      AuxNs5239 v ((⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W) := by
    intro m
    exact ⟨fun h => h.2, fun h => ⟨⟨_, (mul_smul _ _ _).symm⟩, h⟩⟩
  rcases hj with h4 | aux_sym_10106
  · have h_step_19746 : (C₀ • W).a₄ = 0 := by
      have : (-48 : F) * (C₀ • W).a₄ = 0 := by rw [← e₄, f₄, h4, mul_zero]
      simpa using this
    have h_step_40617 : (C₀ • W).a₆ ≠ 0 := by
      intro h
      apply h_step_46560
      rw [h_step_30130, h_step_19746, h]
      ring
    set m : ℤ := aux_sym_7900 v (C₀ • W).a₆ / 6
    obtain ⟨s₁, s₂, s₃, s₄, s₆, h_step_25446⟩ := of_weierstrass_lem_44 (C₀ • W) h₁ h₂ h₃ (hc m)
    set W' := (⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W
    have h_step_25839 : W'.a₆ ≠ 0 := by
      rw [s₆]
      exact mul_ne_zero (pow_ne_zero _ (hc m)) h_step_40617
    have aux_sym_10425 : aux_sym_7900 v W'.a₆ = -6 * m + aux_sym_7900 v (C₀ • W).a₆ := by
      rw [s₆, aux_eq_lem_13931 v (pow_ne_zero _ (hc m)) h_step_40617, aux_eq_lem_11676, h_step_46450]
      push_cast
      ring
    have h_step_38026 : W'.Δ = -(((432 : ℕ) : F) * W'.a₆ ^ 2) := by
      rw [h_step_25446, s₆, h_step_30130, h_step_19746]
      push_cast
      ring
    have h_step_49070 : W'.Δ ≠ 0 := by
      rw [h_step_38026]
      exact neg_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero _ h_step_25839))
    have h_step_30790 : aux_sym_7900 v W'.Δ = aux_sym_7900 v ((432 : ℕ) : F) + 2 * aux_sym_7900 v W'.a₆ := by
      rw [h_step_38026, aux_eq_lem_10642, aux_eq_lem_13931 v (by norm_num) (pow_ne_zero _ h_step_25839),
        aux_eq_lem_11676]
      push_cast
      ring
    have h_step_18978 := aux_le_lem_9166 v 432 5038848 (by norm_num)
    have h_step_7940 := aux_le_lem_1106 v 432 (by norm_num)
    refine ⟨W', (h_step_6774 m).2 ⟨?_, ?_, ?_, ?_, ?_⟩, h_step_49070, by omega, by omega⟩
    · rw [s₁]; simp [DivAtInternal]
    · rw [s₂]; simp [DivAtInternal]
    · rw [s₃]; simp [DivAtInternal]
    · rw [s₄, h_step_19746, mul_zero]; simp [DivAtInternal]
    · rw [aux_iff_lem_1659 v h_step_25839]
      omega
  · have h_step_40617 : (C₀ • W).a₆ = 0 := by
      have : (-864 : F) * (C₀ • W).a₆ = 0 := by rw [← e₆, f₆, aux_sym_10106, mul_zero]
      simpa using this
    have h_step_19746 : (C₀ • W).a₄ ≠ 0 := by
      intro h
      apply h_step_46560
      rw [h_step_30130, h_step_40617, h]
      ring
    set m : ℤ := aux_sym_7900 v (C₀ • W).a₄ / 4
    obtain ⟨s₁, s₂, s₃, s₄, s₆, h_step_25446⟩ := of_weierstrass_lem_44 (C₀ • W) h₁ h₂ h₃ (hc m)
    set W' := (⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W
    have h_step_6129 : W'.a₄ ≠ 0 := by
      rw [s₄]
      exact mul_ne_zero (pow_ne_zero _ (hc m)) h_step_19746
    have aux_sym_4882 : aux_sym_7900 v W'.a₄ = -4 * m + aux_sym_7900 v (C₀ • W).a₄ := by
      rw [s₄, aux_eq_lem_13931 v (pow_ne_zero _ (hc m)) h_step_19746, aux_eq_lem_11676, h_step_46450]
      push_cast
      ring
    have h_step_38026 : W'.Δ = -(((64 : ℕ) : F) * W'.a₄ ^ 3) := by
      rw [h_step_25446, s₄, h_step_30130, h_step_40617]
      push_cast
      ring
    have h_step_49070 : W'.Δ ≠ 0 := by
      rw [h_step_38026]
      exact neg_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero _ h_step_6129))
    have h_step_30790 : aux_sym_7900 v W'.Δ = aux_sym_7900 v ((64 : ℕ) : F) + 3 * aux_sym_7900 v W'.a₄ := by
      rw [h_step_38026, aux_eq_lem_10642, aux_eq_lem_13931 v (by norm_num) (pow_ne_zero _ h_step_6129),
        aux_eq_lem_11676]
      push_cast
      ring
    have h_step_3004 := aux_le_lem_9166 v 64 34012224 (by norm_num)
    have h_step_40005 := aux_le_lem_1106 v 64 (by norm_num)
    refine ⟨W', (h_step_6774 m).2 ⟨?_, ?_, ?_, ?_, ?_⟩, h_step_49070, by omega, by omega⟩
    · rw [s₁]; simp [DivAtInternal]
    · rw [s₂]; simp [DivAtInternal]
    · rw [s₃]; simp [DivAtInternal]
    · rw [aux_iff_lem_1659 v h_step_6129]
      omega
    · rw [s₆, h_step_40617, mul_zero]; simp [DivAtInternal]

end Model

section Conductor

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma eq_of_weierstrass_lem_94 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : W.c₄ = 0 ∨ W.c₆ = 0) (h0 : aux_sym_708 v W ≠ 0) : aux_sym_164 v W = 2 := by
  unfold aux_sym_164
  split_ifs with h1 h2
  · exact absurd h1 h0
  swap
  · rfl
  exfalso
  obtain ⟨W', ⟨⟨C, rfl⟩, hint⟩, -, hnc⟩ := h2
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  rcases hj with h4 | aux_sym_10106
  · apply hnc
    rw [variableChange_c₄, h4, mul_zero]
    simp [DivAtInternal]
  · have h_step_25839 : (C • W).c₆ = 0 := by rw [variableChange_c₆, aux_sym_10106, mul_zero]
    have h_step_49070 : (C • W).Δ ≠ 0 := by
      rw [variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero     _ hu) hΔ
    have h_step_3357 : (C • W).c₄ ≠ 0 := by
      intro h
      apply hnc
      rw [h]
      simp [DivAtInternal]
    obtain ⟨i₄, h_step_12555⟩ := of_weierstrass_lem_7      v hint
    rw [aux_iff_lem_1659 v h_step_3357] at            i₄ hnc
    rw [aux_iff_lem_1659 v h_step_49070] at            h_step_12555
    have rel : (1728 : F) * (C • W).Δ    = (C • W).c₄ ^ 3 := by
      rw [c_relation, h_step_25839]
      ring
    have e := congrArg (aux_sym_7900 v) rel
    rw [aux_eq_lem_13931 v (by norm_num)          h_step_49070, aux_eq_lem_11676] at e
    have h_step_18033 : 0 ≤ aux_sym_7900 v (1728 : F) := by
      simpa using aux_le_lem_1106                v 1728 (by norm_num)
    have hle := le_of_weierstrass_lem_18 v                ⟨⟨C, rfl⟩, hint⟩ h_step_49070 (by simpa using h_step_12555)
    push_cast at i₄ hnc h_step_12555 e
    omega

private lemma le_of_weierstrass_lem_26 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : W.c₄ = 0 ∨ W.c₆ = 0) :
    (aux_sym_708 v W : ℤ) ≤ 5 * aux_sym_164 v W + 12 * aux_sym_7900 v (6 : F) := by
  have aux_sym_10106 := aux_le_lem_6143 v
  by_cases h0 : aux_sym_708 v W = 0
  · rw [h0]
    push_cast
    omega
  · rw [eq_of_weierstrass_lem_94 v W hΔ hj h0]
    obtain ⟨W', hW', h_step_49070, hpos, hle⟩ := ne_zero_of_weierstrass_lem_21 v W hΔ hj
    have := le_of_weierstrass_lem_18 v hW' h_step_49070 hpos
    push_cast
    omega

end Conductor

section ProductFormula

variable {F : Type} [Field F] [NumberField F]

private lemma log_eq_lem_62 {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

private lemma place_ideal_lem_10 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    Real.log ‖FinitePlace.embedding v x‖ =
      -((aux_sym_7900 v x : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) := by
  have aux_sym_6589 : v.valuation F x ≠ 0 := (v.valuation F).ne_zero_iff.mpr hx
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ aux_sym_6589, NNReal.coe_zpow,
    Real.log_zpow, log_eq_lem_62 aux_sym_6589, aux_sym_7900]
  push_cast
  ring

private lemma finrank_ideal_lem :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_7900 v (6 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * Real.log 6 := by
  have aux_sym_10106 : (6 : F) ≠ 0 := by norm_num
  have h_step_55675 : (fun v : HeightOneSpectrum (𝓞 F) =>
      (aux_sym_7900 v (6 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) =
      fun v => -Real.log ‖FinitePlace.embedding v (6 : F)‖ := by
    funext v
    rw [place_ideal_lem_10 v aux_sym_10106, neg_neg]
  have aux_sym_8200 : ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v (6 : F)‖ =
      |(Algebra.norm ℚ (6 : F) : ℝ)|⁻¹ := by
    have h := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w : FinitePlace F => w (6 : F))
    rw [FinitePlace.prod_eq_inv_abs_norm aux_sym_10106] at h
    push_cast at h
    rw [← h]
    exact finprod_congr fun v => FinitePlace.equivHeightOneSpectrum_symm_apply v (6 : F)
  have hnorm : Algebra.norm ℚ (6 : F) = 6 ^ finrank ℚ F := by
    rw [show (6 : F) = algebraMap ℚ F 6 by simp, Algebra.norm_algebraMap]
  rw [h_step_55675, finsum_neg_distrib, ← Real.log_finprod fun v =>
    norm_pos_iff.mpr ((map_ne_zero _).mpr aux_sym_10106), aux_sym_8200, hnorm, Real.log_inv, neg_neg]
  push_cast
  rw [abs_of_pos (by positivity), Real.log_pow]

end ProductFormula

theorem aux_lem_31070 : weierstrassNumberFieldLogDef_5 := by
  intro F _ _ W hΔ hj
  classical
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun v => Real.log (Ideal.absNorm v.asIdeal)
  set n : HeightOneSpectrum (𝓞 F) → ℝ := fun v => (aux_sym_708 v W : ℝ) * L v with hn
  set f : HeightOneSpectrum (𝓞 F) → ℝ := fun v => (aux_sym_164 v W : ℝ) * L v with hf
  set o : HeightOneSpectrum (𝓞 F) → ℝ := fun v => (aux_sym_7900 v (6 : F) : ℝ) * L v with ho
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h_step_14704 : ∀ v, 0 ≤ L v := fun v => Real.log_natCast_nonneg _
  have aux_sym_706 : ∀ v, 0 ≤ f v := fun v => mul_nonneg (Nat.cast_nonneg _) (h_step_14704 v)
  have h_step_6475 : ∀ v, 0 ≤ o v := fun v =>
    mul_nonneg (Int.cast_nonneg (aux_le_lem_6143 v)) (h_step_14704 v)
  have aux_sym_2202 : ∀ v, n v ≤ 5 * f v + 12 * o v := by
    intro v
    have h := le_of_weierstrass_lem_26 v W hΔ hj
    have h' : (aux_sym_708 v W : ℝ) ≤ 5 * (aux_sym_164 v W : ℝ) + 12 * (aux_sym_7900 v (6 : F) : ℝ) := by
      exact_mod_cast h
    simp only [hn, hf, ho]
    nlinarith [h_step_14704 v]
  have hO : ∑ᶠ v, o v = finrank ℚ F * Real.log 6 := finrank_ideal_lem
  have h_step_7659 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have key : ∑ᶠ v, n v ≤ 5 * ∑ᶠ v, f v + 12 * (finrank ℚ F * Real.log 6) := by
    by_cases hfin : (Function.support n).Finite
    · have h_step_28340 : (Function.support o).Finite := by
        by_contra h
        rw [finsum_of_infinite_support h] at hO
        exact (mul_pos hd h_step_7659).ne' hO.symm
      have hsub : Function.support f ⊆ Function.support n := by
        intro v aux_sym_6589
        simp only [Function.mem_support, hf, hn, ne_eq, mul_eq_zero, not_or] at aux_sym_6589 ⊢
        refine ⟨fun h => aux_sym_6589.1 ?_, aux_sym_6589.2⟩
        have h0 : aux_sym_708 v W = 0 := by exact_mod_cast h
        simp [aux_sym_164, h0]
      set s := hfin.toFinset ∪ h_step_28340.toFinset
      have en : ∑ᶠ v, n v = ∑ v ∈ s, n v :=
        finsum_eq_sum_of_support_subset n (by simp [s])
      have aux_sym_2110 : ∑ᶠ v, f v = ∑ v ∈ s, f v :=
        finsum_eq_sum_of_support_subset f (fun v aux_sym_6589 => by simpa [s] using Or.inl (hsub aux_sym_6589))
      have aux_sym_5086 : ∑ᶠ v, o v = ∑ v ∈ s, o v :=
        finsum_eq_sum_of_support_subset o (by simp [s])
      rw [en, aux_sym_2110, ← hO, aux_sym_5086, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => aux_sym_2202 v
    · rw [finsum_of_infinite_support hfin]
      have := finsum_nonneg aux_sym_706
      positivity
  unfold logMinDisc_2 logTameCond_2
  rw [div_le_iff₀ hd]
  calc ∑ᶠ v, n v ≤ 5 * ∑ᶠ v, f v + 12 * (finrank ℚ F * Real.log 6) := key
    _ = (5 * ((∑ᶠ v, f v) / finrank ℚ F) + 12 * Real.log 6) * finrank ℚ F := by
      field_simp

end AuxNs3019
