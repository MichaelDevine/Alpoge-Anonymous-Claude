module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank2
import Proofs.NumberField.NumberFieldPlaceFinrankLe36
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module

section Local

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma exp_eq_lem_13 {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-aux_sym_7900 v x) := by
  rw [aux_sym_7900, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

private lemma aux_iff_lem_220 {x : F} (hx : x ≠ 0) (n : ℕ) : DivAtInternal v x n ↔ (n : ℤ) ≤ aux_sym_7900 v x := by
  rw [DivAtInternal, exp_eq_lem_13 v hx, WithZero.exp_le_exp, neg_le_neg_iff]

private lemma aux_eq_lem_4329 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_7900 v (x * y) = aux_sym_7900 v x + aux_sym_7900 v y := by
  simp only [aux_sym_7900, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma aux_eq_lem_16337 (x : F) (k : ℕ) : aux_sym_7900 v (x ^ k) = k * aux_sym_7900 v x := by
  simp only [aux_sym_7900, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma aux_eq_lem_12585 (x : F) : aux_sym_7900 v x⁻¹ = -aux_sym_7900 v x := by
  simp only [aux_sym_7900, map_inv₀, WithZero.log_inv]

private lemma aux_iff_lem_38 {x : F} (hx : x ≠ 0) :
    v.valuation F x = 1 ↔ aux_sym_7900 v x = 0 := by
  rw [exp_eq_lem_13 v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

private lemma aux_lem_31269 {x : F} (n : ℕ) (h : x ≠ 0 → (n : ℤ) ≤ aux_sym_7900 v x) : DivAtInternal v x n := by
  by_cases hx : x = 0
  · simp [DivAtInternal, hx]
  · exact (aux_iff_lem_220 v hx n).2 (h hx)

private lemma aux_le_lem_3418 {x : F} (hx : x ≠ 0) (h : DivAtInternal v x 0) : 0 ≤ aux_sym_7900 v x := by
  simpa using (aux_iff_lem_220 v hx 0).1 h

private lemma aux_le_lem_1106 (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ aux_sym_7900 v (k : F) := by
  refine aux_le_lem_3418 v hk ?_
  have h := v.valuation_le_one (K := F) (k : 𝓞 F)
  simpa [DivAtInternal] using h

private lemma aux_iff_lem_791 (x : F) : DivAtInternal v x 0 ↔ x ∈ (v.valuation F).integer := by
  simp [DivAtInternal, Valuation.mem_integer_iff]

private lemma of_weierstrass_lem_16 {W : WeierstrassCurve F} (h : AuxNs5239 v W) :
    DivAtInternal v W.c₄ 0 ∧ DivAtInternal v W.c₆ 0 ∧ DivAtInternal v W.Δ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  rw [aux_iff_lem_791] at h₁ h₂ h₃ h₄ h₆
  rw [aux_iff_lem_791, aux_iff_lem_791, aux_iff_lem_791]
  let W₀ : WeierstrassCurve (v.valuation F).integer := ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₆⟩⟩
  have hW : W₀.map (v.valuation F).integer.subtype = W := by
    ext <;> rfl
  rw [← hW, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, WeierstrassCurve.map_Δ]
  exact ⟨W₀.c₄.2, W₀.c₆.2, W₀.Δ.2⟩

private lemma aux_lem_1908 : 0 ≤ aux_sym_7900 v (1728 : F) ∧ aux_sym_7900 v (1728 : F) ≤ 6 * aux_sym_7900 v (6 : F) := by
  have h_step_19903 := aux_le_lem_1106 v 27 (by norm_num)
  have h1728 := aux_le_lem_1106 v 1728 (by norm_num)
  have h : (1728 : F) * 27 = 6 ^ 6 := by norm_num
  have h' := congrArg (aux_sym_7900 v) h
  rw [aux_eq_lem_4329 v (by norm_num) (by norm_num), aux_eq_lem_16337] at h'
  push_cast at h_step_19903 h1728 h'
  constructor <;> omega

private lemma aux_lem_5303 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    ∃ n : ℕ, ∃ W', IsModelAtInternal v W W' ∧ ¬ DivAtInternal v W'.Δ (n + 1) := by
  obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer F
  have h_step_47700 : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have h_step_44170 : aux_sym_7900 v ϖ = 1 := by simp [aux_sym_7900, hϖ]
  set N : ℕ := (aux_sym_7900 v W.a₁).natAbs + (aux_sym_7900 v W.a₂).natAbs + (aux_sym_7900 v W.a₃).natAbs +
    (aux_sym_7900 v W.a₄).natAbs + (aux_sym_7900 v W.a₆).natAbs
  have hc : ϖ ^ N ≠ 0 := pow_ne_zero _ h_step_47700
  have key : ∀ (k : ℕ) (y : F), 1 ≤ k → -(N : ℤ) ≤ aux_sym_7900 v y → DivAtInternal v ((ϖ ^ N) ^ k * y) 0 := by
    intro k y hk hy
    by_cases hy0 : y = 0
    · simp [DivAtInternal, hy0]
    rw [aux_iff_lem_220 v (mul_ne_zero (pow_ne_zero _ hc) hy0), aux_eq_lem_4329 v (pow_ne_zero _ hc) hy0,
      aux_eq_lem_16337, aux_eq_lem_16337, h_step_44170]
    have : (N : ℤ) ≤ (k : ℤ) * ((N : ℤ) * 1) := by nlinarith
    push_cast
    omega
  let C : WeierstrassCurve.VariableChange F := ⟨(Units.mk0 _ hc)⁻¹, 0, 0, 0⟩
  have h_step_44638 : ((C.u⁻¹ : Fˣ) : F) = ϖ ^ N := by simp [C]
  refine ⟨(aux_sym_7900 v (C • W).Δ).toNat, C • W, ⟨⟨C, rfl⟩, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [WeierstrassCurve.variableChange_a₁, h_step_44638, C] using key 1 W.a₁ le_rfl (by omega)
    · simpa [WeierstrassCurve.variableChange_a₂, h_step_44638, C] using key 2 W.a₂ (by norm_num) (by omega)
    · simpa [WeierstrassCurve.variableChange_a₃, h_step_44638, C] using key 3 W.a₃ (by norm_num) (by omega)
    · simpa [WeierstrassCurve.variableChange_a₄, h_step_44638, C] using key 4 W.a₄ (by norm_num) (by omega)
    · simpa [WeierstrassCurve.variableChange_a₆, h_step_44638, C] using key 6 W.a₆ (by norm_num) (by omega)
  · have h_step_49070 : (C • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
    rw [aux_iff_lem_220 v h_step_49070]
    omega

private lemma le_of_weierstrass_lem_3 {W W' : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_step_48336 : W.c₆ ≠ 0) (hW' : IsModelAtInternal v W W') (aux_sym_2099 : ¬ DivAtInternal v W'.Δ (aux_sym_708 v W + 1)) :
    0 ≤ aux_sym_750 v W ∧ 0 ≤ aux_sym_10348 v W := by
  obtain ⟨⟨C, rfl⟩, hint⟩ := hW'
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have h_step_49070 : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have h_step_3357 : (C • W).c₄ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₄]
    exact mul_ne_zero (pow_ne_zero _ hu) hc₄
  have h_step_29235 : (C • W).c₆ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₆]
    exact mul_ne_zero (pow_ne_zero _ hu) h_step_48336
  obtain ⟨i₄, i₆, h_step_12555⟩ := of_weierstrass_lem_16 v hint
  have h_step_37520 := aux_le_lem_3418 v h_step_3357 i₄
  have h_step_12182 := aux_le_lem_3418 v h_step_29235 i₆
  have h_step_30790 := aux_le_lem_3418 v h_step_49070 h_step_12555
  have hle : aux_sym_7900 v (C • W).Δ ≤ aux_sym_708 v W := by
    rw [aux_iff_lem_220 v h_step_49070] at aux_sym_2099
    push_cast at aux_sym_2099
    omega
  have aux_sym_1561 : (aux_sym_708 v W : ℤ) ≤ aux_sym_7900 v (C • W).Δ := by
    have hmem : (aux_sym_7900 v (C • W).Δ).toNat ∈
        {n : ℕ | ∃ W', IsModelAtInternal v W W' ∧ ¬ DivAtInternal v W'.Δ (n + 1)} := by
      refine ⟨C • W, ⟨⟨C, rfl⟩, hint⟩, ?_⟩
      rw [aux_iff_lem_220 v h_step_49070]
      omega
    have := Nat.sInf_le hmem
    rw [← aux_sym_708] at this
    omega
  have h_step_30130 := congrArg (aux_sym_7900 v) (WeierstrassCurve.variableChange_Δ W C)
  have e₄ := congrArg (aux_sym_7900 v) (WeierstrassCurve.variableChange_c₄ W C)
  have e₆ := congrArg (aux_sym_7900 v) (WeierstrassCurve.variableChange_c₆ W C)
  rw [aux_eq_lem_4329 v (pow_ne_zero _ hu) hΔ, aux_eq_lem_16337] at h_step_30130
  rw [aux_eq_lem_4329 v (pow_ne_zero _ hu) hc₄, aux_eq_lem_16337] at e₄
  rw [aux_eq_lem_4329 v (pow_ne_zero _ hu) h_step_48336, aux_eq_lem_16337] at e₆
  push_cast at h_step_30130 e₄ e₆
  have hs : weierstrassDef_69 v W = -aux_sym_7900 v ((C.u : F))⁻¹ := by
    unfold weierstrassDef_69
    omega
  simp only [aux_sym_750, aux_sym_10348, hs]
  exact ⟨by omega, by omega⟩

private lemma le_of_weierstrass_lem_21 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_step_48336 : W.c₆ ≠ 0) : 0 ≤ aux_sym_3538 v W := by
  obtain ⟨W₀, h_step_44149, aux_sym_2099⟩ : ∃ W', IsModelAtInternal v W W' ∧ ¬ DivAtInternal v W'.Δ (aux_sym_708 v W + 1) :=
    Nat.sInf_mem (aux_lem_5303 v W hΔ)
  obtain ⟨ha0, aux_sym_989⟩ := le_of_weierstrass_lem_3 v hΔ hc₄ h_step_48336 h_step_44149 aux_sym_2099
  obtain ⟨aux_sym_7933, -⟩ := aux_lem_1908 v
  unfold aux_sym_3538
  omega

private lemma eq_of_weierstrass_lem_72 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) :
    aux_sym_4971 W / 1728 = W.c₄ ^ 3 * W.Δ⁻¹ * (1728 : F)⁻¹ ∧
      aux_sym_4971 W / 1728 - 1 = W.c₆ ^ 2 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  refine ⟨by rw [aux_sym_4971]; ring, ?_⟩
  rw [aux_sym_4971]
  field_simp
  linear_combination -W.c_relation

private lemma ne_zero_of_weierstrass_lem_12 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_step_48336 : W.c₆ ≠ 0) : aux_sym_4971 W / 1728 ≠ 0 ∧ aux_sym_4971 W / 1728 - 1 ≠ 0 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  obtain ⟨hx, hx1⟩ := eq_of_weierstrass_lem_72 hΔ
  refine ⟨?_, ?_⟩
  · rw [hx]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728)
  · rw [hx1]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_step_48336) (inv_ne_zero hΔ)) (inv_ne_zero h1728)

private lemma eq_of_weierstrass_lem_4 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_step_48336 : W.c₆ ≠ 0) :
    aux_sym_7900 v (aux_sym_4971 W / 1728) = 3 * aux_sym_7900 v W.c₄ - aux_sym_7900 v W.Δ - aux_sym_7900 v (1728 : F) ∧
      aux_sym_7900 v (aux_sym_4971 W / 1728 - 1) = 2 * aux_sym_7900 v W.c₆ - aux_sym_7900 v W.Δ - aux_sym_7900 v (1728 : F) := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  obtain ⟨hx, hx1⟩ := eq_of_weierstrass_lem_72 hΔ
  refine ⟨?_, ?_⟩
  · rw [hx, aux_eq_lem_4329 v (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      aux_eq_lem_4329 v (pow_ne_zero _ hc₄) (inv_ne_zero hΔ), aux_eq_lem_16337, aux_eq_lem_12585, aux_eq_lem_12585]
    push_cast
    ring
  · rw [hx1, aux_eq_lem_4329 v (mul_ne_zero (pow_ne_zero _ h_step_48336) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      aux_eq_lem_4329 v (pow_ne_zero _ h_step_48336) (inv_ne_zero hΔ), aux_eq_lem_16337, aux_eq_lem_12585, aux_eq_lem_12585]
    push_cast
    ring

private lemma eq_zero_of_weierstrass_lem_17 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_step_48336 : W.c₆ ≠ 0)
    (aux_sym_6589 : ∀ x ∈ [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)], x ≠ 0 → aux_sym_7900 v x = 0) :
    aux_sym_708 v W = 0 ∧ aux_sym_164 v W = 0 ∧ aux_sym_750 v W = 0 ∧ aux_sym_10348 v W = 0 ∧
      aux_sym_3538 v W = 0 ∧ aux_sym_7900 v (6 : F) = 0 ∧ v.valuation F (aux_sym_4971 W / 1728) = 1 ∧
      v.valuation F (aux_sym_4971 W / 1728 - 1) = 1 := by
  have hint : ∀ x ∈ [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)], DivAtInternal v x 0 :=
    fun x hx => aux_lem_31269 v 0 fun h0 => by rw [aux_sym_6589 x hx h0]; simp
  have hW : IsModelAtInternal v W W :=
    ⟨⟨1, (one_smul _ _).symm⟩, hint _ (by simp), hint _ (by simp), hint _ (by simp),
      hint _ (by simp), hint _ (by simp)⟩
  have h_step_30790 := aux_sym_6589 _ (by simp) hΔ
  have h_step_37520 := aux_sym_6589 _ (by simp) hc₄
  have h_step_12182 := aux_sym_6589 _ (by simp) h_step_48336
  have aux_sym_10425 := aux_sym_6589 _ (by simp) (by norm_num : (6 : F) ≠ 0)
  have aux_sym_2099 : aux_sym_708 v W = 0 := by
    refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨W, hW, ?_⟩)
    rw [aux_iff_lem_220 v hΔ, h_step_30790]
    norm_num
  obtain ⟨aux_sym_7933, aux_sym_6523⟩ := aux_lem_1908 v
  have hs : weierstrassDef_69 v W = 0 := by simp [weierstrassDef_69, h_step_30790, aux_sym_2099]
  obtain ⟨hx0, h_step_40006⟩ := ne_zero_of_weierstrass_lem_12 hΔ hc₄ h_step_48336
  obtain ⟨h_step_8300, h_step_6665⟩ := eq_of_weierstrass_lem_4 v hΔ hc₄ h_step_48336
  refine ⟨aux_sym_2099, by simp [aux_sym_164, aux_sym_2099], by simp [aux_sym_750, h_step_37520, hs],
    by simp [aux_sym_10348, h_step_12182, hs], ?_, aux_sym_10425, ?_, ?_⟩
  · simp only [aux_sym_3538, aux_sym_750, aux_sym_10348, h_step_37520, h_step_12182, hs, aux_sym_2099]
    omega
  · rw [aux_iff_lem_38 v hx0, h_step_8300]
    omega
  · rw [aux_iff_lem_38 v h_step_40006, h_step_6665]
    omega

end Local

section Sums

variable {F : Type} [Field F] [NumberField F]

private lemma log_eq_lem {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

private lemma place_ideal_lem_9 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    log ‖FinitePlace.embedding v x‖ = -((aux_sym_7900 v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) := by
  have aux_sym_6589 : v.valuation F x ≠ 0 := (v.valuation F).ne_zero_iff.mpr hx
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ aux_sym_6589, NNReal.coe_zpow,
    Real.log_zpow, log_eq_lem aux_sym_6589, aux_sym_7900]
  push_cast
  ring

private lemma place_norm_lem {x : F} (hx : x ≠ 0) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v x‖).Finite ∧
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v x‖ =
        |(Algebra.norm ℚ x : ℝ)|⁻¹ := by
  have key : (fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v x‖) =
      (fun w : FinitePlace F => w x) ∘ FinitePlace.equivHeightOneSpectrum.symm := by
    funext v
    exact (FinitePlace.equivHeightOneSpectrum_symm_apply v x).symm
  refine ⟨?_, ?_⟩
  · rw [key, Function.mulSupport_comp_eq_preimage]
    exact (FinitePlace.hasFiniteMulSupport hx).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
  · have h := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w : FinitePlace F => w x)
    rw [FinitePlace.prod_eq_inv_abs_norm hx] at h
    push_cast at h
    rw [← h]
    exact congrArg (fun f => ∏ᶠ v, f v) key

private lemma ideal_norm_lem_2 {x : F} (hx : x ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
        (aux_sym_7900 v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)).Finite ∧
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_7900 v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
        log |(Algebra.norm ℚ x : ℝ)| := by
  obtain ⟨hfin, aux_sym_8200⟩ := place_norm_lem hx
  have h_step_55675 : (fun v : HeightOneSpectrum (𝓞 F) =>
      (aux_sym_7900 v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) =
      fun v => -log ‖FinitePlace.embedding v x‖ := by
    funext v
    rw [place_ideal_lem_9 v hx, neg_neg]
  rw [h_step_55675]
  refine ⟨hfin.subset fun v aux_sym_6589 => ?_, ?_⟩
  · intro h1
    apply aux_sym_6589
    simp [show ‖FinitePlace.embedding v x‖ = 1 from h1]
  · rw [finsum_neg_distrib,
      ← Real.log_finprod fun v => norm_pos_iff.mpr ((map_ne_zero _).mpr hx), aux_sym_8200, Real.log_inv,
      neg_neg]

private lemma finrank_ideal_lem_2 (n : ℕ) (hn : n ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
        (aux_sym_7900 v (n : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)).Finite ∧
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_7900 v (n : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
        finrank ℚ F * log n := by
  have hx : (n : F) ≠ 0 := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := ideal_norm_lem_2 hx
  refine ⟨h1, ?_⟩
  rw [h2]
  have hN : Algebra.norm ℚ (n : F) = (n : ℚ) ^ finrank ℚ F := by
    rw [← map_natCast (algebraMap ℚ F), Algebra.norm_algebraMap]
  rw [hN]
  push_cast
  rw [abs_pow, abs_of_nonneg (Nat.cast_nonneg _), Real.log_pow]

private lemma aux_ne_zero_lem_166 (x : F) :
    {v : HeightOneSpectrum (𝓞 F) | x ≠ 0 ∧ aux_sym_7900 v x ≠ 0}.Finite := by
  by_cases hx : x = 0
  · simp [hx]
  · refine (ideal_norm_lem_2 hx).1.subset fun v aux_sym_6589 => ?_
    simp only [Function.mem_support]
    exact mul_ne_zero (by exact_mod_cast aux_sym_6589.2)
      (Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)).ne'

private lemma ne_zero_of_list_lem_2 (l : List F) :
    {v : HeightOneSpectrum (𝓞 F) | ∃ x ∈ l, x ≠ 0 ∧ aux_sym_7900 v x ≠ 0}.Finite := by
  refine ((List.finite_toSet l).biUnion fun x _ => aux_ne_zero_lem_166 x).subset ?_
  rintro v ⟨x, hx, h⟩
  exact Set.mem_biUnion hx h

omit [NumberField F] in
private lemma sum_eq_of_finset_lem_74 {f : HeightOneSpectrum (𝓞 F) → ℝ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) (h : ∀ v ∉ S, f v = 0) :
    ∑ᶠ v, f v = ∑ v ∈ S, f v :=
  finsum_eq_sum_of_support_subset f fun v aux_sym_6589 => by
    by_contra hS
    exact aux_sym_6589 (h v hS)

open scoped Classical in
private lemma finrank_ideal_ne_lem (x : F) :
    finrankIdealLogDef_6 x * finrank ℚ F = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [finrankIdealLogDef_6, div_mul_cancel₀ _ hd]
  congr 1
  funext v
  exact finsum_eq_if

private lemma log_le_lem_343 : finrankIdealLogDef_6 (-1 : F) ≤ log 2 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hfin, hsum⟩ := finrank_ideal_lem_2 (F := F) 2 (by norm_num)
  simp only [Nat.cast_ofNat] at hfin hsum
  have h2 : (2 : F) ≠ 0 := by norm_num
  have aux_sym_2202 : ∀ v : HeightOneSpectrum (𝓞 F),
      (if v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F (-1 - 1 : F) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
        (aux_sym_7900 v (2 : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ∧
      ((if v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F (-1 - 1 : F) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≠ 0 →
        (aux_sym_7900 v (2 : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≠ 0) := by
    intro v
    have hL : 0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
      Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
    have aux_sym_6212 := aux_le_lem_1106 v 2 (by norm_num)
    simp only [Nat.cast_ofNat] at aux_sym_6212
    have hm : (-1 - 1 : F) = -2 := by norm_num
    have hiff : (v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F (-1 - 1 : F) ≠ 1) ↔
        aux_sym_7900 v (2 : F) ≠ 0 := by
      rw [hm, Valuation.map_neg, Valuation.map_neg, map_one]
      simp only [ne_eq, not_true_eq_false, false_or, aux_iff_lem_38 v h2]
    simp only [hiff]
    split_ifs with hc
    · have : (1 : ℝ) ≤ aux_sym_7900 v (2 : F) := by exact_mod_cast (by omega : (1 : ℤ) ≤ _)
      exact ⟨by nlinarith, fun _ => mul_ne_zero (by positivity) hL.ne'⟩
    · exact ⟨mul_nonneg (by exact_mod_cast aux_sym_6212) hL.le, fun h => absurd rfl h⟩
  have hle := finsum_le_finsum (hfin.subset fun v aux_sym_6589 => (aux_sym_2202 v).2 aux_sym_6589) hfin fun v => (aux_sym_2202 v).1
  rw [hsum, ← finrank_ideal_ne_lem] at hle
  rw [mul_comm (finrank ℚ F : ℝ)] at hle
  exact le_of_mul_le_mul_right hle hd

private lemma finrank_ideal_le_of_weierstrass_lem_6 (h_step_15425 : auxDef_13143) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0) (h_step_48336 : W.c₆ ≠ 0) :
    finrankIdealLogDef_6 (aux_sym_4971 W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (aux_sym_3538 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F ≤
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_750 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) /
          finrank ℚ F +
        (∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_10348 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) /
          finrank ℚ F +
        logTameCond_2 W + 4 * log 6 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set S := (ne_zero_of_list_lem_2
    [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)]).toFinset with hS
  have hout : ∀ v ∉ S, ∀ x ∈ [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)],
      x ≠ 0 → aux_sym_7900 v x = 0 := by
    intro v aux_sym_6589 x hx h0
    rw [hS, Set.Finite.mem_toFinset] at aux_sym_6589
    by_contra h
    exact aux_sym_6589 ⟨x, hx, h0, h⟩
  have z := fun v aux_sym_6589 => eq_zero_of_weierstrass_lem_17 v hΔ hc₄ h_step_48336 (hout v aux_sym_6589)
  have aux_sym_8197 : ((6 : ℕ) : F) = 6 := by norm_num
  have aux_sym_2697 := (finrank_ideal_lem_2 (F := F) 6 (by norm_num)).2
  rw [aux_sym_8197] at aux_sym_2697
  rw [sum_eq_of_finset_lem_74 S fun v aux_sym_6589 => by simp [(z v aux_sym_6589).2.2.2.2.2.1]] at aux_sym_2697
  have aux_sym_10903 := finrank_ideal_ne_lem (aux_sym_4971 W / 1728)
  rw [sum_eq_of_finset_lem_74 S fun v aux_sym_6589 => by simp [(z v aux_sym_6589).2.2.2.2.2.2]] at aux_sym_10903
  rw [sum_eq_of_finset_lem_74 S fun v aux_sym_6589 => by simp [(z v aux_sym_6589).2.2.2.2.1],
    sum_eq_of_finset_lem_74 S fun v aux_sym_6589 => by simp [(z v aux_sym_6589).2.2.1],
    sum_eq_of_finset_lem_74 S fun v aux_sym_6589 => by simp [(z v aux_sym_6589).2.2.2.1], logTameCond_2,
    sum_eq_of_finset_lem_74 S fun v aux_sym_6589 => by simp [(z v aux_sym_6589).2.1]]
  have aux_sym_2202 : ∀ v ∈ S,
      (if v.valuation F (aux_sym_4971 W / 1728) ≠ 1 ∨ v.valuation F (aux_sym_4971 W / 1728 - 1) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) +
        (aux_sym_3538 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤
      (aux_sym_750 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        (aux_sym_10348 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        (aux_sym_164 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        4 * ((aux_sym_7900 v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) := by
    intro v _
    have hL : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_natCast_nonneg _
    have h := h_step_15425 F v W hΔ hc₄ h_step_48336
    split_ifs at h ⊢ with hc
    · have h' : (aux_sym_3538 v W : ℝ) + 1 ≤
          aux_sym_750 v W + aux_sym_10348 v W + (aux_sym_164 v W : ℝ) + 4 * aux_sym_7900 v (6 : F) := by
        exact_mod_cast h
      nlinarith
    · have h' : (aux_sym_3538 v W : ℝ) + 0 ≤
          aux_sym_750 v W + aux_sym_10348 v W + (aux_sym_164 v W : ℝ) + 4 * aux_sym_7900 v (6 : F) := by
        exact_mod_cast h
      nlinarith
  have hsum := Finset.sum_le_sum aux_sym_2202
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← aux_sym_10903, aux_sym_2697] at hsum
  refine le_of_mul_le_mul_right ?_ hd
  simp only [add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

private lemma finrank_ideal_le_of_weierstrass_lem_4 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_step_48336 : W.c₆ ≠ 0) :
    0 ≤ (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (aux_sym_3538 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F :=
  div_nonneg (finsum_nonneg fun v => mul_nonneg (by exact_mod_cast le_of_weierstrass_lem_21 v hΔ hc₄ h_step_48336)
    (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)

end Sums

section AuxNs1028

variable {F : Type} [Field F] [NumberField F]

private lemma log_le_lem_554 : ht (1728 : F) ≤ log 1728 := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := aux_sym_5167.V.aux_sym_286.log_le_lem_500 F 1728 (by norm_num)
  push_cast at h
  rw [ht, div_le_iff₀ hd]
  linarith

private lemma log_le_of_weierstrass_lem (W : WeierstrassCurve F) :
    ht (aux_sym_4971 W) - log 1728 ≤ ht (aux_sym_4971 W / 1728) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hj : aux_sym_4971 W = aux_sym_4971 W / 1728 * 1728 := (div_mul_cancel₀ _ (by norm_num)).symm
  have h := Height.logHeight₁_mul_le (aux_sym_4971 W / 1728) (1728 : F)
  rw [← hj] at h
  have h1728 := log_le_lem_554 (F := F)
  simp only [ht] at h1728 ⊢
  rw [div_le_iff₀ hd] at h1728
  rw [sub_le_iff_le_add, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

end AuxNs1028

private lemma log_le_lem_769 : log 2 + 8 * log 6 ≤ 16 := by
  have h : log 2 + 8 * log 6 = log (2 * 6 ^ 8) := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [h, Real.log_le_iff_le_exp (by norm_num)]
  have he : (2.7 : ℝ) ≤ exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hp : (2.7 : ℝ) ^ 16 ≤ exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) he 16
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp ⊢
  linarith

theorem aux_lem_3099 : auxDef_11261 := by
  intro d ε C hε h_step_55810 h_step_31185 h_step_15425 h_step_18094 h_step_8908 F _ _ hd W hΔ
  have hT : 0 ≤ logTameCond_2 W :=
    div_nonneg (finsum_nonneg fun v => mul_nonneg (Nat.cast_nonneg _)
      (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have h_step_33788 := log_le_lem_769
  have aux_sym_7560 : 0 < log 2 := Real.log_pos one_lt_two
  have h_step_24669 : log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have h_step_52064 : 0 ≤ log 6 := Real.log_nonneg (by norm_num)
  have h_step_13643 : (0 : ℝ) ≤ 1 + ε := by linarith
  have h_step_2959 : (0 : ℝ) ≤ (1 - 5 * ε) / 6 := by linarith
  have hC : 0 ≤ (1 + ε) * (log 2 + log |(discr F : ℝ)| / d) + C := by
    have h := h_step_31185 F hd (-1) (by norm_num) (by norm_num)
    rw [show ht (-1 : F) = 0 by simp [ht, Height.logHeight₁_neg, Height.logHeight₁_one]] at h
    have hn := log_le_lem_343 (F := F)
    nlinarith [mul_le_mul_of_nonneg_left hn h_step_13643]
  by_cases aux_sym_2720 : W.c₄ = 0 ∨ W.c₆ = 0
  · have hS := h_step_8908 F W hΔ aux_sym_2720
    have hj : ht (aux_sym_4971 W) - log 1728 ≤ 0 := by
      rcases aux_sym_2720 with h4 | aux_sym_10106
      · have : aux_sym_4971 W = 0 := by simp [aux_sym_4971, h4]
        rw [this, ht, Height.logHeight₁_zero, zero_div]
        linarith [Real.log_nonneg   (by norm_num : (1 : ℝ) ≤ 1728)]
      · have : aux_sym_4971 W = 1728 := by
          rw [aux_sym_4971, div_eq_iff hΔ]
          linear_combination -W.c_relation + (W.c₆ + 0) * aux_sym_10106 + 0 * aux_sym_10106
        rw [this]
        linarith [log_le_lem_554 (F := F)]
    have hmax : max (logMinDisc_2 W) (ht (aux_sym_4971 W) - log 1728) ≤ 5 * logTameCond_2 W + 12 * log 6 :=
      max_le hS (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hmax h_step_2959
    nlinarith [mul_nonneg hε.le hT, mul_nonneg hε.le h_step_52064, mul_nonneg hε.le aux_sym_7560.le]
  · obtain ⟨hc₄, h_step_48336⟩ := not_or.mp aux_sym_2720
    obtain ⟨hx0, h_step_40006⟩ := ne_zero_of_weierstrass_lem_12 hΔ hc₄ h_step_48336
    have hA := h_step_31185 F hd (aux_sym_4971 W / 1728) hx0 (sub_ne_zero.mp h_step_40006)
    obtain ⟨aux_sym_1266, hZ2, h_step_52626⟩ := h_step_18094 F W hΔ hc₄ h_step_48336
    have hS := finrank_ideal_le_of_weierstrass_lem_6 h_step_15425 W hΔ hc₄ h_step_48336
    have hG := finrank_ideal_le_of_weierstrass_lem_4 W hΔ hc₄ h_step_48336
    have hj := log_le_of_weierstrass_lem W
    set G := (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (aux_sym_3538 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F
    set A := (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (aux_sym_750 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F
    set B := (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (aux_sym_10348 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F
    set H := ht (aux_sym_4971 W / 1728) + G
    have h1 : H ≤ (1 + ε) * (A + B + logTameCond_2 W + 4 * log 6 + log |(discr F : ℝ)| / d) + C := by
      nlinarith [mul_nonneg hε.le hG, mul_le_mul_of_nonneg_left hS h_step_13643]
    have hAB : A + B ≤ 5 * H / 6 + log 2 / 2 := by linarith
    have h2 : (1 - 5 * ε) / 6 * H ≤
        (1 + ε) * (logTameCond_2 W + log 2 / 2 + 4 * log 6 + log |(discr F : ℝ)| / d) + C := by
      nlinarith [mul_le_mul_of_nonneg_left hAB h_step_13643]
    have hmax : max (logMinDisc_2 W) (ht (aux_sym_4971 W) - log 1728) ≤ H := max_le aux_sym_1266 (by linarith)
    have hk : log 2 / 2 + 4 * log 6 ≤ 8 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hmax h_step_2959, mul_le_mul_of_nonneg_left hk h_step_13643]

end AuxNs3019
