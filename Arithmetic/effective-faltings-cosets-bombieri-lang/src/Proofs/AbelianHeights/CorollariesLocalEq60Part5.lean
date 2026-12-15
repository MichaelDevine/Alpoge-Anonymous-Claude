module
public import Proofs.AbelianHeights.CorollariesNumberFieldProd90
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace Corollaries

open IsDedekindDomain NumberField

section Local

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma val_eq_lem_60 {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-valPrimeSpectrumDef_6 v x) := by
  rw [valPrimeSpectrumDef_6, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

private lemma abelian_heights_iff_lem_12 {x : F} (hx : x ≠ 0) (n : ℕ) : DivAt v x n ↔ (n : ℤ) ≤ valPrimeSpectrumDef_6 v x := by
  rw [DivAt, val_eq_lem_60 v hx, WithZero.exp_le_exp, neg_le_neg_iff]

private lemma abelian_heights_eq_lem_828 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valPrimeSpectrumDef_6 v (x * y) = valPrimeSpectrumDef_6 v x + valPrimeSpectrumDef_6 v y := by
  simp only [valPrimeSpectrumDef_6, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma val_iff_lem_470 (x : F) (k : ℕ) : valPrimeSpectrumDef_6 v (x ^ k) = k * valPrimeSpectrumDef_6 v x := by
  simp only [valPrimeSpectrumDef_6, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma val_iff_lem_382 (x : F) : valPrimeSpectrumDef_6 v x⁻¹ = -valPrimeSpectrumDef_6 v x := by
  simp only [valPrimeSpectrumDef_6, map_inv₀, WithZero.log_inv]

private lemma val_iff_lem_6 {x : F} (hx : x ≠ 0) :
    v.valuation F x = 1 ↔ valPrimeSpectrumDef_6 v x = 0 := by
  rw [val_eq_lem_60 v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

private lemma abelian_heights_ne_zero_lem_358 {x : F} (n : ℕ) (h : x ≠ 0 → (n : ℤ) ≤ valPrimeSpectrumDef_6 v x) : DivAt v x n := by
  by_cases hx : x = 0
  · simp [DivAt, hx]
  · exact (abelian_heights_iff_lem_12 v hx n).2 (h hx)

private lemma abelian_heights_ne_zero_lem_106 {x : F} (hx : x ≠ 0) (h : DivAt v x 0) : 0 ≤ valPrimeSpectrumDef_6 v x := by
  simpa using (abelian_heights_iff_lem_12 v hx 0).1 h

private lemma abelian_heights_le_lem_142 (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ valPrimeSpectrumDef_6 v (k : F) := by
  refine abelian_heights_ne_zero_lem_106 v hk ?_
  have h := v.valuation_le_one (K := F) (k : 𝓞 F)
  simpa [DivAt] using h

private lemma val_iff_lem_200 (x : F) : DivAt v x 0 ↔ x ∈ (v.valuation F).integer := by
  simp [DivAt, Valuation.mem_integer_iff]

private lemma abelian_heights_prop_lem_190 {W : WeierstrassCurve F} (h : IntegralAt v W) :
    DivAt v W.c₄ 0 ∧ DivAt v W.c₆ 0 ∧ DivAt v W.Δ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  rw [val_iff_lem_200] at h₁ h₂ h₃ h₄ h₆
  rw [val_iff_lem_200, val_iff_lem_200, val_iff_lem_200]
  let W₀ : WeierstrassCurve (v.valuation F).integer := ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₆⟩⟩
  have hW : W₀.map (v.valuation F).integer.subtype = W := by
    ext <;> rfl
  rw [← hW, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, WeierstrassCurve.map_Δ]
  exact ⟨W₀.c₄.2, W₀.c₆.2, W₀.Δ.2⟩

private lemma abelian_heights_le_lem_66 :
    0 ≤ valPrimeSpectrumDef_6 v (1728 : F) ∧ valPrimeSpectrumDef_6 v (1728 : F) ≤ 6 * valPrimeSpectrumDef_6 v (6 : F) := by
  have h_eq_hyp_3496 := abelian_heights_le_lem_142 v 27 (by norm_num)
  have h1728 := abelian_heights_le_lem_142 v 1728 (by norm_num)
  have h : (1728 : F) * 27 = 6 ^ 6 := by norm_num
  have h' := congrArg (valPrimeSpectrumDef_6 v) h
  rw [abelian_heights_eq_lem_828 v (by norm_num) (by norm_num), val_iff_lem_470] at h'
  push_cast at h_eq_hyp_3496 h1728 h'
  constructor <;> omega

private lemma abelian_heights_exists_lem_34 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    ∃ n : ℕ, ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1) := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have h_step_hyp_15080 : valPrimeSpectrumDef_6 v π = 1 := by simp [valPrimeSpectrumDef_6, hπ]
  set N : ℕ := (valPrimeSpectrumDef_6 v W.a₁).natAbs + (valPrimeSpectrumDef_6 v W.a₂).natAbs + (valPrimeSpectrumDef_6 v W.a₃).natAbs +
    (valPrimeSpectrumDef_6 v W.a₄).natAbs + (valPrimeSpectrumDef_6 v W.a₆).natAbs with hN
  have hc : π ^ N ≠ 0 := pow_ne_zero _ nat_deg_lt_fld_2
  have key : ∀ (k : ℕ) (y : F), 1 ≤ k → -(N : ℤ) ≤ valPrimeSpectrumDef_6 v y → DivAt v ((π ^ N) ^ k * y) 0 := by
    intro k y hk hy
    by_cases hy0 : y = 0
    · simp [DivAt, hy0]
    rw [abelian_heights_iff_lem_12 v (mul_ne_zero (pow_ne_zero _ hc) hy0), abelian_heights_eq_lem_828 v (pow_ne_zero _ hc) hy0,
      val_iff_lem_470, val_iff_lem_470, h_step_hyp_15080]
    have : (N : ℤ) ≤ (k : ℤ) * ((N : ℤ) * 1) := by nlinarith
    push_cast
    omega
  let C : WeierstrassCurve.VariableChange F := ⟨(Units.mk0 _ hc)⁻¹, 0, 0, 0⟩
  have h_eq_hyp_7768 : ((C.u⁻¹ : Fˣ) : F) = π ^ N := by simp [C]
  refine ⟨(valPrimeSpectrumDef_6 v (C • W).Δ).toNat, C • W, ⟨⟨C, rfl⟩, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := key 1 W.a₁ le_rfl (by omega)
      simpa [WeierstrassCurve.variableChange_a₁, h_eq_hyp_7768, C] using this
    · have := key 2 W.a₂ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₂, h_eq_hyp_7768, C] using this
    · have := key 3 W.a₃ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₃, h_eq_hyp_7768, C] using this
    · have := key 4 W.a₄ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₄, h_eq_hyp_7768, C] using this
    · have := key 6 W.a₆ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₆, h_eq_hyp_7768, C] using this
  · have h_step_hyp_55418 : (C • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
    rw [abelian_heights_iff_lem_12 v h_step_hyp_55418]
    omega

private lemma abelian_heights_le_lem_256 {W W' : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_ne_zero_hyp_1800 : W.c₆ ≠ 0) (hW' : IsModelAt v W W') (artin_galois_exists_of_submodule_matrix_lem : ¬ DivAt v W'.Δ (minDiscOrd v W + 1)) :
    valPrimeSpectrumDef_6 v W.Δ = minDiscOrd v W + 12 * primeSpectrumPrimeSpectrumDef_12 v W ∧
      valPrimeSpectrumDef_6 v W'.c₄ = primeSpectrumPrimeSpectrumDef_2 v W ∧ valPrimeSpectrumDef_6 v W'.c₆ = primeSpectrumPrimeSpectrumDef_16 v W ∧
      0 ≤ primeSpectrumPrimeSpectrumDef_2 v W ∧ 0 ≤ primeSpectrumPrimeSpectrumDef_16 v W := by
  obtain ⟨⟨C, rfl⟩, hint⟩ := hW'
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have h_step_hyp_55418 : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have h_ne_zero_hyp_108 : (C • W).c₄ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₄]
    exact mul_ne_zero (pow_ne_zero _ hu) hc₄
  have h_ne_zero_hyp_1064 : (C • W).c₆ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₆]
    exact mul_ne_zero (pow_ne_zero _ hu) h_ne_zero_hyp_1800
  obtain ⟨i₄, i₆, h_step_hyp_14238⟩ := abelian_heights_prop_lem_190 v hint
  have h_eq_hyp_6526 := abelian_heights_ne_zero_lem_106 v h_ne_zero_hyp_108 i₄
  have h_eq_hyp_2130 := abelian_heights_ne_zero_lem_106 v h_ne_zero_hyp_1064 i₆
  have h_eq_hyp_5344 := abelian_heights_ne_zero_lem_106 v h_step_hyp_55418 h_step_hyp_14238
  have hle : valPrimeSpectrumDef_6 v (C • W).Δ ≤ minDiscOrd v W := by
    rw [abelian_heights_iff_lem_12 v h_step_hyp_55418] at artin_galois_exists_of_submodule_matrix_lem
    push_cast at artin_galois_exists_of_submodule_matrix_lem
    omega
  have IsSumExistsPred28 : (minDiscOrd v W : ℤ) ≤ valPrimeSpectrumDef_6 v (C • W).Δ := by
    have hmem : (valPrimeSpectrumDef_6 v (C • W).Δ).toNat ∈
        {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)} := by
      refine ⟨C • W, ⟨⟨C, rfl⟩, hint⟩, ?_⟩
      rw [abelian_heights_iff_lem_12 v h_step_hyp_55418]
      omega
    have := Nat.sInf_le hmem
    rw [← minDiscOrd] at this
    omega
  have h_eq_hyp_5196 := congrArg (valPrimeSpectrumDef_6 v) (WeierstrassCurve.variableChange_Δ W C)
  have e₄ := congrArg (valPrimeSpectrumDef_6 v) (WeierstrassCurve.variableChange_c₄ W C)
  have e₆ := congrArg (valPrimeSpectrumDef_6 v) (WeierstrassCurve.variableChange_c₆ W C)
  rw [abelian_heights_eq_lem_828 v (pow_ne_zero _ hu) hΔ, val_iff_lem_470] at h_eq_hyp_5196
  rw [abelian_heights_eq_lem_828 v (pow_ne_zero _ hu) hc₄, val_iff_lem_470] at e₄
  rw [abelian_heights_eq_lem_828 v (pow_ne_zero _ hu) h_ne_zero_hyp_1800, val_iff_lem_470] at e₆
  push_cast at h_eq_hyp_5196 e₄ e₆
  have hs : primeSpectrumPrimeSpectrumDef_12 v W = -valPrimeSpectrumDef_6 v ((C.u : F))⁻¹ := by
    unfold primeSpectrumPrimeSpectrumDef_12
    omega
  simp only [primeSpectrumPrimeSpectrumDef_2, primeSpectrumPrimeSpectrumDef_16, hs]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

end Local

theorem abelian_heights_exists_lem_32 : IsAbelianHeightsEqPred346 := by
  intro nat_deg_eq_of_mvpoly_poly_lem_12 F _ _ v W hΔ hc₄ h_ne_zero_hyp_1800
  obtain ⟨W₀, h_step_hyp_49882, artin_galois_exists_of_submodule_matrix_lem⟩ : ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (minDiscOrd v W + 1) :=
    Nat.sInf_mem (abelian_heights_exists_lem_34 v W hΔ)
  obtain ⟨hshift, ha, hb, ha0, polynomial_rings_eq_lem_496⟩ := abelian_heights_le_lem_256 v hΔ hc₄ h_ne_zero_hyp_1800 h_step_hyp_49882 artin_galois_exists_of_submodule_matrix_lem
  have core_arithmetic_eq_lem_23628 : (6 : F) ≠ 0 := by norm_num
  have core_arithmetic_le_lem_6436 : 0 ≤ valPrimeSpectrumDef_6 v (6 : F) := by
    exact_mod_cast abelian_heights_le_lem_142 v 6 (by exact_mod_cast core_arithmetic_eq_lem_23628)
  obtain ⟨convexMeasureDef_642, core_arithmetic_le_lem_4034⟩ := abelian_heights_le_lem_66 v
  have mvpoly_poly_supp_mem_lem_114 : ∀ t : ℕ, 4 * (t : ℤ) ≤ primeSpectrumPrimeSpectrumDef_2 v W → 6 * (t : ℤ) ≤ primeSpectrumPrimeSpectrumDef_16 v W →
      (t : ℤ) ≤ valPrimeSpectrumDef_6 v (6 : F) := by
    intro t h₄ h₆
    have := nat_deg_eq_of_mvpoly_poly_lem_12 F v W W₀ hΔ h_step_hyp_49882 artin_galois_exists_of_submodule_matrix_lem t (abelian_heights_ne_zero_lem_358 v _ fun _ => by push_cast; omega)
      (abelian_heights_ne_zero_lem_358 v _ fun _ => by push_cast; omega)
    exact (abelian_heights_iff_lem_12 v core_arithmetic_eq_lem_23628 t).1 this
  have hf : (minDiscOrd v W = 0 ∧ condExp v W = 0) ∨ (condExp v W = 1 ∧ primeSpectrumPrimeSpectrumDef_2 v W = 0) ∨
      condExp v W = 2 := by
    unfold condExp
    split_ifs with h0 h1
    · exact Or.inl ⟨h0, rfl⟩
    · obtain ⟨W₁, hW₁, hm₁, hc⟩ := h1
      obtain ⟨-, ha₁, -, h_ne_zero_hyp_816, -⟩ := abelian_heights_le_lem_256 v hΔ hc₄ h_ne_zero_hyp_1800 hW₁ hm₁
      have h_ne_zero_hyp_1490 : W₁.c₄ ≠ 0 := fun h => by simp [h, DivAt] at hc
      rw [abelian_heights_iff_lem_12 v h_ne_zero_hyp_1490] at hc
      push_cast at hc
      exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    · exact Or.inr (Or.inr rfl)
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx : jInv W / 1728 = W.c₄ ^ 3 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [jInv]
    ring
  have hx1 : jInv W / 1728 - 1 = W.c₆ ^ 2 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [jInv]
    field_simp
    linear_combination -W.c_relation
  have h_step_hyp_18298 : jInv W / 1728 ≠ 0 := by
    rw [hx]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728)
  have h_ne_zero_hyp_790 : jInv W / 1728 - 1 ≠ 0 := by
    rw [hx1]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_1800) (inv_ne_zero hΔ)) (inv_ne_zero h1728)
  have h_step_hyp_9448 : valPrimeSpectrumDef_6 v (jInv W / 1728) = 3 * valPrimeSpectrumDef_6 v W.c₄ - valPrimeSpectrumDef_6 v W.Δ - valPrimeSpectrumDef_6 v (1728 : F) := by
    rw [hx, abelian_heights_eq_lem_828 v (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      abelian_heights_eq_lem_828 v (pow_ne_zero _ hc₄) (inv_ne_zero hΔ), val_iff_lem_470, val_iff_lem_382, val_iff_lem_382]
    push_cast
    ring
  have h_step_hyp_7598 : valPrimeSpectrumDef_6 v (jInv W / 1728 - 1) =
      2 * valPrimeSpectrumDef_6 v W.c₆ - valPrimeSpectrumDef_6 v W.Δ - valPrimeSpectrumDef_6 v (1728 : F) := by
    rw [hx1, abelian_heights_eq_lem_828 v (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_1800) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      abelian_heights_eq_lem_828 v (pow_ne_zero _ h_ne_zero_hyp_1800) (inv_ne_zero hΔ), val_iff_lem_470, val_iff_lem_382, val_iff_lem_382]
    push_cast
    ring
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le
    (show 0 ≤ min (primeSpectrumPrimeSpectrumDef_2 v W / 4) (primeSpectrumPrimeSpectrumDef_16 v W / 6) by omega)
  have h_norm_le_hyp_118 := mvpoly_poly_supp_mem_lem_114 t (by omega) (by omega)
  unfold primeSpectrumDef_28
  simp only [primeSpectrumPrimeSpectrumDef_2, primeSpectrumPrimeSpectrumDef_16] at ha0 polynomial_rings_eq_lem_496 ht hf ⊢
  split_ifs with h_diff_on_diff_eventually_hyp
  · rw [ne_eq, ne_eq, val_iff_lem_6 v h_step_hyp_18298, val_iff_lem_6 v h_ne_zero_hyp_790, h_step_hyp_9448,
      h_step_hyp_7598] at h_diff_on_diff_eventually_hyp
    omega
  · rw [not_or, not_not, not_not, val_iff_lem_6 v h_step_hyp_18298, val_iff_lem_6 v h_ne_zero_hyp_790, h_step_hyp_9448,
      h_step_hyp_7598] at h_diff_on_diff_eventually_hyp
    omega

end Corollaries
