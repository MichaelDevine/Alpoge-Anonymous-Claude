module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace AuxNs3019

open IsDedekindDomain NumberField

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

private lemma aux_lem_1908 :
    0 ≤ aux_sym_7900 v (1728 : F) ∧ aux_sym_7900 v (1728 : F) ≤ 6 * aux_sym_7900 v (6 : F) := by
  have h_step_19903 := aux_le_lem_1106 v 27 (by norm_num)
  have h1728 := aux_le_lem_1106 v 1728 (by norm_num)
  have h : (1728 : F) * 27 = 6 ^ 6 := by norm_num
  have h' := congrArg (aux_sym_7900 v) h
  rw [aux_eq_lem_4329 v (by norm_num) (by norm_num), aux_eq_lem_16337] at h'
  push_cast at h_step_19903 h1728 h'
  constructor <;> omega

private lemma aux_lem_5303 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    ∃ n : ℕ, ∃ W', IsModelAtInternal v W W' ∧ ¬ DivAtInternal v W'.Δ (n + 1) := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have aux_sym_5293 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have h_step_13317 : aux_sym_7900 v π = 1 := by simp [aux_sym_7900, hπ]
  set N : ℕ := (aux_sym_7900 v W.a₁).natAbs + (aux_sym_7900 v W.a₂).natAbs + (aux_sym_7900 v W.a₃).natAbs +
    (aux_sym_7900 v W.a₄).natAbs + (aux_sym_7900 v W.a₆).natAbs with hN
  have hc : π ^ N ≠ 0 := pow_ne_zero _ aux_sym_5293
  have key : ∀ (k : ℕ) (y : F), 1 ≤ k → -(N : ℤ) ≤ aux_sym_7900 v y → DivAtInternal v ((π ^ N) ^ k * y) 0 := by
    intro k y hk hy
    by_cases hy0 : y = 0
    · simp [DivAtInternal, hy0]
    rw [aux_iff_lem_220 v (mul_ne_zero (pow_ne_zero _ hc) hy0), aux_eq_lem_4329 v (pow_ne_zero _ hc) hy0,
      aux_eq_lem_16337, aux_eq_lem_16337, h_step_13317]
    have : (N : ℤ) ≤ (k : ℤ) * ((N : ℤ) * 1) := by nlinarith
    push_cast
    omega
  let C : WeierstrassCurve.VariableChange F := ⟨(Units.mk0 _ hc)⁻¹, 0, 0, 0⟩
  have h_step_44638 : ((C.u⁻¹ : Fˣ) : F) = π ^ N := by simp [C]
  refine ⟨(aux_sym_7900 v (C • W).Δ).toNat, C • W, ⟨⟨C, rfl⟩, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := key 1 W.a₁ le_rfl (by omega)
      simpa [WeierstrassCurve.variableChange_a₁, h_step_44638, C] using this
    · have := key 2 W.a₂ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₂, h_step_44638, C] using this
    · have := key 3 W.a₃ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₃, h_step_44638, C] using this
    · have := key 4 W.a₄ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₄, h_step_44638, C] using this
    · have := key 6 W.a₆ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₆, h_step_44638, C] using this
  · have h_step_49070 : (C • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
    rw [aux_iff_lem_220 v h_step_49070]
    omega

private lemma le_of_weierstrass_lem_3 {W W' : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_step_48336 : W.c₆ ≠ 0) (hW' : IsModelAtInternal v W W') (aux_sym_2099 : ¬ DivAtInternal v W'.Δ (aux_sym_708 v W + 1)) :
    aux_sym_7900 v W.Δ = aux_sym_708 v W + 12 * weierstrassDef_69 v W ∧
      aux_sym_7900 v W'.c₄ = aux_sym_750 v W ∧ aux_sym_7900 v W'.c₆ = aux_sym_10348 v W ∧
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
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

end Local

theorem aux_lem_5268 : auxDef_4214 := by
  intro aux_sym_3318 F _ _ v W hΔ hc₄ h_step_48336
  obtain ⟨W₀, h_step_44149, aux_sym_2099⟩ : ∃ W', IsModelAtInternal v W W' ∧ ¬ DivAtInternal v W'.Δ (aux_sym_708 v W + 1) :=
    Nat.sInf_mem (aux_lem_5303 v W hΔ)
  obtain ⟨hshift, ha, hb, ha0, aux_sym_989⟩ := le_of_weierstrass_lem_3 v hΔ hc₄ h_step_48336 h_step_44149 aux_sym_2099
  have aux_sym_10106 : (6 : F) ≠ 0 := by norm_num
  have aux_sym_10425 : 0 ≤ aux_sym_7900 v (6 : F) := by
    exact_mod_cast aux_le_lem_1106 v 6 (by exact_mod_cast aux_sym_10106)
  obtain ⟨aux_sym_7933, aux_sym_6523⟩ := aux_lem_1908 v
  have aux_sym_9897 : ∀ t : ℕ, 4 * (t : ℤ) ≤ aux_sym_750 v W → 6 * (t : ℤ) ≤ aux_sym_10348 v W →
      (t : ℤ) ≤ aux_sym_7900 v (6 : F) := by
    intro t h₄ h₆
    have := aux_sym_3318 F v W W₀ hΔ h_step_44149 aux_sym_2099 t (aux_lem_31269 v _ fun _ => by push_cast; omega)
      (aux_lem_31269 v _ fun _ => by push_cast; omega)
    exact (aux_iff_lem_220 v aux_sym_10106 t).1 this
  have hf : (aux_sym_708 v W = 0 ∧ aux_sym_164 v W = 0) ∨ (aux_sym_164 v W = 1 ∧ aux_sym_750 v W = 0) ∨
      aux_sym_164 v W = 2 := by
    unfold aux_sym_164
    split_ifs with h0 h1
    · exact Or.inl ⟨h0, rfl⟩
    · obtain ⟨W₁, hW₁, hm₁, hc⟩ := h1
      obtain ⟨-, ha₁, -, h_step_23080, -⟩ := le_of_weierstrass_lem_3 v hΔ hc₄ h_step_48336 hW₁ hm₁
      have h_step_40991 : W₁.c₄ ≠ 0 := fun h => by simp [h, DivAtInternal] at hc
      rw [aux_iff_lem_220 v h_step_40991] at hc
      push_cast at hc
      exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    · exact Or.inr (Or.inr rfl)
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx : aux_sym_4971 W / 1728 = W.c₄ ^ 3 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [aux_sym_4971]
    ring
  have hx1 : aux_sym_4971 W / 1728 - 1 = W.c₆ ^ 2 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [aux_sym_4971]
    field_simp
    linear_combination -W.c_relation
  have h_step_16173 : aux_sym_4971 W / 1728 ≠ 0 := by
    rw [hx]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728)
  have h_step_22591 : aux_sym_4971 W / 1728 - 1 ≠ 0 := by
    rw [hx1]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_step_48336) (inv_ne_zero hΔ)) (inv_ne_zero h1728)
  have h_step_8300 : aux_sym_7900 v (aux_sym_4971 W / 1728) = 3 * aux_sym_7900 v W.c₄ - aux_sym_7900 v W.Δ - aux_sym_7900 v (1728 : F) := by
    rw [hx, aux_eq_lem_4329 v (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      aux_eq_lem_4329 v (pow_ne_zero _ hc₄) (inv_ne_zero hΔ), aux_eq_lem_16337, aux_eq_lem_12585, aux_eq_lem_12585]
    push_cast
    ring
  have h_step_6665 : aux_sym_7900 v (aux_sym_4971 W / 1728 - 1) =
      2 * aux_sym_7900 v W.c₆ - aux_sym_7900 v W.Δ - aux_sym_7900 v (1728 : F) := by
    rw [hx1, aux_eq_lem_4329 v (mul_ne_zero (pow_ne_zero _ h_step_48336) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      aux_eq_lem_4329 v (pow_ne_zero _ h_step_48336) (inv_ne_zero hΔ), aux_eq_lem_16337, aux_eq_lem_12585, aux_eq_lem_12585]
    push_cast
    ring
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le
    (show 0 ≤ min (aux_sym_750 v W / 4) (aux_sym_10348 v W / 6) by omega)
  have h_step_37723 := aux_sym_9897 t (by omega) (by omega)
  unfold aux_sym_3538
  simp only [aux_sym_750, aux_sym_10348] at ha0 aux_sym_989 ht hf ⊢
  split_ifs with h_step_28198
  · rw [ne_eq, ne_eq, aux_iff_lem_38 v h_step_16173, aux_iff_lem_38 v h_step_22591, h_step_8300,
      h_step_6665] at h_step_28198
    omega
  · rw [not_or, not_not, not_not, aux_iff_lem_38 v h_step_16173, aux_iff_lem_38 v h_step_22591, h_step_8300,
      h_step_6665] at h_step_28198
    omega

end AuxNs3019
