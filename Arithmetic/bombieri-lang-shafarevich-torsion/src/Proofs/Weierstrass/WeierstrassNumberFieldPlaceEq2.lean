module
public import Proofs.Weierstrass.MeasureIntegrableIntegral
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

private lemma aux_lem_5303 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    ∃ n : ℕ, ∃ W', IsModelAtInternal v W W' ∧ ¬ DivAtInternal v W'.Δ (n + 1) := by
  obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer F
  have h_step_47700 : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have h_step_44170 : aux_sym_7900 v ϖ = 1 := by simp [aux_sym_7900, hϖ]
  set N : ℕ := (aux_sym_7900 v W.a₁).natAbs + (aux_sym_7900 v W.a₂).natAbs + (aux_sym_7900 v W.a₃).natAbs +
    (aux_sym_7900 v W.a₄).natAbs + (aux_sym_7900 v W.a₆).natAbs with hN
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
  have h1728 := aux_le_lem_1106 v 1728 (by norm_num)
  push_cast at h1728
  unfold aux_sym_3538
  omega

private lemma eq_zero_of_weierstrass_lem_4 {W : WeierstrassCurve F} (hint : AuxNs5239 v W)
    (hΔ : v.valuation F W.Δ = 1) (h₄ : v.valuation F W.c₄ = 1) (h₆ : v.valuation F W.c₆ = 1)
    (h1728 : v.valuation F (1728 : F) = 1) :
    aux_sym_164 v W = 0 ∧ aux_sym_750 v W = 0 ∧ aux_sym_10348 v W = 0 ∧ aux_sym_3538 v W = 0 := by
  have ho : ∀ y : F, v.valuation F y = 1 → aux_sym_7900 v y = 0 := fun y h => by simp [aux_sym_7900, h]
  have hn : aux_sym_708 v W = 0 := by
    unfold aux_sym_708
    refine Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ W).symm⟩, hint⟩, ?_⟩)
    rw [DivAtInternal, hΔ, ← WithZero.exp_zero, WithZero.exp_le_exp]
    norm_num
  have hs : weierstrassDef_69 v W = 0 := by simp [weierstrassDef_69, ho _ hΔ, hn]
  refine ⟨by simp [aux_sym_164, hn], ?_, ?_, ?_⟩
  · simp [aux_sym_750, hs, ho _ h₄]
  · simp [aux_sym_10348, hs, ho _ h₆]
  · simp [aux_sym_3538, aux_sym_750, aux_sym_10348, hs, ho _ h₄, ho _ h₆, ho _ h1728, hn]

end Local

variable {F : Type} [Field F] [NumberField F]

private lemma aux_ne_lem_232 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) y
  have aux_sym_989 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hy
  have hfin : ∀ c : 𝓞 F, c ≠ 0 → {v : HeightOneSpectrum (𝓞 F) | c ∈ v.asIdeal}.Finite :=
    fun c hc => (Ideal.finite_factors (I := Ideal.span {c}) (by simpa using hc)).subset
      fun v aux_sym_6589 => Ideal.dvd_span_singleton.2 aux_sym_6589
  have aux_sym_3753 : ∀ (v : HeightOneSpectrum (𝓞 F)) (c : 𝓞 F), c ∉ v.asIdeal →
      v.valuation F (algebraMap (𝓞 F) F c) = 1 := fun v c hc =>
    le_antisymm (v.valuation_le_one c) (not_lt.1 fun h => hc ((v.valuation_lt_one_iff_mem c).1 h))
  refine ((hfin a ha0).union (hfin b aux_sym_989)).subset fun v aux_sym_6589 => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at h
  exact aux_sym_6589 (by rw [map_div₀, aux_sym_3753 v a h.1, aux_sym_3753 v b h.2, div_one])

private lemma finrank_ideal_eq_of_finset_lem (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ v ∉ T, v.valuation F (6 : F) = 1) :
    ∑ v ∈ T, (aux_sym_7900 v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) = finrank ℚ F * log 6 := by
  have aux_sym_10106 : (6 : F) ≠ 0 := by norm_num
  have hpos : ∀ v : HeightOneSpectrum (𝓞 F), (0 : ℝ) < Ideal.absNorm v.asIdeal := fun v =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot))
  have hnorm : ∀ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v (6 : F)‖ =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-aux_sym_7900 v (6 : F)) := by
    intro v
    rw [FinitePlace.norm_embedding', exp_eq_lem_13 v aux_sym_10106,
      WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    have key : ∀ (k : ℤ) (h : WithZero.exp k ≠ 0), Multiplicative.toAdd (WithZero.unzero h) = k :=
      fun k h => rfl
    simp [key]
  have hp := FinitePlace.prod_eq_inv_abs_norm aux_sym_10106
  simp only [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm,
    FinitePlace.equivHeightOneSpectrum_symm_apply] at hp
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := T) fun v aux_sym_6589 => by
      by_contra h
      exact (Function.mem_mulSupport.1 aux_sym_6589) (by rw [hnorm]; simp [aux_sym_7900, hT v h])] at hp
  have hn : Algebra.norm ℚ (6 : F) = 6 ^ finrank ℚ F := by
    rw [show (6 : F) = algebraMap ℚ F 6 by simp, Algebra.norm_algebraMap]
  rw [hn] at hp
  have aux_sym_5417 := congrArg Real.log hp
  rw [Real.log_prod fun v _ => by rw [hnorm]; exact (zpow_pos (hpos v) _).ne'] at aux_sym_5417
  simp only [hnorm, Real.log_zpow] at aux_sym_5417
  push_cast at aux_sym_5417
  rw [abs_of_nonneg (by positivity), Real.log_inv, Real.log_pow] at aux_sym_5417
  have e : ∑ v ∈ T, (aux_sym_7900 v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      -∑ v ∈ T, (-(aux_sym_7900 v (6 : F) : ℝ)) * log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, aux_sym_5417]
  ring

private lemma finrank_ideal_le_of_weierstrass_lem_2 (hloc : auxDef_13143) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0)
    (hc₄ : W.c₄ ≠ 0) (h_step_48336 : W.c₆ ≠ 0) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_3538 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F + finrankIdealLogDef_6 (aux_sym_4971 W / 1728) ≤
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_750 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F +
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_10348 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F + logTameCond_2 W + 4 * log 6 := by
  classical
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx0 : aux_sym_4971 W / 1728 ≠ 0 :=
    div_ne_zero (div_ne_zero (pow_ne_zero _ hc₄) hΔ) h1728
  have hx1 : aux_sym_4971 W / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ) := by
    rw [aux_sym_4971]
    field_simp
    linear_combination (-1 : F) * W.c_relation
  have h_step_40006 : aux_sym_4971 W / 1728 - 1 ≠ 0 := by
    rw [hx1]
    exact div_ne_zero (pow_ne_zero _ h_step_48336) (mul_ne_zero h1728 hΔ)
  set x := aux_sym_4971 W / 1728 with hx
  let L : List F := [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.Δ, W.c₄, W.c₆, 6, 1728, x, x - 1]
  have hS : (⋃ y ∈ {y | y ∈ L},
      {v : HeightOneSpectrum (𝓞 F) | y ≠ 0 ∧ v.valuation F y ≠ 1}).Finite :=
    Set.Finite.biUnion (List.finite_toSet L) fun y _ => by
      by_cases hy : y = 0
      · simp [hy]
      · exact (aux_ne_lem_232 hy).subset fun v aux_sym_6589 => aux_sym_6589.2
  set T := hS.toFinset
  have good : ∀ v ∉ T, ∀ y ∈ L, y ≠ 0 → v.valuation F y = 1 := by
    intro v aux_sym_6589 y hy hy0
    by_contra h
    exact aux_sym_6589 (hS.mem_toFinset.2 (Set.mem_biUnion hy ⟨hy0, h⟩))
  have hint : ∀ v ∉ T, AuxNs5239 v W := by
    intro v aux_sym_6589
    have hd : ∀ y ∈ L, DivAtInternal v y 0 := by
      intro y hy
      by_cases hy0 : y = 0
      · simp [DivAtInternal, hy0]
      · simp [DivAtInternal, good v aux_sym_6589 y hy hy0]
    exact ⟨hd _ (by simp [L]), hd _ (by simp [L]), hd _ (by simp [L]), hd _ (by simp [L]),
      hd _ (by simp [L])⟩
  have aux_sym_6647 : ∀ v ∉ T, aux_sym_164 v W = 0 ∧ aux_sym_750 v W = 0 ∧ aux_sym_10348 v W = 0 ∧
      aux_sym_3538 v W = 0 := fun v aux_sym_6589 =>
    eq_zero_of_weierstrass_lem_4 v (hint v aux_sym_6589) (good v aux_sym_6589 _ (by simp [L]) hΔ) (good v aux_sym_6589 _ (by simp [L]) hc₄)
      (good v aux_sym_6589 _ (by simp [L]) h_step_48336) (good v aux_sym_6589 _ (by simp [L]) h1728)
  have h_step_39974 : ∀ v ∉ T, v.valuation F (6 : F) = 1 := fun v aux_sym_6589 =>
    good v aux_sym_6589 _ (by simp [L]) (by norm_num)
  have h_step_21078 : ∀ v ∉ T, ¬ (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) := fun v aux_sym_6589 => by
    rw [not_or, not_not, not_not]
    exact ⟨good v aux_sym_6589 _ (by simp [L]) hx0, good v aux_sym_6589 _ (by simp [L]) h_step_40006⟩
  have hsupp : ∀ φ : HeightOneSpectrum (𝓞 F) → ℝ, (∀ v ∉ T, φ v = 0) →
      ∑ᶠ v, φ v * log (Ideal.absNorm v.asIdeal) = ∑ v ∈ T, φ v * log (Ideal.absNorm v.asIdeal) := by
    intro φ hφ
    refine finsum_eq_sum_of_support_subset _ fun v aux_sym_6589 => ?_
    by_contra h
    exact (Function.mem_support.1 aux_sym_6589) (by simp [hφ v h])
  have h_step_37178 := hsupp (fun v => (aux_sym_3538 v W : ℝ)) fun v aux_sym_6589 => by simp [(aux_sym_6647 v aux_sym_6589).2.2.2]
  have eA := hsupp (fun v => (aux_sym_750 v W : ℝ)) fun v aux_sym_6589 => by simp [(aux_sym_6647 v aux_sym_6589).2.1]
  have eB := hsupp (fun v => (aux_sym_10348 v W : ℝ)) fun v aux_sym_6589 => by simp [(aux_sym_6647 v aux_sym_6589).2.2.1]
  have aux_sym_8653 := hsupp (fun v => (aux_sym_164 v W : ℝ)) fun v aux_sym_6589 => by simp [(aux_sym_6647 v aux_sym_6589).1]
  have aux_sym_2971 : finrankIdealLogDef_6 x = (∑ v ∈ T, if (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) then
      log (Ideal.absNorm v.asIdeal : ℝ) else 0) / finrank ℚ F := by
    rw [finrankIdealLogDef_6]
    congr 1
    rw [finsum_congr fun v => finsum_eq_if]
    refine finsum_eq_sum_of_support_subset _ fun v aux_sym_6589 => ?_
    by_contra h
    exact (Function.mem_support.1 aux_sym_6589) (ite_eq_right (h_step_21078 v h))
  rw [h_step_37178, eA, eB, aux_sym_2971, logTameCond_2, aux_sym_8653]
  have aux_sym_2202 : ∀ v ∈ T, (aux_sym_3538 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
      (if (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
      (aux_sym_750 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (aux_sym_10348 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (aux_sym_164 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        4 * ((aux_sym_7900 v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
    intro v _
    have h := hloc F v W hΔ hc₄ h_step_48336
    rw [← hx] at h
    have hw : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_natCast_nonneg _
    split_ifs at h ⊢
    · have h' : (aux_sym_3538 v W : ℝ) + 1 ≤
          (aux_sym_750 v W : ℝ) + aux_sym_10348 v W + aux_sym_164 v W + 4 * aux_sym_7900 v (6 : F) := by
        exact_mod_cast h
      nlinarith
    · have h' : (aux_sym_3538 v W : ℝ) + 0 ≤
          (aux_sym_750 v W : ℝ) + aux_sym_10348 v W + aux_sym_164 v W + 4 * aux_sym_7900 v (6 : F) := by
        exact_mod_cast h
      nlinarith
  have hsum := Finset.sum_le_sum aux_sym_2202
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [finrank_ideal_eq_of_finset_lem T h_step_39974] at hsum
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h4 : 4 * log 6 = 4 * ((finrank ℚ F : ℝ) * log 6) / finrank ℚ F := by
    field_simp
  rw [h4, ← add_div, ← add_div, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hd.le

theorem aux_lem_24396 : auxDef_9295 := by
  intro hloc h_step_19167 h_step_28688 hgcd F _ _ W ε B hΔ hε h_step_55810 hB habc
  have aux_sym_7560 : log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have he := Real.exp_one_gt_d9
  have h_step_33788 : log 6 < 2 := by
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [Real.exp_one_pow]; norm_num
    rw [Real.log_lt_iff_lt_exp (by norm_num), h2]
    nlinarith
  have h_step_22710 : log 1728 < 9 := by
    have h_step_256 : Real.exp 9 = Real.exp 1 ^ 9 := by rw [Real.exp_one_pow]; norm_num
    rw [Real.log_lt_iff_lt_exp (by norm_num), h_step_256]
    have h_step_19903 : (2.7 : ℝ) ^ 9 < Real.exp 1 ^ 9 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    norm_num at h_step_19903 ⊢
    linarith
  have h_step_42062 : 0 ≤ log 6 := Real.log_nonneg (by norm_num)
  have h_step_30835 : 0 ≤ log 1728 := Real.log_nonneg (by norm_num)
  have hf : 0 ≤ logTameCond_2 W := div_nonneg (finsum_nonneg fun v =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have h_step_36023 : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  by_cases hc : W.c₄ ≠ 0 ∧ W.c₆ ≠ 0
  · obtain ⟨hc₄, h_step_48336⟩ := hc
    have h_step_43670 := habc hc₄ h_step_48336
    obtain ⟨-, h3, h2⟩ := h_step_19167 F W hΔ hc₄ h_step_48336
    have hn := hgcd F W hΔ hc₄ h_step_48336
    have hl := finrank_ideal_le_of_weierstrass_lem_2 hloc hΔ hc₄ h_step_48336
    have hG : 0 ≤ (∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_3538 v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
      div_nonneg (finsum_nonneg fun v => mul_nonneg (by exact_mod_cast le_of_weierstrass_lem_21 v hΔ hc₄ h_step_48336)
        (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
    generalize (∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_3538 v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F = G at hl hG h3 h2 hn
    generalize (∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_750 v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F = A at hl h3
    generalize (∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_10348 v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F = aux_sym_9057 at hl h2
    generalize finrankIdealLogDef_6 (aux_sym_4971 W / 1728) = N at hl h_step_43670
    generalize ht (aux_sym_4971 W / 1728) = h at h_step_43670 h3 h2 hn
    generalize logTameCond_2 W = f at hl hf ⊢
    generalize naiveCurveHeightInternal W = n at hn ⊢
    have e1 : N ≤ (h + G) / 3 + (h + G + log 2) / 2 + f + 4 * log 6 - G := by linarith
    have e2 := mul_le_mul_of_nonneg_left e1 (by linarith : (0 : ℝ) ≤ 1 + ε)
    have aux_sym_7858 : 0 ≤ ε * G := mul_nonneg hε.le hG
    have aux_sym_755 := mul_le_mul_of_nonneg_left hn h_step_36023
    nlinarith
  · have hc' : W.c₄ = 0 ∨ W.c₆ = 0 := by tauto
    have hs := h_step_28688 F W hΔ hc'
    have h_step_12338 : ∀ σ : F →+* ℂ, log (max 1 ‖σ (aux_sym_4971 W)‖) ≤ log 1728 := by
      intro σ
      rcases hc' with h | h
      · simp [aux_sym_4971, h, h_step_30835]
      · have hj : aux_sym_4971 W = 1728 := by
          rw [aux_sym_4971, div_eq_iff hΔ]
          linear_combination (-1 : F) * W.c_relation + W.c₆ * h
        rw [hj, map_ofNat]
        norm_num
    have h_step_4221 : (∑ σ : F →+* ℂ, log (max 1 ‖σ (aux_sym_4971 W)‖)) / finrank ℚ F ≤ log 1728 := by
      have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
      rw [div_le_iff₀ hd]
      calc ∑ σ : F →+* ℂ, log (max 1 ‖σ (aux_sym_4971 W)‖) ≤ ∑ _σ : F →+* ℂ, log 1728 :=
            Finset.sum_le_sum fun σ _ => h_step_12338 σ
        _ = log 1728 * finrank ℚ F := by
            rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
            ring
    have h_step_48919 : naiveCurveHeightInternal W ≤ 5 * logTameCond_2 W + 12 * log 6 + log 1728 := by
      rw [naiveCurveHeightInternal]
      linarith
    generalize logTameCond_2 W = f at hf h_step_48919 ⊢
    generalize naiveCurveHeightInternal W = n at h_step_48919 ⊢
    have aux_sym_755 := mul_le_mul_of_nonneg_left h_step_48919 h_step_36023
    have aux_sym_6595 : 0 ≤ ε * (5 * f + 12 * log 6 + log 1728) := mul_nonneg hε.le (by linarith)
    have aux_sym_8197 : 0 ≤ ε * (f + 9 - log 2) := mul_nonneg hε.le (by linarith)
    nlinarith

end AuxNs3019
