module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.NumberField.ProductFormula

@[expose] public section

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

private lemma aux_iff_lem_38 {x : F} (hx : x ≠ 0) :
    v.valuation F x = 1 ↔ aux_sym_7900 v x = 0 := by
  rw [exp_eq_lem_13 v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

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

variable {F : Type} [Field F] [NumberField F]

private lemma aux_ne_lem_232 (y : F) (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) y).union
    (HeightOneSpectrum.Support.finite (𝓞 F) y⁻¹)).subset fun v aux_sym_6589 => ?_
  rcases lt_or_gt_of_ne aux_sym_6589 with h | h
  · right
    change 1 < v.valuation F y⁻¹
    rw [map_inv₀]
    exact (one_lt_inv₀ ((Valuation.pos_iff _).2 hy)).2 h
  · exact Or.inl h

private lemma finset_eq_zero_of_weierstrass_lem (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (h4 : W.c₄ ≠ 0)
    (aux_sym_10106 : W.c₆ ≠ 0) : ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ v ∉ S,
      aux_sym_708 v W = 0 ∧ aux_sym_164 v W = 0 ∧ aux_sym_750 v W = 0 ∧ aux_sym_10348 v W = 0 ∧
      aux_sym_3538 v W = 0 ∧ aux_sym_7900 v (6 : F) = 0 ∧
      v.valuation F (aux_sym_4971 W / 1728) = 1 ∧ v.valuation F (aux_sym_4971 W / 1728 - 1) = 1 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx : aux_sym_4971 W / 1728 ≠ 0 := div_ne_zero (div_ne_zero (pow_ne_zero _ h4) hΔ) h1728
  have hx1 : aux_sym_4971 W / 1728 - 1 ≠ 0 := by
    have e : aux_sym_4971 W / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ) := by
      rw [aux_sym_4971, div_div, div_sub_one (mul_ne_zero hΔ h1728), mul_comm W.Δ]
      congr 1
      linear_combination -W.c_relation
    rw [e]
    exact div_ne_zero (pow_ne_zero _ aux_sym_10106) (mul_ne_zero h1728 hΔ)
  set L : List F := [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.Δ, W.c₄, W.c₆, 1728, 6, aux_sym_4971 W / 1728,
    aux_sym_4971 W / 1728 - 1] with hL
  have hfin : (⋃ y ∈ {y | y ∈ L}, {v : HeightOneSpectrum (𝓞 F) |
      y ≠ 0 ∧ v.valuation F y ≠ 1}).Finite := by
    refine (L.finite_toSet).biUnion fun y _ => ?_
    by_cases hy : y = 0
    · simp [hy]
    · exact (aux_ne_lem_232 y hy).subset fun v aux_sym_6589 => aux_sym_6589.2
  refine ⟨hfin.toFinset, fun v aux_sym_6589 => ?_⟩
  have hu : ∀ y ∈ L, y ≠ 0 → v.valuation F y = 1 := by
    intro y hy hy0
    by_contra aux_sym_8036
    exact aux_sym_6589 (hfin.mem_toFinset.2 (Set.mem_biUnion hy ⟨hy0, aux_sym_8036⟩))
  have hint : ∀ y ∈ L, DivAtInternal v y 0 := by
    intro y hy
    by_cases hy0 : y = 0
    · simp [DivAtInternal, hy0]
    · simp [DivAtInternal, hu y hy hy0]
  have o : ∀ y ∈ L, y ≠ 0 → aux_sym_7900 v y = 0 := fun y hy hy0 =>
    (aux_iff_lem_38 v hy0).1 (hu y hy hy0)
  have h_step_30790 := o W.Δ (by simp [hL]) hΔ
  have aux_sym_4882 := o W.c₄ (by simp [hL]) h4
  have aux_sym_10425 := o W.c₆ (by simp [hL]) aux_sym_10106
  have h_step_18033 := o 1728 (by simp [hL]) h1728
  have h_step_8047 := o 6 (by simp [hL]) (by norm_num)
  have aux_sym_2099 : aux_sym_708 v W = 0 := by
    refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
    refine ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hint _ (by simp [hL]), hint _ (by simp [hL]),
      hint _ (by simp [hL]), hint _ (by simp [hL]), hint _ (by simp [hL])⟩, ?_⟩
    rw [aux_iff_lem_220 v hΔ, h_step_30790]
    norm_num
  have hs : weierstrassDef_69 v W = 0 := by simp [weierstrassDef_69, h_step_30790, aux_sym_2099]
  refine ⟨aux_sym_2099, by simp [aux_sym_164, aux_sym_2099], by simp [aux_sym_750, aux_sym_4882, hs],
    by simp [aux_sym_10348, aux_sym_10425, hs], by simp [aux_sym_3538, aux_sym_750, aux_sym_10348, aux_sym_4882, aux_sym_10425, hs, aux_sym_2099, h_step_18033],
    h_step_8047, hu _ (by simp [hL]) hx, hu _ (by simp [hL]) hx1⟩

private lemma log_eq_lem {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

private lemma place_ideal_lem_9 (v : HeightOneSpectrum (𝓞 F)) {c : F} (hc : c ≠ 0) :
    log ‖FinitePlace.embedding v c‖ =
      -((aux_sym_7900 v c : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  have aux_sym_6589 : v.valuation F c ≠ 0 := (v.valuation F).ne_zero_iff.mpr hc
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ aux_sym_6589, NNReal.coe_zpow,
    Real.log_zpow, log_eq_lem aux_sym_6589, aux_sym_7900]
  push_cast
  ring

private lemma place_norm_lem {c : F} (hc : c ≠ 0) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v c‖).Finite ∧
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v c‖ =
        |(Algebra.norm ℚ c : ℝ)|⁻¹ := by
  have key : (fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v c‖) =
      (fun w : FinitePlace F => w c) ∘ FinitePlace.equivHeightOneSpectrum.symm := by
    funext v
    exact (FinitePlace.equivHeightOneSpectrum_symm_apply v c).symm
  refine ⟨?_, ?_⟩
  · rw [key, Function.mulSupport_comp_eq_preimage]
    exact (FinitePlace.hasFiniteMulSupport hc).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
  · have h := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w : FinitePlace F => w c)
    rw [FinitePlace.prod_eq_inv_abs_norm hc] at h
    push_cast at h
    rw [← h]
    exact congrArg (fun f => ∏ᶠ v, f v) key

private lemma ideal_norm_lem {c : F} (hc : c ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
        (aux_sym_7900 v c : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite ∧
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_7900 v c : ℝ) * log (Ideal.absNorm v.asIdeal) =
        log |(Algebra.norm ℚ c : ℝ)| := by
  obtain ⟨hfin, aux_sym_8200⟩ := place_norm_lem hc
  have h_step_55675 : (fun v : HeightOneSpectrum (𝓞 F) =>
      (aux_sym_7900 v c : ℝ) * log (Ideal.absNorm v.asIdeal)) =
      fun v => -log ‖FinitePlace.embedding v c‖ := by
    funext v
    rw [place_ideal_lem_9 v hc, neg_neg]
  rw [h_step_55675]
  refine ⟨hfin.subset fun v aux_sym_6589 => ?_, ?_⟩
  · intro h1
    apply aux_sym_6589
    simp [show ‖FinitePlace.embedding v c‖ = 1 from h1]
  · rw [finsum_neg_distrib, ← Real.log_finprod fun v =>
      norm_pos_iff.mpr ((map_ne_zero _).mpr hc), aux_sym_8200, Real.log_inv, neg_neg]

private lemma aux_le_lem_2333 (v : HeightOneSpectrum (𝓞 F)) (m : ℕ) (hm : 0 < m)
    (h : v.valuation F (m : F) ≠ 1) : 1 ≤ aux_sym_7900 v (m : F) := by
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have h0 := aux_le_lem_1106 v m hm0
  have h1 : aux_sym_7900 v (m : F) ≠ 0 := fun h' => h ((aux_iff_lem_38 v hm0).2 h')
  omega

private lemma finrank_ideal_le_of_finset_lem_6 (m : ℕ) (hm : 0 < m) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ S, (aux_sym_7900 v (m : F) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ finrank ℚ F * log m := by
  classical
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  obtain ⟨hfin, hsum⟩ := ideal_norm_lem hm0
  have hnorm : (Algebra.norm ℚ (m : F) : ℝ) = (m : ℝ) ^ finrank ℚ F := by
    rw [← map_natCast (algebraMap ℚ F), Algebra.norm_algebraMap]
    push_cast
    rfl
  rw [hnorm, abs_of_nonneg (by positivity), Real.log_pow] at hsum
  have hnn : ∀ v : HeightOneSpectrum (𝓞 F),
      0 ≤ (aux_sym_7900 v (m : F) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    intro v
    refine mul_nonneg (by exact_mod_cast aux_le_lem_1106 v m hm0) (Real.log_nonneg ?_)
    have : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  rw [← hsum, finsum_eq_sum_of_support_subset _ (s := S ∪ hfin.toFinset)
    (fun v aux_sym_6589 => Finset.mem_union_right _ (hfin.mem_toFinset.2 aux_sym_6589))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun v _ _ => hnn v)

private lemma finrank_log_le_lem_11 : Height.logHeight₁ (1728 : F) ≤ finrank ℚ F * log 1728 := by
  have h := Height.logHeight₁_sum_le (K := F) (Finset.range 1728) (fun _ => (1 : F))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one,
    mul_zero, add_zero] at h
  rw [totalWeight_eq_finrank] at h
  push_cast at h
  exact h

private lemma aux_le_lem_2667 (y : F) : ht y - log 1728 ≤ ht (y / 1728) := by
  have h := Height.logHeight₁_mul_le (1728 : F) (y / 1728)
  rw [mul_div_cancel₀ _ (by norm_num : (1728 : F) ≠ 0)] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h1 := finrank_log_le_lem_11 (F := F)
  unfold ht
  rw [sub_le_iff_le_add, div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

private lemma log_le_lem_343 : finrankIdealLogDef_6 (-1 : F) ≤ log 2 := by
  have h2 : ((2 : ℕ) : F) ≠ 0 := by norm_num
  set T := (aux_ne_lem_232 ((2 : ℕ) : F) h2).toFinset
  have h_step_10179 : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (-1) ≠ 1 ∨
      v.valuation F (-1 - 1) ≠ 1} = {v | v.valuation F ((2 : ℕ) : F) ≠ 1} := by
    ext v
    have : (-1 - 1 : F) = -((2 : ℕ) : F) := by norm_num
    simp [this, Valuation.map_neg]
  have hsum : (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (-1) ≠ 1 ∨
      v.valuation F (-1 - 1) ≠ 1), log (Ideal.absNorm v.asIdeal)) =
      ∑ v ∈ T, log (Ideal.absNorm v.asIdeal) := by
    change (∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (-1) ≠ 1 ∨
      v.valuation F (-1 - 1) ≠ 1}, log (Ideal.absNorm v.asIdeal)) = _
    rw [h_step_10179]
    exact finsum_mem_eq_finite_toFinset_sum _ _
  have hle : ∑ v ∈ T, log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ T, (aux_sym_7900 v ((2 : ℕ) : F) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    refine Finset.sum_le_sum fun v aux_sym_6589 => ?_
    have hv' : v.valuation F ((2 : ℕ) : F) ≠ 1 := by simpa [T] using aux_sym_6589
    have h1 : (1 : ℝ) ≤ aux_sym_7900 v ((2 : ℕ) : F) := by
      exact_mod_cast aux_le_lem_2333 v 2 (by norm_num) hv'
    nlinarith [Real.log_natCast_nonneg (Ideal.absNorm v.asIdeal)]
  have hS := finrank_ideal_le_of_finset_lem_6 (F := F) 2 (by norm_num) T
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold finrankIdealLogDef_6
  rw [hsum, div_le_iff₀ hd]
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at hS
  linarith

private lemma le_of_log_lem_51 (ε E h G I aux_sym_705 AuxNs3085 aux_sym_2554 O D J : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 5)
    (hG : 0 ≤ G) (hO : O ≤ log 6) (hloc : I + G ≤ aux_sym_705 + AuxNs3085 + aux_sym_2554 + 4 * O) (hD : D ≤ h + G)
    (hA : 3 * aux_sym_705 ≤ h + G) (hB : 2 * AuxNs3085 ≤ h + G + log 2) (h_step_31185 : h ≤ (1 + ε) * I + E)
    (aux_sym_5952 : J ≤ h) (aux_sym_5417 : log 2 / 2 + 4 * log 6 ≤ 8) :
    (1 - 5 * ε) / 6 * max D J ≤ (1 + ε) * (aux_sym_2554 + 8) + E := by
  have hmax : max D J ≤ h + G := max_le hD (by linarith)
  have hc : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  have h1 : 0 ≤ 1 + ε := by linarith
  have key : (1 - 5 * ε) / 6 * (h + G) ≤ (1 + ε) * (aux_sym_2554 + 8) + E := by
    nlinarith [mul_le_mul_of_nonneg_left hloc h1, mul_le_mul_of_nonneg_left hA h1,
      mul_le_mul_of_nonneg_left hB h1, mul_le_mul_of_nonneg_left hO h1,
      mul_le_mul_of_nonneg_left aux_sym_5417 h1, mul_nonneg hε0.le hG]
  exact (mul_le_mul_of_nonneg_left hmax hc).trans key

private lemma log_lem_12 : log 2 / 2 + 4 * log 6 ≤ 8 := by
  have h2 := Real.log_two_lt_d9
  have h_step_13662 : log (9 / 8) ≤ 9 / 8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h_step_256 : log 9 = 3 * log 2 + log (9 / 8) := by
    rw [show (9 : ℝ) = 2 ^ 3 * (9 / 8) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  have h3 : log 9 = 2 * log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
  have aux_sym_10106 : log 6 = log 2 + log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  nlinarith

theorem aux_lem_12766 : auxDef_5115 := by
  intro d ε A hε0 hε h_step_31185 h_step_15425 h_step_18094 h_step_8908 F _ _ hd W hΔ
  have aux_sym_5417 := log_lem_12
  have aux_sym_7560 : 0 < log 2 := Real.log_pos (by norm_num)
  have h_step_33788 : log 2 ≤ log 6 := Real.log_le_log (by norm_num) (by norm_num)
  have h_step_21006 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hwt : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
    fun v => Real.log_natCast_nonneg _
  have hCf : 0 ≤ logTameCond_2 W :=
    div_nonneg (finsum_nonneg fun v => mul_nonneg (Nat.cast_nonneg _) (hwt v)) h_step_21006.le
  by_cases aux_sym_2720 : W.c₄ = 0 ∨ W.c₆ = 0
  · have hS := h_step_8908 F W hΔ aux_sym_2720
    have hE : -((1 + ε) * log 2) ≤ A * (1 + log |(discr F : ℝ)|) := by
      have h1 := h_step_31185 F hd (-1) (by norm_num) (by norm_num)
      have h0 : ht (-1 : F) = 0 := by simp [ht, Height.logHeight₁_neg]
      have h2 := log_le_lem_343 (F := F)
      nlinarith
    have aux_sym_5952 : ht (aux_sym_4971 W) - log 1728 ≤ 0 := by
      rcases aux_sym_2720 with h4 | aux_sym_10106
      · have : aux_sym_4971 W = 0 := by simp [aux_sym_4971, h4]
        rw [this]
        simp [ht, Real.log_nonneg]
      · have : aux_sym_4971 W = 1728 := by
          unfold aux_sym_4971
          rw [div_eq_iff hΔ]
          linear_combination -(W.c_relation) + W.c₆ * aux_sym_10106
        have h := aux_le_lem_2667 (1728 : F)
        rw [this]
        rw [div_self (by norm_num)] at h
        simpa [ht] using h
    have hM : max (logMinDisc_2 W) (ht (aux_sym_4971 W) - log 1728) ≤ 5 * logTameCond_2 W + 12 * log 6 :=
      max_le hS (by linarith)
    have hc : 0 ≤ (1 - 5 * ε) / 6 := by linarith
    refine (mul_le_mul_of_nonneg_left hM hc).trans ?_
    nlinarith [mul_nonneg hε0.le hCf, mul_nonneg hε0.le (aux_sym_7560.le.trans h_step_33788),
      mul_nonneg hε0.le aux_sym_7560.le]
  simp only [not_or] at aux_sym_2720
  obtain ⟨h4, aux_sym_10106⟩ := aux_sym_2720
  have hx0 : aux_sym_4971 W / 1728 ≠ 0 :=
    div_ne_zero (div_ne_zero (pow_ne_zero 3 h4) hΔ) (by norm_num)
  have h_step_7377 : aux_sym_4971 W / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ) := by
    unfold aux_sym_4971
    field_simp
    linear_combination -W.c_relation
  have hx1 : aux_sym_4971 W / 1728 ≠ 1 := by
    intro h
    rw [h, sub_self] at h_step_7377
    exact div_ne_zero (pow_ne_zero 2 aux_sym_10106) (mul_ne_zero (by norm_num) hΔ) h_step_7377.symm
  have h_step_27939 := h_step_31185 F hd _ hx0 hx1
  obtain ⟨hD, hA, hB⟩ := h_step_18094 F W hΔ h4 aux_sym_10106
  obtain ⟨S, hS⟩ := finset_eq_zero_of_weierstrass_lem W hΔ h4 aux_sym_10106
  have conv : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ, (∀ v ∉ S, f v = 0) →
      ∑ᶠ v, f v = ∑ v ∈ S, f v := fun f hf =>
    finsum_eq_sum_of_support_subset f fun v aux_sym_6589 => by
      by_contra h
      exact aux_sym_6589 (hf v h)
  have aux_sym_3024 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ aux_sym_750 v W ∧ 0 ≤ aux_sym_10348 v W := by
    intro v
    obtain ⟨W₀, h_step_44149, aux_sym_2099⟩ : ∃ W', IsModelAtInternal v W W' ∧ ¬ DivAtInternal v W'.Δ (aux_sym_708 v W + 1) :=
      Nat.sInf_mem (aux_lem_5303 v W hΔ)
    obtain ⟨-, -, -, ha0, aux_sym_989⟩ := le_of_weierstrass_lem_3 v hΔ h4 aux_sym_10106 h_step_44149 aux_sym_2099
    exact ⟨ha0, aux_sym_989⟩
  have hg : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ aux_sym_3538 v W := by
    intro v
    have h1728 := (aux_lem_1908 v).1
    have := aux_sym_3024 v
    unfold aux_sym_3538
    omega
  have hG : 0 ≤ (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (aux_sym_3538 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
    div_nonneg (finsum_nonneg fun v => mul_nonneg (by exact_mod_cast hg v) (hwt v)) h_step_21006.le
  have hO : (∑ v ∈ S, (aux_sym_7900 v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      log 6 := by
    have h := finrank_ideal_le_of_finset_lem_6 (F := F) 6 (by norm_num) S
    push_cast at h
    rw [div_le_iff₀ h_step_21006]
    linarith
  have key : ∀ v ∈ S, ((if v.valuation F (aux_sym_4971 W / 1728) ≠ 1 ∨
        v.valuation F (aux_sym_4971 W / 1728 - 1) ≠ 1 then log (Ideal.absNorm v.asIdeal : ℝ) else 0) +
        (aux_sym_3538 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) ≤
      (aux_sym_750 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (aux_sym_10348 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (aux_sym_164 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        4 * ((aux_sym_7900 v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
    intro v _
    have hl := h_step_15425 F v W hΔ h4 aux_sym_10106
    have hw := hwt v
    split_ifs at hl ⊢
    · have h' : ((aux_sym_3538 v W : ℤ) : ℝ) + 1 ≤ (aux_sym_750 v W : ℝ) + aux_sym_10348 v W +
          (aux_sym_164 v W : ℝ) + 4 * (aux_sym_7900 v (6 : F) : ℝ) := by exact_mod_cast hl
      nlinarith
    · have h' : ((aux_sym_3538 v W : ℤ) : ℝ) ≤ (aux_sym_750 v W : ℝ) + aux_sym_10348 v W +
          (aux_sym_164 v W : ℝ) + 4 * (aux_sym_7900 v (6 : F) : ℝ) := by exact_mod_cast (by simpa using hl)
      nlinarith
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have aux_sym_8859 : finrankIdealLogDef_6 (aux_sym_4971 W / 1728) = (∑ v ∈ S, if v.valuation F (aux_sym_4971 W / 1728) ≠ 1 ∨
      v.valuation F (aux_sym_4971 W / 1728 - 1) ≠ 1 then log (Ideal.absNorm v.asIdeal : ℝ) else 0) /
      finrank ℚ F := by
    unfold finrankIdealLogDef_6
    congr 1
    rw [conv]
    · exact Finset.sum_congr rfl fun v _ => finsum_eq_if
    · intro v aux_sym_6589
      obtain ⟨-, -, -, -, -, -, h1, h2⟩ := hS v aux_sym_6589
      rw [finsum_eq_if]
      simp [h1, h2]
  have h_step_37178 := conv (fun v => (aux_sym_3538 v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v aux_sym_6589 => by simp [(hS v aux_sym_6589).2.2.2.2.1]
  have eA := conv (fun v => (aux_sym_750 v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v aux_sym_6589 => by simp [(hS v aux_sym_6589).2.2.1]
  have eB := conv (fun v => (aux_sym_10348 v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v aux_sym_6589 => by simp [(hS v aux_sym_6589).2.2.2.1]
  have aux_sym_2158 := conv (fun v => (aux_sym_164 v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v aux_sym_6589 => by simp [(hS v aux_sym_6589).2.1]
  have hloc : finrankIdealLogDef_6 (aux_sym_4971 W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (aux_sym_3538 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_750 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
          finrank ℚ F +
        (∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_10348 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
          finrank ℚ F + logTameCond_2 W +
        4 * ((∑ v ∈ S, (aux_sym_7900 v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) := by
    rw [aux_sym_8859, h_step_37178, eA, eB, logTameCond_2, aux_sym_2158, mul_div_assoc', ← add_div, ← add_div,
      ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hsum h_step_21006.le
  exact le_of_log_lem_51 ε _ _ _ _ _ _ _ _ _ _ hε0 hε hG hO hloc hD hA hB h_step_27939
    (aux_le_lem_2667 _) aux_sym_5417

end AuxNs3019
