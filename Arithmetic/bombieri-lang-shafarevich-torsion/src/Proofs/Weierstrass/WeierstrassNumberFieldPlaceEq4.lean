module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module Height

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

private lemma aux_eq_lem_7037 (x : F) : aux_sym_7900 v (-x) = aux_sym_7900 v x := by
  simp only [aux_sym_7900, Valuation.map_neg]

private lemma aux_iff_lem_38 {x : F} (hx : x ≠ 0) :
    v.valuation F x = 1 ↔ aux_sym_7900 v x = 0 := by
  rw [exp_eq_lem_13 v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

private lemma aux_le_lem_3418 {x : F} (hx : x ≠ 0) (h : DivAtInternal v x 0) : 0 ≤ aux_sym_7900 v x := by
  simpa using (aux_iff_lem_220 v hx 0).1 h

private lemma aux_le_lem_1106 (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ aux_sym_7900 v (k : F) := by
  refine aux_le_lem_3418 v hk ?_
  have h := v.valuation_le_one (K := F) (k : 𝓞 F)
  simpa [DivAtInternal] using h

private lemma aux_le_lem_7033 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x - y ≠ 0) :
    min (aux_sym_7900 v x) (aux_sym_7900 v y) ≤ aux_sym_7900 v (x - y) := by
  have h := Valuation.map_sub (v.valuation F) x y
  rw [exp_eq_lem_13 v hx, exp_eq_lem_13 v hy, exp_eq_lem_13 v hxy] at h
  rcases le_max_iff.1 h with h | h <;> rw [WithZero.exp_le_exp] at h <;> omega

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

private lemma eq_of_weierstrass_lem_44 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) :
    aux_sym_7900 v W.Δ = aux_sym_708 v W + 12 * weierstrassDef_69 v W := by
  obtain ⟨W', hW', aux_sym_2099⟩ : ∃ W', IsModelAtInternal v W W' ∧ ¬ DivAtInternal v W'.Δ (aux_sym_708 v W + 1) :=
    Nat.sInf_mem (aux_lem_5303 v W hΔ)
  obtain ⟨⟨C, rfl⟩, hint⟩ := hW'
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have h_step_49070 : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have h_step_30790 : 0 ≤ aux_sym_7900 v (C • W).Δ := by
    refine aux_le_lem_3418 v h_step_49070 ?_
    obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := hint
    have hmem : ∀ y : F, DivAtInternal v y 0 → y ∈ (v.valuation F).integer := fun y h => by
      simpa [DivAtInternal, Valuation.mem_integer_iff] using h
    let W₀ : WeierstrassCurve (v.valuation F).integer :=
      ⟨⟨_, hmem _ h₁⟩, ⟨_, hmem _ h₂⟩, ⟨_, hmem _ h₃⟩, ⟨_, hmem _ h₄⟩, ⟨_, hmem _ h₆⟩⟩
    have hW : W₀.map (v.valuation F).integer.subtype = C • W := by
      ext <;> rfl
    have := W₀.Δ.2
    rw [Valuation.mem_integer_iff] at this
    simpa [DivAtInternal, ← hW, WeierstrassCurve.map_Δ] using this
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
  rw [aux_eq_lem_4329 v (pow_ne_zero _ hu) hΔ, aux_eq_lem_16337] at h_step_30130
  push_cast at h_step_30130
  unfold weierstrassDef_69
  omega

private lemma aux_le_lem_9762 : 0 ≤ aux_sym_7900 v (1728 : F) := by
  exact_mod_cast aux_le_lem_1106 v 1728 (by norm_num)

private lemma eq_of_weierstrass_lem_29 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_step_48336 : W.c₆ ≠ 0) :
    aux_sym_7900 v (aux_sym_4971 W / 1728) = 3 * aux_sym_7900 v W.c₄ - aux_sym_7900 v W.Δ - aux_sym_7900 v (1728 : F) ∧
      aux_sym_7900 v (aux_sym_4971 W / 1728 - 1) = 2 * aux_sym_7900 v W.c₆ - aux_sym_7900 v W.Δ - aux_sym_7900 v (1728 : F) := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx : aux_sym_4971 W / 1728 = W.c₄ ^ 3 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [aux_sym_4971]
    ring
  have hx1 : aux_sym_4971 W / 1728 - 1 = W.c₆ ^ 2 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [aux_sym_4971]
    field_simp
    linear_combination -W.c_relation
  constructor
  · rw [hx, aux_eq_lem_4329 v (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      aux_eq_lem_4329 v (pow_ne_zero _ hc₄) (inv_ne_zero hΔ), aux_eq_lem_16337, aux_eq_lem_12585, aux_eq_lem_12585]
    push_cast
    ring
  · rw [hx1, aux_eq_lem_4329 v (mul_ne_zero (pow_ne_zero _ h_step_48336) (inv_ne_zero hΔ)) (inv_ne_zero h1728),
      aux_eq_lem_4329 v (pow_ne_zero _ h_step_48336) (inv_ne_zero hΔ), aux_eq_lem_16337, aux_eq_lem_12585, aux_eq_lem_12585]
    push_cast
    ring

private lemma aux_le_lem_9577 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (h_step_48336 : W.c₆ ≠ 0) :
    (aux_sym_708 v W : ℤ) ≤ max 0 (-aux_sym_7900 v (aux_sym_4971 W / 1728)) + aux_sym_3538 v W ∧
      3 * aux_sym_750 v W ≤ max 0 (aux_sym_7900 v (aux_sym_4971 W / 1728)) + aux_sym_3538 v W ∧
      2 * aux_sym_10348 v W ≤ max 0 (aux_sym_7900 v (aux_sym_4971 W / 1728 - 1)) + aux_sym_3538 v W := by
  have hshift := eq_of_weierstrass_lem_44 v hΔ
  have o := aux_le_lem_9762 v
  obtain ⟨h_step_8300, h_step_6665⟩ := eq_of_weierstrass_lem_29 v hΔ hc₄ h_step_48336
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hk : (1728 : F) * W.Δ ≠ 0 := mul_ne_zero h1728 hΔ
  have e₁ := W.c_relation
  have u₁ := aux_le_lem_7033 v (pow_ne_zero 3 hc₄) (pow_ne_zero 2 h_step_48336) (e₁ ▸ hk)
  rw [← e₁, aux_eq_lem_4329 v h1728 hΔ, aux_eq_lem_16337, aux_eq_lem_16337] at u₁
  have e₂ : W.c₄ ^ 3 - 1728 * W.Δ = W.c₆ ^ 2 := by linear_combination -e₁
  have aux_sym_2424 := aux_le_lem_7033 v (pow_ne_zero 3 hc₄) hk (e₂ ▸ pow_ne_zero 2 h_step_48336)
  rw [e₂, aux_eq_lem_4329 v h1728 hΔ, aux_eq_lem_16337, aux_eq_lem_16337] at aux_sym_2424
  have e₃ : W.c₆ ^ 2 - -(1728 * W.Δ) = W.c₄ ^ 3 := by linear_combination e₁
  have u₃ := aux_le_lem_7033 v (pow_ne_zero 2 h_step_48336) (neg_ne_zero.2 hk)
    (e₃ ▸ pow_ne_zero 3 hc₄)
  rw [e₃, aux_eq_lem_7037, aux_eq_lem_4329 v h1728 hΔ, aux_eq_lem_16337, aux_eq_lem_16337] at u₃
  unfold aux_sym_3538 aux_sym_750 aux_sym_10348
  rw [h_step_8300, h_step_6665]
  push_cast at u₁ aux_sym_2424 u₃ ⊢
  omega

private lemma ideal_log_le_lem_6 : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)

private lemma place_ideal_lem_7 {y : F} (hy : y ≠ 0) :
    log⁺ (FinitePlace.equivHeightOneSpectrum.symm v y) =
      ((max 0 (-aux_sym_7900 v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding',
    exp_eq_lem_13 v hy, WithZero.exp_eq_coe_ofAdd,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_ofAdd, NNReal.coe_zpow, NNReal.coe_natCast]
  rw [show ∀ r : ℝ, log⁺ r = max 0 (log r) from fun r => rfl, Real.log_zpow, Int.cast_max,
    Int.cast_zero, max_mul_of_nonneg _ _ (ideal_log_le_lem_6 v), zero_mul]

end Local

section auxDef_12271

variable {F : Type} [Field F] [NumberField F]

private lemma ideal_log_le_lem_12 {y : F} (hy : y ≠ 0) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F),
        ((max 0 (-aux_sym_7900 v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤ logHeight₁ y := by
  rw [NumberField.logHeight₁_eq]
  have hinf : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w y) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hfin : ∑ᶠ w : FinitePlace F, log⁺ (w y) = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
      ((max 0 (-aux_sym_7900 v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    exact finsum_congr fun v => place_ideal_lem_7 v hy
  linarith

private lemma ideal_log_le_lem_3 {y : F} (hy : y ≠ 0) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F),
        ((max 0 (aux_sym_7900 v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤ logHeight₁ y := by
  have h := ideal_log_le_lem_12 (inv_ne_zero hy)
  simp only [aux_eq_lem_12585, neg_neg] at h
  rwa [Height.logHeight₁_inv] at h

private lemma aux_ne_lem_232 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  have h : (Function.mulSupport fun w : FinitePlace F => w y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  refine (h.preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset ?_
  intro v aux_sym_6589
  simp only [Set.mem_preimage, Function.mem_mulSupport, Set.mem_ofPred_eq] at aux_sym_6589 ⊢
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding', ne_eq,
    NNReal.coe_eq_one, WithZeroMulInt.toNNReal_eq_one_iff _ _
      (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v))]
  exact aux_sym_6589

private lemma aux_lem_10886 (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | ¬ DivAtInternal v y 0}.Finite := by
  by_cases hy : y = 0
  · simp [DivAtInternal, hy]
  refine (aux_ne_lem_232 hy).subset fun v aux_sym_6589 => ?_
  simp only [Set.mem_ofPred_eq] at aux_sym_6589 ⊢
  intro h
  exact aux_sym_6589 (by simp [DivAtInternal, h])

private lemma ideal_log_le_lem_11 {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite)
    {f g h : HeightOneSpectrum (𝓞 F) → ℤ} (hf : ∀ v ∉ S, f v = 0) (hg : ∀ v ∉ S, g v = 0)
    (hh : ∀ v ∉ S, h v = 0) (hle : ∀ v, f v ≤ g v + h v) :
    ∑ᶠ v, (f v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ᶠ v, (g v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        ∑ᶠ v, (h v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  have fin : ∀ k : HeightOneSpectrum (𝓞 F) → ℤ, (∀ v ∉ S, k v = 0) →
      (Function.support fun v => (k v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)).Finite :=
    fun k hk => hS.subset fun v aux_sym_6589 => by
      by_contra h_step_36671
      exact aux_sym_6589 (by simp [hk v h_step_36671])
  rw [← finsum_add_distrib (fin g hg) (fin h hh)]
  refine finsum_le_finsum (fin f hf) ?_ fun v => ?_
  · refine (fin (g + h) fun v aux_sym_6589 => by simp [hg v aux_sym_6589, hh v aux_sym_6589]).subset fun v aux_sym_6589 => ?_
    simp only [Function.mem_support, Pi.add_apply, Int.cast_add] at aux_sym_6589 ⊢
    rwa [← add_mul] at aux_sym_6589
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by rw [← Int.cast_add]; exact Int.cast_le.2 (hle v))
      (ideal_log_le_lem_6 v)

end auxDef_12271

theorem aux_lem_25118 : weierstrassNumberFieldFinrankDef_29 := by
  intro F _ _ W hΔ hc₄ h_step_48336
  set x := aux_sym_4971 W / 1728 with h_step_5469
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx0 : x ≠ 0 := by
    rw [h_step_5469, aux_sym_4971]
    exact div_ne_zero (div_ne_zero (pow_ne_zero _ hc₄) hΔ) h1728
  have h_step_40006 : x - 1 ≠ 0 := by
    rw [h_step_5469, aux_sym_4971, sub_ne_zero]
    intro h
    rw [div_div, div_eq_one_iff_eq (mul_ne_zero hΔ h1728)] at h
    apply h_step_48336
    have := W.c_relation
    have h2 : W.c₆ ^ 2 = 0 := by linear_combination h + this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h2
  set S : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | ¬ DivAtInternal v W.a₁ 0} ∪ {v | ¬ DivAtInternal v W.a₂ 0} ∪ {v | ¬ DivAtInternal v W.a₃ 0} ∪
      {v | ¬ DivAtInternal v W.a₄ 0} ∪ {v | ¬ DivAtInternal v W.a₆ 0} ∪ {v | v.valuation F W.Δ ≠ 1} ∪
      {v | v.valuation F W.c₄ ≠ 1} ∪ {v | v.valuation F W.c₆ ≠ 1} ∪
      {v | v.valuation F (1728 : F) ≠ 1} with h_step_38171
  have hS : S.Finite := by
    simp only [h_step_38171]
    exact ((((((((aux_lem_10886 _).union (aux_lem_10886 _)).union
      (aux_lem_10886 _)).union (aux_lem_10886 _)).union (aux_lem_10886 _)).union
      (aux_ne_lem_232 hΔ)).union (aux_ne_lem_232 hc₄)).union
      (aux_ne_lem_232 h_step_48336)).union (aux_ne_lem_232 h1728)
  have out : ∀ v ∉ S, aux_sym_708 v W = 0 ∧ aux_sym_750 v W = 0 ∧ aux_sym_10348 v W = 0 ∧
      aux_sym_3538 v W = 0 ∧ aux_sym_7900 v x = 0 ∧ aux_sym_7900 v (x - 1) = 0 := by
    intro v aux_sym_6589
    simp only [h_step_38171, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at aux_sym_6589
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₆⟩, h_step_38616⟩, h_step_3875⟩, h_step_39771⟩, h_step_10744⟩ := aux_sym_6589
    rw [aux_iff_lem_38 v hΔ] at h_step_38616
    rw [aux_iff_lem_38 v hc₄] at h_step_3875
    rw [aux_iff_lem_38 v h_step_48336] at h_step_39771
    rw [aux_iff_lem_38 v h1728] at h_step_10744
    have hn : aux_sym_708 v W = 0 := by
      refine Nat.le_zero.1 (Nat.sInf_le ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, h₁, h₂, h₃, h₄, h₆⟩, ?_⟩)
      rw [aux_iff_lem_220 v hΔ]
      omega
    have hs : weierstrassDef_69 v W = 0 := by
      simp [weierstrassDef_69, hn, h_step_38616]
    obtain ⟨h_step_8300, h_step_6665⟩ := eq_of_weierstrass_lem_29 v hΔ hc₄ h_step_48336
    refine ⟨hn, ?_, ?_, ?_, ?_, ?_⟩
    · simp [aux_sym_750, hs, h_step_3875]
    · simp [aux_sym_10348, hs, h_step_39771]
    · simp [aux_sym_3538, aux_sym_750, aux_sym_10348, hs, h_step_3875, h_step_39771, hn, h_step_10744]
    · rw [h_step_8300]
      omega
    · rw [h_step_6665]
      omega
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hH : ht x = logHeight₁ x / finrank ℚ F := rfl
  rw [hH]
  set G := ∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_3538 v W : ℝ) * log (Ideal.absNorm v.asIdeal)
  refine ⟨?_, ?_, ?_⟩
  · have key := ideal_log_le_lem_11 hS (f := fun v => (aux_sym_708 v W : ℤ))
      (g := fun v => max 0 (-aux_sym_7900 v x)) (h := fun v => aux_sym_3538 v W)
      (fun v aux_sym_6589 => by simp [(out v aux_sym_6589).1]) (fun v aux_sym_6589 => by simp [(out v aux_sym_6589).2.2.2.2.1])
      (fun v aux_sym_6589 => (out v aux_sym_6589).2.2.2.1) (fun v => (aux_le_lem_9577 v hΔ hc₄ h_step_48336).1)
    have hp := ideal_log_le_lem_12 (F := F) hx0
    simp only [Int.cast_natCast] at key
    rw [logMinDisc_2, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  · have key := ideal_log_le_lem_11 hS (f := fun v => 3 * aux_sym_750 v W)
      (g := fun v => max 0 (aux_sym_7900 v x)) (h := fun v => aux_sym_3538 v W)
      (fun v aux_sym_6589 => by simp [(out v aux_sym_6589).2.1]) (fun v aux_sym_6589 => by simp [(out v aux_sym_6589).2.2.2.2.1])
      (fun v aux_sym_6589 => (out v aux_sym_6589).2.2.2.1) (fun v => (aux_le_lem_9577 v hΔ hc₄ h_step_48336).2.1)
    have hz := ideal_log_le_lem_3 (F := F) hx0
    rw [mul_div_assoc', mul_finsum, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hd.le
    simp only [Int.cast_mul, Int.cast_ofNat, mul_assoc] at key
    linarith
  · have key := ideal_log_le_lem_11 hS (f := fun v => 2 * aux_sym_10348 v W)
      (g := fun v => max 0 (aux_sym_7900 v (x - 1))) (h := fun v => aux_sym_3538 v W)
      (fun v aux_sym_6589 => by simp [(out v aux_sym_6589).2.2.1]) (fun v aux_sym_6589 => by simp [(out v aux_sym_6589).2.2.2.2.2])
      (fun v aux_sym_6589 => (out v aux_sym_6589).2.2.2.1) (fun v => (aux_le_lem_9577 v hΔ hc₄ h_step_48336).2.2)
    have hz := ideal_log_le_lem_3 (F := F) h_step_40006
    have hsub := Height.logHeight₁_sub_le x (1 : F)
    rw [Height.logHeight₁_one, NumberField.totalWeight_eq_finrank] at hsub
    simp only [Int.cast_mul, Int.cast_ofNat, mul_assoc] at key
    rw [mul_div_assoc', mul_finsum, ← add_div,
      show log 2 = (finrank ℚ F : ℝ) * log 2 / finrank ℚ F by field_simp, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hd.le
    linarith

end AuxNs3019
