module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField16

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma le_of_exp_lem_9 {x : WithZero (Multiplicative ℤ)}
    (h : WithZero.exp (-1) < x) : 1 ≤ x := by
  have hx : x ≠ 0 := ne_zero_of_lt h
  rw [← WithZero.exp_zero, ← WithZero.le_log_iff_exp_le hx]
  have := (WithZero.lt_log_iff_exp_lt hx).2 h
  omega

private lemma ideal_log_le_lem_6 (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_natCast_nonneg _

private lemma eq_zero_of_weierstrass_lem_14 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (h₁ : v.valuation F W.a₁ ≤ 1) (h₂ : v.valuation F W.a₂ ≤ 1)
    (h₃ : v.valuation F W.a₃ ≤ 1) (h₄ : v.valuation F W.a₄ ≤ 1) (h₆ : v.valuation F W.a₆ ≤ 1)
    (hinv : v.valuation F W.Δ⁻¹ ≤ 1) : aux_sym_164 v W = 0 := by
  have aux_sym_2099 : aux_sym_708 v W = 0 := by
    refine Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, ?_⟩, ?_⟩)
    · simp only [AuxNs5239, DivAtInternal, Nat.cast_zero, neg_zero, WithZero.exp_zero]
      exact ⟨h₁, h₂, h₃, h₄, h₆⟩
    · have hpos : 0 < v.valuation F W.Δ := by
        rw [pos_iff_ne_zero, Valuation.ne_zero_iff]
        exact hΔ
      rw [map_inv₀, inv_le_one₀ hpos] at hinv
      simp only [DivAtInternal, not_le]
      exact lt_of_lt_of_le (by simp) hinv
  simp [aux_sym_164, aux_sym_2099]

private lemma lt_of_weierstrass_lem_16 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (h : aux_sym_164 v W = 1) : 1 < v.valuation F (aux_sym_4971 W) := by
  have aux_sym_2099 : aux_sym_708 v W ≠ 0 := by
    intro h0
    simp [aux_sym_164, h0] at h
  obtain ⟨W', ⟨⟨C, rfl⟩, hint⟩, -, hc₄⟩ : ∃ W', IsModelAtInternal v W W' ∧
      ¬ DivAtInternal v W'.Δ (aux_sym_708 v W + 1) ∧ ¬ DivAtInternal v W'.c₄ 1 := by
    by_contra aux_sym_8036
    simp [aux_sym_164, aux_sym_2099, aux_sym_8036] at h
  have aux_sym_2075 : DivAtInternal v (C • W).Δ 1 := by
    by_contra hnd
    exact aux_sym_2099 (Nat.sInf_eq_zero.2 (Or.inl ⟨C • W, ⟨⟨C, rfl⟩, hint⟩, by simpa using hnd⟩))
  have h_step_49070 : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (by simp) hΔ
  have hj : aux_sym_4971 W = (C • W).c₄ ^ 3 / (C • W).Δ := by
    rw [aux_sym_4971, variableChange_c₄, variableChange_Δ]
    field_simp
  have hc : 1 ≤ v.valuation F (C • W).c₄ :=
    le_of_exp_lem_9 (by simpa [DivAtInternal] using hc₄)
  rw [hj, map_div₀, map_pow, lt_div_iff₀ ((Valuation.pos_iff _).2 h_step_49070), one_mul]
  calc v.valuation F (C • W).Δ ≤ WithZero.exp (-1) := by simpa [DivAtInternal] using aux_sym_2075
    _ < 1 := by simp
    _ ≤ v.valuation F (C • W).c₄ ^ 3 := one_le_pow₀ hc

private lemma le_of_weierstrass_lem_23 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (aux_sym_164 v W : ℝ) ≤ (if 1 < v.valuation F (aux_sym_4971 W) then 1 else 0) +
      2 * (if aux_sym_164 v W = 2 then 1 else 0) := by
  have hle : aux_sym_164 v W ≤ 2 := by
    unfold aux_sym_164
    split_ifs <;> omega
  rcases (by omega : aux_sym_164 v W = 0 ∨ aux_sym_164 v W = 1 ∨ aux_sym_164 v W = 2) with h | h | h
  · rw [h]
    split_ifs <;> norm_num
  · simp only [h, lt_of_weierstrass_lem_16 v W hΔ h, ↓reduceIte]
    norm_num
  · simp only [h, ↓reduceIte]
    split_ifs <;> norm_num

theorem aux_lem_21395 : weierstrassNumberFieldDef_17 := by
  intro F _ _ W hΔ
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hL : ∀ v, 0 ≤ L v := fun v => ideal_log_le_lem_6 v
  have aux_sym_1264 : 0 ≤ weierstrassFinrankIdealDef W :=
    div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => hL v) (Nat.cast_nonneg _)
  refine ⟨?_, aux_sym_1264⟩
  let S : Set (HeightOneSpectrum (𝓞 F)) :=
    HeightOneSpectrum.Support (𝓞 F) W.a₁ ∪ HeightOneSpectrum.Support (𝓞 F) W.a₂ ∪
      HeightOneSpectrum.Support (𝓞 F) W.a₃ ∪ HeightOneSpectrum.Support (𝓞 F) W.a₄ ∪
      HeightOneSpectrum.Support (𝓞 F) W.a₆ ∪ HeightOneSpectrum.Support (𝓞 F) W.Δ⁻¹ ∪
      HeightOneSpectrum.Support (𝓞 F) (aux_sym_4971 W)
  have hS : S.Finite := by
    simp only [S]
    repeat' apply Set.Finite.union
    all_goals exact HeightOneSpectrum.Support.finite _ _
  have h_step_28198 : ∀ v ∉ S, aux_sym_164 v W = 0 := by
    intro v aux_sym_6589
    simp only [S, Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq, not_or,
      not_lt] at aux_sym_6589
    obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₆⟩, hinv⟩, -⟩ := aux_sym_6589
    exact eq_zero_of_weierstrass_lem_14 v W hΔ h₁ h₂ h₃ h₄ h₆ hinv
  have h_step_52772 : ∀ v ∉ S, ¬ 1 < v.valuation F (aux_sym_4971 W) := fun v aux_sym_6589 h =>
    aux_sym_6589 (Set.mem_union_right _ h)
  have e₁ : ∑ᶠ v, (aux_sym_164 v W : ℝ) * L v = ∑ v ∈ hS.toFinset, (aux_sym_164 v W : ℝ) * L v := by
    refine finsum_eq_sum_of_support_subset _ fun v aux_sym_6589 => ?_
    rw [Set.Finite.coe_toFinset]
    by_contra h
    simp [h_step_28198 v h] at aux_sym_6589
  have e₂ : ∑ᶠ (v) (_ : 1 < v.valuation F (aux_sym_4971 W)), L v =
      ∑ v ∈ hS.toFinset, if 1 < v.valuation F (aux_sym_4971 W) then L v else 0 := by
    simp only [finsum_eq_if]
    refine finsum_eq_sum_of_support_subset _ fun v aux_sym_6589 => ?_
    rw [Set.Finite.coe_toFinset]
    by_contra h
    simp [h_step_52772 v h] at aux_sym_6589
  have e₃ : ∑ᶠ (v) (_ : aux_sym_164 v W = 2), L v =
      ∑ v ∈ hS.toFinset, if aux_sym_164 v W = 2 then L v else 0 := by
    simp only [finsum_eq_if]
    refine finsum_eq_sum_of_support_subset _ fun v aux_sym_6589 => ?_
    rw [Set.Finite.coe_toFinset]
    by_contra h
    simp [h_step_28198 v h] at aux_sym_6589
  simp only [logTameCond_2, finrankIdealLogDef_4, weierstrassFinrankIdealDef]
  rw [e₁, e₂, e₃, mul_div_assoc', ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => ?_) (Nat.cast_nonneg _)
  calc (aux_sym_164 v W : ℝ) * L v ≤ ((if 1 < v.valuation F (aux_sym_4971 W) then 1 else 0) +
      2 * (if aux_sym_164 v W = 2 then 1 else 0)) * L v :=
        mul_le_mul_of_nonneg_right (le_of_weierstrass_lem_23 v W hΔ) (hL v)
    _ = _ := by split_ifs <;> ring

end AuxNs3019
