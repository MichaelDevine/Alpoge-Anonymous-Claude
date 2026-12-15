module

public import Proofs.WittSubspace.ConductorCountAbelianHeightsNs274

@[expose] public section

namespace Corollaries.ConductorCount

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma abelian_heights_eq_lem_880 (W : WeierstrassCurve ℤ_[p]) : AbelianHeightsNs274 W W :=
  ⟨0, 0, 0, by rw [← VariableChange.one_def, one_smul]⟩

private lemma abelian_heights_prop_lem_464 {W W' W'' : WeierstrassCurve ℤ_[p]} (h : AbelianHeightsNs274 W W')
    (h' : AbelianHeightsNs274 W' W'') : AbelianHeightsNs274 W W'' := by
  obtain ⟨r, s, t, rfl⟩ := h
  obtain ⟨r', s', t', rfl⟩ := h'
  refine ⟨r' + r, s' + s, t' + r' * s + t, ?_⟩
  rw [← mul_smul]
  congr 1
  ext <;> simp [VariableChange.mul_def]

private lemma abelian_heights_eq_lem_1888 {W W' : WeierstrassCurve ℤ_[p]}
    (h : AbelianHeightsNs274 W W') : W'.Δ = W.Δ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_Δ]

private lemma val_iff_lem_300 {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx]

private lemma val_exists_lem_52 (core_arithmetic_exists_lem_630 : IsPrimeExistsPred58) (supp_coeff_le_of_mvpoly_poly_lem_80 : IsPrimeNePred10) (d : ℕ) :
    ∀ (n : ℕ) (W : WeierstrassCurve ℤ_[p]), 1 ≤ n → HasStarOrders W n → W.Δ ≠ 0 →
      W.Δ.valuation < n + d →
      ∃ (W' : WeierstrassCurve ℤ_[p]) (k : ℕ), AbelianHeightsNs274 W W' ∧
        IsAbsEqZeroPred26 W' (.val_fld_2836 (k + 1)) := by
  induction d with
  | zero =>
    intro n W hn hW hΔ core_arithmetic_eq_lem_15176
    have := (val_iff_lem_300 hΔ _).1 (supp_coeff_le_of_mvpoly_poly_lem_80 p W n hn hW).1
    omega
  | succ d ih =>
    intro n W hn hW hΔ core_arithmetic_eq_lem_15176
    by_cases ht : SatisfiesStarCondition W n
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact ⟨W, k, abelian_heights_eq_lem_880 W, hW, ht⟩
    · obtain ⟨W', hW', h_step_hyp_48158⟩ := core_arithmetic_exists_lem_630 p W n hn hW ht
      have h_step_hyp_55418 := abelian_heights_eq_lem_1888 hW'
      obtain ⟨W'', k, h_step_hyp_40918, hk⟩ :=
        ih (n + 1) W' (by omega) h_step_hyp_48158 (by rwa [h_step_hyp_55418]) (by rw [h_step_hyp_55418]; omega)
      exact ⟨W'', k, abelian_heights_prop_lem_464 hW' h_step_hyp_40918, hk⟩

theorem abelian_heights_exists_lem_70 : IsWittSubspaceEqPred88 := by
  intro hcusp h_step_hyp_42614 witt_subspace_prop_of_mvpoly_poly_lem_138 core_arithmetic_exists_lem_630 supp_coeff_le_of_mvpoly_poly_lem_80 p _ W hΔ
  have sumDef_264 : ∀ W' : WeierstrassCurve ℤ_[p], AbelianHeightsNs274 W W' → ∀ κ, IsAbsEqZeroPred26 W' κ →
      ∃ W'' : WeierstrassCurve ℤ_[p], AbelianHeightsNs274 W W'' ∧
        ((∃ κ, IsAbsEqZeroPred26 W'' κ) ∨ HasCoefficientOrders W'' 1 2 3 4 6) :=
    fun W' h κ hκ => ⟨W', h, Or.inl ⟨κ, hκ⟩⟩
  by_cases h_step_hyp_6248 : (p : ℤ_[p]) ∣ W.Δ ∧ (p : ℤ_[p]) ∣ W.c₄
  swap
  · refine sumDef_264 W (abelian_heights_eq_lem_880 W) (.val_fld_2236 W.Δ.valuation)
      ⟨(val_iff_lem_300 hΔ _).2 le_rfl, by rw [val_iff_lem_300 hΔ]; omega, ?_⟩
    by_contra! h
    exact h_step_hyp_6248 ⟨by simpa using (val_iff_lem_300 hΔ 1).2 (by omega), h.2⟩
  obtain ⟨W₁, h₁, hc⟩ := hcusp p W h_step_hyp_6248.1 h_step_hyp_6248.2
  by_cases h₆ : (p : ℤ_[p]) ^ 2 ∣ W₁.a₆
  swap
  · exact sumDef_264 W₁ h₁ .val_fld_5436 ⟨hc, h₆⟩
  by_cases h₈ : (p : ℤ_[p]) ^ 3 ∣ W₁.b₈
  swap
  · exact sumDef_264 W₁ h₁ .val_fld_5670 ⟨hc, h₆, h₈⟩
  by_cases h_eq_hyp_7738 : (p : ℤ_[p]) ^ 3 ∣ W₁.b₆
  swap
  · exact sumDef_264 W₁ h₁ .val_fld_2224 ⟨hc, h₆, h₈, h_eq_hyp_7738⟩
  obtain ⟨W₂, h₂, ho₂⟩ := h_step_hyp_42614 p W₁ hc h₆ h₈ h_eq_hyp_7738
  replace h₂ := abelian_heights_prop_lem_464 h₁ h₂
  by_cases hd : (p : ℤ_[p]) ^ 7 ∣ cubicDisc W₂
  swap
  · exact sumDef_264 W₂ h₂ (.val_fld_2836 0) ⟨ho₂, hd⟩
  obtain ⟨W₃, h₃, h_step_hyp_29078⟩ := (witt_subspace_prop_of_mvpoly_poly_lem_138 p W₂).1 ho₂ hd
  replace h₃ := abelian_heights_prop_lem_464 h₂ h₃
  have h_eq_hyp_5030 : W₃.Δ = W.Δ := abelian_heights_eq_lem_1888 h₃
  by_cases ha₂ : (p : ℤ_[p]) ^ 2 ∣ W₃.a₂
  swap
  · obtain ⟨h_scheme_hyp_58, k, h₄, hk⟩ := val_exists_lem_52 core_arithmetic_exists_lem_630 supp_coeff_le_of_mvpoly_poly_lem_80 W.Δ.valuation 1 W₃ le_rfl
      ⟨h_step_hyp_29078, ha₂⟩ (by rwa [h_eq_hyp_5030]) (by rw [h_eq_hyp_5030]; omega)
    exact sumDef_264 h_scheme_hyp_58 (abelian_heights_prop_lem_464 h₃ h₄) _ hk
  have h_step_hyp_12640 : HasCoefficientOrders W₃ 1 2 2 3 4 := ⟨h_step_hyp_29078.1, ha₂, h_step_hyp_29078.2.2⟩
  by_cases hb : (p : ℤ_[p]) ^ 5 ∣ W₃.b₆
  swap
  · exact sumDef_264 W₃ h₃ .val_fld_1134 ⟨h_step_hyp_12640, hb⟩
  obtain ⟨h_scheme_hyp_58, h₄, h_step_hyp_8090⟩ := (witt_subspace_prop_of_mvpoly_poly_lem_138 p W₃).2 h_step_hyp_12640 hb
  replace h₄ := abelian_heights_prop_lem_464 h₃ h₄
  by_cases h_eq_zero_hyp_52 : (p : ℤ_[p]) ^ 4 ∣ h_scheme_hyp_58.a₄
  swap
  · exact sumDef_264 h_scheme_hyp_58 h₄ .val_fld_1782 ⟨h_step_hyp_8090, h_eq_zero_hyp_52⟩
  have h_step_hyp_27958 : HasCoefficientOrders h_scheme_hyp_58 1 2 3 4 5 :=
    ⟨h_step_hyp_8090.1, h_step_hyp_8090.2.1, h_step_hyp_8090.2.2.1, h_eq_zero_hyp_52, h_step_hyp_8090.2.2.2.2⟩
  by_cases h_ne_zero_hyp_1466 : (p : ℤ_[p]) ^ 6 ∣ h_scheme_hyp_58.a₆
  swap
  · exact sumDef_264 h_scheme_hyp_58 h₄ .val_fld_6626 ⟨h_step_hyp_27958, h_ne_zero_hyp_1466⟩
  exact ⟨h_scheme_hyp_58, h₄, Or.inr ⟨h_step_hyp_8090.1, h_step_hyp_8090.2.1, h_step_hyp_8090.2.2.1, h_eq_zero_hyp_52, h_ne_zero_hyp_1466⟩⟩

end Corollaries.ConductorCount
