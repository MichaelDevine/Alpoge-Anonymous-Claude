module

public import Proofs.Weierstrass.WeierstrassPrime3

@[expose] public section

namespace AuxNs3019.AuxNs531

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma of_weierstrass_lem_18 (W : WeierstrassCurve ℤ_[p]) : AuxNs3178 W W :=
  ⟨0, 0, 0, by rw [← VariableChange.one_def, one_smul]⟩

private lemma of_weierstrass_lem_45 {W W' W'' : WeierstrassCurve ℤ_[p]} (h : AuxNs3178 W W')
    (h' : AuxNs3178 W' W'') : AuxNs3178 W W'' := by
  obtain ⟨r, s, t, rfl⟩ := h
  obtain ⟨r', s', t', rfl⟩ := h'
  refine ⟨r' + r, s' + s, t' + r' * s + t, ?_⟩
  rw [← mul_smul]
  congr 1
  ext <;> simp [VariableChange.mul_def]

private lemma eq_of_weierstrass_lem_60 {W W' : WeierstrassCurve ℤ_[p]}
    (h : AuxNs3178 W W') : W'.Δ = W.Δ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_Δ]

private lemma aux_iff_lem_1241 {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx]

private lemma weierstrass_ne_zero_lem (aux_sym_5024 : weierstrassPrimeDef_18) (aux_sym_7917 : weierstrassPrimeDef_48) (d : ℕ) :
    ∀ (n : ℕ) (W : WeierstrassCurve ℤ_[p]), 1 ≤ n → HasStarOrdersInternal W n → W.Δ ≠ 0 →
      W.Δ.valuation < n + d →
      ∃ (W' : WeierstrassCurve ℤ_[p]) (k : ℕ), AuxNs3178 W W' ∧
        weierstrassDef_58 W' (.ctor_5 (k + 1)) := by
  induction d with
  | zero =>
    intro n W hn hW hΔ aux_sym_6589
    have := (aux_iff_lem_1241 hΔ _).1 (aux_sym_7917 p W n hn hW).1
    omega
  | succ d ih =>
    intro n W hn hW hΔ aux_sym_6589
    by_cases ht : SatisfiesStarConditionInternal W n
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact ⟨W, k, of_weierstrass_lem_18 W, hW, ht⟩
    · obtain ⟨W', hW', h_step_42611⟩ := aux_sym_5024 p W n hn hW ht
      have h_step_49070 := eq_of_weierstrass_lem_60 hW'
      obtain ⟨W'', k, h_step_36139, hk⟩ :=
        ih (n + 1) W' (by omega) h_step_42611 (by rwa [h_step_49070]) (by rw [h_step_49070]; omega)
      exact ⟨W'', k, of_weierstrass_lem_45 hW' h_step_36139, hk⟩

theorem aux_lem_10797 : auxDef_957 := by
  intro hcusp h_step_37622 aux_sym_5102 aux_sym_5024 aux_sym_7917 p _ W hΔ
  have aux_sym_4336 : ∀ W' : WeierstrassCurve ℤ_[p], AuxNs3178 W W' → ∀ κ, weierstrassDef_58 W' κ →
      ∃ W'' : WeierstrassCurve ℤ_[p], AuxNs3178 W W'' ∧
        ((∃ κ, weierstrassDef_58 W'' κ) ∨ AuxNs631 W'' 1 2 3 4 6) :=
    fun W' h κ hκ => ⟨W', h, Or.inl ⟨κ, hκ⟩⟩
  by_cases h_step_5457 : (p : ℤ_[p]) ∣ W.Δ ∧ (p : ℤ_[p]) ∣ W.c₄
  swap
  · refine aux_sym_4336 W (of_weierstrass_lem_18 W) (.ctor_4 W.Δ.valuation)
      ⟨(aux_iff_lem_1241 hΔ _).2 le_rfl, by rw [aux_iff_lem_1241 hΔ]; omega, ?_⟩
    by_contra! h
    exact h_step_5457 ⟨by simpa using (aux_iff_lem_1241 hΔ 1).2 (by omega), h.2⟩
  obtain ⟨W₁, h₁, hc⟩ := hcusp p W h_step_5457.1 h_step_5457.2
  by_cases h₆ : (p : ℤ_[p]) ^ 2 ∣ W₁.a₆
  swap
  · exact aux_sym_4336 W₁ h₁ .ctor_8 ⟨hc, h₆⟩
  by_cases h₈ : (p : ℤ_[p]) ^ 3 ∣ W₁.b₈
  swap
  · exact aux_sym_4336 W₁ h₁ .ctor_9 ⟨hc, h₆, h₈⟩
  by_cases h_step_44475 : (p : ℤ_[p]) ^ 3 ∣ W₁.b₆
  swap
  · exact aux_sym_4336 W₁ h₁ .ctor_3 ⟨hc, h₆, h₈, h_step_44475⟩
  obtain ⟨W₂, h₂, ho₂⟩ := h_step_37622 p W₁ hc h₆ h₈ h_step_44475
  replace h₂ := of_weierstrass_lem_45 h₁ h₂
  by_cases hd : (p : ℤ_[p]) ^ 7 ∣ aux_sym_4929 W₂
  swap
  · exact aux_sym_4336 W₂ h₂ (.ctor_5 0) ⟨ho₂, hd⟩
  obtain ⟨W₃, h₃, h_step_25702⟩ := (aux_sym_5102 p W₂).1 ho₂ hd
  replace h₃ := of_weierstrass_lem_45 h₂ h₃
  have h_step_29138 : W₃.Δ = W.Δ := eq_of_weierstrass_lem_60 h₃
  by_cases ha₂ : (p : ℤ_[p]) ^ 2 ∣ W₃.a₂
  swap
  · obtain ⟨h_step_51886, k, h₄, hk⟩ := weierstrass_ne_zero_lem aux_sym_5024 aux_sym_7917 W.Δ.valuation 1 W₃ le_rfl
      ⟨h_step_25702, ha₂⟩ (by rwa [h_step_29138]) (by rw [h_step_29138]; omega)
    exact aux_sym_4336 h_step_51886 (of_weierstrass_lem_45 h₃ h₄) _ hk
  have h_step_11165 : AuxNs631 W₃ 1 2 2 3 4 := ⟨h_step_25702.1, ha₂, h_step_25702.2.2⟩
  by_cases hb : (p : ℤ_[p]) ^ 5 ∣ W₃.b₆
  swap
  · exact aux_sym_4336 W₃ h₃ .ctor ⟨h_step_11165, hb⟩
  obtain ⟨h_step_51886, h₄, h_step_7109⟩ := (aux_sym_5102 p W₃).2 h_step_11165 hb
  replace h₄ := of_weierstrass_lem_45 h₃ h₄
  by_cases h_step_19746 : (p : ℤ_[p]) ^ 4 ∣ h_step_51886.a₄
  swap
  · exact aux_sym_4336 h_step_51886 h₄ .ctor_2 ⟨h_step_7109, h_step_19746⟩
  have h_step_24705 : AuxNs631 h_step_51886 1 2 3 4 5 :=
    ⟨h_step_7109.1, h_step_7109.2.1, h_step_7109.2.2.1, h_step_19746, h_step_7109.2.2.2.2⟩
  by_cases h_step_40617 : (p : ℤ_[p]) ^ 6 ∣ h_step_51886.a₆
  swap
  · exact aux_sym_4336 h_step_51886 h₄ .ctor_10 ⟨h_step_24705, h_step_40617⟩
  exact ⟨h_step_51886, h₄, Or.inr ⟨h_step_7109.1, h_step_7109.2.1, h_step_7109.2.2.1, h_step_19746, h_step_40617⟩⟩

end AuxNs3019.AuxNs531
