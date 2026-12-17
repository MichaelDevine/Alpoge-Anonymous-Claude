module
public import Proofs.Measure.MeasureGaloisNumberField339

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1960
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem aux_lem_12915 {g : aux_sym_6503} {i j : ℕ} (h : i < j) {μ : ℝ} (hi : μ ∈ g.aux_sym_2084 i)
    (hj : μ ∈ g.aux_sym_2084 j) : False := by
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hi hj
  have hij : (i : ℝ) + 1 ≤ j := by
    have := Nat.succ_le_of_lt h
    exact_mod_cast this
  have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := mul_le_mul_of_nonneg_right hij g.fld_2681.le
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.fld_2271.le
  linarith [hi.2, hj.1]

private theorem of_nnreal_lem_171 {g : aux_sym_6503} (T : ℝ) {a : ℕ → ℝ → ℝ≥0} (h : g.AuxNs4445 a) :
    (logDef_70 g T).AuxNs4445 a := by
  obtain ⟨h1, h2⟩ := h
  have hz : ∀ m μ i, g.K ≤ i → μ ∈ g.aux_sym_2084 i → a m μ = 0 := by
    intro m μ i hi hμ
    refine h2 m μ fun j hj h_step_14393 => ?_
    exact aux_lem_12915 (lt_of_lt_of_le hj hi) h_step_14393 hμ
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => h2 m μ fun i hi => hμ i ?_⟩
  · by_cases hK : i < g.K
    · exact h1 m i hK μ hμ μ' hμ'
    · rw [hz m μ i (not_lt.mp hK) hμ, hz m μ' i (not_lt.mp hK) hμ']
  · exact lt_of_lt_of_le hi (Nat.le_add_right _ _)

theorem le_of_alg_hom_finset_lem_2 (g : aux_sym_6503) (T : ℝ) (σ : L ≃ₐ[ℚ] L) (n : ℕ) (hn : 1 ≤ n) (κ : Type) (Ps : Finset (aux_sym_360 L))
    (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (h_step_30186 : ∀ α i, (S α).f i ≤ n)
    (hbelow : ∀ α i, iA α ≤ i → (S α).f i = 0) (i : finsetDef_376 κ Ps n × (L ≃ₐ[ℚ] L)) :
    AuxNs5949 n (algHomNnrealFinsetDef_2 g σ n iA aux_sym_6470 S i) ∧ (logDef_70 g T).AuxNs4445 (algHomNnrealFinsetDef_2 g σ n iA aux_sym_6470 S i) ∧
      ∀ m μ, algHomNnrealFinsetDef_2 g σ n iA aux_sym_6470 S i m μ ≤ 1 := by
  have hgen : ∀ AuxStruct242 : AuxNs38 g, (∀ k, AuxStruct242.f k ≤ n) →
      AuxNs5949 n AuxStruct242.aux_sym_3831 ∧ (logDef_70 g T).AuxNs4445 AuxStruct242.aux_sym_3831 ∧ ∀ m μ, AuxStruct242.aux_sym_3831 m μ ≤ 1 :=
    fun AuxStruct242 h => ⟨AuxStruct242.aux_lem_32991 h, of_nnreal_lem_171 T AuxStruct242.aux_lem_25197, AuxStruct242.aux_le_lem_2961⟩
  obtain ⟨γ, τ'⟩ := i
  cases γ with
  | inl α =>
    simp only [algHomNnrealFinsetDef_2]
    refine hgen _ fun k => ?_
    simp only [algHomDef_44, aux_sym_6503.aux_sym_4361]
    have h1 := h_step_30186 α k
    rcases Nat.lt_or_ge k (iA α) with hk | hk
    · split_ifs <;> omega
    · have h2 := hbelow α k hk
      split_ifs <;> omega
  | inr x =>
    by_cases hσ : σ = 1
    · simp only [algHomNnrealFinsetDef_2, if_pos hσ]
      refine ⟨⟨fun _ => ?_, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
        ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩
      exact measurable_const
    · simp only [algHomNnrealFinsetDef_2, if_neg hσ]
      refine hgen _ fun k => ?_
      obtain ⟨h1, h2, h3⟩ := eq_zero_of_alg_hom_lem_19 g hσ n (iA x.2.1) (aux_sym_6470 x.2.1) (aux_sym_8334 g (iA x.2.1) (aux_sym_1974 x.1.1))
        (S x.2.1) (h_step_30186 x.2.1) (x.2.2.1 + 1) k
      by_cases e1 : τ' = σ
      · rw [e1]; exact h1
      · by_cases e2 : τ' = 1
        · rw [e2]; exact h2.trans hn
        · rw [h3 τ' e2 e1]; exact Nat.zero_le n

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1960
