import Proofs.NumberField.NumberFieldPolyFinrankLe26

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Polynomial aux_sym_5167.D

variable {F : Type} [Field F] [NumberField F]

theorem coeff_ne_zero_lem_8 (hb : AuxNs866) (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F) :
    ∃ m : 𝓞 F, m ≠ 0 ∧ aux_sym_5167.aux_sym_349.aux_sym_2211 m ≤ numberFieldDef_65 G α β lam + 2 * aux_sym_7889 F ∧
      (∀ i e, ∃ y : 𝓞 F, (y : F) = m * (G.coeff i).coeff e ∧
        aux_sym_5167.aux_sym_349.aux_sym_2211 y ≤ numberFieldDef_65 G α β lam + 2 * aux_sym_7889 F) ∧
      (∀ e, ∃ y : 𝓞 F, (y : F) = m * lam.coeff e ∧ aux_sym_5167.aux_sym_349.aux_sym_2211 y ≤ numberFieldDef_65 G α β lam + 2 * aux_sym_7889 F) ∧
      (∃ y : 𝓞 F, (y : F) = m * α ∧ aux_sym_5167.aux_sym_349.aux_sym_2211 y ≤ numberFieldDef_65 G α β lam + 2 * aux_sym_7889 F) ∧
      (∃ y : 𝓞 F, (y : F) = m * β ∧ aux_sym_5167.aux_sym_349.aux_sym_2211 y ≤ numberFieldDef_65 G α β lam + 2 * aux_sym_7889 F) := by
  classical
  set B := numberFieldDef_65 G α β lam + 2 * aux_sym_7889 F with h_step_18648
  have hB0 : 0 ≤ B := by
    have := aux_le_lem_3711 G α β lam
    have := aux_le_lem_6563 (F := F)
    linarith
  let x : ((Σ _ : ℕ, Fin 2 →₀ ℕ) ⊕ ((Fin 2 →₀ ℕ) ⊕ Fin 2)) → F :=
    Sum.elim (fun p => (G.coeff p.1).coeff p.2) (Sum.elim lam.coeff ![α, β])
  let s := (G.support.sigma fun i => (G.coeff i).support).disjSum (lam.support.disjSum (Finset.univ : Finset (Fin 2)))
  have hsum : ∑ k ∈ s, aux_sym_4157.ht (x k) = numberFieldDef_65 G α β lam := by
    simp only [s, x, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Finset.sum_sigma, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold numberFieldDef_65 coeffSumDef mvpolyCoeffSumDef
    ring
  obtain ⟨m, y, hm0, hml, hy⟩ := hb F _ s x
  rw [hsum] at hml hy
  have h0 : aux_sym_5167.aux_sym_349.aux_sym_2211 (0 : 𝓞 F) = 0 := by
    simp [aux_sym_5167.aux_sym_349.aux_sym_2211, aux_sym_5167.D.AuxNs6858.aux_eq_zero_lem_58]
  have aux_sym_6647 : ∀ z : F, z = 0 → ∃ y : 𝓞 F, (y : F) = m * z ∧ aux_sym_5167.aux_sym_349.aux_sym_2211 y ≤ B := fun z hz =>
    ⟨0, by rw [hz, mul_zero]; rfl, by rw [h0]; exact hB0⟩
  refine ⟨m, hm0, hml, fun i e => ?_, fun e => ?_, ?_, ?_⟩
  · by_cases hmem : (⟨i, e⟩ : Σ _ : ℕ, Fin 2 →₀ ℕ) ∈ G.support.sigma fun i => (G.coeff i).support
    · exact ⟨y (Sum.inl ⟨i, e⟩), hy _ (Finset.inl_mem_disjSum.2 hmem)⟩
    · refine aux_sym_6647 _ ?_
      simp only [Finset.mem_sigma, Polynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_and_or,
        not_not] at hmem
      rcases hmem with h | h
      · rw [h]; rfl
      · exact h
  · by_cases hmem : e ∈ lam.support
    · exact ⟨y (Sum.inr (Sum.inl e)), hy _ (Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.2 hmem))⟩
    · exact aux_sym_6647 _ (by rwa [MvPolynomial.mem_support_iff, not_not] at hmem)
  · exact ⟨y (Sum.inr (Sum.inr 0)), hy _ (Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_univ _)))⟩
  · exact ⟨y (Sum.inr (Sum.inr 1)), hy _ (Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_univ _)))⟩

end aux_sym_5167.aux_sym_10058
