import Proofs.AbelianHeights.AllDegreesFormFinrankLogLe

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Polynomial Arithmetic2.D

variable {F : Type} [Field F] [NumberField F]

theorem coeff_exists_lem_58 (hb : WittSubspaceNs136) (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F) :
    ∃ m : 𝓞 F, m ≠ 0 ∧ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 m ≤ polynomialRingsDef_362 G α β lam + 2 * finrankLogDef_14 F ∧
      (∀ i e, ∃ y : 𝓞 F, (y : F) = m * (G.coeff i).coeff e ∧
        Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y ≤ polynomialRingsDef_362 G α β lam + 2 * finrankLogDef_14 F) ∧
      (∀ e, ∃ y : 𝓞 F, (y : F) = m * lam.coeff e ∧ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y ≤ polynomialRingsDef_362 G α β lam + 2 * finrankLogDef_14 F) ∧
      (∃ y : 𝓞 F, (y : F) = m * α ∧ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y ≤ polynomialRingsDef_362 G α β lam + 2 * finrankLogDef_14 F) ∧
      (∃ y : 𝓞 F, (y : F) = m * β ∧ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y ≤ polynomialRingsDef_362 G α β lam + 2 * finrankLogDef_14 F) := by
  classical
  set B := polynomialRingsDef_362 G α β lam + 2 * finrankLogDef_14 F with h_step_hyp_21066
  have hB0 : 0 ≤ B := by
    have := mvpoly_poly_le_lem_134 G α β lam
    have := finrank_le_lem_206 (F := F)
    linarith
  let x : ((Σ _ : ℕ, Fin 2 →₀ ℕ) ⊕ ((Fin 2 →₀ ℕ) ⊕ Fin 2)) → F :=
    Sum.elim (fun p => (G.coeff p.1).coeff p.2) (Sum.elim lam.coeff ![α, β])
  let s := (G.support.sigma fun i => (G.coeff i).support).disjSum (lam.support.disjSum (Finset.univ : Finset (Fin 2)))
  have hsum : ∑ k ∈ s, AbcStatement.ht (x k) = polynomialRingsDef_362 G α β lam := by
    simp only [s, x, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Finset.sum_sigma, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold polynomialRingsDef_362 suppCoeffSumDef hP_2
    ring
  obtain ⟨m, y, hm0, hml, hy⟩ := hb F _ s x
  rw [hsum] at hml hy
  have h0 : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by
    simp [Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2, Arithmetic2.D.ConvexMeasureNs2232.witt_subspace_eq_zero_lem_18]
  have witt_subspace_eq_zero_lem_174 : ∀ z : F, z = 0 → ∃ y : 𝓞 F, (y : F) = m * z ∧ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y ≤ B := fun z hz =>
    ⟨0, by rw [hz, mul_zero]; rfl, by rw [h0]; exact hB0⟩
  refine ⟨m, hm0, hml, fun i e => ?_, fun e => ?_, ?_, ?_⟩
  · by_cases hmem : (⟨i, e⟩ : Σ _ : ℕ, Fin 2 →₀ ℕ) ∈ G.support.sigma fun i => (G.coeff i).support
    · exact ⟨y (Sum.inl ⟨i, e⟩), hy _ (Finset.inl_mem_disjSum.2 hmem)⟩
    · refine witt_subspace_eq_zero_lem_174 _ ?_
      simp only [Finset.mem_sigma, Polynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_and_or,
        not_not] at hmem
      rcases hmem with h | h
      · rw [h]; rfl
      · exact h
  · by_cases hmem : e ∈ lam.support
    · exact ⟨y (Sum.inr (Sum.inl e)), hy _ (Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.2 hmem))⟩
    · exact witt_subspace_eq_zero_lem_174 _ (by rwa [MvPolynomial.mem_support_iff, not_not] at hmem)
  · exact ⟨y (Sum.inr (Sum.inr 0)), hy _ (Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_univ _)))⟩
  · exact ⟨y (Sum.inr (Sum.inr 1)), hy _ (Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_univ _)))⟩

end Arithmetic2.AllDegreesForm
