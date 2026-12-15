import Proofs.WittSubspace.WittSubspaceNs392DefsWittSubspace748

open MvPolynomial

noncomputable section
namespace Arithmetic2.WittSubspaceNs392
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

section IsWittMatrixPrimeLePred
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

omit [Fact p.Prime] in
private theorem coeff_eq_lem_622 (l : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K l).coeff j = X ⟨(l, j), Nat.lt_succ_of_le hj⟩ := by
  simp [threeSiteGhzOrWittVar, primeDef_54, hj]

omit [Fact p.Prime] in
private theorem witt_subspace_mem_lem_192 (u : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ) (γ : ℤ)
    (hu : ∀ v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) (l : Fin 2) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K u) γ m (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K l) := fun j hj => by
  rw [coeff_eq_lem_622 p K m l hj]
  convert WittJetPolynomials.polynomial_rings_mem_lem_580 (R := K) u ⟨(l, j), Nat.lt_succ_of_le hj⟩ using 2
  exact (hu ⟨(l, j), Nat.lt_succ_of_le hj⟩).symm

omit [Fact p.Prime] in
private theorem witt_subspace_prop_lem_482 (u : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ)
    (hu : ∀ v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)), u v = v.1.2 * (p : ℤ) ^ v.1.2) (l : Fin 2) :
    WittJetPolynomials.WittSubspaceNs982 (WittJetPolynomials.mvpolyPolyDef_300 K u) 0 m (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K l) := fun j hj => by
  rw [coeff_eq_lem_622 p K m l hj, zero_add]
  convert WittJetPolynomials.polynomial_rings_mem_lem_580 (R := K) u ⟨(l, j), Nat.lt_succ_of_le hj⟩ using 2
  exact (hu ⟨(l, j), Nat.lt_succ_of_le hj⟩).symm

private theorem supp_le_of_witt_matrix_lem (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (u : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ)
    (hu : ∀ v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)),
      (WittJetPolynomials.arithmeticAction B' (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (WittJetPolynomials.mvpolyPolyDef_300 K u).F (u v))
    (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    ∀ b ∈ (wittMatrixDef_20 p K m B' (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight u a :=
  WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 (WittJetPolynomials.FilteredRingGrading.mvpoly_poly_supp_eq_lem _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 u c) u _ _ _ (fun v _ => hu v)
    fun c hc => by rw [Finset.mem_singleton.1 (support_monomial_subset hc)])

private theorem coeff_mem_of_witt_matrix_lem_18 [CharP K p] (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (u : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ) (hu : ∀ v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)), u v = v.1.2 * (p : ℤ) ^ v.1.2)
    (v : ConvexMeasureNs106 (primeDef_54 2 (m + 1))) :
    (WittJetPolynomials.arithmeticAction B' (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (WittJetPolynomials.mvpolyPolyDef_300 K u).F (u v) := by
  have h := WittJetPolynomials.WittSubspaceNs982.arithmeticAction (S := CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (WittJetPolynomials.mono_mem_lem_14 u) (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 u c) B'
    (witt_subspace_prop_lem_482 p K m u hu) v.1.1 v.1.2 (Nat.lt_succ_iff.mp v.2)
  rwa [zero_add, ← hu] at h

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_2412 (b : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    absDef_436 p b 0 + absDef_436 p b 1 = Finsupp.weight (fun v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) => p ^ v.1.2) b := by
  simp only [absDef_436, Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rcases Fin.exists_fin_two.mp ⟨v.1.1, rfl⟩ with h | h <;> simp [h]

private theorem witt_subspace_eq_lem_404 {σ : Type*} (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← WittJetPolynomials.supp_sum_mem_lem_52]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

end IsWittMatrixPrimeLePred

theorem witt_subspace_le_lem_1050 : IsWittMatrixPrimeLePred := by
  intro p _ K _ _ m B' a b hb
  have hle (u : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ) (γ : ℤ) (hu : ∀ v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) :
      Finsupp.weight u b ≤ Finsupp.weight u a :=
    supp_le_of_witt_matrix_lem p K m B' u (fun v => by
      have h := WittJetPolynomials.LinearRecurrenceNs54.arithmeticAction (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 u c) B' (witt_subspace_mem_lem_192 p K m u γ hu) v.1.1 v.1.2
        (Nat.lt_succ_iff.mp v.2)
      rwa [← hu] at h) a b hb
  have mvpoly_poly_ideal_exists_lem_42 := hle (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) 1 fun v => by push_cast; ring
  have h_step_hyp_8128 := hle (fun v => -((p ^ v.1.2 : ℕ) : ℤ)) (-1) fun v => by push_cast; ring
  rw [WittJetPolynomials.supp_sum_mem_lem_52 (w := fun v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) => p ^ v.1.2),
    WittJetPolynomials.supp_sum_mem_lem_52 (w := fun v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) => p ^ v.1.2)] at mvpoly_poly_ideal_exists_lem_42
  rw [witt_subspace_eq_lem_404, witt_subspace_eq_lem_404] at h_step_hyp_8128
  refine ⟨?_, ?_⟩
  · rw [witt_subspace_eq_lem_2412, witt_subspace_eq_lem_2412]
    omega
  · have hu (v : ConvexMeasureNs106 (primeDef_54 2 (m + 1))) :
        ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ) = v.1.2 * (p : ℤ) ^ v.1.2 := by push_cast; ring
    have h := supp_le_of_witt_matrix_lem p K m B' _ (coeff_mem_of_witt_matrix_lem_18 p K m B' _ hu) a b hb
    rw [WittJetPolynomials.supp_sum_mem_lem_52, WittJetPolynomials.supp_sum_mem_lem_52, Nat.cast_le] at h
    exact h

end Arithmetic2.WittSubspaceNs392
