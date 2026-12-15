import Proofs.WittSubspace.WittSubspaceNs392WittSubspaceEqPart4
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22

namespace Arithmetic2.WittSubspaceNs392
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

section
variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem coeff_mem_lem_146 (g : ℕ → ℤ) {u : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ}
    (hu : ∀ v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)), u v = g v.1.2) (l : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K l).coeff j ∈ (WittJetPolynomials.mvpolyPolyDef_300 K u).F (g j) := by
  rw [WittSubspaceNs882.witt_coeff_eq_lem_34 (dep := primeDef_54 2 (m + 1)) (l := l) (Nat.lt_succ_of_le hj)]
  convert WittJetPolynomials.polynomial_rings_mem_lem_580 (R := K) u (WittSubspaceNs882.wittSubspaceDef_22 l j (Nat.lt_succ_of_le hj)) using 2
  exact (hu (WittSubspaceNs882.wittSubspaceDef_22 l j (Nat.lt_succ_of_le hj))).symm

private theorem coeff_mem_of_witt_matrix_lem_12 [Fact p.Prime]
    (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (u : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ) (γ : ℤ)
    (hu : ∀ v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) (v : ConvexMeasureNs106 (primeDef_54 2 (m + 1))) :
    (WittJetPolynomials.arithmeticAction B' (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (WittJetPolynomials.mvpolyPolyDef_300 K u).F (u v) := by
  rw [hu v]
  exact WittJetPolynomials.LinearRecurrenceNs54.arithmeticAction (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 u c) B'
    (fun l j hj => coeff_mem_lem_146 (fun j => γ * (p : ℤ) ^ j) hu l hj) v.1.1 v.1.2
    (Nat.lt_succ_iff.mp v.2)

private theorem coeff_mem_of_witt_matrix_lem_8 [Fact p.Prime] [CharP K p]
    (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (u : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ)
    (hu : ∀ v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)), u v = v.1.2 * (p : ℤ) ^ v.1.2) (v : ConvexMeasureNs106 (primeDef_54 2 (m + 1))) :
    (WittJetPolynomials.arithmeticAction B' (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (WittJetPolynomials.mvpolyPolyDef_300 K u).F (u v) := by
  have h := WittJetPolynomials.WittSubspaceNs982.arithmeticAction (S := CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (γ := 0) (WittJetPolynomials.mono_mem_lem_14 u)
    (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 u c) B'
    (fun l j hj => by simpa only [zero_add] using
      coeff_mem_lem_146          (p := p) (fun j : ℕ => (j : ℤ) * (p : ℤ) ^ j) hu l hj) v.1.1 v.1.2
    (Nat.lt_succ_iff.mp v.2)
  rwa [zero_add, ← hu] at h

end

theorem witt_subspace_le_lem_1050 : IsWittMatrixPrimeLePred := by
  intro p _ K _ _ m B' a b hb
  have hle (u : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ) (γ : ℤ)
      (hu : ∀ v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) :
      Finsupp.weight u b ≤ Finsupp.weight u a :=
    supp_le_of_coeff_lem (coeff_mem_of_witt_matrix_lem_12 B' u γ hu) a b hb
  have mvpoly_poly_ideal_exists_lem_42 := hle (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) 1 fun v => by push_cast; ring
  have h_step_hyp_8128 := hle (fun v => -1 * ((p ^ v.1.2 : ℕ) : ℤ)) (-1) fun v => by push_cast; ring
  rw [WittJetPolynomials.supp_sum_mem_lem_52 (w := fun v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) => p ^ v.1.2),
    WittJetPolynomials.supp_sum_mem_lem_52 (w := fun v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) => p ^ v.1.2)] at mvpoly_poly_ideal_exists_lem_42
  rw [witt_subspace_eq_lem_736, witt_subspace_eq_lem_736] at h_step_hyp_8128
  refine ⟨?_, ?_⟩
  · rw [witt_subspace_eq_lem_2200, witt_subspace_eq_lem_2200, WittSubspaceNs404.wt, WittSubspaceNs404.wt]
    omega
  · have hu (v : ConvexMeasureNs106 (primeDef_54 2 (m + 1))) :
        ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ) = v.1.2 * (p : ℤ) ^ v.1.2 := by push_cast; ring
    have h := supp_le_of_coeff_lem (coeff_mem_of_witt_matrix_lem_8 B' _ hu) a b hb
    rwa [WittJetPolynomials.supp_sum_mem_lem_52, WittJetPolynomials.supp_sum_mem_lem_52, Nat.cast_le] at h

end Arithmetic2.WittSubspaceNs392
