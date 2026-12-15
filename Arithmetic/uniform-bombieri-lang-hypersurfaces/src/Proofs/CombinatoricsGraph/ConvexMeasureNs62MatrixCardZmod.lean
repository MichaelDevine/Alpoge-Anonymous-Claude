module
public import Proofs.CoreArithmetic.ConvexMeasureNs62MatrixDetZmod

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

theorem MatrixLinearNs2686.matrix_card_zmod_le_lem (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) (hp : p ≠ 2) {k : ℕ} (hk : 0 < k) (hkp : k < p) :
    (Finset.univ.filter fun t : ZMod p => IsZmodMatrixZmodExistsPred ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k)).card ≤ k - 1 := by
  obtain ⟨P, Q, IsPolyCoeffNatDegLePred6, hcoeff, deriv_coeff_nat_deg_le_lem_6⟩ := MatrixLinearNs2686.mvpoly_poly_sum_exists_lem matrix_eq_zero_lem_168 k
  have core_arithmetic_exists_lem_758 : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact absurd (Nat.le_of_dvd hk h) (by omega)
  have hQ : Q ≠ 0 := by
    rintro rfl
    exact core_arithmetic_exists_lem_758 (by simpa using hcoeff.symm)
  have hsub : (Finset.univ.filter fun t : ZMod p =>
      IsZmodMatrixZmodExistsPred ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k)) ⊆ Q.roots.toFinset := by
    intro t ht
    obtain ⟨c, hc⟩ := (Finset.mem_filter.mp ht).2
    rw [deriv_coeff_nat_deg_le_lem_6] at hc
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ, Polynomial.IsRoot.def]
    by_contra coeff_ne_zero_of_val_lem
    have h_le_hyp_10838 := eq_sub_of_add_eq' hc
    refine MatrixLinearNs2686.zmod_ne_zero_lem_124 matrix_eq_zero_lem_168 hp ⟨(Q.eval t)⁻¹ * (c - P.eval t), ?_⟩
    rw [mul_smul, sub_smul, ← h_le_hyp_10838, smul_smul, inv_mul_cancel₀ coeff_ne_zero_of_val_lem, one_smul]
  calc _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card Q.roots := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ k - 1 := IsPolyCoeffNatDegLePred6

end Corollaries.ConvexMeasureNs62
