module
public import Proofs.Polynomial.PolyMatrixDet28

@[expose] public section

namespace AuxNs3019.AuxNs273

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

theorem AuxNs6298.matrix_zmod_le_lem_2 (aux_sym_5952 : AuxNs6298 J) (hp : p ≠ 2) {k : ℕ} (hk : 0 < k) (hkp : k < p) :
    (Finset.univ.filter fun t : ZMod p => matrixZmodDef_25 ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k)).card ≤ k - 1 := by
  obtain ⟨P, Q, aux_sym_8921, hcoeff, aux_sym_5406⟩ := AuxNs6298.aux_lem_346 aux_sym_5952 k
  have aux_sym_6142 : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact absurd (Nat.le_of_dvd hk h) (by omega)
  have hQ : Q ≠ 0 := by
    rintro rfl
    exact aux_sym_6142 (by simpa using hcoeff.symm)
  have hsub : (Finset.univ.filter fun t : ZMod p =>
      matrixZmodDef_25 ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k)) ⊆ Q.roots.toFinset := by
    intro t ht
    obtain ⟨c, hc⟩ := (Finset.mem_filter.mp ht).2
    rw [aux_sym_5406] at hc
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ, Polynomial.IsRoot.def]
    by_contra aux_sym_8036
    have h_step_38694 := eq_sub_of_add_eq' hc
    refine AuxNs6298.aux_lem_28202 aux_sym_5952 hp ⟨(Q.eval t)⁻¹ * (c - P.eval t), ?_⟩
    rw [mul_smul, sub_smul, ← h_step_38694, smul_smul, inv_mul_cancel₀ aux_sym_8036, one_smul]
  calc _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card Q.roots := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ k - 1 := aux_sym_8921

end AuxNs3019.AuxNs273
