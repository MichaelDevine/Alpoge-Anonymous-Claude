import Proofs.MvPolynomial.MvpolyMatrixDet245
import Proofs.MvPolynomial.MvpolyMatrixDet192
import Proofs.Matrix.MatrixLinearMapComplex13

set_option autoImplicit false
namespace aux_sym_4729.AuxNs475.AuxNs4441

theorem aux_sym_10543 (aux_sym_4440 : auxDef_9806) : detDef := fun s ζ R a n q m f G G' T κ hR hm hN hA hM hS hκ hΓ => by
  have h := aux_lem_31813 (a := a) id Function.injective_id
  have r : 16 ≤ R := le_trans (by norm_num) hR
  have ha := hM.dim.1
  have hB : 16 * R ≤ A 3 R := by
    have h1 := aux_sym_6438 ((AuxNs6402.A.aux_lem_12351.2.2 0 0 R 0).2.2 r)
    have h2 : A 1 R ≤ A 3 R := ack_mono_right 6 ((lt_ack_right 6 R).trans (lt_ack_right 6 _)).le
    refine le_trans ?_ (h1.trans h2)
    rw [pow_succ]
    exact Nat.mul_le_mul_right R (r.trans (Nat.le_self_pow (by norm_num) R))
  have cd : Fintype.card (Fin a ⊕ Fin a) = a + a := by simp
  obtain ⟨L, -, aux_sym_1247, aux_sym_2187, aux_sym_3490, aux_sym_10256⟩ := aux_sym_216 aux_sym_3620.aux_sym_10360.aux_lem_6998 aux_sym_3620.aux_sym_10360.aux_lem_12314 aux_sym_3620.aux_sym_10360.aux_lem_21743 aux_sym_4440
    (h.up (fun _ => id) (by omega) (aux_sym_3620.AuxNs931.aux_lem_3265 h.aux_sym_9531 (by omega)))
    (aux_sym_3620.aux_sym_10360.aux_lem_663 _ _ (A 3 R) (by omega) (by rw [card_eq_lem_74, cd]; omega)
      (((AuxNs6402.A.aux_lem_12351.1 _ _ _ 0).2.2.2.2.2.2.1 (aux_mem_lem_239 id).1).2.1 _ (by omega))) le_rfl hR hm hN hA hM hS hκ hΓ
  obtain ⟨K, hK⟩ := aux_sym_3620.aux_sym_10360.aux_lem_10676 _ L 14 _ (by omega) (by norm_num) aux_sym_1247 (aux_lem_15865 aux_sym_2187 (by norm_num))
  exact ⟨_, inferInstance, inferInstance, L, K, aux_decl_63 id, by omega, hK, h.aux_sym_5420.continuous, aux_injective_lem_234, h.aux_sym_5923,
    fun i => i.rec aux_sym_3490 fun p => aux_sym_10256 p.1 p.2⟩

end aux_sym_4729.AuxNs475.AuxNs4441
