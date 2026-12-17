import Proofs.General.AuxModule69

noncomputable section

namespace aux_sym_5167.AuxNs6225.Val.AuxNs4404

open Module AuxNs6291 IntermediateField Polynomial
open scoped Classical

theorem aux_sym_10227 {k L : Type} [Field k] [Field L] [Algebra k L] [AuxNs699 k L] (hC : AuxNs2638)
    (P : aux_sym_9762 k L) {t : L} {c : k} (ht : P.aux_decl_218 1 (t - algebraMap k L c)) (p : k[X]) :
    P.val (aeval t p) = p.eval c := by
  have aux_sym_9449 : P.aux_decl_218 0 t := by
    have h2 : t = (t - algebraMap k L c) + algebraMap k L c := by ring
    rw [h2]
    exact hC.aux_sym_3120 k L P 0 _ _ (P.aux_lem_27824 (by norm_num) ht) (P.aux_sym_1816 hC.fld_124 c)
  have hq : ∀ q : k[X], P.aux_decl_218 0 (aeval t q) := by
    intro q
    induction q using Polynomial.induction_on with
    | C a => simpa using P.aux_sym_1816 hC.fld_124 a
    | add p q hp hq => simpa using hC.aux_sym_3120 k L P 0 _ _ hp hq
    | monomial n a h =>
      have := P.aux_sym_1014 hC.aux_sym_7194 h aux_sym_9449
      simpa [pow_succ, mul_assoc] using this
  apply P.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926
  have hp : p = C (p.eval c) + (X - C c) * (p /ₘ (X - C c)) := by
    conv_lhs => rw [← modByMonic_add_div p (X - C c), modByMonic_X_sub_C_eq_C_eval]
  have he : aeval t p - algebraMap k L (p.eval c) =
      (t - algebraMap k L c) * aeval t (p /ₘ (X - C c)) := by
    conv_lhs => rw [hp]
    simp
  rw [he]
  simpa using P.aux_sym_1014 hC.aux_sym_7194 ht (hq _)

end aux_sym_5167.AuxNs6225.Val.AuxNs4404
