import Proofs.CoreArithmetic.CoreArithmeticUnitPart46

noncomputable section

namespace Arithmetic2.Parshin.Val.ArtinGaloisNs2050

open Module CoreArithmeticNs3662 IntermediateField Polynomial
open scoped Classical

theorem mvpoly_poly_mem_lem_304 {k L : Type} [Field k] [Field L] [Algebra k L] [MatrixLinearNs232 k L] (hC : LinearRecurrenceNs64)
    (P : Place k L) {t : L} {c : k} (ht : P.suppSumProdDef 1 (t - algebraMap k L c)) (p : k[X]) :
    P.val (aeval t p) = p.eval c := by
  have matrix_linear_exists_lem_1318 : P.suppSumProdDef 0 t := by
    have h2 : t = (t - algebraMap k L c) + algebraMap k L c := by ring
    rw [h2]
    exact hC.artinGaloisDef_482 k L P 0 _ _ (P.sum_mem_lem_1812 (by norm_num) ht) (P.artin_galois_eq_lem_1500 hC.val_fld_270 c)
  have hq : ∀ q : k[X], P.suppSumProdDef 0 (aeval t q) := by
    intro q
    induction q using Polynomial.induction_on with
    | C a => simpa using P.artin_galois_eq_lem_1500 hC.val_fld_270 a
    | add p q hp hq => simpa using hC.artinGaloisDef_482 k L P 0 _ _ hp hq
    | monomial n a h =>
      have := P.matrix_linear_le_lem_176 hC.val_eq_lem_308 h matrix_linear_exists_lem_1318
      simpa [pow_succ, mul_assoc] using this
  apply P.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816
  have hp : p = C (p.eval c) + (X - C c) * (p /ₘ (X - C c)) := by
    conv_lhs => rw [← modByMonic_add_div p (X - C c), modByMonic_X_sub_C_eq_C_eval]
  have he : aeval t p - algebraMap k L (p.eval c) =
      (t - algebraMap k L c) * aeval t (p /ₘ (X - C c)) := by
    conv_lhs => rw [hp]
    simp
  rw [he]
  simpa using P.matrix_linear_le_lem_176 hC.val_eq_lem_308 ht (hq _)

end Arithmetic2.Parshin.Val.ArtinGaloisNs2050
