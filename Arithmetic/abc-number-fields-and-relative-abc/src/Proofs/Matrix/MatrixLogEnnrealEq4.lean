import Proofs.Measure.MeasureIntegralNumberField10

open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3510
open aux_sym_4249 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

private theorem aux_eq_lem_9675 (A : AuxStruct6) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.aux_sym_2528 q (S ⊓ S') = A.B.aux_sym_2528 q S ⊓ A.B.aux_sym_2528 q S' := by
  classical
  simpa only [AuxNs5586.matrix_eq_lem_242, AuxStruct26.Sub.aux_lem_27450] using A.B.aux_sym_4424 q 1 S S'

private theorem matrix_lem_48 (A : AuxStruct6) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.matrixEnnrealNnrealDef_2 q (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.aux_sym_6126 S') =
      (A.B.pl q).T.rel (A.B.aux_sym_2528 q (S ⊔ S')) (A.B.aux_sym_2528 q S ⊔ A.B.aux_sym_2528 q S') := by
  have cast : aux_sym_9362 A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [AuxNs4244.matrixEnnrealNnrealDef_2, cast, A.B.fld_2377, AuxStruct26.Sub.matrix_eq_lem_72, AuxStruct26.Sub.aux_lem_78]

private theorem aux_ne_lem_75 (A : AuxStruct6) (q : Nat.Primes) {S S' : A.M.Sub Unit} (hS : A.AuxNs457 S)
    (hS' : A.AuxNs457 S') : (A.B.pl q).T.rel (A.B.aux_sym_2528 q (S ⊔ S')) (A.B.aux_sym_2528 q S ⊔ A.B.aux_sym_2528 q S') ≠ ∞ := by
  have h := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.aux_sym_6126 S')
      (AuxStruct26.AuxNs457.aux_sym_6126 hS hS')
  have hq : ENNReal.ofReal (Real.log q) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast q.2.one_lt))).ne'
  rw [← matrix_lem_48]
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h q (by rw [htop, ENNReal.mul_top hq])

theorem aux_lem_16508 : auxDef_10929 := by
  intro A q S S' n hS hS'
  simp only [AuxNs4244.aux_sym_7820, AuxNs4244.auxDef_9267, aux_eq_lem_9675]
  exact aux_sym_223.aux_le_lem_8383 (A.B.fld_288 q S).1 (A.B.fld_288 q S').1 (A.B.fld_288 q _).1
    ((A.B.aux_sym_2528 q).mono.le_map_sup S S') (aux_ne_lem_75 A q hS hS') n.pt.2

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3510
