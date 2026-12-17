import Proofs.Measure.MeasureIntermediateFieldMvpoly9
import Proofs.MvPolynomial.MvpolyMatrixDetLe34
import Proofs.MvPolynomial.MvpolyMatrixFilter4
import Proofs.MvPolynomial.MvpolyMatrixRingHom38
import Proofs.MvPolynomial.MvpolyMatrixExp2
import Proofs.Matrix.MatrixDetComplexLe15
import Proofs.General.AuxLemmas1469

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_7188.H.X
open W aux_sym_4729 aux_sym_4729.AuxNs4961 aux_sym_4729.aux_sym_5247
theorem aux_le_lem_7715 {R : ℕ} (aux_sym_8675 : aux_sym_6058 R) (bs' : auxDef_369) (aux_sym_2103 : complexDef_243) (pr : aux_sym_10278.compactDef_4) (aux_sym_9054 : mvpolyIdealComplexDef_3) (aux_sym_3501 : derivationDef_32) (sc : detComplexDerivDef) (aux_sym_7980 : auxDef_6107) (tb : measureMvpolyComplexDef)
    (aux_sym_5928 : auxDef_10081) (sd : complexDerivDef_6) {n : ℕ} (h : n ≤ R) : ∃ c ≤ A 114 R, aux_sym_5247.aux_sym_2926 (fun h : detComplexLogDef => h n) c :=
  have aux_sym_638 := F.aux_le_lem_6083 aux_sym_8675 aux_sym_2103 h
  aux_decl_311 (j := 2) (k := 112) (AuxNs2729.aux_le_lem_6669 (aux_sym_7269 aux_sym_8675) aux_sym_7980 (aux_decl_311 (j := 30) (k := 82) (aux_lem_21659 (aux_sym_7269 aux_sym_8675) aux_sym_2103 aux_sym_3501 (aux_sym_151 h)
    (fun e l => (AuxNs6833.aux_le_lem_9508 aux_sym_8675 aux_sym_9078.F.aux_lem_3728 tb (l.trans h)).imp fun _ p => ⟨p.1.trans (Nat.cast_le.2 (aux_le_lem_8047 (by decide))), p.2⟩)
    (aux_sym_4565 (aux_sym_7376.aux_le_lem_9978 aux_sym_8675 (AuxNs4961.aux_sym_2745 (j := 0) aux_sym_8675 (by decide)))) (aux_sym_4565 aux_sym_638) (fun e l => aux_sym_4565 (Y.aux_le_lem_5254 aux_sym_8675 tb (l.trans h)))
    (aux_decl_311 (j := 21) (k := 61) (aux_sym_7296.aux_le_lem_4563 (aux_sym_7269 aux_sym_8675) bs' aux_sym_2103 pr aux_sym_9054 (aux_sym_3159.aux_sym_5950 aux_sym_2103 pr sc) (aux_sym_151 h)
      (fun e l => aux_sym_4565 (LT.A.aux_sym_6157.aux_le_lem_2619 aux_sym_8675 aux_lem_28678 (AuxNs4961.aux_sym_2745 (j := 0) aux_sym_8675 (by norm_num)) (l.trans h))) (aux_sym_4565 (K.aux_le_lem_6316 aux_sym_8675 bs' aux_sym_2103 pr aux_sym_9054 aux_sym_5928 sd h)) (aux_sym_4565 aux_sym_638)
      fun e l => aux_decl_311 (j := 60) (k := 1) (Y.aux_le_lem_4607 (aux_sym_7269 aux_sym_8675) (aux_sym_151 (l.trans h)) (AuxNs4961.ad (j := 0) aux_sym_8675 (l.trans h) (AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)))))))))
end aux_sym_6671.aux_sym_7188.H.X
