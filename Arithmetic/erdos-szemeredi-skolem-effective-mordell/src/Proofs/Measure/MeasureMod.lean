import Proofs.General.AuxLemmas403
import Proofs.Matrix.MatrixComplexNorm2
import Proofs.Derivation.DerivationMvpolyPoly13
import Proofs.NumberField.NumberFieldMvpolyRingHom
import Proofs.Matrix.MatrixDetLinearMap
import Proofs.Matrix.MatrixRingHomAlgHomExists
import Proofs.Matrix.MatrixAlgHomFinset
import Proofs.Matrix.MatrixDetIdealEq
import Proofs.Matrix.MatrixDetSubmodule26
import Proofs.Matrix.MatrixSubmoduleRingHomEq4
import Proofs.MvPolynomial.MvpolyPolyLinIndep
import Proofs.Derivation.DerivationMvpolyMatrix7
import Proofs.MvPolynomial.MvpolyMatrixDet116
import Proofs.NumberField.NumberFieldMvpolyMatrixLe11
import Proofs.General.AuxLemmas537
import Proofs.Measure.MeasureDerivationMvpolyLe2
import Proofs.Polynomial.PolyMatrixComplexDefs2
import Proofs.NumberField.NumberFieldMvpolyFinrankLe17
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixNeZero
import Proofs.MvPolynomial.MvpolyOption
import Proofs.General.AuxLemmas7
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly10
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly2
import Proofs.Matrix.MatrixDetComplex54
import Proofs.MvPolynomial.MvpolyMatrixComplex25
import Proofs.MvPolynomial.MvpolyMatrixComplex16
import Proofs.MvPolynomial.MvpolyMatrixDet83
import Proofs.Derivation.DerivationSubmoduleAlgHom
import Proofs.MvPolynomial.MvpolyPolyIdeal16
import Proofs.General.AuxLemmas336
import Proofs.MvPolynomial.MvpolyIdealCard
import Proofs.MvPolynomial.MvpolyMatrixDetMem2
import Proofs.Matrix.MatrixDetSubmodule24
import Proofs.Derivation.DerivationMvpolyRingHomEq5
import Proofs.NumberField.NumberFieldDerivationMvpoly13
import Proofs.Valuation.ValuationMvpolyMatrixEq
import Proofs.General.AuxLemmas191
import Proofs.General.AuxLemmas632
import Proofs.NumberField.NumberFieldMvpolyMatrix60
import Proofs.Polynomial.PolySubmoduleIdeal2
import Proofs.General.AuxLemmas269
import Proofs.General.AuxLemmas558
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq20
import Proofs.General.AuxLemmas412
import Proofs.NumberField.NumberFieldMvpolyMatrix26
import Proofs.MvPolynomial.MvpolyMatrixDet16
import Proofs.MvPolynomial.MvpolyMatrixDetLe8
import Proofs.NumberField.NumberFieldMatrixDetEqZero2

namespace aux_sym_5167.AuxNs2305.AuxNs2522
open aux_sym_5167.aux_sym_6953 aux_sym_5167.aux_sym_6953.AuxNs6656 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2305.AuxNs6858 aux_sym_5167.AuxNs2305.AuxNs3864 AuxNs4304
open scoped Nat

theorem aux_lem_26686 : AuxNs6656.AuxNs5867 where
  aux_sym_8186 := aux_lem_6251
  diagonal := aux_lem_26708
  invertible := aux_lem_28507
  volume := aux_lem_7319
  form := aux_lem_10653
  fld_2822 := aux_lem_19709
  point := aux_lem_26733
  chain := aux_lem_25697
  minor := aux_lem_14291
  aux_sym_3864 := aux_lem_1831
  aux_sym_9637 := aux_lem_7024
  aux_sym_4531 := aux_lem_11508
  projection := aux_lem_26286
  levelZero := aux_lem_13910
  sections := aux_lem_25155
  kernel := aux_lem_27764
  aux_sym_3533 := aux_lem_23391
  aux_sym_7162 := aux_lem_21520
  step := aux_decl_945
  all := aux_lem_4592
  evaluation := aux_lem_4209
  aux_sym_1687 := aux_sym_1687
  aux_sym_7831 := aux_lem_13232
  shape := aux_lem_6800
  change := aux_lem_17034
  flat := aux_lem_10381
  rank := aux_lem_14935
  fld_2119 := aux_lem_20293
  roots := aux_lem_2806
  positivity := aux_lem_24058
  aux_sym_2536 := aux_lem_22554
  sized := aux_lem_4468
  aux_sym_10073 := aux_sym_10073
  fld_388 := aux_lem_25886
  aux_sym_900 := aux_lem_23707
  complex := aux_lem_19055
  points := aux_lem_21852
  top := aux_lem_22647

def auxDef_11843 : ℕ → ℕ → ℕ := auxDef_823 auxDef_7932 auxDef_7623

theorem aux_lem_42 : auxDef_125 auxDef_11843 :=
  aux_lem_5555 aux_lem_21742 aux_lem_23570 aux_lem_15650 (aux_lem_26178 aux_lem_30930 aux_lem_19047)
    (aux_lem_16814 aux_lem_19047) _ _ (aux_lem_2534 aux_lem_30930) aux_lem_7731

theorem aux_le_lem_10669 (g n : ℕ) : auxDef_11843 g n ≤ ack 6 (g + n + 5) := by
  have h := aux_lem_22480 (le_refl 4)
  rw [Nat.add_comm _ 5]
  refine (aux_le_lem_10349 (c := 100) le_rfl ?_ (by omega)).trans (aux_le_lem_1409 5 5 _)
  generalize (ack 4)^[5] = H at h
  have h₁ := aux_le_lem_8952 h g n
  have h₂ := (aux_le_lem_1420 h g).trans (h.aux_sym_3857 le_rfl (Nat.le_add_right g n))
  have hg : g ≤ H^[0] (g + n) := Nat.le_add_right g n
  have hn : n ≤ H^[0] (g + n) := Nat.le_add_left n g
  unfold auxDef_11843 auxDef_823
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_le_lem_3532 h | apply h.aux_sym_266
    | apply h.aux_sym_351 | apply h.aux_sym_32 | apply h.aux_le_lem_55

theorem aux_lem_31460 : numberFieldMatrixFinrankDef_2 (auxDef_3827 auxDef_11843) fun g n M d => ack 23 (g + n + M + d + 5) :=
  aux_lem_8039 aux_lem_26686 aux_lem_42

theorem aux_lem_8926 : numberFieldMatrixFinrankDef_2 (fun g n => (ack 9 (g + n + 5))!) fun g n M d => ack 23 (g + n + M + d + 5) :=
  fun g n => ⟨Nat.factorial_pos _, fun M hM hd => (aux_lem_31460 g n).2 M hM
    ((Nat.dvd_factorial (aux_lem_31460 g n).1 (aux_le_lem_274 aux_le_lem_10669 g n)).trans hd)⟩

end aux_sym_5167.AuxNs2305.AuxNs2522
