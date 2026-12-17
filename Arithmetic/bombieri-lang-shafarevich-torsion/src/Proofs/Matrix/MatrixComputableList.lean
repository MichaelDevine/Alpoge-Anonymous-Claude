import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Norm.RingHomPrimeNorm2
import Proofs.NumberField.NumberFieldValuationPadicEq
import Proofs.MvPolynomial.MvpolyRingHomComplexMem
import Proofs.Polynomial.PolyMatrixRingHom4
import Proofs.MvPolynomial.MvpolyMatrixRingHom7
import Proofs.NumberField.NumberFieldMod12
import Proofs.NumberField.NumberFieldMatrixLinearMapMem
import Proofs.Scheme.SchemeGaloisIntermediateField
import Proofs.Matrix.MatrixMod15

set_option linter.unusedSectionVars false
open Module Matrix AuxNs2092.K aux_sym_1701 AuxNs1944
noncomputable section
namespace aux_sym_4240.K

def listDef_75 (g r a b : ℕ) : Prop := ∀ i ∈ List.range g,
  (r : ℤ) ∣ 4 * (((b / r ^ g / r ^ i % r : ℕ) : ℤ) - ((a / r ^ g / r ^ i % r : ℕ) : ℤ)) ∧
  (r : ℤ) ∣ 4 * (((b % r ^ g / r ^ i % r : ℕ) : ℤ) - ((a % r ^ g / r ^ i % r : ℕ) : ℤ))

theorem aux_iff_lem_1911 {r : ℕ} (x y : Fin r) : 4 • (((x : ℕ) : ℚ) / r - ((y : ℕ) : ℚ) / r) ∈ AddSubgroup.zmultiples (1 : ℚ) ↔
    (r : ℤ) ∣ 4 * (((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)) := by
  have aux_sym_6612 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 x.pos.ne'
  rw [AddSubgroup.mem_zmultiples_iff]
  refine exists_congr fun k => ?_
  rw [zsmul_one, nsmul_eq_mul, ← sub_div, ← mul_div_assoc, eq_div_iff aux_sym_6612, ← Int.cast_inj (α := ℚ), eq_comm]
  push_cast
  rw [mul_comm (k : ℚ)]

theorem aux_iff_lem_497 {g r : ℕ} (a b : Fin (r ^ g * r ^ g)) :
    4 • (aux_sym_9366 ((aux_sym_9982 g r).symm b) - aux_sym_9366 ((aux_sym_9982 g r).symm a)) ∈ AuxStruct291 (Fin g) ↔ listDef_75 g r a b := by
  refine Iff.trans (b := (∀ i : Fin g, _) ∧ ∀ i : Fin g, _) (and_congr
    (forall_congr' fun i => (forall_prop_of_true trivial).trans
      (aux_iff_lem_1911 (((aux_sym_9982 g r).symm b).1 i) (((aux_sym_9982 g r).symm a).1 i)))
    (forall_congr' fun i => (forall_prop_of_true trivial).trans
      (aux_iff_lem_1911 (((aux_sym_9982 g r).symm b).2 i) (((aux_sym_9982 g r).symm a).2 i)))) ?_
  exact ⟨fun h i hi => ⟨h.1 ⟨i, List.mem_range.1 hi⟩, h.2 ⟨i, List.mem_range.1 hi⟩⟩,
    fun h => ⟨fun i => (h i (List.mem_range.2 i.2)).1, fun i => (h i (List.mem_range.2 i.2)).2⟩⟩

attribute [local irreducible] Computable

theorem aux_lem_3906 : ComputablePred fun x : (ℕ × ℕ) × ℕ × ℕ => listDef_75 x.1.1 x.1.2 x.2.1 x.2.2 := by
  unfold listDef_75
  refine aux_sym_7783.mem_of_computable_list_lem ?_ (by fun_prop)
  exact aux_sym_7783.aux_lem_30575 (aux_sym_7783.of_computable_lem_45 (by fun_prop) (by fun_prop)) (aux_sym_7783.of_computable_lem_45 (by fun_prop) (by fun_prop))

end aux_sym_4240.K

end
