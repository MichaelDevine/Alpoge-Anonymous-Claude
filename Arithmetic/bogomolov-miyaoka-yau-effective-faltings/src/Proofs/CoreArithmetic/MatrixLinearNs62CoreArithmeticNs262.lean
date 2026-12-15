module

public import Proofs.CoreArithmetic.CoreArithmeticNs786PPConvexMeasureEq

@[expose] public section

open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs1682.MatrixLinearNs62
open CoreArithmeticNs170 CoreArithmeticNs170.Sub CoreArithmeticNs786
universe u
variable {R : Type} [CommRing R] {N N' : ConvexMeasureNs1682.{u} R} (e : N.MatrixLinearNs62 N') {ι κ : Type} [Fintype ι] [Fintype κ]

def CoreArithmeticNs262 (A : N.toCoreArithmeticNs170.Sub ι) (A' : N'.toCoreArithmeticNs170.Sub ι) : Prop := ∃ h : A ∈ N.L ι, (e.e ι ⟨A, h⟩).1 = A'

theorem core_arithmetic_eq_lem_1024 (φ : ℝ) : e.CoreArithmeticNs262 (N.convexMeasureDef_204 φ ι) (N'.convexMeasureDef_204 φ ι) :=
  ⟨core_arithmetic_mem_lem_930 φ, congrArg Subtype.val ((e.shift (-φ) ι ⟨_, N.matrix_mem_lem_52 ι⟩).trans (by rw [e.o]))⟩

theorem core_arithmetic_mem_lem_356 : e.CoreArithmeticNs262 (N.o.pow ι) (N'.o.pow ι) := ⟨N.matrix_mem_lem_52 ι, congrArg Subtype.val (e.o ι)⟩

namespace CoreArithmeticNs262
variable {e} {A B : N.toCoreArithmeticNs170.Sub ι} {A' B' : N'.toCoreArithmeticNs170.Sub ι} {C : N.toCoreArithmeticNs170.Sub κ} {C' : N'.toCoreArithmeticNs170.Sub κ}

theorem convex_measure_mem_lem_12 (h : e.CoreArithmeticNs262 A A') : A' ∈ N'.L ι := h.2 ▸ (e.e ι ⟨A, h.1⟩).2

theorem convex_measure_mem_lem_14 (h : e.CoreArithmeticNs262 A A') (h' : e.CoreArithmeticNs262 A B') : A' = B' := h.2.symm.trans h'.2

theorem rel (hA : e.CoreArithmeticNs262 A A') (hB : e.CoreArithmeticNs262 B B') : N'.rel A' B' = N.rel A B := by
  rw [← hA.2, ← hB.2, e.rel]

theorem convex_measure_eq_lem_7024 (hA : e.CoreArithmeticNs262 A A') : N'.convex_measure_eq_lem_7024 A' = N.convex_measure_eq_lem_7024 A := by
  rw [ConvexMeasureNs1682.convex_measure_eq_lem_7024, ConvexMeasureNs1682.convex_measure_eq_lem_7024, hA.rel e.core_arithmetic_mem_lem_356, e.core_arithmetic_mem_lem_356.rel hA]

theorem mono (hA : e.CoreArithmeticNs262 A A') (hB : e.CoreArithmeticNs262 B B') (h : A ≤ B) : A' ≤ B' :=
  N'.strict ((hA.rel hB).trans (N.convex_measure_eq_zero_lem_766 h))

theorem abs_eq_lem_14 (hA : e.CoreArithmeticNs262 A A') (hB : e.CoreArithmeticNs262 B B') : e.CoreArithmeticNs262 (A ⊔ B) (A' ⊔ B') :=
  ⟨(N.L ι).supClosed hA.1 hB.1, by
    rw [← hA.2, ← hB.2]
    exact congrArg Subtype.val ((e.e ι).map_sup ⟨A, hA.1⟩ ⟨B, hB.1⟩)⟩

theorem convex_measure_prop_of_matrix_lem_4 (t : Matrix κ ι R) (hA : e.CoreArithmeticNs262 A A') (hC : e.CoreArithmeticNs262 C C') :
    e.CoreArithmeticNs262 (A ⊓ C.tensorLiouvilleDef_10 t) (A' ⊓ C'.tensorLiouvilleDef_10 t) :=
  ⟨N.core_arithmetic_prop_of_matrix_lem_134 t _ hA.1 _ hC.1, by rw [← hA.2, ← hC.2]; exact e.convex_measure_prop_of_matrix_lem_4 t ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩

theorem convex_measure_eq_lem_4092 (hA : e.CoreArithmeticNs262 A A') (hC : e.CoreArithmeticNs262 C C') : e.CoreArithmeticNs262 (A.convex_measure_eq_lem_4092 C) (A'.convex_measure_eq_lem_4092 C') :=
  ⟨N.prop_fld_1266 _ hA.1 _ hC.1, by rw [← hA.2, ← hC.2]; exact e.convex_measure_eq_lem_4092 ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩

theorem map {t : Matrix κ ι R} (ht : CoreArithmeticEvalNs t) (hA : e.CoreArithmeticNs262 A A') : e.CoreArithmeticNs262 (A.map t) (A'.map t) := by
  classical
  obtain ⟨s, hs⟩ := matrix_eq_lem_1648.1 ht
  have h := (N.map_mem' t s hs).1 A hA.1
  exact ⟨h, by rw [← hA.2]; exact e.map t ⟨A, hA.1⟩ h ht⟩

theorem core_arithmetic_prop_of_matrix_lem_2 (t : Matrix κ ι R) (hA : e.CoreArithmeticNs262 A A') (hC : e.CoreArithmeticNs262 C C') :
    e.CoreArithmeticNs262 (A.map t ⊔ C) (A'.map t ⊔ C') := by
  classical
  simpa only [matrix_eq_lem_624, Sub.matrix_eq_lem] using (hA.convex_measure_eq_lem_4092 hC).map (matrix_eq_lem_1922 t)

theorem core_arithmetic_prop_of_matrix_lem_128 (v : Matrix ι κ R) {U : κ → N.toCoreArithmeticNs170.Sub Unit} {U' : κ → N'.toCoreArithmeticNs170.Sub Unit}
    (hU : ∀ i, e.CoreArithmeticNs262 (U i) (U' i)) (hA : e.CoreArithmeticNs262 A A') : e.CoreArithmeticNs262 (submodule_abs_le_of_matrix_lem v U ⊔ A) (submodule_abs_le_of_matrix_lem v U' ⊔ A') := by
  classical
  unfold submodule_abs_le_of_matrix_lem
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty, bot_sup_eq] using hA
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, sup_assoc, sup_assoc]
    exact (hU i).core_arithmetic_prop_of_matrix_lem_2 _ ih

theorem shift (s : ℝ) (hA : e.CoreArithmeticNs262 A A') :
    e.CoreArithmeticNs262 (N.shift s ι ⟨A, hA.1⟩).1 (N'.shift s ι ⟨A', hA.convex_measure_mem_lem_12⟩).1 := by
  obtain ⟨h, rfl⟩ := hA
  exact ⟨(N.shift s ι _).2, congrArg Subtype.val (e.shift s ι _)⟩

theorem eval {T : Type} {U : T → N.toCoreArithmeticNs170.Sub Unit} {U' : T → N'.toCoreArithmeticNs170.Sub Unit} (hU : ∀ a, e.CoreArithmeticNs262 (U a) (U' a))
    (x : CoreArithmeticNs3316 R T ι) : e.CoreArithmeticNs262 (x.eval U) (x.eval U') := by
  induction x with
  | gen a => exact hU a
  | convex_measure_eq_lem_4092 _ _ h h' => exact h.convex_measure_eq_lem_4092 h'
  | map _ ht _ h => exact h.map ht
  | IsMatrixIffPred12 t _ _ h h' => exact h.convex_measure_prop_of_matrix_lem_4 t h'
end CoreArithmeticNs262

theorem gen {T : Type} {U : T → N.toCoreArithmeticNs170.Sub Unit} {U' : T → N'.toCoreArithmeticNs170.Sub Unit} (hU : ∀ a, e.CoreArithmeticNs262 (U a) (U' a))
    (h : N.GeneralPosition U) : N'.GeneralPosition U' := by
  refine ⟨fun a => (hU a).convex_measure_mem_lem_12, fun ι _ S' hS' ε hε => ?_⟩
  let S := (e.e ι).symm ⟨S', hS'⟩
  have hS : e.CoreArithmeticNs262 S.1 S' := ⟨S.2, congrArg Subtype.val ((e.e ι).apply_symm_apply ⟨S', hS'⟩)⟩
  obtain ⟨x, hx⟩ := h.2 ι S.1 S.2 ε hε
  exact ⟨x, by rwa [hS.rel (CoreArithmeticNs262.eval hU x), (CoreArithmeticNs262.eval hU x).rel hS]⟩

end PlacedTensorLiouville.ConvexMeasureNs1682.MatrixLinearNs62
