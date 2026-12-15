module
public import Proofs.CoreArithmetic.CoreArithmeticNs786PPConvexMeasureEqPart2

@[expose] public section

open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs1682.MatrixLinearNs62
open CoreArithmeticNs170 CoreArithmeticNs170.Sub CoreArithmeticNs786
universe u
variable {R : Type} [CommRing R] {N N' : ConvexMeasureNs1682.{u} R} (e : N.MatrixLinearNs62 N') {ι κ : Type} [Fintype ι] [Fintype κ]

def CoreArithmeticNs262 (A : N.toCoreArithmeticNs170.Sub ι) (A' : N'.toCoreArithmeticNs170.Sub ι) : Prop := ∃ h : A ∈ N.L ι, (e.e ι ⟨A, h⟩).1 = A'

theorem core_arithmetic_eq_lem_1024 (φ : ℝ) : e.CoreArithmeticNs262 (N.convexMeasureDef_204 φ ι) (N'.convexMeasureDef_204 φ ι) :=
  ⟨core_arithmetic_mem_lem_930 φ, congrArg Subtype.val ((e.shift (-φ) ι _).trans (congrArg _ (e.o ι)))⟩

theorem core_arithmetic_mem_lem_356 : e.CoreArithmeticNs262 (N.o.pow ι) (N'.o.pow ι) := ⟨N.matrix_mem_lem_52 ι, congrArg Subtype.val (e.o ι)⟩

namespace CoreArithmeticNs262
variable {e} {A B : N.toCoreArithmeticNs170.Sub ι} {A' B' : N'.toCoreArithmeticNs170.Sub ι} {C : N.toCoreArithmeticNs170.Sub κ} {C' : N'.toCoreArithmeticNs170.Sub κ}

theorem convex_measure_mem_lem_12 (h : e.CoreArithmeticNs262 A A') : A' ∈ N'.L ι := h.2 ▸ (e.e ι _).2
theorem convex_measure_mem_lem_14 (h : e.CoreArithmeticNs262 A A') (h' : e.CoreArithmeticNs262 A B') : A' = B' := h.2.symm.trans h'.2

theorem rel (hA : e.CoreArithmeticNs262 A A') (hB : e.CoreArithmeticNs262 B B') : N'.rel A' B' = N.rel A B := by
  obtain ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ := And.intro hA hB
  exact e.rel ι _ _
theorem convex_measure_eq_lem_7024 (hA : e.CoreArithmeticNs262 A A') : N'.convex_measure_eq_lem_7024 A' = N.convex_measure_eq_lem_7024 A := by
  simp only [ConvexMeasureNs1682.convex_measure_eq_lem_7024, hA.rel (core_arithmetic_mem_lem_356 e), (core_arithmetic_mem_lem_356 e).rel hA]
theorem mono (hA : e.CoreArithmeticNs262 A A') (hB : e.CoreArithmeticNs262 B B') (h : A ≤ B) : A' ≤ B' := by
  obtain ⟨⟨ha, rfl⟩, ⟨hb, rfl⟩⟩ := And.intro hA hB
  exact (e.e ι).monotone (show (⟨A, ha⟩ : N.L ι) ≤ ⟨B, hb⟩ from h)
theorem abs_eq_lem_14 (hA : e.CoreArithmeticNs262 A A') (hB : e.CoreArithmeticNs262 B B') : e.CoreArithmeticNs262 (A ⊔ B) (A' ⊔ B') := by
  obtain ⟨⟨ha, rfl⟩, ⟨hb, rfl⟩⟩ := And.intro hA hB
  exact ⟨(N.L ι).sup_mem ha hb, congrArg Subtype.val ((e.e ι).map_sup ⟨A, ha⟩ ⟨B, hb⟩)⟩
theorem convex_measure_prop_of_matrix_lem_4 (t : Matrix κ ι R) (hA : e.CoreArithmeticNs262 A A') (hC : e.CoreArithmeticNs262 C C') :
    e.CoreArithmeticNs262 (A ⊓ C.tensorLiouvilleDef_10 t) (A' ⊓ C'.tensorLiouvilleDef_10 t) := by
  obtain ⟨⟨ha, rfl⟩, ⟨hc, rfl⟩⟩ := And.intro hA hC
  exact ⟨_, e.convex_measure_prop_of_matrix_lem_4 t ⟨A, ha⟩ ⟨C, hc⟩⟩
theorem convex_measure_eq_lem_4092 (hA : e.CoreArithmeticNs262 A A') (hC : e.CoreArithmeticNs262 C C') : e.CoreArithmeticNs262 (A.convex_measure_eq_lem_4092 C) (A'.convex_measure_eq_lem_4092 C') := by
  obtain ⟨⟨ha, rfl⟩, ⟨hc, rfl⟩⟩ := And.intro hA hC
  exact ⟨_, e.convex_measure_eq_lem_4092 ⟨A, ha⟩ ⟨C, hc⟩⟩
theorem map {t : Matrix κ ι R} (ht : CoreArithmeticEvalNs t) (hA : e.CoreArithmeticNs262 A A') : e.CoreArithmeticNs262 (A.map t) (A'.map t) := by
  classical
  obtain ⟨⟨ha, rfl⟩, ⟨s, hs⟩⟩ := And.intro hA (matrix_eq_lem_1648.1 ht)
  exact ⟨_, e.map t ⟨A, ha⟩ ((N.map_mem' t s hs).1 A ha) ht⟩

theorem core_arithmetic_prop_of_matrix_lem_2 (t : Matrix κ ι R) (hA : e.CoreArithmeticNs262 A A') (hC : e.CoreArithmeticNs262 C C') :
    e.CoreArithmeticNs262 (A.map t ⊔ C) (A'.map t ⊔ C') := by
  classical
  have key : ∀ {M : CoreArithmeticNs170.{u} R} (X : M.Sub ι) (Y : M.Sub κ),
      (X.convex_measure_eq_lem_4092 Y).map (Matrix.fromCols t 1) = X.map t ⊔ Y := fun X Y => by
    rw [matrix_eq_lem_1318, CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2, CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_eq_lem_46, Matrix.fromCols_mul_fromRows,
      Matrix.fromCols_mul_fromRows]
    simp
  simpa only [key] using map (matrix_eq_lem_1922 t) (convex_measure_eq_lem_4092 hA hC)

theorem core_arithmetic_prop_of_matrix_lem_128 (v : Matrix ι κ R) {U : κ → N.toCoreArithmeticNs170.Sub Unit} {U' : κ → N'.toCoreArithmeticNs170.Sub Unit}
    (hU : ∀ i, e.CoreArithmeticNs262 (U i) (U' i)) (hA : e.CoreArithmeticNs262 A A') : e.CoreArithmeticNs262 (submodule_abs_le_of_matrix_lem v U ⊔ A) (submodule_abs_le_of_matrix_lem v U' ⊔ A') := by
  classical
  have step : ∀ s : Finset κ, ∀ {B : N.toCoreArithmeticNs170.Sub ι} {B' : N'.toCoreArithmeticNs170.Sub ι}, e.CoreArithmeticNs262 B B' →
      e.CoreArithmeticNs262 (s.sup (fun i => suppSumDef (fun j => v j i) (U i)) ⊔ B)
        (s.sup (fun i => suppSumDef (fun j => v j i) (U' i)) ⊔ B') := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro B B' h; simpa using h
    | insert i s _ ih =>
      intro B B' h
      simp only [Finset.sup_insert, sup_assoc]
      exact core_arithmetic_prop_of_matrix_lem_2 _ (hU i) (ih h)
  exact step Finset.univ hA

theorem shift (s : ℝ) (hA : e.CoreArithmeticNs262 A A') :
    e.CoreArithmeticNs262 (N.shift s ι ⟨A, hA.1⟩).1 (N'.shift s ι ⟨A', hA.convex_measure_mem_lem_12⟩).1 := by
  obtain ⟨ha, rfl⟩ := hA
  exact ⟨(N.shift s ι _).2, congrArg Subtype.val (e.shift s ι ⟨A, ha⟩)⟩

theorem eval {T : Type} {U : T → N.toCoreArithmeticNs170.Sub Unit} {U' : T → N'.toCoreArithmeticNs170.Sub Unit}
    (hU : ∀ a, e.CoreArithmeticNs262 (U a) (U' a)) (x : CoreArithmeticNs3316 R T ι) : e.CoreArithmeticNs262 (x.eval U) (x.eval U') := by
  induction x with
  | gen a => exact hU a
  | convex_measure_eq_lem_4092 x x' ih ih' => exact ih.convex_measure_eq_lem_4092 ih'
  | map t ht x ih => exact ih.map ht
  | IsMatrixIffPred12 t x x' ih ih' => exact ih.convex_measure_prop_of_matrix_lem_4 t ih'
end CoreArithmeticNs262

theorem gen {T : Type} {U : T → N.toCoreArithmeticNs170.Sub Unit} {U' : T → N'.toCoreArithmeticNs170.Sub Unit}
    (hU : ∀ a, e.CoreArithmeticNs262 (U a) (U' a)) (h : N.GeneralPosition U) : N'.GeneralPosition U' := by
  refine ⟨fun a => (hU a).convex_measure_mem_lem_12, fun ι _ S hS ε hε => ?_⟩
  let A := (e.e ι).symm ⟨S, hS⟩
  have hA : e.CoreArithmeticNs262 A.1 S := ⟨A.2, congrArg Subtype.val ((e.e ι).apply_symm_apply ⟨S, hS⟩)⟩
  obtain ⟨x, hx⟩ := h.2 ι A.1 A.2 ε hε
  exact ⟨x, by rwa [hA.rel (CoreArithmeticNs262.eval hU x), (CoreArithmeticNs262.eval hU x).rel hA]⟩

end PlacedTensorLiouville.ConvexMeasureNs1682.MatrixLinearNs62
