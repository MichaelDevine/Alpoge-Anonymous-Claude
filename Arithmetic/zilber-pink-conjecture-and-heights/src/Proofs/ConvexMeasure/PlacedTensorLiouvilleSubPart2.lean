module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart53
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart4
import Proofs.MatrixLinear.MatrixLinearNs938CardNe16Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R] (M : ConvexMeasureNs826.{u} R)
abbrev Sub (ι : Type) := M.toCoreArithmeticNs170.Sub ι
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
def matrixLinearDef_900 (A : M.Sub ι) : ℝ := (M.rel A ⊥).toReal
theorem convex_measure_exists_lem_148 (s : Set (M.Sub ι)) : ∃ b, IsLUB s b := MatrixLinearNs938.core_arithmetic_exists_lem_18 s
theorem convex_measure_exists_lem_322 (s : Set (M.Sub ι)) : ∃ b, IsGLB s b := MatrixLinearNs938.convex_measure_exists_lem_416 s
theorem convex_measure_eq_lem_6674 (A B : M.Sub ι) : matrixLinearDef_900 (A ⊔ B) + matrixLinearDef_900 (A ⊓ B) = matrixLinearDef_900 A + matrixLinearDef_900 B :=
  MatrixLinearNs938.matrix_linear_le_lem_2374 A B
theorem tendsto_mono_exists_lem_2 : StrictMono (matrixLinearDef_900 : M.Sub ι → ℝ) := MatrixLinearNs938.tendsto_mono_exists_lem
theorem tendsto_exists_of_mono_lem_10 (a : ℕ → M.Sub ι) (h : Monotone a) (_ : BddAbove (Set.range fun n => matrixLinearDef_900 (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => matrixLinearDef_900 (a n)) atTop (𝓝 (matrixLinearDef_900 b)) :=
  MatrixLinearNs938.tendsto_exists_of_mono_lem a h
theorem convex_measure_ne_lem_68 (a : ℕ → M.Sub ι) (h : Antitone a) (_ : BddBelow (Set.range fun n => matrixLinearDef_900 (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => matrixLinearDef_900 (a n)) atTop (𝓝 (matrixLinearDef_900 b)) :=
  MatrixLinearNs938.tendsto_exists_lem_24 a h
theorem convex_measure_eq_zero_lem_754 : matrixLinearDef_900 (⊥ : M.Sub ι) = 0 := by simp [matrixLinearDef_900, M.convex_measure_eq_zero_lem_766 le_rfl]
instance : CoreArithmeticExtendNs4 (M.Sub ι) where
  __ := (inferInstance : Lattice (M.toCoreArithmeticNs170.Sub ι))
  __ := (inferInstance : BoundedOrder (M.toCoreArithmeticNs170.Sub ι))
  sSup s := (convex_measure_exists_lem_148 s).choose
  sInf s := (convex_measure_exists_lem_322 s).choose
  isLUB_sSup s := (convex_measure_exists_lem_148 s).choose_spec
  isGLB_sInf s := (convex_measure_exists_lem_322 s).choose_spec
  val := matrixLinearDef_900
  matrix_linear_exists_of_matrix_lem_30 := convex_measure_eq_lem_6674
  strict := tendsto_mono_exists_lem_2
  up := tendsto_exists_of_mono_lem_10
  down := convex_measure_ne_lem_68
  val_bot := convex_measure_eq_zero_lem_754
theorem convex_measure_eq_lem_1920 (A : M.Sub ι) : val A = matrixLinearDef_900 A := rfl
def mass_2 (M : ConvexMeasureNs826.{u} R) : ℝ := matrixLinearDef_900 (⊤ : M.Sub Unit)
theorem card_eq_lem_38 : matrixLinearDef_900 (⊤ : M.Sub ι) = Fintype.card ι * M.mass_2 := by
  rw [matrixLinearDef_900, MatrixLinearNs938.card_ne_lem_16, ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
theorem convex_measure_eq_of_matrix_lem_64 (t : Matrix κ ι R) (A : M.Sub ι) :
    matrixLinearDef_900 A = matrixLinearDef_900 (A.map t) + matrixLinearDef_900 (A ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) :=
  MatrixLinearNs938.matrix_linear_eq_lem_5706 (MatrixLinearNs938.matrix_linear_eq_of_matrix_lem_10 M.toCoreArithmeticNs3730 t A ⊥)
theorem convex_measure_eq_lem_204 (A : M.Sub ι) (B : M.Sub κ) : matrixLinearDef_900 (A.convex_measure_eq_lem_4092 B : M.Sub (ι ⊕ κ)) = matrixLinearDef_900 A + matrixLinearDef_900 B := by
  simp [matrixLinearDef_900, MatrixLinearNs938.matrix_linear_eq_lem_8976, ENNReal.toReal_add, MatrixLinearNs938.core_arithmetic_ne_of_matrix_lem]
abbrev F (M : ConvexMeasureNs826.{u} R) := FilteredRingGrading (M.Sub Unit)
theorem core_arithmetic_ne_of_matrix_lem (A B : M.Sub ι) : M.rel A B ≠ ∞ := MatrixLinearNs938.core_arithmetic_ne_of_matrix_lem A B
theorem core_arithmetic_eq_lem_10086 (A B : M.Sub ι) : (M.rel A B).toReal = ConvexMeasureNs2062.rel A B :=
  eq_sub_of_add_eq (MatrixLinearNs938.matrix_linear_le_lem_1058 A B).symm
theorem convex_measure_eq_lem_6992 (A B : M.Sub ι) : M.rel A B = ENNReal.ofReal (ConvexMeasureNs2062.rel A B) := by
  rw [← core_arithmetic_eq_lem_10086, ENNReal.ofReal_toReal (core_arithmetic_ne_of_matrix_lem A B)]
theorem sum_mem_lem_2074 : PlacedTensorLiouville.mass_2 (M.Sub Unit) = M.mass_2 := rfl
theorem card_lt_lem_30 : PlacedTensorLiouville.mass_2 (M.Sub ι) = Fintype.card ι * M.mass_2 := card_eq_lem_38
theorem card_sum_eq_lem_26 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    matrixLinearDef_900 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 A : M.Sub (ι × J)) = ∑ j, matrixLinearDef_900 (A j) := by
  rw [matrixLinearDef_900, ← CoreArithmeticNs170.Sub.matrix_linear_eq_zero_lem_1442, MatrixLinearNs938.sum_eq_lem_2270, ENNReal.toReal_sum fun _ _ => core_arithmetic_ne_of_matrix_lem _ _]; rfl
theorem card_eq_lem_550 (U : M.Sub Unit) : matrixLinearDef_900 (U.pow ι : M.Sub ι) = Fintype.card ι * matrixLinearDef_900 U := by
  rw [matrixLinearDef_900, ← CoreArithmeticNs170.Sub.matrix_linear_eq_zero_lem_454, MatrixLinearNs938.card_eq_lem_356, ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
theorem matrix_le_lem_96 (t : Matrix κ ι R) (A : M.Sub ι) : matrixLinearDef_900 (A.map t : M.Sub κ) ≤ matrixLinearDef_900 A :=
  (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans_eq (convex_measure_eq_of_matrix_lem_64 t A).symm
theorem convex_measure_eq_lem_1664 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (A : M.Sub ι) :
    matrixLinearDef_900 A = matrixLinearDef_900 (A.matrixLinearDef_58 f : M.Sub ι) + matrixLinearDef_900 (A ⊓ CoreArithmeticNs170.Sub.IsMatrixLinearIffPred130 f ⊥) :=
  MatrixLinearNs938.matrix_linear_eq_lem_5706 (MatrixLinearNs938.matrix_linear_eq_lem_8058 M.toCoreArithmeticNs3730 f A ⊥)
private theorem cont_le_lem_22 {A B : M.Sub ι} {C D : M.Sub κ} (h : M.rel C D ≤ M.rel A B)
    (h' : M.rel D C ≤ M.rel B A) : ConvexMeasureNs2062.convexMeasureDef_34 C D ≤ ConvexMeasureNs2062.convexMeasureDef_34 A B := by
  simp only [ConvexMeasureNs2062.convex_measure_le_lem_906, ← core_arithmetic_eq_lem_10086]
  gcongr <;> simp [core_arithmetic_ne_of_matrix_lem, *]
theorem matrix_le_lem_242 (t : Matrix κ ι R) (A B : M.Sub ι) :
    ConvexMeasureNs2062.convexMeasureDef_34 (A.map t : M.Sub κ) (B.map t) ≤ ConvexMeasureNs2062.convexMeasureDef_34 A B :=
  cont_le_lem_22 (MatrixLinearNs938.convex_measure_le_of_mono_lem M.toCoreArithmeticNs3730 t A B) (MatrixLinearNs938.convex_measure_le_of_mono_lem M.toCoreArithmeticNs3730 t B A)
theorem convex_measure_le_of_matrix_lem_14 (t : Matrix κ ι R) (A B : M.Sub κ) :
    ConvexMeasureNs2062.convexMeasureDef_34 (A.tensorLiouvilleDef_10 t : M.Sub ι) (B.tensorLiouvilleDef_10 t) ≤ ConvexMeasureNs2062.convexMeasureDef_34 A B :=
  cont_le_lem_22 (MatrixLinearNs938.matrix_linear_le_of_matrix_lem_42 M.toCoreArithmeticNs3730 t A B) (MatrixLinearNs938.matrix_linear_le_of_matrix_lem_42 M.toCoreArithmeticNs3730 t B A)
theorem matrix_linear_eq_of_matrix_lem_12 {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub ι) :
    ((⨆ j, A j).map t : M.Sub κ) = ⨆ j, ((A j).map t : M.Sub κ) :=
  (CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_2 t).l_iSup
theorem convex_measure_eq_of_matrix_lem_6 {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub κ) :
    ((⨅ j, A j).tensorLiouvilleDef_10 t : M.Sub ι) = ⨅ j, ((A j).tensorLiouvilleDef_10 t : M.Sub ι) :=
  (CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_2 t).u_iInf
theorem convex_measure_eq_lem_132 {J : Type} [Finite J] (A : J → M.Sub ι) : (⨆ j, A j).1 = ⨆ j, (A j).1 := by
  cases nonempty_fintype J
  rw [← Finset.sup_univ_eq_iSup A, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11370, Finset.sup_univ_eq_iSup]
theorem matrix_eq_lem_654 (t : Matrix κ ι R) (U : ι → M.Sub Unit) :
    (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun k => t k i) (U i) : M.Sub κ) =
    (CoreArithmeticNs170.Sub.coreArithmeticDef_34 U).map (Matrix.of fun k (p : Unit × ι) => t k p.2) :=
  Subtype.ext (by rw [convex_measure_eq_lem_132]; exact MatrixLinearNs938.matrix_eq_lem_654 t U)
theorem card_le_lem_976 (S T : M.Sub Unit) (_ : T ≤ S) :
    val (S.pow ι : M.Sub ι) - val (T.pow ι : M.Sub ι) ≤ Fintype.card ι * (val S - val T) :=
  by simp only [convex_measure_eq_lem_1920, card_eq_lem_550, mul_sub, le_refl]
def convexMeasureDef_772 (ι : Type) [Fintype ι] (x : M.F) : FilteredRingGrading (M.Sub ι) :=
  FilteredRingGrading.convexMeasureDef_142 ⟨CoreArithmeticNs170.Sub.pow ι, fun _ _ => CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692⟩ (Fintype.card ι) card_le_lem_976 CoreArithmeticNs170.Sub.matrix_linear_le_lem_1510
    CoreArithmeticNs170.Sub.matrix_linear_eq_zero_lem_454 x
@[simp] theorem convex_measure_eq_lem_3978 (x : M.F) (a : ℝ) : (convexMeasureDef_772 ι x).step a = (x.step a).pow ι := rfl

def ConvexMeasureNs748 {M N : ConvexMeasureNs826.{u} R} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) : Prop :=
  ∀ ι [Fintype ι] (A : M.Sub ι), matrixLinearDef_900 (M := N) (φ.app ι A) = matrixLinearDef_900 A
namespace ConvexMeasureNs748
variable {M N P : ConvexMeasureNs826.{u} R} {φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170} (h : ConvexMeasureNs748 φ)
theorem polynomial_rings_eq_lem_6 (M : ConvexMeasureNs826.{u} R) : ConvexMeasureNs748 (CoreArithmeticNs170.Hom.polynomial_rings_eq_lem_6 M.toCoreArithmeticNs170) := fun _ _ _ => by simp
include h
theorem comp {ψ : N.toCoreArithmeticNs170.Hom P.toCoreArithmeticNs170} (h' : ConvexMeasureNs748 ψ) : ConvexMeasureNs748 (ψ.comp φ) :=
  fun ι _ A => by simp [h ι A, h' ι]
theorem convex_measure_eq_lem_4764 (A B : M.Sub ι) :
    ConvexMeasureNs2062.rel (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = ConvexMeasureNs2062.rel A B := by
  simp only [ConvexMeasureNs2062.rel, ← CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1646, convex_measure_eq_lem_1920, h ι]
theorem rel (A B : M.Sub ι) : N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  rw [convex_measure_eq_lem_6992, convex_measure_eq_lem_6992, h.convex_measure_eq_lem_4764]
theorem convexMeasureDef_34 (A B : M.Sub ι) : ConvexMeasureNs2062.convexMeasureDef_34 (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = ConvexMeasureNs2062.convexMeasureDef_34 A B := by
  rw [ConvexMeasureNs2062.convex_measure_le_lem_906, ConvexMeasureNs2062.convex_measure_le_lem_906, h.convex_measure_eq_lem_4764, h.convex_measure_eq_lem_4764]
theorem val_iff_lem {A B : M.Sub ι} : φ.app ι A ≤ φ.app ι B ↔ A ≤ B :=
  ⟨fun e => ConvexMeasureNs2062.convex_measure_le_lem_1886 ((h.convex_measure_eq_lem_4764 A B).symm.trans (ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 e)).le, (φ.mono ·)⟩
theorem inj_exists_lem : Function.Injective (φ.app ι) :=
  fun _ _ e => le_antisymm (h.val_iff_lem.1 e.le) (h.val_iff_lem.1 e.ge)
theorem mass_2 : N.mass_2 = M.mass_2 := by simpa [ConvexMeasureNs826.mass_2] using h Unit ⊤
theorem matrix_linear_eq_lem_13568 {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j) = (⨆ j, φ.app ι (A j) : N.Sub ι) :=
  MatrixLinearNs938.matrix_linear_eq_lem_4330 (φ.app ι) (fun A => h ι A) A
theorem convex_measure_eq_lem_398 {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨅ j, A j) = (⨅ j, φ.app ι (A j) : N.Sub ι) :=
  MatrixLinearNs938.matrix_linear_eq_lem_3728 (φ.app ι) (fun A => h ι A) A
end ConvexMeasureNs748
theorem convex_measure_prop_lem_404 {M N : ConvexMeasureNs826.{u} R} {φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170}
    (h : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : ConvexMeasureNs748 φ :=
  fun ι _ A => by simpa [matrixLinearDef_900] using congrArg ENNReal.toReal (h ι A ⊥)
def matrix_linear_prop_lem_2170 {M N : ConvexMeasureNs826.{u} R} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (h : ∀ A : M.Sub Unit, matrixLinearDef_900 (M := N) (φ.app Unit A) = matrixLinearDef_900 A) (x : M.F) : N.F :=
  FilteredRingGrading.convex_measure_prop_lem_10 (⟨φ.app Unit, OrderHomClass.mono (φ.app Unit)⟩ : M.Sub Unit →o N.Sub Unit) h
    (φ.app Unit).map_top' x
end ConvexMeasureNs826

end PlacedTensorLiouville
