module

public import Proofs.CoreArithmetic.CoreArithmeticNs908AbelianHeightsExists
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart46

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace Arithmetic2.E.CoreArithmeticNs908
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ConvexMeasureNs2062

private theorem prime_le_lem_98 (A : MatrixLinearNs110) (P : Nat.Primes) (U : A.M.Sub Unit) : val (A.red P U) = val U := A.convex_measure_eq_lem_6836 P U

private theorem convex_measure_le_of_prime_lem_6 (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (P : Nat.Primes) {U U' : A.M.Sub Unit}
    (h : A.ConvexMeasureNs104 U) (h' : A.ConvexMeasureNs104 U') :
    val (A.red P (U ⊔ U')) - val (A.red P U ⊔ A.red P U') ≤ A.matrixPrimeDef_8 P U U' := by
  have fin := MatrixLinearNs110.log_ne_zero_of_matrix_lem P
    (d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (MatrixLinearNs110.convex_measure_eq_lem_7706 h h'))
  have cast : ∀ (K : Type) [CommRing K],
      matrixMatrixDef_262 K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := A.convex_measure_le_of_matrix_lem_34 P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (MatrixLinearNs110.matrix_linear_prop_lem_1388 U U')
  have bound := ENNReal.toReal_mono fin index
  rw [ConvexMeasureNs826.core_arithmetic_le_lem_3296 le, ← MatrixLinearNs110.matrix_ne_lem_22, ← MatrixLinearNs110.matrix_eq_lem_808] at bound
  simpa only [MatrixLinearNs110.matrix_linear_prop_lem_1388, cast, A.matrix_linear_eq_of_finrank_lem_2, CoreArithmeticNs170.Sub.matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem, ConvexMeasureNs826.convex_measure_eq_lem_1920] using bound

theorem core_arithmetic_eq_lem_16712 : ArtinGaloisNs1956 := by
  intro A d P U U' h h'
  have bound := convex_measure_le_of_prime_lem_6 A d P h h'
  rw [convex_measure_le_lem_2826, convex_measure_eq_lem_1834 ((A.red P).mono.le_map_sup U U'), convex_measure_eq_lem_1834 ((A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := matrix_linear_exists_of_matrix_lem_30 U U'
  have below := matrix_linear_exists_of_matrix_lem_30 (A.red P U) (A.red P U')
  simp only [prime_le_lem_98] at bound below ⊢
  linarith

private theorem core_arithmetic_le_lem_4666 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a a' b b' : L) :
    convexMeasureDef_34 (a ⊔ a') (b ⊔ b') ≤ convexMeasureDef_34 a b + convexMeasureDef_34 a' b' := by
  have right := convex_measure_le_lem_3904 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [convex_measure_eq_zero_lem_780 (a ⊔ a') (b ⊔ a') (b ⊔ b'), convex_measure_le_lem_3904 a b a']

private theorem core_arithmetic_le_lem_4044 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a a' b b' : L) :
    convexMeasureDef_34 (a ⊓ a') (b ⊓ b') ≤ convexMeasureDef_34 a b + convexMeasureDef_34 a' b' := by
  have right := mono_le_lem_122 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [convex_measure_eq_zero_lem_780 (a ⊓ a') (b ⊓ a') (b ⊓ b'), mono_le_lem_122 a b a']

private theorem core_arithmetic_prop_lem_664 (A : MatrixLinearNs110) {α : Type} (f : α → A.M.Sub Unit) (x : ArtinGaloisJoinNs α)
    (hx : x.CoreArithmeticNs186 (fun a => A.ConvexMeasureNs104 (f a))) : A.ConvexMeasureNs104 (x.eval f) := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact MatrixLinearNs110.convex_measure_eq_lem_6516 (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact MatrixLinearNs110.convex_measure_eq_lem_690 (ih hx.1) (ih' hx.2)

theorem abs_le_lem_2316 : IsMatrixLinearEqPred1678 := by
  intro hR1 A d P α f V x hx
  induction x with
  | atom a =>
    show convexMeasureDef_34 (A.red P (f a)) (V a) ≤ convexMeasureDef_34 (A.red P (f a)) (V a) + 0
    linarith
  | sup x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (core_arithmetic_prop_lem_664 A f x hx.1) (core_arithmetic_prop_lem_664 A f y hx.2)
    have t := convex_measure_eq_zero_lem_780 (A.red P (x.eval f ⊔ y.eval f)) (A.red P (x.eval f) ⊔ A.red P (y.eval f))
      (x.eval V ⊔ y.eval V)
    have s := core_arithmetic_le_lem_4666 (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have core_arithmetic_le_lem_4728 := ih hx.1
    have core_arithmetic_le_lem_2850 := ih' hx.2
    show convexMeasureDef_34 (A.red P (x.eval f ⊔ y.eval f)) (x.eval V ⊔ y.eval V) ≤
      (IsPrimeAbsPropPred8 (fun a => convexMeasureDef_34 (A.red P (f a)) (V a)) x + IsPrimeAbsPropPred8 (fun a => convexMeasureDef_34 (A.red P (f a)) (V a)) y) +
      (IsPrimeAbsPropPred2 A P f x + IsPrimeAbsPropPred2 A P f y + A.matrixPrimeDef_8 P (x.eval f) (y.eval f))
    linarith [e.1]
  | inf x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (core_arithmetic_prop_lem_664 A f x hx.1) (core_arithmetic_prop_lem_664 A f y hx.2)
    have t := convex_measure_eq_zero_lem_780 (A.red P (x.eval f ⊓ y.eval f)) (A.red P (x.eval f) ⊓ A.red P (y.eval f))
      (x.eval V ⊓ y.eval V)
    have s := core_arithmetic_le_lem_4044 (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have core_arithmetic_le_lem_4728 := ih hx.1
    have core_arithmetic_le_lem_2850 := ih' hx.2
    show convexMeasureDef_34 (A.red P (x.eval f ⊓ y.eval f)) (x.eval V ⊓ y.eval V) ≤
      (IsPrimeAbsPropPred8 (fun a => convexMeasureDef_34 (A.red P (f a)) (V a)) x + IsPrimeAbsPropPred8 (fun a => convexMeasureDef_34 (A.red P (f a)) (V a)) y) +
      (IsPrimeAbsPropPred2 A P f x + IsPrimeAbsPropPred2 A P f y + A.matrixPrimeDef_8 P (x.eval f) (y.eval f))
    linarith [e.2]

end Arithmetic2.E.CoreArithmeticNs908
