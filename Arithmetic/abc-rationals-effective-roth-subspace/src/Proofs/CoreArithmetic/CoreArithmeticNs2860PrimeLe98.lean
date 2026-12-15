import Proofs.CombinatoricsGraph.CoreArithmeticNs2860CombinatoricsGraphEq

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs2860
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ConvexMeasureNs2062

private theorem prime_le_lem_98 (A : MatrixLinearNs110) (P : Nat.Primes) (U : A.M.Sub Unit) :
    val (A.red P U) = val U :=
  A.convex_measure_eq_lem_6836 P U

private theorem convex_measure_le_of_prime_lem_6 (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (P : Nat.Primes)
    {U U' : A.M.Sub Unit} (h : A.ConvexMeasureNs104 U) (h' : A.ConvexMeasureNs104 U') :
    val (A.red P (U ⊔ U')) - val (A.red P U ⊔ A.red P U') ≤ A.matrixPrimeDef_8 P U U' := by
  have fin := MatrixLinearNs110.log_ne_zero_of_matrix_lem P
    (d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (MatrixLinearNs110.convex_measure_eq_lem_7706 h h'))
  have cast : ∀ (K : Type) [CommRing K],
      matrixMatrixDef_262 K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
        Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := A.convex_measure_le_of_matrix_lem_34 P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (MatrixLinearNs110.matrix_linear_prop_lem_1388 U U')
  have bound := ENNReal.toReal_mono fin index
  rw [ConvexMeasureNs826.core_arithmetic_le_lem_3296 le, ← MatrixLinearNs110.matrix_ne_lem_22, ← MatrixLinearNs110.matrix_eq_lem_808] at bound
  simpa only [MatrixLinearNs110.matrix_linear_prop_lem_1388, cast, A.matrix_linear_eq_of_finrank_lem_2, CoreArithmeticNs170.Sub.matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem,
    ConvexMeasureNs826.convex_measure_eq_lem_1920] using bound

theorem core_arithmetic_eq_lem_7512 : IsPrimeLePred124 := by
  intro A d P U U' h h'
  have bound := convex_measure_le_of_prime_lem_6 A d P h h'
  rw [convex_measure_le_lem_2826, convex_measure_eq_lem_1834 ((A.red P).mono.le_map_sup U U'),
    convex_measure_eq_lem_1834 ((A.red P).mono.map_inf_le U U')]
  have := matrix_linear_exists_of_matrix_lem_30 U U'
  have := matrix_linear_exists_of_matrix_lem_30 (A.red P U) (A.red P U')
  simp only [prime_le_lem_98] at *
  constructor <;> linarith

private theorem core_arithmetic_le_lem_4666 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a a' b b' : L) :
    convexMeasureDef_34 (a ⊔ a') (b ⊔ b') ≤ convexMeasureDef_34 a b + convexMeasureDef_34 a' b' := by
  have := convex_measure_le_lem_3904 a' b' b
  rw [sup_comm a', sup_comm b'] at this
  linarith [convex_measure_eq_zero_lem_780 (a ⊔ a') (b ⊔ a') (b ⊔ b'), convex_measure_le_lem_3904 a b a']

private theorem core_arithmetic_le_lem_4044 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a a' b b' : L) :
    convexMeasureDef_34 (a ⊓ a') (b ⊓ b') ≤ convexMeasureDef_34 a b + convexMeasureDef_34 a' b' := by
  have := mono_le_lem_122 a' b' b
  rw [inf_comm a', inf_comm b'] at this
  linarith [convex_measure_eq_zero_lem_780 (a ⊓ a') (b ⊓ a') (b ⊓ b'), mono_le_lem_122 a b a']

private theorem core_arithmetic_prop_lem_664 (A : MatrixLinearNs110) {α : Type} (f : α → A.M.Sub Unit) (x : ArtinGaloisJoinNs α)
    (hx : x.CoreArithmeticNs186 fun a => A.ConvexMeasureNs104 (f a)) : A.ConvexMeasureNs104 (x.eval f) := by
  induction x with
  | atom a => exact hx
  | sup x y ihx ihy => exact MatrixLinearNs110.convex_measure_eq_lem_6516 (ihx hx.1) (ihy hx.2)
  | inf x y ihx ihy => exact MatrixLinearNs110.convex_measure_eq_lem_690 (ihx hx.1) (ihy hx.2)

theorem abs_eq_lem_380 : IsPrimeLePred := by
  intro A d P α f V x hx
  induction x with
  | atom a => simp [ArtinGaloisJoinNs.eval, IsPrimeAbsPropPred6, IsPrimeAbsPropPred]
  | sup x y ihx ihy =>
    have e := (core_arithmetic_eq_lem_7512 A d P _ _ (core_arithmetic_prop_lem_664 A f x hx.1) (core_arithmetic_prop_lem_664 A f y hx.2)).1
    simp only [ArtinGaloisJoinNs.eval, IsPrimeAbsPropPred6, IsPrimeAbsPropPred]
    linarith [ihx hx.1, ihy hx.2, core_arithmetic_le_lem_4666 (A.red P (x.eval f)) (A.red P (y.eval f))
      (x.eval V) (y.eval V), convex_measure_eq_zero_lem_780 (A.red P (x.eval f ⊔ y.eval f))
      (A.red P (x.eval f) ⊔ A.red P (y.eval f)) (x.eval V ⊔ y.eval V)]
  | inf x y ihx ihy =>
    have e := (core_arithmetic_eq_lem_7512 A d P _ _ (core_arithmetic_prop_lem_664 A f x hx.1) (core_arithmetic_prop_lem_664 A f y hx.2)).2
    simp only [ArtinGaloisJoinNs.eval, IsPrimeAbsPropPred6, IsPrimeAbsPropPred]
    linarith [ihx hx.1, ihy hx.2, core_arithmetic_le_lem_4044 (A.red P (x.eval f)) (A.red P (y.eval f))
      (x.eval V) (y.eval V), convex_measure_eq_zero_lem_780 (A.red P (x.eval f ⊓ y.eval f))
      (A.red P (x.eval f) ⊓ A.red P (y.eval f)) (x.eval V ⊓ y.eval V)]

theorem core_arithmetic_eq_lem_17180 : IsLogPrimeCardExistsPred4 := by
  intro A d α f D η x hx hη
  obtain ⟨B, hB, hP⟩ := combinatorics_graph_eq_lem_1034 A d α f D η x hx hη
  exact ⟨B, hB, fun P h_le_hyp_15198 V => (abs_eq_lem_380 A d P α f V x (hx.mono fun _ h => h.1)).trans
    (add_le_add le_rfl (hP P h_le_hyp_15198))⟩

end ExplicitBounds.CoreArithmeticNs2860
