module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisEqPart4
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableLePrime
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureSubset
public import Proofs.ConvexMeasure.MatrixLinearNs1134ConvexMeasure14
public import Proofs.MatrixLinear.CombinatoricsGraphNs618ArtinGaloisMatrix
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart10
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart6
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphNs282
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraph636
public import Proofs.ConvexMeasure.IndepFramesSurjective

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace MatrixLinearNs1712

def IsMatrixDetCoprimeNeZeroPred (v : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(v : ℤ); 0, 1]

theorem det_coprime_ne_zero_lem :
    (∀ v : Fin 3, (IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v)).det = 1) ∧
      (Pairwise fun v v' : Fin 3 => IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v) 0 0 * IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v') 0 1 -
        IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v) 0 1 * IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v') 0 0 ≠ 0) ∧
      (∀ v : Fin 3, matrixMatrixDef_2 (IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v)) ≤ 6) ∧ IsCoprime ((6, 1) : ℤ × ℤ).1 ((6, 1) : ℤ × ℤ).2 ∧
      (∀ v : Fin 3, IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v) 0 0 * ((6, 1) : ℤ × ℤ).1 + IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v) 0 1 * ((6, 1) : ℤ × ℤ).2 ≠ 0) ∧
      ht ((6, 1) : ℤ × ℤ) ≤ Real.log ((6 : ℕ) : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> simp [IsMatrixDetCoprimeNeZeroPred, convexMeasureDef_106, Matrix.det_fin_two]
  · intro v v' h_eq_hyp_9068
    fin_cases v <;> fin_cases v' <;> simp_all [IsMatrixDetCoprimeNeZeroPred, convexMeasureDef_106]
  · intro v
    unfold matrixMatrixDef_2
    apply Finset.sup_le
    rintro ⟨i, j⟩ -
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [IsMatrixDetCoprimeNeZeroPred, convexMeasureDef_106]
  · exact isCoprime_one_right
  · intro v
    fin_cases v <;> simp [IsMatrixDetCoprimeNeZeroPred, convexMeasureDef_106]
  · unfold ht
    norm_num

theorem matrix_linear_eq_lem_9026 {R : Type} [CommRing R] [Fintype R] {A B : towerBound → R} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B))
    (c : R) : MatrixLinearNs1134 fun ω => A ω + c * B ω := by
  let e : R × R ≃ R × R :=
    { toFun := fun x => (x.1 + c * x.2, x.2)
      invFun := fun x => (x.1 - c * x.2, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have h2 : MatrixLinearNs1134 fun ω => e (mvpoly_poly_eq_lem_28 A B ω) := h.comp (convex_measure_eq_lem_4216 e)
  exact MatrixLinearNs1134.computable_eq_lem_10 (E' := B) (by simpa [e, mvpoly_poly_eq_lem_28] using h2)

open Classical in
theorem matrix_linear_eq_of_prime_lem_36 {A : MatrixLinearNs110} (P : Nat.Primes) (y : Fin 3 → (A.res P).M.F)
    (z : OnePoint (PrimeZmodPrimeStruct P) → (A.res P).M.F)
    (hz : ∀ v, z ((((convexMeasureDef_106 v : ℕ) : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) = y v) :
    convexMeasureDef_844 (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((convexMeasureDef_106 v : ℕ) : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) z
        (((6 : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) =
      IsConvexMeasureExistsPred82 (P : ℕ) (fun i => ((convexMeasureDef_106 i : ℕ) : ℤ)) y 6 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  rw [CoreArithmeticNs2200.combinatorics_graph_eq_of_zmod_lem_4 (w := fun x => z (linear_recurrence_le_lem (P : ℕ) x)) (fun i => by rw [CoreArithmeticNs2200.zmod_eq_lem_690]; exact hz i) 6,
    ← PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs196.combinatorics_graph_eq_of_zmod_lem_26, CoreArithmeticNs2200.zmod_eq_lem_690]
  congr 1
  ext x
  simp [CoreArithmeticNs2200.convexMeasureDef_14, CoreArithmeticNs2200.zmod_eq_lem_690]

end MatrixLinearNs1712

end AnalyticZeroFree
