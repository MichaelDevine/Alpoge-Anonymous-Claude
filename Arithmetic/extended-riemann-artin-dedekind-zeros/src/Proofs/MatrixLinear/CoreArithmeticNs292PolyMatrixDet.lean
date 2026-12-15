module

public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
public import Proofs.ConvexMeasure.ConvexMeasureNs620ConvexMeasure402
public import Proofs.ConvexMeasure.MatrixLinearNs1650CombinatoricsGraphLtPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.CoreArithmeticNs292

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

theorem poly_matrix_det_eq_lem {R : Type*} [CommRing R] (r : ℕ) (s : R) : (matrixDef_820 r s).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [matrixDef_820]
  · intro i j hij
    simp only [matrixDef_820]
    rw [Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij), Nat.cast_zero, zero_mul]

def zmodZmodDef_234 {R : Type*} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) :=
  (Matrix.toLinearEquiv' (matrixDef_820 r s)
    (Matrix.invertibleOfIsUnitDet _ (by rw [poly_matrix_det_eq_lem]; exact isUnit_one))).toEquiv

theorem matrix_linear_eq_lem_9656 {R : Type*} [CommRing R] (r : ℕ) (s : R) (Z : Fin (r + 1) → R) :
    zmodZmodDef_234 r s Z = sumDef_528 s Z := rfl

theorem zmod_eq_lem_1144 {n r : ℕ} {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (s : ZMod (p ^ n)) :
    MatrixLinearNs1134 fun ω => sumDef_528 s (Z ω) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 IsConvexMeasureExistsPred82 (zmodZmodDef_234 r s)

theorem convex_measure_eq_of_zmod_lem_614 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {F : towerBound → σ → ZMod (p ^ n)}
    (hF : MatrixLinearNs1134 F) (α : σ) : MatrixLinearNs1134 fun ω => F ω α :=
  ((convex_measure_iff_lem_316 (E := fun α ω => F ω α)).1 hF).1 α

def zmodZmodDef_232 {n r : ℕ} {𝔅 : Type} (Z : towerBound → 𝔅 → Fin (r + 1) → ZMod (p ^ n)) (t : ℤ) :
    towerBound → 𝔅 × Fin (r + 1) → ZMod (p ^ n) :=
  fun ω q => sumDef_528 (t : ZMod (p ^ n)) (Z ω q.1) q.2

theorem matrix_linear_prop_of_zmod_lem_20 {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : towerBound → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (t : ℤ) : MatrixLinearNs1134 (zmodZmodDef_232 Z t) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 IsConvexMeasureExistsPred82 ((Equiv.piCongrRight fun _ => zmodZmodDef_234 r (t : ZMod (p ^ n))).trans (Equiv.curry _ _ _).symm)

theorem matrix_linear_mem_of_zmod_lem_2 (S : WittSubspaceNs1120 D) {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : towerBound → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (T : 𝔅 → AbsAbsStruct r) (hT : ∀ β, IsConvexMeasureEqPred56 n (T β))
    (t : ℤ) : ∃ ℒ : Set W.M.F, CoreArithmeticNs488 ℒ ∧ (∀ β, zmodZmodDef_46 S n (T β) (fun ω => Z ω β) t ∈ ℒ) ∧
      ∀ x ∈ ℒ, ConvexMeasureNs956 x := by
  have hF := matrix_linear_prop_of_zmod_lem_20 IsConvexMeasureExistsPred82 t
  obtain ⟨ℒ, h_step_hyp_57356, hmem, hN, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (n := n) (E := fun q ω => zmodZmodDef_232 Z t ω q) hF
  refine ⟨ℒ, h_step_hyp_57356, fun β => ?_, fun x hx => (hN x hx).2.convex_measure_eq_lem_7594 hF.1⟩
  unfold zmodZmodDef_46 AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem
  exact AnalyticZeroFree.Cone.ConvexMeasureNs620.core_arithmetic_mem_lem_430 h_step_hyp_57356 fun i _ => hmem (β, i) _ (AnalyticZeroFree.Cone.abs_mem_lem_258 S (hT β i))

theorem matrix_linear_eq_zero_of_zmod_lem_6 (S : WittSubspaceNs1120 D) {n r : ℕ} (Z : towerBound → Fin (r + 1) → ZMod (p ^ n)) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    (w : Node2) : IsAbsZmodPropPred8 S n (0 : AbsAbsStruct r) Z w = 0 := by
  cases w with
  | none =>
    simp only [IsAbsZmodPropPred8, zmodDef_228, AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem]
    exact convex_measure_eq_zero_lem_840 fun i _ => AnalyticZeroFree.Cone.artin_galois_eq_zero_lem_536 S (convex_measure_eq_of_zmod_lem_614 IsConvexMeasureExistsPred82 i)
  | some v =>
    simp only [IsAbsZmodPropPred8, zmodZmodDef_46, AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem]
    exact convex_measure_eq_zero_lem_840 fun i _ => AnalyticZeroFree.Cone.artin_galois_eq_zero_lem_536 S (convex_measure_eq_of_zmod_lem_614 (zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _) i)

theorem matrix_linear_eq_of_zmod_lem_170 (S : WittSubspaceNs1120 D) {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : towerBound → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (T : 𝔅 → AbsAbsStruct r) (hT : ∀ β, IsConvexMeasureEqPred56 n (T β))
    (s : Finset 𝔅) (t : ℤ) : ConvexMeasureNs956 (core_arithmetic_prop_lem_1546 s fun β => zmodZmodDef_46 S n (T β) (fun ω => Z ω β) t) := by
  obtain ⟨ℒ, h_step_hyp_57356, hmem, h_step_hyp_15458⟩ := matrix_linear_mem_of_zmod_lem_2 S IsConvexMeasureExistsPred82 T hT t
  exact h_step_hyp_15458 _ (AnalyticZeroFree.Cone.ConvexMeasureNs620.core_arithmetic_mem_lem_430 h_step_hyp_57356 fun β _ => hmem β)

theorem matrix_linear_eq_of_zmod_lem_172 (S : WittSubspaceNs1120 D) {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : towerBound → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (T : 𝔅 → AbsAbsStruct r) (hT : ∀ β, IsConvexMeasureEqPred56 n (T β))
    (β : 𝔅) (t : ℤ) :
    core_arithmetic_prop_lem_1546 Finset.univ (fun β' => zmodZmodDef_46 S n (T β') (fun ω => Z ω β') t) =
      zmodZmodDef_46 S n (T β) (fun ω => Z ω β) t ⊞₂ core_arithmetic_prop_lem_1546 (Finset.univ.erase β) fun β' => zmodZmodDef_46 S n (T β') (fun ω => Z ω β') t := by
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -⟩ := matrix_linear_mem_of_zmod_lem_2 S IsConvexMeasureExistsPred82 T hT t
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ β)]
  exact AnalyticZeroFree.Cone.ConvexMeasureNs620.convex_measure_eq_lem_1934 h_step_hyp_57356 (Finset.notMem_erase β _) fun i _ => hmem i

end ArtinDedekindLSeries.ArtinGaloisNs38.CoreArithmeticNs292
