module
public import Proofs.ConvexMeasure.PolynomialRingsNs50CharPConvexMeasureEq
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

open Matrix PlacedTensorLiouville.MatrixLinearNs1650

private theorem matrix_det_lt_lem_6 (r : ℕ) (u : ℤ) : (matrixDef_820 r u).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [matrixDef_820]
  · intro i l hli
    simp [matrixDef_820, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]

private def matrixDef_644 (Φ : Type) [DecidableEq Φ] (r : ℕ) (u : ℤ) :
    Matrix (Φ × Fin (r + 1)) (Φ × Fin (r + 1)) ℤ :=
  (Matrix.blockDiagonal fun _ : Φ => matrixDef_820 r u).submatrix Prod.swap Prod.swap

private theorem det_eq_lem_6 (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) :
    (matrixDef_644 Φ r u).det = 1 := by
  have h := Matrix.det_submatrix_equiv_self (Equiv.prodComm Φ (Fin (r + 1)))
    (Matrix.blockDiagonal fun _ : Φ => matrixDef_820 r u)
  rw [matrixDef_644, show (Prod.swap : Φ × Fin (r + 1) → Fin (r + 1) × Φ) = Equiv.prodComm Φ (Fin (r + 1)) from rfl, h,
    Matrix.det_blockDiagonal]
  simp [matrix_det_lt_lem_6]

private theorem zmod_eq_lem_630 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r N : ℕ} (u : ℤ)
    (Z : Φ × Fin (r + 1) → ZMod N) (φ : Φ) (i : Fin (r + 1)) :
    ((matrixDef_644 Φ r u).map (Int.cast : ℤ → ZMod N) *ᵥ Z) (φ, i) = sumDef_528 (u : ZMod N) (fun l => Z (φ, l)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, matrixDef_644, Matrix.map_apply,
    Matrix.submatrix_apply, Prod.swap, Matrix.blockDiagonal_apply]
  rw [Finset.sum_eq_single φ]
  · simp [sumDef_528, matrixDef_820, Matrix.mulVec, dotProduct]
  · intro φ' _ h
    simp [Ne.symm h]
  · simp

private theorem matrix_linear_eq_of_matrix_det_lem_130 {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} [NeZero N]
    {E : towerBound → σ → ZMod N} (hE : MatrixLinearNs1134 E) (M : Matrix σ σ (ZMod N)) (hM : IsUnit M.det) :
    MatrixLinearNs1134 fun ω => M *ᵥ E ω :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE
    { toFun := fun z => M *ᵥ z
      invFun := fun z => M⁻¹ *ᵥ z
      left_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
      right_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM] }

private theorem det_zmod_eq_lem_12 (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) (N : ℕ) :
    ((matrixDef_644 Φ r u).map (Int.cast : ℤ → ZMod N)).det = 1 := by
  rw [show (matrixDef_644 Φ r u).map (Int.cast : ℤ → ZMod N) = (Int.castRingHom (ZMod N)).mapMatrix (matrixDef_644 Φ r u)
    from rfl, ← RingHom.map_det, det_eq_lem_6, map_one]

private theorem zmod_eq_of_prime_lem {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
    {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (a : Φ → AbsAbsStruct r) (ha : ∀ φ i, ConvexMeasureNs1910 n (a φ i))
    {E : towerBound → Φ × Fin (r + 1) → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) (u : ℤ) :
    (core_arithmetic_prop_lem_1546 Finset.univ fun φ => Cone.ideal_mem_of_mvpoly_poly_lem S n (a φ) fun ω => sumDef_528 (u : ZMod (p ^ n)) fun l => E ω (φ, l)) =
      Cone.ideal_mem_of_mvpoly_poly_lem S n (fun q => a q.1 q.2) fun ω => (matrixDef_644 Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω := by
  have hF : MatrixLinearNs1134 fun ω => (matrixDef_644 Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω :=
    matrix_linear_eq_of_matrix_det_lem_130 hE _ (by rw [det_zmod_eq_lem_12]; exact isUnit_one)
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -, -⟩ :=
    S.convex_measure_eq_zero_of_zmod_lem_32 (E := fun q ω => ((matrixDef_644 Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω) q) hF
  have hu : ∀ q : Φ × Fin (r + 1), primeZmodDef_20 S n (a q.1 q.2)
      (fun ω => ((matrixDef_644 Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω) q) ∈ ℒ :=
    fun q => hmem q _ (AnalyticZeroFree.Cone.abs_mem_lem_258 S (ha q.1 q.2))
  rw [Cone.ideal_mem_of_mvpoly_poly_lem, h_step_hyp_57356.core_arithmetic_eq_lem_576 hu]
  refine convex_measure_eq_lem_5068 fun φ _ => ?_
  rw [Cone.ideal_mem_of_mvpoly_poly_lem]
  refine convex_measure_eq_lem_5068 fun i _ => ?_
  simp only [zmod_eq_lem_630]

theorem matrix_linear_prop_of_prime_zmod_lem_2 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (n : ℕ) {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {r : ℕ} (a : Φ → AbsAbsStruct r) (ha : ∀ φ i, ConvexMeasureNs1910 n (a φ i)) {s : ℕ → ℝ → ℝ≥0} (hs : ConvexMeasureNs1910 n s)
    (hle : ∀ φ i m μ, a φ i m μ ≤ s m μ) {E : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) (u : ℤ)
    {Γ : Type} {V : towerBound → Γ} (hV : Loc V) :
    tensorLiouvilleDef_126 (CoreArithmeticNs32.primeZmodDef_48 (w := w) P n a E (some u)) (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' V) ≤
      tensorLiouvilleDef_126 (Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P hP) n (fun _ => s) E) (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' V) := by
  have h_exists_hyp_210 : CoreArithmeticNs32.primeZmodDef_48 (w := w) P n a E (some u) = Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P hP) n (fun q => a q.1 q.2)
      fun ω => (matrixDef_644 Φ r u).map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) *ᵥ E ω := by
    simp only [CoreArithmeticNs32.primeZmodDef_48, hP, ↓reduceDIte]
    exact zmod_eq_of_prime_lem (w.sys P hP) a ha hE u
  rw [h_exists_hyp_210]
  have key := ArtinDedekindLSeries.PolynomialRingsNs50.zmod_le_of_matrix_det_lem (w.sys P hP) (fun q => ha q.1 q.2) hs (fun q => hle q.1 q.2) (matrixDef_644 Φ r u)
    (by rw [det_eq_lem_6, Int.cast_one]; exact isUnit_one) hE hV
  exact key

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226
