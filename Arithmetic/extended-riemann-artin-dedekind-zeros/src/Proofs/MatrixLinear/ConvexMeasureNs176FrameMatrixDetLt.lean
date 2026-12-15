module
public import Proofs.ConvexMeasure.ConvexMeasureNs176ZmodZmod134
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146.ConvexMeasureNs176

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

open Matrix

section Frame

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

theorem matrix_det_lt_lem_4 (r : ℕ) (u : ℤ) : (matrixDef_820 r u).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [matrixDef_820]
  · intro i l hli
    simp [matrixDef_820, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]

def matrixDetDef_26 (Φ : Type) [DecidableEq Φ] (r : ℕ) (u : ℤ) : Matrix (Φ × Fin (r + 1)) (Φ × Fin (r + 1)) ℤ :=
  (Matrix.blockDiagonal fun _ : Φ => matrixDef_820 r u).submatrix Prod.swap Prod.swap

theorem det_eq_lem_148 (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) : (matrixDetDef_26 Φ r u).det = 1 := by
  have h := Matrix.det_submatrix_equiv_self (Equiv.prodComm Φ (Fin (r + 1)))
    (Matrix.blockDiagonal fun _ : Φ => matrixDef_820 r u)
  rw [matrixDetDef_26, show (Prod.swap : Φ × Fin (r + 1) → Fin (r + 1) × Φ) = Equiv.prodComm Φ (Fin (r + 1)) from rfl, h,
    Matrix.det_blockDiagonal]
  simp [matrix_det_lt_lem_4]

theorem zmod_eq_lem_16 {N : ℕ} (u : ℤ) (Z : Φ × Fin (r + 1) → ZMod N) (φ : Φ) (i : Fin (r + 1)) :
    ((matrixDetDef_26 Φ r u).map (Int.cast : ℤ → ZMod N) *ᵥ Z) (φ, i) = sumDef_528 (u : ZMod N) (fun l => Z (φ, l)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, matrixDetDef_26, Matrix.map_apply,
    Matrix.submatrix_apply, Prod.swap, Matrix.blockDiagonal_apply]
  rw [Finset.sum_eq_single φ]
  · simp [sumDef_528, matrixDef_820, Matrix.mulVec, dotProduct]
  · intro φ' _ h
    simp [Ne.symm h]
  · simp

theorem det_zmod_eq_lem_14 (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) (N : ℕ) :
    ((matrixDetDef_26 Φ r u).map (Int.cast : ℤ → ZMod N)).det = 1 := by
  rw [show (matrixDetDef_26 Φ r u).map (Int.cast : ℤ → ZMod N) = (Int.castRingHom (ZMod N)).mapMatrix (matrixDetDef_26 Φ r u)
    from rfl, ← RingHom.map_det, det_eq_lem_148, map_one]

end Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem matrix_linear_eq_of_matrix_det_lem_62 {N : ℕ} [NeZero N] {E₁ E₂ : towerBound → σ → ZMod N} (h : MatrixLinearNs1134 fun o => (E₁ o, E₂ o))
    (M : Matrix σ σ (ZMod N)) (hM : IsUnit M.det) : MatrixLinearNs1134 fun o => (M *ᵥ E₁ o, M *ᵥ E₂ o) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h
    { toFun := fun z => (M *ᵥ z.1, M *ᵥ z.2)
      invFun := fun z => (M⁻¹ *ᵥ z.1, M⁻¹ *ᵥ z.2)
      left_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
      right_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM] }

theorem matrix_linear_eq_of_zmod_lem_126 {N : ℕ} [NeZero N] {E₁ E₂ : towerBound → σ → ZMod N} (h : MatrixLinearNs1134 fun o => (E₁ o, E₂ o)) :
    MatrixLinearNs1134 fun o => (E₁ o, E₁ o + E₂ o) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h
    { toFun := fun x => (x.1, x.1 + x.2)
      invFun := fun x => (x.1, x.2 - x.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

theorem combinatorics_graph_eq_of_zmod_lem_52 (S : WittSubspaceNs1120 D) {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (b : Φ → AbsAbsStruct r)
    (hb : ∀ φ i, ConvexMeasureNs1910 n (b φ i)) {E : towerBound → Φ × Fin (r + 1) → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    (core_arithmetic_prop_lem_1546 Finset.univ fun φ => Cone.ideal_mem_of_mvpoly_poly_lem S n (b φ) fun o l => E o (φ, l)) =
      Cone.ideal_mem_of_mvpoly_poly_lem S n (fun q => b q.1 q.2) E := by
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (E := fun q o => E o q) hE
  have hu : ∀ q : Φ × Fin (r + 1), primeZmodDef_20 S n (b q.1 q.2) (fun o => E o q) ∈ ℒ :=
    fun q => hmem q _ (AnalyticZeroFree.Cone.abs_mem_lem_258 S (hb q.1 q.2))
  rw [Cone.ideal_mem_of_mvpoly_poly_lem, h_step_hyp_57356.core_arithmetic_eq_lem_576 hu]
  rfl

theorem matrix_linear_eq_of_matrix_det_lem_20 (S : WittSubspaceNs1120 D) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ConvexMeasureNs1910 n (A α))
    (M : Matrix σ σ (ZMod (p ^ n))) (hM : IsUnit M.det) {F₁ F₂ : towerBound → σ → ZMod (p ^ n)}
    (h : MatrixLinearNs1134 fun o => (F₁ o, F₂ o)) :
    Cone.ideal_mem_of_mvpoly_poly_lem S n A (fun o => M *ᵥ F₁ o) ⊞₂ Cone.ideal_mem_of_mvpoly_poly_lem S n A (fun o => M *ᵥ F₂ o) =
      Cone.ideal_mem_of_mvpoly_poly_lem S n A (fun o => M *ᵥ F₁ o) ⊞₂ Cone.ideal_mem_of_mvpoly_poly_lem S n A (fun o => M *ᵥ (F₁ o + F₂ o)) := by
  rw [convex_measure_eq_of_zmod_lem_378 S hA (matrix_linear_eq_of_matrix_det_lem_62 h M hM)]
  simp only [Matrix.mulVec_add]

theorem matrix_linear_prop_of_prime_zmod_lem_4 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (P : Nat.Primes) (n : ℕ)
    (a : Φ → AbsAbsStruct r) (ha : ∀ φ, IsConvexMeasureEqPred56 n (a φ)) {E₁ E₂ : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}
    (h : MatrixLinearNs1134 fun o => (E₁ o, E₂ o)) (v : Node2) :
    CoreArithmeticNs32.primeZmodDef_48 (w := w) P n a E₁ v ⊞₂ CoreArithmeticNs32.primeZmodDef_48 (w := w) P n a E₂ v =
      CoreArithmeticNs32.primeZmodDef_48 (w := w) P n a E₁ v ⊞₂ CoreArithmeticNs32.primeZmodDef_48 (w := w) P n a (fun o => E₁ o + E₂ o) v := by
  unfold CoreArithmeticNs32.primeZmodDef_48
  split_ifs with h7
  · have h₁ : MatrixLinearNs1134 E₁ := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h
    have h₂ : MatrixLinearNs1134 E₂ := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h
    have h₃ : MatrixLinearNs1134 fun o => E₁ o + E₂ o := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (matrix_linear_eq_of_zmod_lem_126 h)
    cases v with
    | none =>
      simp only [IsAbsZmodPropPred8, zmodDef_228]
      rw [combinatorics_graph_eq_of_zmod_lem_52 _ (fun φ => a φ ∘ Fin.rev) (fun φ i => ha φ _) h₁,
        combinatorics_graph_eq_of_zmod_lem_52 _ (fun φ => a φ ∘ Fin.rev) (fun φ i => ha φ _) h₂,
        combinatorics_graph_eq_of_zmod_lem_52 _ (fun φ => a φ ∘ Fin.rev) (fun φ i => ha φ _) h₃]
      have hA : ∀ q : Φ × Fin (r + 1), ConvexMeasureNs1910 n ((a q.1 ∘ Fin.rev) q.2) := fun q => ha q.1 _
      have t1 := convex_measure_eq_of_zmod_lem_378 (w.sys P h7) hA h
      exact t1
    | some u =>
      simp only [IsAbsZmodPropPred8, zmodZmodDef_46]
      set M := (matrixDetDef_26 Φ r u).map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) with h_step_hyp_22732
      have hM : IsUnit M.det := by rw [h_step_hyp_22732, det_zmod_eq_lem_14]; exact isUnit_one
      have key : ∀ E : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n),
          (fun φ => Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n (a φ) fun o => sumDef_528 (u : ZMod ((P : ℕ) ^ n)) fun l => E o (φ, l)) =
            fun φ => Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n (a φ) fun o l => (M *ᵥ E o) (φ, l) := by
        intro E
        funext φ
        congr 1
        funext o l
        rw [h_step_hyp_22732, zmod_eq_lem_16]
      have hu : ∀ {E : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}, MatrixLinearNs1134 E → MatrixLinearNs1134 fun o => M *ᵥ E o :=
        fun hE => CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE
          { toFun := fun z => M *ᵥ z
            invFun := fun z => M⁻¹ *ᵥ z
            left_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
            right_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM] }
      have hb : ∀ φ i, ConvexMeasureNs1910 n (a φ i) := fun φ i => ha φ i
      rw [key, key, key, combinatorics_graph_eq_of_zmod_lem_52 _ a hb (hu h₁), combinatorics_graph_eq_of_zmod_lem_52 _ a hb (hu h₂), combinatorics_graph_eq_of_zmod_lem_52 _ a hb (hu h₃)]
      have hA : ∀ q : Φ × Fin (r + 1), ConvexMeasureNs1910 n (a q.1 q.2) := fun q => ha q.1 q.2
      have t1 := matrix_linear_eq_of_matrix_det_lem_20 (w.sys P h7) hA M hM h
      exact t1
  · rfl

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146.ConvexMeasureNs176
