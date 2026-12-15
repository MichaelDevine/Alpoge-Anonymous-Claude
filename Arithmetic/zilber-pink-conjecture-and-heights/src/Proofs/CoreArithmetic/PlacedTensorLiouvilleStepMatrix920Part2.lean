module
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleSubMatrixSumIffPart2
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleLogLe1032Part2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs872
open MatrixLinearNs110

section h_step_hyp_25920
variable {ι ι' : Type} (e : Option ι' ≃ ι)

open Classical in
def matrixDef_920 : Matrix ι ι' ℤ := fun k j => if k = e (some j) then 1 else 0
def matrixDef_308 (v : ι' → ℤ) : ι → ℤ := fun k => (e.symm k).elim 1 v
open Classical in
def matrixDef_732 : Matrix Unit ι ℤ := fun _ k => if k = e none then 1 else 0

theorem core_arithmetic_eq_lem_14298 (v : ι' → ℤ) : matrixDef_308 e v (e none) = 1 := by simp [matrixDef_308]
theorem core_arithmetic_eq_zero_lem_1032 (v : ι' → ℤ) (j : ι') : matrixDef_308 e v (e (some j)) = v j := by simp [matrixDef_308]

variable [Fintype ι']
theorem matrix_eq_zero_lem_50 (u : ι' → ℤ) : (matrixDef_920 e).mulVec u (e none) = 0 := by simp [matrixDef_920, Matrix.mulVec, dotProduct]
theorem matrix_eq_lem_2858 (u : ι' → ℤ) (j : ι') : (matrixDef_920 e).mulVec u (e (some j)) = u j := by
  simp only [matrixDef_920, Matrix.mulVec, dotProduct, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [e.injective.eq_iff, Ne.symm hi]) (by simp)]
  simp

def matrixMatrixDef_298 {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ) : Matrix ι (Fin (n + 1)) ℤ :=
  fun k => Fin.cons (matrixDef_308 e v k) fun i => (matrixDef_920 e).mulVec (fun j => w j i) k

variable {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ)
theorem core_arithmetic_eq_lem_2652 (k : ι) : matrixMatrixDef_298 e v w k 0 = matrixDef_308 e v k := rfl
theorem core_arithmetic_eq_lem_3770 (k : ι) (i : Fin n) :
    matrixMatrixDef_298 e v w k i.succ = (matrixDef_920 e).mulVec (fun j => w j i) k := by simp [matrixMatrixDef_298]

theorem core_arithmetic_eq_zero_lem_914 : IsAbsExistsPred210 (matrixMatrixDef_298 e v w) (e none) = 1 := by
  simp [IsAbsExistsPred210, Fin.sum_univ_succ, core_arithmetic_eq_lem_2652, core_arithmetic_eq_lem_3770, core_arithmetic_eq_lem_14298, matrix_eq_zero_lem_50]
theorem core_arithmetic_eq_zero_lem_880 (j : ι') :
    IsAbsExistsPred210 (matrixMatrixDef_298 e v w) (e (some j)) = (if v j = 0 then 0 else 1) + IsAbsExistsPred210 w j := by
  simp only [IsAbsExistsPred210, Fin.sum_univ_succ, core_arithmetic_eq_lem_2652, core_arithmetic_eq_lem_3770, core_arithmetic_eq_zero_lem_1032, matrix_eq_lem_2858]

theorem sum_eq_lem_1376 [Fintype ι] (f : ι → ℝ) : ∑ k, f k = f (e none) + ∑ j, f (e (some j)) := by
  rw [← e.sum_comp, Fintype.sum_option]

end h_step_hyp_25920

variable {A : MatrixLinearNs110} {ι κ : Type} [Fintype ι] [Fintype κ]

def index (ℓ : Nat.Primes) (S' S : A.M.Sub ι) (v : ι → ℤ) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ S') (A.IsPolynomialRingsExistsPred102 ℓ S ⊔ CoreArithmeticNs170.Sub.suppSumDef v (A.pl ℓ).T.o)

theorem convex_measure_le_lem_3632 (ℓ : Nat.Primes) (S : A.M.Sub ι) : A.IsPolynomialRingsExistsPred102 ℓ S ≤ (A.pl ℓ).T.o.pow ι :=
  MatrixLinearNs110.core_arithmetic_eq_lem_14748 (A := A) (ι := ι) ℓ ▸ (A.IsPolynomialRingsExistsPred102 ℓ).monotone le_top

theorem core_arithmetic_eq_of_matrix_prime_lem_12 (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) (T : A.M.Sub κ) :
    A.IsPolynomialRingsExistsPred102 ℓ (T.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ s)) = (A.pl ℓ).T.o.pow ι ⊓ (A.IsPolynomialRingsExistsPred102 ℓ T).tensorLiouvilleDef_10 s := by
  simpa [MatrixLinearNs110.core_arithmetic_eq_lem_14748] using A.core_arithmetic_eq_of_matrix_prime_lem_12 ℓ s ⊤ T

section Step
variable [DecidableEq ι] [DecidableEq κ] {s : Matrix κ ι ℤ} {r : Matrix ι κ ℤ} {c : ι → ℤ} {d : Matrix Unit ι ℤ}
  (h : MatrixLinearNs30 s r c d)
include h

theorem MatrixLinearNs30.core_arithmetic_eq_of_prime_lem_54 (ℓ : Nat.Primes) (S : A.M.Sub ι) :
    index ℓ ((IsAbsExistsPred156 s S).tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ s)) S c = A.matrixMatrixPrimeDef ℓ s S := by
  rw [index, core_arithmetic_eq_of_matrix_prime_lem_12, ← h.ideal_eq_of_mvpoly_poly_lem _ (convex_measure_le_lem_3632 ℓ S)]
  exact h.matrix_linear_eq_lem_13640 _ _ (convex_measure_le_lem_3632 ℓ _) _

theorem MatrixLinearNs30.core_arithmetic_eq_of_prime_lem_2 (ℓ : Nat.Primes) (T' T : A.M.Sub κ) (u : κ → ℤ) :
    index ℓ (T'.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ s)) (T.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ s)) (r.mulVec u) = index ℓ T' T u := by
  rw [index, index, core_arithmetic_eq_of_matrix_prime_lem_12, core_arithmetic_eq_of_matrix_prime_lem_12, ← h.matrix_linear_eq_lem_8928]
  exact h.matrix_linear_eq_lem_13640 _ _ (convex_measure_le_lem_3632 ℓ _) _

theorem MatrixLinearNs30.core_arithmetic_eq_lem_24864 (S : A.M.Sub ι) :
    (IsAbsExistsPred156 s S).tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ s) = S ⊔ CoreArithmeticNs170.Sub.suppSumDef (fun k => (c k : ℚ)) ⊤ := by
  have := (h.matrix_det_eq_lem_2 (Int.castRingHom ℚ)).ideal_eq_of_mvpoly_poly_lem (M := A.M.toCoreArithmeticNs170) ⊤ (Z := S) (by rw [matrix_eq_lem_40]; exact le_top)
  rwa [matrix_eq_lem_40, top_inf_eq] at this

theorem MatrixLinearNs30.core_arithmetic_eq_lem_23872 (T : A.M.Sub κ) (u : κ → ℤ) :
    (T ⊔ CoreArithmeticNs170.Sub.suppSumDef (fun j => (u j : ℚ)) ⊤).tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ s) =
      T.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ s) ⊔ CoreArithmeticNs170.Sub.suppSumDef (fun k => (r.mulVec u k : ℚ)) ⊤ := by
  have := (h.matrix_det_eq_lem_2 (Int.castRingHom ℚ)).matrix_linear_eq_lem_8928 (M := A.M.toCoreArithmeticNs170) ⊤ T fun j => (u j : ℚ)
  rw [matrix_eq_lem_40, top_inf_eq, top_inf_eq] at this
  convert this using 3
  ext k; simp [Matrix.mulVec, dotProduct]

theorem MatrixLinearNs30.core_arithmetic_prop_of_card_lem_38 (hc : Fintype.card ι = Fintype.card κ + 1) (T : A.M.Sub κ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (T.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ s)) = ConvexMeasureNs826.matrixLinearDef_900 T + 1 := by
  rw [← A.mass]; exact (h.matrix_det_eq_lem_2 (Int.castRingHom ℚ)).core_arithmetic_eq_of_matrix_lem_142 A.M hc T

end Step

structure CoreArithmeticStepNs (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) {n : ℕ} (v : Matrix ι (Fin n) ℤ)
    (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ) : Prop where
  first : T 0 = S
  next : ∀ i : Fin n, T (i + 1) = T i ⊔ CoreArithmeticNs170.Sub.suppSumDef (fun j => (v j i : ℚ)) ⊤
  last : T n = ⊤
  tensorLiouvilleDef_76 : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j
  ind : X = ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
    ∑ i : Fin n, index ℓ (T (i + 1)) (T i) fun j => v j i
  score : y = ∑ j, a j - ∑ i : Fin n, lam i * (ConvexMeasureNs826.matrixLinearDef_900 (T (i + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (T i)) -
    ∑ j, Real.log (c j + IsAbsExistsPred210 v j : ℕ)

omit [Fintype ι] in
theorem core_arithmetic_eq_lem_10002 [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' :=
  submodule_matrix_sum_eq_lem fun x => by simp [Subsingleton.elim x 0, zero_mem]

theorem CoreArithmeticStepNs.witt_subspace_exists_lem_2 [IsEmpty ι] (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) :
    CoreArithmeticStepNs S a c 0 0 (n := 0) 0 (fun _ => S) 0 :=
  ⟨rfl, fun i => i.elim0, core_arithmetic_eq_lem_10002 _ _, fun _ i => i.elim0, by simp, by simp⟩

theorem CoreArithmeticStepNs.computable_eq_lem_6 [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) {u : κ → ℤ} {s : Matrix κ ι ℤ}
    (hs : MatrixLinearNs30 s (matrixDef_920 e) (matrixDef_308 e u) (matrixDef_732 e)) {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ}
    {X : ℝ≥0∞} {y : ℝ} (hu : ∀ j, u j ≠ 0 → Real.log |(u j : ℝ)| ≤ a (e none) - a (e (some j)))
    {n : ℕ} {v : Matrix κ (Fin n) ℤ} {T : ℕ → A.M.Sub κ} {lam : Fin n → ℝ}
    (h : CoreArithmeticStepNs (IsAbsExistsPred156 s S) (fun j => a (e (some j))) (fun j => c (e (some j)) + if u j = 0 then 0 else 1)
      X y v T lam) :
    CoreArithmeticStepNs S a c (A.logPrimeSumDef_10 s S + X) (y + a (e none) * (ConvexMeasureNs826.matrixLinearDef_900 S - ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 s S)) - Real.log (1 + c (e none)))
      (matrixMatrixDef_298 e u v) (fun i => i.rec S fun i _ => (T i).tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ s)) (Fin.cons (a (e none)) lam) := by
  have hc : Fintype.card ι = Fintype.card κ + 1 := by rw [← Fintype.card_option, Fintype.card_congr e]
  have h_eq_hyp_2578 (k : ℕ) : ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) ((T k).tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ s)) = ConvexMeasureNs826.matrixLinearDef_900 (T k) + 1 := hs.core_arithmetic_prop_of_card_lem_38 hc _
  refine ⟨rfl, fun i => ?_, ?_, fun j i hji => ?_, ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.val_zero, core_arithmetic_eq_lem_2652]
      exact h.first ▸ hs.core_arithmetic_eq_lem_24864 S
    · simp only [Fin.val_succ, core_arithmetic_eq_lem_3770]
      exact (congrArg _ (h.next i)).trans (hs.core_arithmetic_eq_lem_23872 _ _)
  · show (T n).tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ s) = ⊤
    rw [h.last, matrix_mem_lem]
  · obtain ⟨o, rfl⟩ := e.surjective j
    refine Fin.cases (fun hji => ?_) (fun i hji => ?_) i hji
    · rw [core_arithmetic_eq_lem_2652] at hji ⊢
      cases o with
      | none => simp [core_arithmetic_eq_lem_14298]
      | some j => rw [core_arithmetic_eq_zero_lem_1032] at hji ⊢; exact hu j hji
    · rw [core_arithmetic_eq_lem_3770] at hji ⊢
      cases o with
      | none => exact absurd (matrix_eq_zero_lem_50 e _) hji
      | some j => rw [matrix_eq_lem_2858] at hji ⊢; exact h.tensorLiouvilleDef_76 j i hji
  · rw [h.ind, MatrixLinearNs110.logPrimeSumDef_10, ← ENNReal.tsum_add]
    refine tsum_congr fun ℓ => ?_
    rw [← mul_add, Fin.sum_univ_succ]
    congr 2
    · simp only [Fin.val_zero, core_arithmetic_eq_lem_2652]
      exact (h.first ▸ hs.core_arithmetic_eq_of_prime_lem_54 ℓ S).symm
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, core_arithmetic_eq_lem_3770]
      exact (hs.core_arithmetic_eq_of_prime_lem_2 ℓ _ _ _).symm
  · have hm (j : κ) : ((c (e (some j)) + IsAbsExistsPred210 (matrixMatrixDef_298 e u v) (e (some j)) : ℕ) : ℝ) =
        ((c (e (some j)) + if u j = 0 then 0 else 1) + IsAbsExistsPred210 v j : ℕ) := by
      rw [core_arithmetic_eq_zero_lem_880, add_assoc]
    rw [sum_eq_lem_1376 e a, sum_eq_lem_1376 e, Fin.sum_univ_succ, core_arithmetic_eq_zero_lem_914]
    simp only [hm, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, h_eq_hyp_2578, Nat.rec_zero]
    rw [h.first, h.score, add_comm (c (e none))]
    push_cast; simp only [add_sub_add_right_eq_sub]; ring

theorem CoreArithmeticStepNs.log_card_le_lem_12 {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.IsAbsExistsPred4) {a : ι → ℝ} {c : ι → ℕ} {X : ℝ≥0∞}
    {y : ℝ} {n : ℕ} {v : Matrix ι (Fin n) ℤ} {T : ℕ → A.M.Sub ι} {lam : Fin n → ℝ}
    (h : CoreArithmeticStepNs (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) a c X y v T lam) :
    X ≠ ∞ ∧ X.toReal + y ≤ ∑ j, (a j * ConvexMeasureNs826.matrixLinearDef_900 (U j) + Real.binEntropy (ConvexMeasureNs826.matrixLinearDef_900 (U j))) := by
  classical
  obtain ⟨w, hw, hX⟩ := A.matrix_fld_18 n U v T hU h.first h.next h.last
  replace hX : X ≤ ENNReal.ofReal (matrixDef_120 (Matrix.fromCols 1 v) w) := by rw [h.ind]; exact hX
  have hX' : X.toReal ≤ matrixDef_120 (Matrix.fromCols 1 v) w := ENNReal.toReal_le_of_le_ofReal (combinatorics_graph_le_of_matrix_lem_8 hw) hX
  have hc := convex_measure_le_of_matrix_lem_30 hw h.tensorLiouvilleDef_76 c
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX, ?_⟩
  rw [h.score]
  simp only [Finset.sum_add_distrib] at hc ⊢
  linarith

end CoreArithmeticNs872
end PlacedTensorLiouville
