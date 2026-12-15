module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixSumIffPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace MatrixLinearNs2830
open MatrixLinearNs110
variable {A : MatrixLinearNs110} {ι κ κ' μ : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem matrix_linear_eq_lem_9434 (x : ι ⊕ κ → A.M.W) :
    arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_212 ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [matrix_sum_iff_lem_12, matrixDef_212, matrixMatrixDef_262]

omit [Fintype ι] in
theorem abs_lt_lem_460 (z : κ → A.M.W) :
    arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_774 ι κ)) z = Sum.elim (fun _ => 0) z := by
  classical
  ext (i | k) <;> simp [matrix_sum_iff_lem_12, matrixDef_774, matrixMatrixDef_262]

theorem matrix_eq_lem_1398 [DecidableEq κ] : (matrixDef_774 ι κ).transpose * matrixDef_774 ι κ = 1 := by
  ext k k'
  simp [Matrix.mul_apply, matrixDef_774, Matrix.one_apply, Fintype.sum_sum_type, eq_comm]

theorem core_arithmetic_eq_lem_10514 (S : A.M.Sub (ι ⊕ κ)) : card_eq_lem_12 (matrixDef_212 ι κ) S = IsAbsExistsPred156 (matrixDef_774 ι κ) (flat S) := by
  ext x
  simp only [Submodule.mem_inf, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, Submodule.mem_bot, CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6, matrix_linear_eq_lem_9434,
    abs_lt_lem_460]
  refine ⟨fun ⟨hx, h0⟩ => ⟨fun k => x (.inr k), ?_⟩, ?_⟩
  · have e : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
      ext (i | k)
      exacts [by simpa [matrix_linear_eq_lem_9434] using (congrFun h0 i).symm, rfl]
    exact ⟨e ▸ hx, e⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, (Submodule.mem_bot ℚ).2 (by rw [matrix_linear_eq_lem_9434]; rfl)⟩

theorem core_arithmetic_eq_lem_20884 {T T' : A.M.Sub κ} (h : IsAbsExistsPred156 (matrixDef_774 ι κ) T = IsAbsExistsPred156 (matrixDef_774 ι κ) T') :
    T = T' := by
  classical
  have key (T : A.M.Sub κ) : IsAbsExistsPred156 (matrixDef_774 ι κ).transpose (IsAbsExistsPred156 (matrixDef_774 ι κ) T) = T := by
    rw [matrix_inj_eq_lem_38, matrix_eq_lem_1398, IsAbsExistsPred156, matrix_inj_exists_lem_8, CoreArithmeticNs170.Sub.matrix_eq_lem]
  rw [← key T, h, key]

theorem core_arithmetic_eq_lem_8508 (S : A.M.Sub (ι ⊕ κ)) :
    ConvexMeasureNs826.matrixLinearDef_900 S = ConvexMeasureNs826.matrixLinearDef_900 (core_arithmetic_eq_lem_20108 S) + ConvexMeasureNs826.matrixLinearDef_900 (flat S) := by
  classical
  rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ (matrixDef_212 ι κ)) S]
  change _ + ConvexMeasureNs826.matrixLinearDef_900 (card_eq_lem_12 (matrixDef_212 ι κ) S) = _
  rw [core_arithmetic_eq_lem_10514, IsAbsExistsPred156, matrix_linear_prop_of_matrix_lem_90 (s := matrixMatrixDef_262 ℚ (matrixDef_774 ι κ).transpose)
    (by rw [← matrix_eq_lem_312, matrix_eq_lem_1398, matrix_inj_exists_lem_8])]

theorem core_arithmetic_eq_of_matrix_lem_400 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    card_eq_lem_12 s (IsAbsExistsPred156 t S) = IsAbsExistsPred156 t (card_eq_lem_12 (s * t) S) := by
  dsimp only [card_eq_lem_12, IsAbsExistsPred156]
  rw [matrix_eq_lem_312, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14]

section h_step_hyp_61348
variable {p : Matrix (ι ⊕ κ') (ι ⊕ κ) ℤ} {q : Matrix κ' κ ℤ}
  (h₁ : matrixDef_212 ι κ' * p = matrixDef_212 ι κ) (h₂ : p * matrixDef_774 ι κ = matrixDef_774 ι κ' * q) (S : A.M.Sub (ι ⊕ κ))
include h₁

theorem core_arithmetic_eq_lem_12656 : core_arithmetic_eq_lem_20108 (IsAbsExistsPred156 p S) = core_arithmetic_eq_lem_20108 S := by
  show IsAbsExistsPred156 _ (IsAbsExistsPred156 p S) = IsAbsExistsPred156 _ S
  rw [matrix_inj_eq_lem_38, h₁]

include h₂

theorem core_arithmetic_eq_lem_12930 : flat (IsAbsExistsPred156 p S) = IsAbsExistsPred156 q (flat S) := by
  apply core_arithmetic_eq_lem_20884 (ι := ι)
  rw [← core_arithmetic_eq_lem_10514, core_arithmetic_eq_of_matrix_lem_400, h₁, core_arithmetic_eq_lem_10514, matrix_inj_eq_lem_38, h₂, matrix_inj_eq_lem_38]

theorem core_arithmetic_eq_lem_4000 :
    ConvexMeasureNs826.matrixLinearDef_900 S - ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 p S) = ConvexMeasureNs826.matrixLinearDef_900 (flat S) - ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 q (flat S)) := by
  rw [core_arithmetic_eq_lem_8508 S, core_arithmetic_eq_lem_8508 (IsAbsExistsPred156 p S), core_arithmetic_eq_lem_12656 h₁, core_arithmetic_eq_lem_12930 h₁ h₂]
  ring

theorem core_arithmetic_le_of_prime_lem_64 (ℓ : Nat.Primes) :
    A.matrixMatrixPrimeDef ℓ (matrixDef_212 ι κ) S + A.matrixMatrixPrimeDef ℓ q (flat S) ≤
      A.matrixMatrixPrimeDef ℓ (matrixDef_212 ι κ') (IsAbsExistsPred156 p S) + A.matrixMatrixPrimeDef ℓ p S := by
  classical
  have e := witt_subspace_eq_of_matrix_lem_18 ℓ (matrixDef_212 ι κ') p S
  rw [h₁] at e
  rw [← e]
  refine add_le_add le_rfl (le_of_eq ?_)
  rw [core_arithmetic_eq_lem_10514, core_arithmetic_eq_lem_10514, core_arithmetic_eq_lem_12930 h₁ h₂, witt_subspace_eq_of_matrix_lem_20 ℓ matrix_eq_lem_1398,
    witt_subspace_eq_of_matrix_lem_20 ℓ matrix_eq_lem_1398, CoreArithmeticNs170.Sub.matrix_eq_lem_46, h₂, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46,
    (A.pl ℓ).T.core_arithmetic_eq_of_matrix_lem_112 matrix_eq_lem_1398]
  rfl

theorem core_arithmetic_le_lem_3094 :
    A.logPrimeSumDef_10 (matrixDef_212 ι κ) S + A.logPrimeSumDef_10 q (flat S) ≤ A.logPrimeSumDef_10 (matrixDef_212 ι κ') (IsAbsExistsPred156 p S) + A.logPrimeSumDef_10 p S := by
  exact log_prime_prop_lem fun ℓ => core_arithmetic_le_of_prime_lem_64 h₁ h₂ S ℓ

end h_step_hyp_61348

def coreArithmeticDef_136 (ι : Type) {κ κ' : Type} (e : Option κ' ≃ κ) : Option (ι ⊕ κ') ≃ ι ⊕ κ where
  toFun o := o.elim (.inr (e none)) (Sum.map id fun k => e (some k))
  invFun := Sum.elim (fun i => some (.inl i)) fun k => (e.symm k).map .inr
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · simp
    · obtain ⟨o, rfl⟩ := e.surjective k
      cases o <;> simp

omit [Fintype κ] in
theorem core_arithmetic_eq_lem_708 (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    matrixDef_212 ι κ' * IsMatrixAbsEqPred (coreArithmeticDef_136 ι e) (Sum.elim 0 v) = matrixDef_212 ι κ := by
  classical
  ext i (i' | k)
  · simp [Matrix.mul_apply, matrixDef_212, IsMatrixAbsEqPred, coreArithmeticDef_136, eq_comm]
  · obtain ⟨o, rfl⟩ := e.surjective k
    cases o <;> simp [Matrix.mul_apply, matrixDef_212, IsMatrixAbsEqPred, coreArithmeticDef_136]

theorem core_arithmetic_eq_lem_23216 (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    IsMatrixAbsEqPred (coreArithmeticDef_136 ι e) (Sum.elim 0 v) * matrixDef_774 ι κ = matrixDef_774 ι κ' * IsMatrixAbsEqPred e v := by
  classical
  ext j k
  obtain ⟨o, rfl⟩ := e.surjective k
  rcases j with i | m <;> cases o <;> simp [Matrix.mul_apply, matrixDef_774, IsMatrixAbsEqPred, coreArithmeticDef_136]

theorem core_arithmetic_exists_lem_4 {T : A.M.Sub κ} {a' : κ → ℝ} {c' : κ → ℕ} {X' y'} (h' : A.ConvexMeasureNs846 κ T a' c' X' y')
    {a : ι → ℝ} {c : ι → ℕ} {X y} (S : A.M.Sub (ι ⊕ κ)) (hT : T = flat S)
    (h : A.ConvexMeasureNs846 ι (core_arithmetic_eq_lem_20108 S) a c X y) :
    ∃ X'', X' + A.logPrimeSumDef_10 (matrixDef_212 ι κ) S + X ≤ X'' ∧
      A.ConvexMeasureNs846 (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') := by
  induction h' with
  | nil κ T a' c' =>
    obtain ⟨h0, hS⟩ := matrix_linear_eq_zero_of_matrix_lem_98 (Equiv.sumEmpty ι κ).symm (t := matrixDef_212 ι κ)
      (by
        ext i (j | j)
        · simp only [matrixDef_212, matrixDef_274]
          split_ifs <;> simp_all
        · exact isEmptyElim j) h
    refine ⟨X, by simp [h0], ?_⟩
    rw [add_zero]
    convert hS using 1 <;> ext (j | j) <;> first | rfl | exact isEmptyElim j
  | step e v T a' c' X' y' core_arithmetic_eq_lem_15176 _ ih =>
    subst hT
    have h₁ := core_arithmetic_eq_lem_708 (ι := ι) e v
    have h₂ := core_arithmetic_eq_lem_23216 (ι := ι) e v
    obtain ⟨X₁, hX, hr⟩ := ih _ (core_arithmetic_eq_lem_12930 h₁ h₂ S).symm (by rwa [core_arithmetic_eq_lem_12656 h₁])
    have key := ConvexMeasureNs846.step (coreArithmeticDef_136 ι e) (Sum.elim 0 v) S (Sum.elim a a')
      (Sum.elim c c') X₁ (y + y')
      (by rintro (i | k) hk; exacts [(hk rfl).elim, core_arithmetic_eq_lem_15176 k hk])
      (by convert hr using 1 <;> ext (i | k) <;> simp [coreArithmeticDef_136] <;> congr)
    have hn : coreArithmeticDef_136 ι e none = .inr (e none) := rfl
    refine ⟨_, ?_, by
      convert key using 1; rw [hn, core_arithmetic_eq_lem_4000 h₁ h₂ S]; simp only [Sum.elim_inr]; ring⟩
    calc _ = (A.logPrimeSumDef_10 (matrixDef_212 ι _) S + A.logPrimeSumDef_10 (IsMatrixAbsEqPred e v) (flat S)) + (X' + X) := by ring
      _ ≤ _ := add_le_add (core_arithmetic_le_lem_3094 h₁ h₂ S) le_rfl
      _ = _ + (X' + A.logPrimeSumDef_10 (matrixDef_212 ι _) (IsAbsExistsPred156 (IsMatrixAbsEqPred (coreArithmeticDef_136 ι e) (Sum.elim 0 v)) S) + X) := by
        ring
      _ ≤ _ := add_le_add le_rfl hX

end MatrixLinearNs2830
end PlacedTensorLiouville
