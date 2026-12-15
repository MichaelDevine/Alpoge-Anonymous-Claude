import Proofs.MatrixLinear.MatrixLinearNs962CoreArithmeticNs220
import Proofs.MatrixLinear.MatrixLinearNs962InjEqAbs

namespace MatrixLinearNs962

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ] {A : σ → Matrix κ κ ℤ} {adj : σ → σ} {t ρ : ℕ}
  {P Q : Matrix κ κ ℝ}

omit [DecidableEq κ] in
private theorem matrix_linear_eq_lem_12414 (a b : ℝ) (x : κ → ℝ) :
    value_2 (a • P + b • Q) x = a * value_2 P x + b * value_2 Q x := by
  simp only [value_2, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

omit [DecidableEq κ] in
private theorem matrix_le_lem_222 (h : P.PosDef) (x : κ → ℝ) : 0 ≤ value_2 P x := by
  simpa [value_2] using h.posSemidef.dotProduct_mulVec_nonneg x

omit [DecidableEq κ] in
theorem MatrixLinearNs106.convex_eq_lem (hP : MatrixLinearNs106 A adj t P) (hQ : MatrixLinearNs106 A adj t Q) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1) :
    MatrixLinearNs106 A adj t ((1 - ε) • P + ε • Q) where
  posDef := (hP.posDef.smul (sub_pos.2 h₁)).add (hQ.posDef.smul h₀)
  separated m hm := by
    rw [matrix_linear_eq_lem_12414]
    nlinarith [hP.separated m hm, hQ.separated m hm]
  adjoint a := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      hP.adjoint, hQ.adjoint]
  bounded a x := by
    rw [matrix_linear_eq_lem_12414, matrix_linear_eq_lem_12414]
    nlinarith [hP.bounded a x, hQ.bounded a x]

theorem matrix_exists_of_card_lem (ht : Fintype.card κ ≤ t) (hρ : matrixLinearDef_566 t ≤ ρ) (hP : MatrixLinearNs106 A adj t P)
    (hQ : MatrixLinearNs106 A adj t Q) (p : MatrixLinearReductionNs ρ P) (q : MatrixLinearReductionNs ρ Q) : ∃ (n : ℕ) (F : ℕ → Matrix κ κ ℝ), F 0 = P ∧ F n = Q ∧
      (∀ i ≤ n, MatrixLinearNs106 A adj t (F i) ∧ MatrixLinearReductionNs ρ (F i)) ∧
        ∀ i < n, Below (2 + matrixLinearDef_430 t (2 * t * ρ)) (F (i + 1)) (F i) := by
  obtain ⟨y, y₀, hy⟩ := id q
  let Φ : Matrix κ κ ℝ → ℝ := fun F => ∑ i, value_2 F ((↑) ∘ y i)
  have single : ∀ F : Matrix κ κ ℝ, F.PosDef → ∀ i, value_2 F ((↑) ∘ y i) ≤ Φ F := fun F h i =>
    Finset.single_le_sum (f := fun i => value_2 F ((↑) ∘ y i)) (fun _ _ => matrix_le_lem_222 h _) (Finset.mem_univ i)
  have ρ₁ : 1 ≤ ρ := (Nat.one_le_pow _ _ (by omega)).trans hρ
  have h_le_hyp_13432 : Φ Q ≤ t * ρ := (Finset.sum_le_card_nsmul _ _ _ fun i _ => hy i).trans (by
    rw [nsmul_eq_mul, Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ht) (Nat.cast_nonneg _))
  have below : ∀ (c : ℕ) F, MatrixLinearNs106 A adj t F → (∀ i, value_2 Q ((↑) ∘ y i) ≤ c) → Φ F ≤ c →
      Below (matrixLinearDef_430 t c) Q F := fun c F h k le =>
    matrix_linear_prop_of_matrix_det_lem_60 ht hQ.posDef h.posDef h.separated y₀ k fun i => (single F h.posDef i).trans le
  obtain ⟨c, hc⟩ := exists_nat_ge (max (Φ P) (Φ Q))
  rw [max_le_iff] at hc
  obtain ⟨ε, ε₀, ε₁, small⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε * matrixLinearDef_430 t c ≤ 1 := by
    have : (0 : ℝ) ≤ matrixLinearDef_430 t c := Nat.cast_nonneg _
    refine ⟨1 / (matrixLinearDef_430 t c + 2), by positivity, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith
  obtain ⟨k, hk⟩ := exists_nat_ge (Φ P / ε)
  rw [div_le_iff₀ ε₀] at hk
  replace hc := hc.symm
  obtain ⟨IsZmodLePred10, mvpoly_poly_eq_lem_1628⟩ := hc
  induction k generalizing P with
  | zero | succ k ih => ?_
  all_goals
    by_cases sum_ne_zero_of_abs_lem : Φ P ≤ (2 * t * ρ : ℕ)
    · refine ⟨1, fun i => i.casesOn P fun _ => Q, rfl, rfl, ?_, ?_⟩
      · rintro (_ | i) -
        exacts [⟨hP, p⟩, ⟨hQ, q⟩]
      · rintro (_ | i) hi
        · refine fun x => (below _ P hP (fun i => ((single Q hQ.posDef i).trans h_le_hyp_13432).trans ?_) sum_ne_zero_of_abs_lem x).trans ?_
          · exact_mod_cast (by nlinarith : t * ρ ≤ 2 * t * ρ)
          · exact mul_le_mul_of_nonneg_right (by simp) (matrix_le_lem_222 hP.posDef x)
        · omega
  · exact absurd (hk.trans (by simp; positivity)) sum_ne_zero_of_abs_lem
  obtain ⟨G, hG, g, le⟩ := (hP.convex_eq_lem hQ ε₀ ε₁).matrix_linear_exists_of_card_lem ht
  simp only [Below, one_mul, matrix_linear_eq_lem_12414] at le
  have h_le_hyp_7116 : Φ G ≤ (1 - ε) * Φ P + ε * Φ Q := by
    simp only [Φ, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => le _
  have one : (1 : ℝ) ≤ t * ρ := by
    rcases Nat.eq_zero_or_pos t with rfl | pos
    · have : IsEmpty κ := Fintype.card_eq_zero_iff.1 (Nat.le_zero.1 ht)
      exact absurd (by simp [Φ]) sum_ne_zero_of_abs_lem
    · exact_mod_cast Nat.mul_pos pos ρ₁
  push_cast at sum_ne_zero_of_abs_lem hk
  rw [not_le] at sum_ne_zero_of_abs_lem
  have IsConvexMeasureLePred100 : MatrixLinearReductionNs ρ G := g.imp fun x k => ⟨k.1, fun i => (k.2 i).trans (Nat.cast_le.2 hρ)⟩
  obtain ⟨n, F, rfl, last, all, step⟩ := ih hG IsConvexMeasureLePred100 (by nlinarith) (by nlinarith)
  refine ⟨n + 1, fun i => i.casesOn P F, rfl, last, ?_, ?_⟩
  · rintro (_ | i) hi
    exacts [⟨hP, p⟩, all i (by omega)]
  · rintro (_ | i) hi
    · intro x
      have h₁ := below c P hP (fun i => (single Q hQ.posDef i).trans IsZmodLePred10) mvpoly_poly_eq_lem_1628 x
      have h₂ := matrix_le_lem_222 hP.posDef x
      have h₃ : (0 : ℝ) ≤ matrixLinearDef_430 t (2 * t * ρ) := Nat.cast_nonneg _
      have h₄ : ε * value_2 Q x ≤ value_2 P x := by nlinarith
      change value_2 (F 0) x ≤ _ * value_2 P x
      nlinarith [le x]
    · exact step i (by omega)

end MatrixLinearNs962
