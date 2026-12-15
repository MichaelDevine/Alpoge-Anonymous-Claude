import Proofs.CoreArithmetic.CoreArithmeticNs2522Abs314
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart18
import Proofs.ComplexAnalytic.KAbsNeZero

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem core_arithmetic_prop_of_matrix_lem_148 (T : CoreArithmeticNs194 ν) {f : Matrix ν ν ℂ → Matrix ν ν ℂ} (h₁ : ∀ Z, MatrixLinearNs1282 Z → MatrixLinearNs1282 (f Z))
    (h₂ : ∀ Z, MatrixLinearNs1282 Z → ∃ Y, MatrixLinearNs1282 Y ∧ f Y = Z) (h₃ : ∀ Z, MatrixLinearNs1282 Z → ∃ κ, T.MatrixLinearNs1850 Z (f Z) κ) (h : MatrixLinearNs1282 Ω) :
    ∃ γ : CombinatoricsGraphNs704 ν, γ.CoreArithmeticNs44 ∧ γ.CoreArithmeticNs3616 Ω (f Ω) := by
  obtain ⟨γ, hγ⟩ := T.artin_galois_eq_lem_5160
  have k : ∀ Z, MatrixLinearNs1282 Z → γ.CoreArithmeticNs3616 Z (f Z) := fun Z IsConvexMeasureExistsPred82 => (h₃ Z IsConvexMeasureExistsPred82).elim fun κ => hγ _ _ κ IsConvexMeasureExistsPred82 (h₁ Z IsConvexMeasureExistsPred82)
  refine ⟨γ, ⟨fun Z IsConvexMeasureExistsPred82 => ⟨_, h₁ Z IsConvexMeasureExistsPred82, k Z IsConvexMeasureExistsPred82⟩, fun Z IsConvexMeasureExistsPred82 => ?_⟩, k Ω h⟩
  obtain ⟨Y, hY, rfl⟩ := h₂ Z IsConvexMeasureExistsPred82
  exact ⟨Y, hY, k Y hY⟩

theorem CoreArithmeticNs24.artin_galois_eq_lem_5160 (s : CoreArithmeticNs24 Ω W) (h : MatrixLinearNs1282 Ω) : ∃ γ : CombinatoricsGraphNs704 ν, γ.CoreArithmeticNs44 ∧ γ.CoreArithmeticNs3616 Ω W := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := matrix_prop_lem_66 hS
    have := core_arithmetic_prop_of_matrix_lem_148 T (f := fun Z => Z + S.map (Int.cast : ℤ → ℂ)) (fun _ k => matrix_det_eq_lem_116 k hS)
      (fun _ k => matrix_eq_lem_2428 k hS) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | rotate U hU =>
    obtain ⟨T, hT⟩ := matrix_prop_of_det_lem_6 hU
    have := core_arithmetic_prop_of_matrix_lem_148 T (f := fun Z => (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ))
      (fun _ k => core_arithmetic_eq_of_matrix_det_lem_46 k hU) (fun _ k => matrix_eq_of_det_lem_2 k hU) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | invert i =>
    exact core_arithmetic_prop_of_matrix_lem_148 _ (fun _ k => combinatorics_graph_prop_of_matrix_lem_26 k i)
      (fun _ k => matrix_linear_exists_lem_1062 k i) (fun Z k => ⟨_, core_arithmetic_prop_lem_1750 k i⟩) h

theorem abs_eq_lem_1432 (c : Relation.ReflTransGen CoreArithmeticNs24 Ω W) (h : MatrixLinearNs1282 Ω) : MatrixLinearNs1282 W := by
  induction c with
  | refl => exact h
  | tail _ s ih => exact s.absDef_314 ih

theorem abs_eq_lem_796 : IsMatrixExistsPred22 := by
  intro g Ω W h c
  induction c with
  | refl =>
    obtain ⟨γ, hγ⟩ := CombinatoricsGraphNs704.core_arithmetic_eq_lem_7642 (ν := Fin g)
    exact ⟨γ, ⟨fun Z k => ⟨Z, k, hγ Z⟩, fun Z k => ⟨Z, k, hγ Z⟩⟩, hγ Ω⟩
  | tail c s ih =>
    obtain ⟨γ, γ₁, γ₂⟩ := ih
    obtain ⟨δ, δ₁, δ₂⟩ := s.artin_galois_eq_lem_5160 (abs_eq_lem_1432 c h)
    obtain ⟨ε, hε⟩ := γ.core_arithmetic_prop_lem_3570 δ
    refine ⟨ε, ⟨fun X hX => ?_, fun Z IsConvexMeasureExistsPred82 => ?_⟩, hε _ _ _ γ₂ δ₂⟩
    · obtain ⟨Y, hY, k⟩ := γ₁.1 X hX
      obtain ⟨Z, IsConvexMeasureExistsPred82, k'⟩ := δ₁.1 Y hY
      exact ⟨Z, IsConvexMeasureExistsPred82, hε _ _ _ k k'⟩
    · obtain ⟨Y, hY, k'⟩ := δ₁.2 Z IsConvexMeasureExistsPred82
      obtain ⟨X, hX, k⟩ := γ₁.2 Y hY
      exact ⟨X, hX, hε _ _ _ k k'⟩

theorem core_arithmetic_eq_lem_21238 : IsMatrixEqPred60 := fun _ _ h a =>
  ⟨matrix_linear_eq_lem_10374 h.1 a, fun m j => by rw [matrix_linear_eq_lem_11578, add_comm]⟩

theorem core_arithmetic_eq_lem_9618 : IsMatrixExistsPred220 := by
  intro g Ω h q
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (h.abelian_heights_ne_zero_lem_360 (m := 2) even_two two_ne_zero ((2 : ℝ)⁻¹ • q))
  refine ⟨q + IsConvexMeasureExistsPred2 b, ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩, fun e => hb ?_⟩
  · ext i <;> simp [IsConvexMeasureExistsPred2, core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem, div_eq_inv_mul]
  · simp [CoreArithmeticNs1168.K.suppCoeffDef, mvpoly_poly_eq_lem_4, smul_smul, e]

end CoreArithmeticNs2522
