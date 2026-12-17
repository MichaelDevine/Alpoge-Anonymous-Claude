import Proofs.Matrix.MatrixDetComplex46
import Proofs.Matrix.MatrixComplexFinset8
import Proofs.Matrix.MatrixLinearMapComplexNeZero

namespace AuxNs4304

open AuxNs2092.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem exists_of_matrix_complex_lem_15 (T : AuxNs393 ν) {f : Matrix ν ν ℂ → Matrix ν ν ℂ} (h₁ : ∀ Z, aux_sym_4990 Z → aux_sym_4990 (f Z))
    (h₂ : ∀ Z, aux_sym_4990 Z → ∃ Y, aux_sym_4990 Y ∧ f Y = Z) (h₃ : ∀ Z, aux_sym_4990 Z → ∃ κ, T.AuxNs4634 Z (f Z) κ) (h : aux_sym_4990 Ω) :
    ∃ γ : AuxNs4456 ν, γ.AuxNs90 ∧ γ.aux_sym_9908 Ω (f Ω) := by
  obtain ⟨γ, hγ⟩ := T.aux_lem_16621
  have k : ∀ Z, aux_sym_4990 Z → γ.aux_sym_9908 Z (f Z) := fun Z aux_sym_5944 => (h₃ Z aux_sym_5944).elim fun κ => hγ _ _ κ aux_sym_5944 (h₁ Z aux_sym_5944)
  refine ⟨γ, ⟨fun Z aux_sym_5944 => ⟨_, h₁ Z aux_sym_5944, k Z aux_sym_5944⟩, fun Z aux_sym_5944 => ?_⟩, k Ω h⟩
  obtain ⟨Y, hY, rfl⟩ := h₂ Z aux_sym_5944
  exact ⟨Y, hY, k Y hY⟩

theorem AuxNs57.aux_lem_16621 (s : AuxNs57 Ω W) (h : aux_sym_4990 Ω) : ∃ γ : AuxNs4456 ν, γ.AuxNs90 ∧ γ.aux_sym_9908 Ω W := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := matrix_complex_exists_lem_6 hS
    have := exists_of_matrix_complex_lem_15 T (f := fun Z => Z + S.map (Int.cast : ℤ → ℂ)) (fun _ k => of_matrix_lem_150 k hS)
      (fun _ k => matrix_complex_eq_lem_41 k hS) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | rotate U hU =>
    obtain ⟨T, hT⟩ := matrix_complex_exists_of_det_lem hU
    have := exists_of_matrix_complex_lem_15 T (f := fun Z => (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ))
      (fun _ k => of_matrix_det_lem_65 k hU) (fun _ k => matrix_complex_eq_of_det_lem k hU) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | invert i =>
    exact exists_of_matrix_complex_lem_15 _ (fun _ k => aux_lem_24135 k i)
      (fun _ k => aux_eq_lem_11573 k i) (fun Z k => ⟨_, complex_lem_171 k i⟩) h

theorem aux_lem_30932 (c : Relation.ReflTransGen AuxNs57 Ω W) (h : aux_sym_4990 Ω) : aux_sym_4990 W := by
  induction c with
  | refl => exact h
  | tail _ s ih => exact s.aux_sym_5808 ih

theorem aux_lem_17252 : matrixComplexDef_11 := by
  intro g Ω W h c
  induction c with
  | refl =>
    obtain ⟨γ, hγ⟩ := AuxNs4456.aux_lem_9833 (ν := Fin g)
    exact ⟨γ, ⟨fun Z k => ⟨Z, k, hγ Z⟩, fun Z k => ⟨Z, k, hγ Z⟩⟩, hγ Ω⟩
  | tail c s ih =>
    obtain ⟨γ, γ₁, γ₂⟩ := ih
    obtain ⟨δ, δ₁, δ₂⟩ := s.aux_lem_16621 (aux_lem_30932 c h)
    obtain ⟨ε, hε⟩ := γ.aux_exists_lem_533 δ
    refine ⟨ε, ⟨fun X hX => ?_, fun Z aux_sym_5944 => ?_⟩, hε _ _ _ γ₂ δ₂⟩
    · obtain ⟨Y, hY, k⟩ := γ₁.1 X hX
      obtain ⟨Z, aux_sym_5944, k'⟩ := δ₁.1 Y hY
      exact ⟨Z, aux_sym_5944, hε _ _ _ k k'⟩
    · obtain ⟨Y, hY, k'⟩ := δ₁.2 Z aux_sym_5944
      obtain ⟨X, hX, k⟩ := γ₁.2 Y hY
      exact ⟨X, hX, hε _ _ _ k k'⟩

theorem aux_lem_27458 : matrixComplexDef_175 := fun _ _ h a =>
  ⟨aux_eq_lem_12187 h.1 a, fun m j => by rw [eq_of_option_lem_79, add_comm]⟩

theorem aux_lem_12432 : matrixComplexDef_169 := by
  intro g Ω h q
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (h.aux_ne_zero_lem_1108 (m := 2) even_two two_ne_zero ((2 : ℝ)⁻¹ • q))
  refine ⟨q + aux_sym_283 b, ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩, fun e => hb ?_⟩
  · ext i <;> simp [aux_sym_283, aux_decl_185, aux_sym_5846, div_eq_inv_mul]
  · simp [AuxNs2092.K.aux_sym_317, aux_sym_79, smul_smul, e]

end AuxNs4304
