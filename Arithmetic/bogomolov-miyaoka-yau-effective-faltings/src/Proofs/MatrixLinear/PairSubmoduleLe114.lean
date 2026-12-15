import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair

open Module

namespace MatrixLinearNs860

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

theorem submodule_le_lem_114 (hL : LinearRecurrenceNs64) (A B : SchemesCurvesNs8 k F) : matrixDef_200 k A * matrixDef_200 k B ≤ matrixDef_200 k (A + B) := by
  rw [Submodule.mul_le]
  intro f hf g hg
  rw [hL.val_fld_2362 k F] at hf hg ⊢
  intro P
  have h := P.matrix_linear_le_lem_176 hL.val_eq_lem_308 (hf P) (hg P)
  exact P.sum_mem_lem_1812 (by simp only [Finsupp.add_apply]; omega) h

omit [MatrixLinearNs232 k F] in
theorem submodule_abs_le_lem_22 (M : Submodule k F) (n : ℕ) : M ^ n = @NPow.npow (Submodule k F) Monoid.toNPow n M := by
  induction n with
  | zero => rw [Submodule.pow_zero]; exact (pow_zero M).symm
  | succ n ih => rw [Submodule.pow_succ, ih]; exact (pow_succ M n).symm

theorem submodule_le_lem_152 (hL : LinearRecurrenceNs64) (A : SchemesCurvesNs8 k F) (n : ℕ) :
    @NPow.npow (Submodule k F) Monoid.toNPow n (matrixDef_200 k A) ≤ matrixDef_200 k (n • A) := by
  rw [← submodule_abs_le_lem_22]
  induction n with
  | zero =>
    rw [Submodule.pow_zero, zero_smul, Submodule.one_le]
    simpa using matrix_linear_mem_lem_2804 (k := k) (F := F) hL.val_fld_2362 hL.val_fld_270 1
  | succ n ih =>
    rw [Submodule.pow_succ, succ_nsmul]
    exact (mul_le_mul' ih le_rfl).trans (submodule_le_lem_114 hL _ _)

theorem submodule_finite_lem_2 (hL : LinearRecurrenceNs64) (X : Frame k F) (U U₁ : Submodule k F) (hU : U ≤ X.R 2 0)
    (h₁ : U₁ ≤ U) : Module.Finite k (U₁ ^ 95 * U ^ 5 : Submodule k F) := by
  have hA : U ≤ matrixDef_200 k ((2 : ℤ) • X.K + 0) := hU
  have hle : U₁ ^ 95 * U ^ 5 ≤ matrixDef_200 k (95 • ((2 : ℤ) • X.K + 0) + 5 • ((2 : ℤ) • X.K + 0)) :=
    (mul_le_mul' ((pow_le_pow_left' (h₁.trans hA) 95).trans (submodule_le_lem_152 hL _ 95))
      ((pow_le_pow_left' hA 5).trans (submodule_le_lem_152 hL _ 5))).trans (submodule_le_lem_114 hL _ _)
  have := hL.val_fld_3990 k F (95 • ((2 : ℤ) • X.K + 0) + 5 • ((2 : ℤ) • X.K + 0))
  exact Submodule.finiteDimensional_of_le hle

end MatrixLinearNs860

open MatrixLinearNs860 in
theorem matrix_linear_eq_lem_4504 : ArtinGaloisNs2582 := by
  intro hL h_eq_hyp_2486 h_step_hyp_49724 h_step_hyp_20566 k F _ _ _ _ X U U₁ c E hU h₁ hdim hg h_supp_mem_hyp_54 h2 hlo hhi
  obtain ⟨s, hs, s', hs', Γ, hs0, h_mvpoly_poly_ne_zero_hyp_22, hcard, hΓ⟩ := h_eq_hyp_2486 k F U₁ E X.K h_supp_mem_hyp_54 h2
  obtain ⟨W, h_sum_mem_hyp_104, h_finite_hyp_196, h_card_hyp_112, h_step_hyp_33888⟩ := h_step_hyp_49724 k F X U c Γ hU hdim hg (by omega)
    fun P hP => (hΓ P hP).1
  have hT := h_step_hyp_20566 k F s s' Γ W 95 hs0 h_mvpoly_poly_ne_zero_hyp_22 (fun P hP => (hΓ P hP).2) h_finite_hyp_196 h_step_hyp_33888
  have h_mem_hyp_2074 : Submodule.span k {s, s'} ≤ U₁ := by
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hs
    · exact hs'
  have hle : (Submodule.span k {s, s'} ^ 95 * W : Submodule k F) ≤ U₁ ^ 95 * U ^ 5 :=
    mul_le_mul' (pow_le_pow_left' h_mem_hyp_2074 95) h_sum_mem_hyp_104
  have := submodule_finite_lem_2 hL X U U₁ hU h₁
  have e := submodule_abs_le_lem_22 (Submodule.span k {s, s'}) 95
  replace hT := e ▸ hT
  have key : (95 + 1) * finrank k W ≤ finrank k (U₁ ^ 95 * U ^ 5 : Submodule k F) :=
    le_trans hT (Submodule.finrank_mono hle)
  generalize finrank k (U₁ ^ 95 * U ^ 5 : Submodule k F) = b at key ⊢
  generalize finrank k W = a at key h_card_hyp_112
  omega

end Arithmetic2.CoreArithmeticNs3662.Pair
