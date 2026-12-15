module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPolyMatrix

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

private lemma polynomial_rings_eq_zero_of_mvpoly_poly_lem_172 {ι : Type} {P Q : Ideal (MvPolynomial ι ℂ)} (hPQ : P ≤ Q)
    {n : ℕ} (w : Fin n → MvPolynomial ι ℂ ⧸ P)
    (core_arithmetic_eq_lem_15176 : AlgebraicIndependent ℂ (Ideal.Quotient.factorₐ ℂ hPQ ∘ w))
    (s : Algebra.adjoin ℂ (Set.range w)) (hs : Ideal.Quotient.factorₐ ℂ hPQ (s : _) = 0) :
    s = 0 := by
  obtain ⟨f, hf⟩ : (s : MvPolynomial ι ℂ ⧸ P) ∈ (aeval (R := ℂ) w).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact s.2
  have core_arithmetic_eq_zero_lem_46 : aeval (Ideal.Quotient.factorₐ ℂ hPQ ∘ w) f = 0 := by
    change aeval (fun i => Ideal.Quotient.factorₐ ℂ hPQ (w i)) f = 0
    rw [← MvPolynomial.comp_aeval_apply, ← hs, ← hf]
    rfl
  have : f = 0 := by
    rw [algebraicIndependent_iff_injective_aeval] at core_arithmetic_eq_lem_15176
    exact core_arithmetic_eq_lem_15176 (by rw [core_arithmetic_eq_zero_lem_46, map_zero])
  apply Subtype.ext
  rw [← hf, this, map_zero]
  rfl

theorem polynomial_rings_exists_lem_462 : MvpolyPolyIdealStruct134 := by
  intro ι _ P Q n hP _ hPQ ⟨v, core_arithmetic_eq_lem_15176⟩ hP1
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨q, h_step_hyp_4534, h_ideal_hyp_104⟩ : ∃ q ∈ Q, q ∉ P := SetLike.exists_of_lt (lt_of_le_of_ne hPQ coeff_ne_zero_of_val_lem)
  choose a ha using fun j => Ideal.Quotient.mk_surjective (I := Q) (v j)
  set w : Fin n → MvPolynomial ι ℂ ⧸ P := fun j => Ideal.Quotient.mk P (a j)
  have hφw : Ideal.Quotient.factorₐ ℂ hPQ ∘ w = v := funext fun j => ha j
  have hw : AlgebraicIndependent ℂ w :=
    AlgebraicIndependent.of_comp (Ideal.Quotient.factorₐ ℂ hPQ) (hφw ▸ core_arithmetic_eq_lem_15176)
  have halg : IsAlgebraic (Algebra.adjoin ℂ (Set.range w)) (Ideal.Quotient.mk P q) := by
    by_contra matrix_linear_mem_lem_1702
    have h_step_hyp_51478 := (hw.option_iff_transcendental _).mpr matrix_linear_mem_lem_1702
    exact hP1 _ (h_step_hyp_51478.comp (finSuccEquiv n) (finSuccEquiv n).injective)
  have h_step_hyp_11710 : Ideal.Quotient.mk P q ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hmem : Ideal.Quotient.mk P q ∈ RingHom.ker (Ideal.Quotient.factorₐ ℂ hPQ) := by
    rw [RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h_step_hyp_4534
  apply Ideal.under_ne_bot_of_algebraic_mem h_step_hyp_11710 hmem halg
  rw [eq_bot_iff]
  intro s hs
  rw [Ideal.mem_bot]
  exact polynomial_rings_eq_zero_of_mvpoly_poly_lem_172 hPQ w (hφw ▸ core_arithmetic_eq_lem_15176) s hs

end Arithmetic2.AbelianHeights
