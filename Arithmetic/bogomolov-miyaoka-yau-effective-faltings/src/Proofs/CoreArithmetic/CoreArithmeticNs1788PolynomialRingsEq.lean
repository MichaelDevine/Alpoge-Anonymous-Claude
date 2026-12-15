import Proofs.CoreArithmetic.EffectiveFormArtinGaloisNs2132

noncomputable section

namespace Arithmetic2.EffectiveForm.CoreArithmeticNs1788

variable {α : Type} [PolynomialRingsNs10 α]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_4 {f : α × ℕ → ℕ} {n : α → ℕ} (hf : ArtinGaloisNs2378 f) (hn : ArtinGaloisNs2378 n) :
    ArtinGaloisNs2378 fun a => ∑ s ∈ Finset.range (n a), f (a, s) := by
  obtain ⟨B, c, m, b⟩ := hf
  have matrix_linear_le_lem_412 := ArtinGaloisNs2378.polynomial_rings_le_of_computable_lem c
  refine ArtinGaloisNs2378.core_arithmetic_le_lem_78 (g := fun a => n a * B (sz a + n a)) (by fun_prop) fun a => ?_
  refine (Finset.sum_le_card_nsmul _ _ (B (sz a + n a)) fun s hs => (b (a, s)).trans (m ?_)).trans (by simp)
  exact Nat.add_le_add_left (Finset.mem_range.1 hs).le _

theorem log_le_lem {f : α × ℕ → ℝ} {n : α → ℕ} (hf : ArtinGaloisNs2378 f) (hn : ArtinGaloisNs2378 n) :
    ArtinGaloisNs2378 fun a => ∑ s ∈ Finset.range (n a), f (a, s) :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_4 hf.size hn).matrix_det_eq_lem_2.polynomial_rings_eq_of_abs_lem_12 fun a => (Finset.abs_sum_le_sum_abs _ _).trans (by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun s _ => abs_iff_lem_116 _)

end Arithmetic2.EffectiveForm.CoreArithmeticNs1788
