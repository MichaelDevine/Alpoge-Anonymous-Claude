import Proofs.PolynomialRings.PolynomialRingsNs1266SumMatrix12

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open CoreArithmeticNs1168.K CoreArithmeticNs2522 Matrix Complex MvPolynomial Arithmetic2.AbelianHeights PolynomialRingsNs1266

theorem polynomial_rings_eq_lem_6882 : PolynomialRingsNs1266 := by
  intro g M hM h₄ T
  obtain ⟨s, l, hs, heven⟩ := polynomial_rings_exists_lem_622 T hM.ne' h₄
  have h₂ : 2 ∣ M := dvd_trans (by norm_num) h₄
  let f : MatrixStruct28 g M → MatrixStruct28 g M := fun e =>
    ⟨s.map e.1, (polynomial_rings_iff_lem_238 hM h₂ _).2 (heven _ ((polynomial_rings_iff_lem_238 hM h₂ _).1 e.2))⟩
  have hinj : Function.Injective s.map := Finite.injective_iff_surjective.2 s.surjective
  have hf : Function.Bijective f :=
    Finite.injective_iff_bijective.1 fun e e' k => Subtype.ext (hinj (congrArg Subtype.val k))
  refine ⟨s, Equiv.ofBijective f hf, fun e => rfl, fun Ω W κ h_step_hyp_61992 hW h => ?_⟩
  obtain ⟨A, diff_det_eq_of_matrix_lem_6, hA⟩ := h.2.1
  exact ⟨A, diff_det_eq_of_matrix_lem_6, funext fun b => by rw [Pi.smul_apply, smul_eq_mul]; exact polynomial_rings_eq_lem_5928 hs h h_step_hyp_61992 hW b,
    fun e j => sum_eq_of_matrix_lem_58 hs h h_step_hyp_61992 hW hA e j,
    fun c P => sum_eq_of_mvpoly_poly_lem_2 h_step_hyp_61992 hW c (s.map c.1, s.map c.2) A _ (polynomial_rings_eq_of_matrix_lem_88 hs h h_step_hyp_61992 hW hA c) P⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
