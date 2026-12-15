import Proofs.ArtinGalois.MatrixLinearNs800CardAbsLe
import Proofs.MatrixLinear.CoreArithmeticNs3646Stop
import Proofs.MatrixLinear.MatrixLinearNs718MatrixLinearEq

set_option autoImplicit false
namespace MatrixLinearNs800.CoreArithmeticNs3646
open UniformBounds
theorem polynomial_rings_prop_of_mvpoly_poly_lem_336 : MatrixLinearNs800.IsFinrankSubmoduleAbsExistsPred2 := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C pp f₀ f c
  refine ⟨fun η val_fld_3528 => ?_, fun W V K ρ J polynomial_rings_eq_lem_1896 r h_le_hyp_2194 ch cl => ?_⟩
  · obtain ⟨h, e⟩ := c.gen η
    obtain ⟨β, hβ⟩ : ∃ β, h β ≠ 0 := by
      by_contra! z
      exact val_fld_3528 (e.trans (Finset.sum_eq_zero fun α _ => by rw [z, zero_pow pp.ne_zero, zero_mul]))
    have := c.mvpoly_poly_tot_deg_exists_lem h β
    rw [← e] at this
    refine ⟨∏ l, t l ^ (β (.inl l)).rev.1, fun i => (β (.inr i)).rev, fun z => hβ (this.symm.trans (Eq.trans (congrArg C ?_) z))⟩
    simp only [Fintype.prod_sum_type, Algebra.smul_def, map_prod, map_pow, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    ring
  have := Fact.mk pp
  have := charP_of_injective_algebraMap (algebraMap k R).injective p
  have := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  obtain ⟨C₀, c₀⟩ := MatrixLinearNs2160.MatrixLinearNs718.matrix_linear_eq_lem_536 p k Ω τ t D₀ pp f₀
  have := f₀.sep
  have e : ∀ i j, D i (algebraMap Ω R (t j)) = if i = .inl j then 1 else 0 := fun i j => f.dual i (.inl j)
  obtain ⟨-, -, h4, h5, core_arithmetic_eq_lem_23628⟩ := SchemesCurvesNs450.hyp rfl rfl c.lin c.mon f.dual c.gen c₀.gen fun a b =>
    ⟨D₀ a b, ((MatrixLinearNs2160.MatrixLinearNs718.J.log_card_sum_le_lem f₀.dual (IsScalarTower.toAlgHom k Ω R) (D (.inl a)) b).trans (by simp [e])).symm⟩
  obtain ⟨n, l, h⟩ := stop c.lin (fun a => D (.inl a)) h4 h5 core_arithmetic_eq_lem_23628 polynomial_rings_eq_lem_1896 r h_le_hyp_2194 ch cl
  exact ⟨n, l, SchemesCurvesNs450.PolynomialRingsNs468 c.lin _, fun _ ⟨g, m, e⟩ => e ▸ cl n l g m, fun g m => ⟨g, m, rfl⟩, (SchemesCurvesNs450.lead c.lin).2 h⟩
end MatrixLinearNs800.CoreArithmeticNs3646
