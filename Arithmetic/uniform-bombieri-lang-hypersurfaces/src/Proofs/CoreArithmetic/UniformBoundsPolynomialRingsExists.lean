import Proofs.PolynomialRings.UniformBoundsCombinatoricsGraphNs888
import Proofs.MatrixLinear.SchemesCurvesNs450NormLeMatrix
import Proofs.MatrixLinear.MatrixLinearNs718MatrixLinearEq

set_option autoImplicit false
namespace UniformBounds
theorem polynomial_rings_exists_lem : ArtinGaloisStruct484 := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C pp f₀ f c E V K ρ J polynomial_rings_eq_lem_1896 r h_le_hyp_2194 MvpolyPolyStruct214 ch cl ld
  have := Fact.mk pp
  have := charP_of_injective_algebraMap (algebraMap k R).injective p
  have := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  obtain ⟨C₀, c₀⟩ := MatrixLinearNs2160.MatrixLinearNs718.matrix_linear_eq_lem_536 p k Ω τ t D₀ pp f₀
  have := f₀.sep
  have e : ∀ i j, D i (algebraMap Ω R (t j)) = if i = .inl j then 1 else 0 := fun i j => f.dual i (.inl j)
  obtain ⟨h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := SchemesCurvesNs450.hyp rfl rfl c.lin c.mon f.dual c.gen c₀.gen fun a b =>
    ⟨D₀ a b, ((MatrixLinearNs2160.MatrixLinearNs718.J.log_card_sum_le_lem f₀.dual (IsScalarTower.toAlgHom k Ω R) (D (.inl a)) b).trans (by simp [e])).symm⟩
  obtain ⟨F, n, a, b⟩ := SchemesCurvesNs450.polynomial_rings_exists_lem c.lin h2 h3 (fun a => D (.inl a)) h4 h5 core_arithmetic_eq_lem_23628 polynomial_rings_eq_lem_1896 r h_le_hyp_2194 MvpolyPolyStruct214 ch cl ((SchemesCurvesNs450.lead c.lin).1 ld)
  exact ⟨F, n, a, fun i => ⟨(b i).1, (b i).2.1, (b i).2.2.1, ⟨(b i).2.2.2.1.1, (SchemesCurvesNs450.lead c.lin).2 (b i).2.2.2.1.2⟩, (b i).2.2.2.2⟩⟩
end UniformBounds
