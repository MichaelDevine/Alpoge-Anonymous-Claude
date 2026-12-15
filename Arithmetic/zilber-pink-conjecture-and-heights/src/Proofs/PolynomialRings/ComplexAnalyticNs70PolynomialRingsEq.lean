import Proofs.ComplexAnalytic.ComplexAnalyticNs70MvpolyPolyIdeal
import Proofs.ComplexAnalytic.ComplexAnalyticNs152Inj

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.TensorLiouvilleNs194.ComplexAnalyticNs70
open PureShimura MvPolynomial Filter Topology
open MatrixLinearNs2372 (ConvexMeasureNs1122)
theorem polynomial_rings_eq_lem_338 (mvpolyPolyDef_182 : ComplexAnalyticNs6.ArtinGaloisStruct8) (mvpoly_poly_le_of_submodule_lem : PureShimura.Z.CoreArithmeticNs2176) (lv : PureShimura.F.CanonicalHeights) : IsAnalyticEqPred2 := fun D M κ _ θ 𝒯 M0 LinearRecurrenceNs110 b c => by
  have q := c.bij.1
  refine ⟨fun v m => (q v m).2 ▸ PolynomialRingsNs1402.ComplexAnalyticNs152.matrix_linear_eq_lem_6810 mvpolyPolyDef_182 c b (q v m).1, fun v m q₀ r => ?_, fun v m v' m' r => ?_⟩
  · obtain ⟨S, Ψ, e, k⟩ := PolynomialRingsNs1402.ComplexAnalyticNs152.core_arithmetic_eq_lem_90 mvpolyPolyDef_182 mvpoly_poly_le_of_submodule_lem c M0 LinearRecurrenceNs110 b (q v m).1
    obtain ⟨a1, a2, a3, -, polynomial_rings_le_lem_1128⟩ := k q₀ r
    rw [(q v m).2] at e
    refine ⟨Ψ, a2, ?_, ((continuousAt_fst (p := (v, q₀))).eventually e).mono fun z h ⟨s, s0, u⟩ => u ▸ (h s s0).2⟩
    filter_upwards [polynomial_rings_le_lem_1128, a1.continuousAt.eventually_ne a3] with p h n ⟨y, core_arithmetic_le_lem_1694, s, _, u⟩
    exact ⟨_, n, h fun j P i o => by rw [u, mvpoly_poly_lin_indep_le_lem i, o _ (q y core_arithmetic_le_lem_1694).1, mul_zero]⟩
  obtain ⟨γ, g, e⟩ := (b.sep _ (q v m).1 _ (q v' m').1).1 r
  have a := ((lv D M).1 γ).1 g
  refine ⟨_, c.artin_galois_prop_lem_1672 γ a.1, by rw [← e]; exact (q v' m').2, fun w u => ?_⟩
  have n : arithmeticAction γ (c.pt w) ∈ D.X := a.1.2.subset ⟨_, (q w u).1, rfl⟩
  exact ⟨(c.bij.2 _ n).1, (b.sep _ (q w u).1 _ (q _ (c.bij.2 _ n).1).1).2 ⟨γ, g, (c.bij.2 _ n).2.1⟩⟩

end PureShimuraBounds.TensorLiouvilleNs194.ComplexAnalyticNs70
