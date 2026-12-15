import Proofs.MatrixLinear.MatrixLinearNs2614SumEqDiff
import Proofs.CoreArithmetic.ConvexMeasureNs386AbsExists60
import Proofs.ComplexAnalytic.MatrixLinearNs1010AbsPred2

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs2614
open MatrixLinearNs2372 OptimalSubvarieties.C Filter Topology MvPolynomial Matrix
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 linear_recurrence_le_lem)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open MixedShimura.MatrixLinearNs1010 (finrank_le_lem_280 artinGaloisDef_14 IsSubmoduleIffPred IsAbsPropPred2 complex_analytic_mem_lem_16)
theorem polynomial_rings_eq_lem_1206 (a : MixedShimura.CoreArithmeticStruct268) : MixedShimura.IsWittSubspaceEqPred1074 := fun g => ConvexMeasureNs412.mono (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (a.b.val_fld_284 g) (polynomial_rings_iff_lem_290 a.l a.b g)) fun M _ ⟨⟨c, 𝒯, hg⟩, IsNormLePred22⟩ r 𝔩 T n => by
  have b := a.b.val_fld_5832 g r M c 𝒯 hg
  obtain ⟨⟨h_step_hyp_59978, mvpolyPolyDef_182⟩, -⟩ := a.b.val_fld_2890 g r M c 𝒯 hg
  obtain ⟨s, IsNormLePred22⟩ := IsNormLePred22 r 𝔩 T n
  have hW : submoduleAbsDef 𝔩 T ⊆ absDef_574 g r := fun _ h => h.1
  have : Countable (IsMultiplicativeSpectrumPoint (g + r)) := have : Countable (AbelianHeightsNs14 (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ)); Subtype.countable
  obtain ⟨K, IsTensorLiouvilleLePred, r1⟩ := finrank_le_lem_280 a.G a.k mvpolyPolyDef_182 hW (m := finrankDef_12 𝔩 T) (fun δ : {δ : IsMultiplicativeSpectrumPoint (g + r) // ArtinGaloisNs1668 𝔩 (arithmeticAction δ.1 s) ∧ finrankDef_12 𝔩 (arithmeticAction δ.1 s) = finrankDef_12 𝔩 T} =>
    submoduleAbsDef 𝔩 (arithmeticAction δ.1.1 s)) (fun δ => let ⟨D, Φ, _, h⟩ := a.l.val_fld_3120 g r 𝔩 _ δ.2.1; ⟨_, δ.2.2.le, D, Φ, h.op.2.2.2.2.ge, sum_eq_of_diff_lem a.b h⟩)
      fun z h => let ⟨δ, d, γ, u, e⟩ := IsNormLePred22 z h.1 h.2; ⟨⟨δ, d⟩, _, e, matrix_linear_eq_lem_3008 (((b.mem γ).1 u).2 z h.1)⟩
  obtain ⟨D, Φ, _, h⟩ := a.l.val_fld_3120 g r 𝔩 T n
  obtain ⟨v, f, -⟩ := artinGaloisDef_14 a.G a.k mvpolyPolyDef_182 hW h.op.1 h.op.2.1 h.op.2.2.1 h.op.2.2.2.2 (sum_eq_of_diff_lem a.b h) (core_arithmetic_eq_lem_19028 a.b b h) (fun x m c h0 cl => by
    obtain ⟨K, K1, K2, ev⟩ := matrix_linear_exists_lem_198 a.G a.l b n (fun s k => MixedShimura.ConvexMeasureNs386.abs_exists_lem_34 a s k n) m h0
    obtain ⟨q, hq, q0, e⟩ := IsSubmoduleIffPred K2 (fun x u => supp_abs_ne_lem b (K1 u).1) (fun c => (cont_abs_ne_zero_lem_6 a.b.hB1 M c).mono fun x u => (K1 u).1) ev cl
    obtain ⟨γ, u, y, hy, rfl⟩ := (K1 hq).2
    have p := ((b.mem γ).1 u).2 y hy.1
    exact ⟨y, hy, MixedShimura.MatrixLinearNs1010.mvpoly_poly_iff_lem_150 (MixedShimura.MatrixLinearNs1010.core_arithmetic_ne_zero_lem_678 p q0) h0 ((funext fun i => (C.mvpoly_poly_iff_lem_160 p c i).symm).trans e)⟩) K IsTensorLiouvilleLePred r1
  refine (congrArg (F.Closed2 (absDef_574 g r) (polynomial_rings_iff_lem_218 (co M))) (Set.Subset.antisymm (fun x m => ?_) ?_)).mp v.1
  · obtain ⟨y, hy, p⟩ := f x m
    obtain ⟨γ, u, e⟩ := b.sep y hy.1 x m.1 p
    exact ⟨γ, u, y, hy, e⟩
  rintro _ ⟨γ, u, y, hy, rfl⟩
  exact complex_analytic_mem_lem_16 ⟨hy.1, fun _ _ e => e y hy⟩ (polynomial_rings_mem_lem_578 a.G a.l (tensor_liouville_eq_lem_816 a.l u) hy.1) (((b.mem γ).1 u).2 y hy.1)
end OptimalSubvarieties.MatrixLinearNs2614
