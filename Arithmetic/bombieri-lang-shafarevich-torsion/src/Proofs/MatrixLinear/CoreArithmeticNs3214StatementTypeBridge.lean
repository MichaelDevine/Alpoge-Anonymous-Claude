import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmetic3398
import Proofs.PolynomialRings.ProjectiveVarietiesPolynomialRingsStruct188
set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem statement_type_bridge (o : MatrixLinearStruct34) : IsConvexMeasureEqPred88 fun _ J _ _ _ D => IsNormMemPred J D.ϑ := by
  intro σ J J' _ _ D hD p U G G' P hc G₂ P₂ hc₂ matrix_linear_le_lem_2338 y hy j v
  have h := fun t ht => hD (G' t) (o.PolynomialRingsNs1896 _ _ _ _ 0 0 J' U G' hc.top t ht)
  obtain ⟨pj, h1, h2⟩ := h y hy
  obtain ⟨b, -, ι, -, -, e⟩ := h1 _ rfl
  choose μ hμ using fun i => (o.MatrixLinearNs2568.2 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top
    (fun t ht => (h t ht).1) y hy (v i)).1
  have q : D.Ω (G' y) (P₂ y) = D.Ω (G' y) (P y) := _root_.funext fun x => by
    obtain ⟨a, ha⟩ := (pj.artin_galois_prop_lem_1672 _).1 ((D.Z (G' y)).artin_galois_prop_lem_1672 x) x (mem_chart_source _ x)
    have u := ha.2.self_of_nhds
    have on := (o.MatrixLinearNs1394 _ _ (G' y) _).1.2 u.2.1
    obtain ⟨β, hβ⟩ := ((hc.patch y hy).matrix_linear_nonempty_lem_12 ℂ (RingHom.id ℂ) _ on).1
    obtain ⟨β', hβ'⟩ := ((hc₂.patch y hy).matrix_linear_nonempty_lem_12 ℂ (RingHom.id ℂ) _ on).1
    have t := (((h2 (G₂ y) (P₂ y) (hc₂.patch y hy)).1.2 _ a x β' ((D.Z (G' y)).artin_galois_prop_lem_1672 x) ha hβ').trans
      (matrix_linear_le_lem_2338 y hy ℂ (RingHom.id ℂ) _ on β β' hβ hβ' _ fun i => ((o.MatrixLinearNs1394 _ _ (G' y) _).2.1 u.2.1 _).2
        ((u.2.2.2 _).2 ⟨0, Pi.single (finProdFinEquiv i) 1, by rw [zero_smul, zero_add]; rfl⟩))).trans
      ((h2 (G y) (P y) (hc.patch y hy)).1.2 _ a x β ((D.Z (G' y)).artin_galois_prop_lem_1672 x) ha hβ).symm
    rwa [detDef_4, detDef_4, ((o.D1 _ _).2.1 x).1, MatrixLinearNs1368.cont_matrix_eq_lem_20, Matrix.det_one, one_mul, one_mul,
      OpenPartialHomeomorph.left_inv _ (mem_chart_source _ x)] at t
  rw [mvpoly_poly_tot_deg_ne_zero_lem, mvpoly_poly_tot_deg_ne_zero_lem, e (P y) j _ μ hμ, e (P₂ y) j _ μ hμ, q]

end ProjectiveVarieties.CoreArithmeticNs3214

namespace ProjectiveVarieties
open CoreArithmeticNs3214

theorem matrix_linear_eq_lem_4296 : IsPolynomialRingsExistsPred182 := by
  have R := core_arithmetic_prop_lem_3398
  have o := core_arithmetic_eq_lem_18738
  have matrix_linear_mem_lem_1776 := R.MatrixLinearSysNs o
  have matrix_linear_ne_zero_lem_38 := R.ArtinGaloisNs2428 o matrix_linear_mem_lem_1776
  have polynomialRingsDef_754 := R.CoreArithmeticNs2932 o (R.val_fld_2286 o R.CoreArithmeticNs3124) (R.PolynomialRingsNs1668 o R.CoreArithmeticNs3124)
  have h_eq_hyp_4998 := R.PolynomialRingsNs2342 o R.CoreArithmeticNs3124
  have q : ConvexMeasureStruct46 := ⟨o, R.CoreArithmeticNs3124, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, polynomialRingsDef_754, R.ArtinGaloisNs1022 o polynomialRingsDef_754, R.ArtinGaloisNs990 o, R.ArtinGaloisNs188 o R.CoreArithmeticNs3124, R.PolynomialRingsNs226 o matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38, R.PolynomialRingsNs2268 o h_eq_hyp_4998 (R.PolynomialRingsNs1538 o h_eq_hyp_4998)⟩
  intro N n d
  obtain ⟨u, u', hl⟩ := R.prop_fld_1012 q N n d
  refine ⟨u, u', fun σ J J' _ _ hN hn hd => ?_⟩
  obtain ⟨D, hD⟩ := R.TensorLiouvilleNs172 o matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 σ J J'
  obtain ⟨κ, hκ⟩ := core_arithmetic_eq_lem_1996 (σ.r * σ.n) σ.N' σ.d' J' D.θ ⟨D.m, D.𝒢, D.Z, D.ε, D.K, fun G' hG => ⟨(hD G' hG).1,
    fun k hk => let ⟨b, ι, _, h1, h2, _⟩ := (hD G' hG).2.1 k hk; ⟨b, ι, h1, h2⟩⟩⟩ 0 0
  have a := R.ComplexAnalyticNs70 q σ J J' D hD
  have b := R.ArtinGaloisNs812 q σ J J' D hD
  have e := R.ArtinGaloisNs1504 q σ J J' D hD
  exact ⟨κ, D.θ, D.ϑ, D.ν, hκ, ⟨a.1, e.1, a.2.1, a.2.2, b.1, b.2, e.2, hl σ J J' D hD hN hn hd, R.MatrixLinearNs1178 q σ J J' D hD,
    R.ConvexMeasureNs2192 q σ J J' D hD⟩, statement_type_bridge o σ J J' D hD⟩

end ProjectiveVarieties
