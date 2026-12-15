import Proofs.PolynomialRings.CPolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs2176ArtinGaloisNs1958

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.C
open PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192

theorem core_arithmetic_eq_lem_25324 : PolynomialRingsStruct114 → IsPolynomialRingsEqPred896 := by
  intro o Γ D k hs hN hn _ _ _ _ hT hk hG hy _ p τ hp hτ
  have K := o.toArtinGaloisNs206
  have s := PolynomialRingsNs2176.ideal_exists_of_prime_lem K o.val_fld_2000 o.val_fld_536 o.val_fld_2642 (artinGaloisDef_1050 K (polynomial_rings_eq_lem_2428 K hs (IsAbelianHeightsLePred24 1))) hN (polynomial_rings_eq_lem_2428 K hn (IsAbelianHeightsLePred24 1)) hk hT hp hG hy hτ
  refine polynomial_rings_eq_lem_78 s fun z => exists_congr fun e => and_congr_right' (exists_congr fun χ => ⟨fun ⟨a, f, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, h_lt_hyp_1872, x, t, i, v1, v2, v3, matrix_linear_le_lem_1238⟩ =>
    ⟨a none, fun o => a (some o), f, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84 none, fun o => wittMvpolyPolyDef_84 (some o), u4, fun x t h => (h_lt_hyp_1872 x t h.1 h.2.1 h.2.2).imp_right fun w u => w u.1 u.2, x, t, ⟨v1, v2, v3⟩, i, matrix_linear_le_lem_1238⟩,
    fun ⟨a₀, a, f, u1, core_arithmetic_eq_lem_20322, u0, wittMvpolyPolyDef_84, u4, h_lt_hyp_1872, x, t, v, i, matrix_linear_le_lem_1238⟩ => ⟨fun o => o.elim a₀ a, f, u1, core_arithmetic_eq_lem_20322, Option.forall.2 ⟨u0, wittMvpolyPolyDef_84⟩, u4,
      fun x t h1 h2 h3 => (h_lt_hyp_1872 x t ⟨h1, h2, h3⟩).imp_right fun w i j => w (i, j), x, t, i, v.1, v.2.1, v.2.2, matrix_linear_le_lem_1238⟩⟩)

end ProjectiveVarieties.C
