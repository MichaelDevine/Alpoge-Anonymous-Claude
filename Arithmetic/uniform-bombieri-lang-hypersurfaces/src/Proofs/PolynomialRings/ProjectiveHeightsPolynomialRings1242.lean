import Proofs.ArtinGalois.ProjectiveHeightsMvpolyPolyLt
import Proofs.PolynomialRings.SearchHeightsMatrixLinearEq

noncomputable section

namespace Arithmetic2.ProjectiveHeights

open MvPolynomial Arithmetic2.V.SchemeSetting Arithmetic2.Hyperbolic

theorem polynomial_rings_prop_lem_1242 {N : ℕ} {S S' : Set (Space2 N)} (hS : S' ⊆ S) (h : NoEntireCurve S) :
    NoEntireCurve S' :=
  fun f hf artin_galois_exists_lem_314 => h f hf fun z => hS (artin_galois_exists_lem_314 z)

theorem polynomial_rings_exists_lem_760 : IsArtinGaloisEqPred1080 := by
  intro h_step_hyp_3106 h_eq_hyp_746 k _ N S y b hS hb hy
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := b.pos; omega⟩
  obtain ⟨n, s, hs⟩ := SearchHeights.PolynomialRingsNs866.polynomial_rings_exists_lem_840 k y
  have hV : HasTrdeg k (SearchHeights.PolynomialRingsNs866.core_arithmetic_prop_lem_162 k hb).SchemesCurvesStruct8 n :=
    ⟨_, (SearchHeights.PolynomialRingsNs866.absDef_28 hb).symm.isTranscendenceBasis hs⟩
  have hG : 0 < n → IsSchemesCurvesExistsPred108 k (SearchHeights.PolynomialRingsNs866.core_arithmetic_prop_lem_162 k hb).SchemesCurvesStruct8 n :=
    fun core_arithmetic_le_lem_1142 => h_step_hyp_3106 k (SearchHeights.PolynomialRingsNs866.core_arithmetic_prop_lem_162 k hb) n core_arithmetic_le_lem_1142 hV
      (polynomial_rings_prop_lem_1242 (fun x hx => hy x hx.1 fun _ f hf hfy =>
        hx.2 f (SearchHeights.PolynomialRingsNs866.polynomial_rings_mem_of_mvpoly_poly_lem_256 k y hf hfy)) hS)
  exact h_eq_hyp_746.2 _ _ (SearchHeights.PolynomialRingsNs866.absDef_28 hb).toRingEquiv (h_eq_hyp_746.1 k _ n hV hG)

end Arithmetic2.ProjectiveHeights
