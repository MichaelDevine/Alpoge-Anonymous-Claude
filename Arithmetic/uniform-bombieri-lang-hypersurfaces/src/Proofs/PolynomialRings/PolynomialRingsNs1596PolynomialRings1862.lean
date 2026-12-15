module
public import Proofs.PolynomialRings.PolynomialRingsNs1596PolynomialRingsEq
public import Proofs.AbelianHeights.AbcStatementLogHeightFinrank

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1596

open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm

theorem polynomial_rings_prop_lem_1862 (hF : PolynomialRingsNs1876) (G : ℕ → ℕ) (h : LangVojtaWith G) :
    IsLogHeightFinrankExistsPred22 := by
  intro P m f _ diff_on_diff_exists_lem_8 hind
  obtain ⟨g, T, hb, hfr⟩ := hF P m 0 (P.n + 1) f diff_on_diff_exists_lem_8
  obtain ⟨U, _, hU⟩ := polynomial_rings_exists_lem_312 P f T hb.1.2.1 (G g) (q := 1) one_ne_zero
  refine ⟨U, (G g : ℝ), fun d => ⟨(G (g + d) : ℝ), ?_⟩⟩
  intro F _ _ hd φ
  subst hd
  rcases h g P T m f hb hfr hind F _ (artin_galois_prop_of_inj_lem_4 P U φ) with hex | hle
  · exact absurd hex (hU F φ).2
  · exact hle

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1596
