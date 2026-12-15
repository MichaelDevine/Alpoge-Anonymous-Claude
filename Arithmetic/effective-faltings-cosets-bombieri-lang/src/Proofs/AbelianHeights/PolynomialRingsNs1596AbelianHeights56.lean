module
public import Proofs.AbelianHeights.PolynomialRingsNs1596FinrankEqMvpoly
public import Proofs.PolynomialRings.PolynomialRingsNs1596MvpolyPolyExists

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1596

open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm

theorem abelian_heights_prop_lem_56 (hF : PolynomialRingsNs1876) (G : ℕ → ℕ) (h : IsWittSubspaceEqPred666 G) :
    IsAbelianHeightsExistsPred188 := by
  intro P m k N f diff_on_diff_exists_lem_8 ε hε
  obtain ⟨g₁, T, hb₁, h_step_hyp_35878⟩ := hF P m k N f diff_on_diff_exists_lem_8
  obtain ⟨g, q, p, hg, hb, hfr, hpb, hq, hp⟩ :=
    mvpoly_poly_exists_lem_90 P T m k f ⌈1 / ε⌉₊ g₁ hb₁ h_step_hyp_35878
  obtain ⟨U, hU⟩ := finrank_eq_of_mvpoly_poly_lem P m k f T hb.1.2.1 q p hq hp (G g)
  refine ⟨U, fun d => ⟨(G (g + d) : ℝ), hU d ε (fun L => (G (g + d) : ℝ) * (1 + L)) ?_⟩⟩
  intro F _ _ y hd hy hex
  subst hd
  rcases h g P T m k N f p (aeval P.x q) hb hfr hpb hp F y hy with hE | supp_coeff_le_of_mvpoly_poly_lem_80
  · exact absurd hE hex
  · have h_lt_hyp_1080 : 1 / ε ≤ (g : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hg)
    have hε' : (1 : ℝ) / (g + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at h_lt_hyp_1080
      nlinarith
    have hy0 : 0 ≤ logHeight y / finrank ℚ F :=
      div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    have key : ((k : ℝ) + 1 / (g + 1)) * (logHeight y / finrank ℚ F) ≤
        (k + ε) * (logHeight y / finrank ℚ F) :=
      mul_le_mul_of_nonneg_right (by linarith) hy0
    linarith

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1596
