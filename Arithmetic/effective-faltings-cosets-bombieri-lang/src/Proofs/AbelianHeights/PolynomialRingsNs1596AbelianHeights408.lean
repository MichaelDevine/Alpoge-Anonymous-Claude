module
public import Proofs.AbelianHeights.PolynomialRingsNs1596FinrankEqMvpoly
public import Proofs.PolynomialRings.PolynomialRingsNs1596MvpolyPolyExists

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1596

open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm

theorem abelian_heights_prop_lem_408 (hF : PolynomialRingsNs1876) (G : ℕ → ℕ) (h : IsMvpolyPolyLogHeightLePred6 G) :
    IsAbelianHeightsExistsPred258 := by
  intro P m k N f diff_on_diff_exists_lem_8 d ε hε
  obtain ⟨g₁, T, hb, hfr⟩ := hF P m k N f diff_on_diff_exists_lem_8
  obtain ⟨g, q, p, hg, hbg, h_step_hyp_41676, hp, hq, hqp⟩ :=
    mvpoly_poly_exists_lem_90 P T m k f ⌈1 / ε⌉₊ g₁ hb hfr
  obtain ⟨U, hU⟩ := finrank_eq_of_mvpoly_poly_lem P m k f T hbg.1.2.1 q p hq hqp (G (g + d))
  have h_lt_hyp_1080 : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h1 : 1 / ε ≤ g := (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast hg)
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨U, (G (g + d) : ℝ), hU d ε _ fun F _ _ y h_diff_hyp_104 hy hex => ?_⟩
  rcases h g P T m k N f p (aeval P.x q) hbg h_step_hyp_41676 hp hqp F y hy with hex' | hle
  · rw [h_diff_hyp_104] at hex'
    exact absurd hex' hex
  · rw [h_diff_hyp_104] at hle
    have h0 : 0 ≤ logHeight y / (d : ℝ) := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    have hmul : ((k : ℝ) + 1 / ((g : ℝ) + 1)) * (logHeight y / d) ≤ (k + ε) * (logHeight y / d) :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    linarith

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1596
