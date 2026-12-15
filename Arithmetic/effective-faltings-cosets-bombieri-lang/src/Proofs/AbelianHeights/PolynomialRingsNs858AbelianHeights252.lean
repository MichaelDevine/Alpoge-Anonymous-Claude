module
public import Proofs.PolynomialRings.PolynomialRingsNs858PolynomialRings126
public import Proofs.CoreArithmetic.PolynomialRingsNs264CoreArithmeticEqPart2
public import Proofs.CoreArithmetic.PolynomialRingsNs264CoreArithmeticEq

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs858

open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.PolynomialRingsNs264 Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1596

theorem abelian_heights_prop_lem_252 (G : ℕ → ℕ) (h : IsPolynomialRingsEqPred308 G) :
    IsAbelianHeightsExistsPred188 := by
  intro P m k N f diff_on_diff_exists_lem_8 ε hε
  obtain ⟨g₁, T, hb₁, h_step_hyp_35878⟩ := core_arithmetic_eq_lem_2054 P m k N f diff_on_diff_exists_lem_8
  obtain ⟨g, q, p, hg, hb, -, hpb, hq, hp⟩ :=
    mvpoly_poly_exists_lem_90 P T m k f ⌈1 / ε⌉₊ g₁ hb₁ h_step_hyp_35878
  obtain ⟨U, hU⟩ := finrank_eq_of_mvpoly_poly_lem P m k f T hb.1.2.1 q p hq hp (G g)
  refine ⟨U, fun d => ⟨(G (g + d) : ℝ), hU d ε (fun L => (G (g + d) : ℝ) * (1 + L)) ?_⟩⟩
  intro F _ _ y hd hy hex
  subst hd
  rcases h g P T m k N f p (aeval P.x q) hb diff_on_diff_exists_lem_8 hpb hp F y hy with hE | supp_coeff_le_of_mvpoly_poly_lem_80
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

theorem abelian_heights_prop_lem_414 (G : ℕ → ℕ) (h : IsPolynomialRingsEqPred1520 G) :
    IsAbelianHeightsExistsPred258 := by
  intro P m k N f diff_on_diff_exists_lem_8 d ε hε
  obtain ⟨g₁, T, hb, hfr⟩ := core_arithmetic_eq_lem_2054 P m k N f diff_on_diff_exists_lem_8
  obtain ⟨g, q, p, hg, hbg, -, hp, hq, hqp⟩ :=
    mvpoly_poly_exists_lem_90 P T m k f ⌈1 / ε⌉₊ g₁ hb hfr
  obtain ⟨U, hU⟩ := finrank_eq_of_mvpoly_poly_lem P m k f T hbg.1.2.1 q p hq hqp (G (g + d))
  have h_lt_hyp_1080 : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h1 : 1 / ε ≤ g := (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast hg)
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨U, (G (g + d) : ℝ), hU d ε _ fun F _ _ y h_diff_hyp_104 hy hex => ?_⟩
  rcases h g P T m k N f p (aeval P.x q) hbg diff_on_diff_exists_lem_8 hp hqp F y hy with hex' | hle
  · rw [h_diff_hyp_104] at hex'
    exact absurd hex' hex
  · rw [h_diff_hyp_104] at hle
    have h0 : 0 ≤ logHeight y / (d : ℝ) := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    have hmul : ((k : ℝ) + 1 / ((g : ℝ) + 1)) * (logHeight y / d) ≤ (k + ε) * (logHeight y / d) :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    linarith

theorem abelian_heights_prop_lem_624 (G : ℕ → ℕ) (h : IsPolynomialRingsEqPred1304 G) :
    IsLogHeightFinrankExistsPred22 := by
  intro P m f _ diff_on_diff_exists_lem_8 hind
  obtain ⟨g, T, hb, -⟩ := core_arithmetic_eq_lem_2054 P m 0 (P.n + 1) f diff_on_diff_exists_lem_8
  obtain ⟨U, _, hU⟩ := polynomial_rings_exists_lem_312 P f T hb.1.2.1 (G g) (q := 1) one_ne_zero
  refine ⟨U, (G g : ℝ), fun d => ⟨(G (g + d) : ℝ), ?_⟩⟩
  intro F _ _ hd φ
  subst hd
  rcases h g P T m f hb diff_on_diff_exists_lem_8 hind F _ (artin_galois_prop_of_inj_lem_4 P U φ) with hex | hle
  · exact absurd hex (hU F φ).2
  · exact hle

end Arithmetic2.PolynomialRingsNs858
