module
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe34
public import Proofs.MvPolynomial.MvpolyFinsetAevalNeZero

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs4735

open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

theorem aux_lem_18276 (hF : AuxNs5613) (G : ℕ → ℕ) (h : auxDef_9033 G) :
    auxDef_11775 := by
  intro P m k N f aux_sym_5417 d ε hε
  obtain ⟨g₁, T, hb, hfr⟩ := hF P m k N f aux_sym_5417
  obtain ⟨g, q, p, hg, hbg, h_step_36766, hp, hq, hqp⟩ :=
    mvpoly_aeval_ne_zero_lem_16 P T m k f ⌈1 / ε⌉₊ g₁ hb hfr
  obtain ⟨U, hU⟩ := number_field_finrank_le_of_mvpoly_lem P m k f T hbg.1.2.1 q p hq hqp (G (g + d))
  have h_step_26777 : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h1 : 1 / ε ≤ g := (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast hg)
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨U, (G (g + d) : ℝ), hU d ε _ fun F _ _ y h_step_55963 hy hex => ?_⟩
  rcases h g P T m k N f p (aeval P.x q) hbg h_step_36766 hp hqp F y hy with hex' | hle
  · rw [h_step_55963] at hex'
    exact absurd hex' hex
  · rw [h_step_55963] at hle
    have h0 : 0 ≤ logHeight y / (d : ℝ) := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    have hmul : ((k : ℝ) + 1 / ((g : ℝ) + 1)) * (logHeight y / d) ≤ (k + ε) * (logHeight y / d) :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    linarith

end aux_sym_5167.AuxNs890.AuxNs4735
