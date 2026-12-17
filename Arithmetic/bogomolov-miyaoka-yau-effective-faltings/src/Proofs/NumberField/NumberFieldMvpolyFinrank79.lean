module
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe34
public import Proofs.MvPolynomial.MvpolyFinsetAevalNeZero

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs4735

open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

theorem aux_lem_2679 (hF : AuxNs5613) (G : ℕ → ℕ) (h : auxDef_5776 G) :
    auxDef_9005 := by
  intro P m k N f aux_sym_5417 ε hε
  obtain ⟨g₁, T, hb₁, h_step_31658⟩ := hF P m k N f aux_sym_5417
  obtain ⟨g, q, p, hg, hb, hfr, hpb, hq, hp⟩ :=
    mvpoly_aeval_ne_zero_lem_16 P T m k f ⌈1 / ε⌉₊ g₁ hb₁ h_step_31658
  obtain ⟨U, hU⟩ := number_field_finrank_le_of_mvpoly_lem P m k f T hb.1.2.1 q p hq hp (G g)
  refine ⟨U, fun d => ⟨(G (g + d) : ℝ), hU d ε (fun L => (G (g + d) : ℝ) * (1 + L)) ?_⟩⟩
  intro F _ _ y hd hy hex
  subst hd
  rcases h g P T m k N f p (aeval P.x q) hb hfr hpb hp F y hy with hE | aux_sym_7917
  · exact absurd hE hex
  · have h_step_26777 : 1 / ε ≤ (g : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hg)
    have hε' : (1 : ℝ) / (g + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at h_step_26777
      nlinarith
    have hy0 : 0 ≤ logHeight y / finrank ℚ F :=
      div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    have key : ((k : ℝ) + 1 / (g + 1)) * (logHeight y / finrank ℚ F) ≤
        (k + ε) * (logHeight y / finrank ℚ F) :=
      mul_le_mul_of_nonneg_right (by linarith) hy0
    linarith

end aux_sym_5167.AuxNs890.AuxNs4735
