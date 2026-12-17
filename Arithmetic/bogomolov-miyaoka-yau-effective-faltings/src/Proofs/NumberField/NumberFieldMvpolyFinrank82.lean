module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation24
public import Proofs.General.AuxLemmas916
public import Proofs.General.AuxLemmas858

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2660

open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs890 aux_sym_5167.AuxNs890.AuxNs4735

theorem aux_lem_11423 (G : ℕ → ℕ) (h : auxDef_3132 G) :
    auxDef_9005 := by
  intro P m k N f aux_sym_5417 ε hε
  obtain ⟨g₁, T, hb₁, h_step_31658⟩ := aux_lem_2811 P m k N f aux_sym_5417
  obtain ⟨g, q, p, hg, hb, -, hpb, hq, hp⟩ :=
    mvpoly_aeval_ne_zero_lem_16 P T m k f ⌈1 / ε⌉₊ g₁ hb₁ h_step_31658
  obtain ⟨U, hU⟩ := number_field_finrank_le_of_mvpoly_lem P m k f T hb.1.2.1 q p hq hp (G g)
  refine ⟨U, fun d => ⟨(G (g + d) : ℝ), hU d ε (fun L => (G (g + d) : ℝ) * (1 + L)) ?_⟩⟩
  intro F _ _ y hd hy hex
  subst hd
  rcases h g P T m k N f p (aeval P.x q) hb aux_sym_5417 hpb hp F y hy with hE | aux_sym_7917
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

theorem aux_lem_18582 (G : ℕ → ℕ) (h : auxDef_12794 G) :
    auxDef_11775 := by
  intro P m k N f aux_sym_5417 d ε hε
  obtain ⟨g₁, T, hb, hfr⟩ := aux_lem_2811 P m k N f aux_sym_5417
  obtain ⟨g, q, p, hg, hbg, -, hp, hq, hqp⟩ :=
    mvpoly_aeval_ne_zero_lem_16 P T m k f ⌈1 / ε⌉₊ g₁ hb hfr
  obtain ⟨U, hU⟩ := number_field_finrank_le_of_mvpoly_lem P m k f T hbg.1.2.1 q p hq hqp (G (g + d))
  have h_step_26777 : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h1 : 1 / ε ≤ g := (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast hg)
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨U, (G (g + d) : ℝ), hU d ε _ fun F _ _ y h_step_55963 hy hex => ?_⟩
  rcases h g P T m k N f p (aeval P.x q) hbg aux_sym_5417 hp hqp F y hy with hex' | hle
  · rw [h_step_55963] at hex'
    exact absurd hex' hex
  · rw [h_step_55963] at hle
    have h0 : 0 ≤ logHeight y / (d : ℝ) := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    have hmul : ((k : ℝ) + 1 / ((g : ℝ) + 1)) * (logHeight y / d) ≤ (k + ε) * (logHeight y / d) :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    linarith

theorem aux_lem_27935 (G : ℕ → ℕ) (h : auxDef_11103 G) :
    numberFieldFinrankAlgHomDef_18 := by
  intro P m f _ aux_sym_5417 hind
  obtain ⟨g, T, hb, -⟩ := aux_lem_2811 P m 0 (P.n + 1) f aux_sym_5417
  obtain ⟨U, _, hU⟩ := alg_hom_ne_zero_lem_18 P f T hb.1.2.1 (G g) (q := 1) one_ne_zero
  refine ⟨U, (G g : ℝ), fun d => ⟨(G (g + d) : ℝ), ?_⟩⟩
  intro F _ _ hd φ
  subst hd
  rcases h g P T m f hb aux_sym_5417 hind F _ (aux_sym_1130 P U φ) with hex | hle
  · exact absurd hex (hU F φ).2
  · exact hle

end aux_sym_5167.AuxNs2660
