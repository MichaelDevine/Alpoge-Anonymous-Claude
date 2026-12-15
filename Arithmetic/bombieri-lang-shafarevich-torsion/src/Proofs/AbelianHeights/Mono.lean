module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly220

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial NumberField Height Module

private lemma Cone.AbelianHeightsNs38.mono' {𝒞 : Cone} {s N : ℕ} (h : 𝒞.AbelianHeightsNs38 s) (hsN : s ≤ N) :
    𝒞.AbelianHeightsNs38 N := by
  have IsConvexMeasureExistsPred82 : (s : ℤ) ≤ N := by exact_mod_cast hsN
  obtain ⟨complex_analytic_eq_lem_98, q, h_mem_hyp_2074, hcard, h_ideal_mem_hyp_38, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, h_mem_hyp_2504⟩ := h
  refine ⟨complex_analytic_eq_lem_98, q, h_mem_hyp_2074, hcard.trans hsN,
    fun G hG => ⟨(h_ideal_mem_hyp_38 G hG).1.trans hsN, fun a => ((h_ideal_mem_hyp_38 G hG).2 a).trans IsConvexMeasureExistsPred82⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hsN, fun k =>
      ⟨((hq y).2.2.2 k).1.trans hsN, fun a => (((hq y).2.2.2 k).2 a).trans IsConvexMeasureExistsPred82⟩⟩,
    hθ.trans hsN, hη.trans hsN, hΦ.trans hsN, hA.trans hsN, fun y => (hwt y).trans hsN,
    hk.trans hsN, fun f => ⟨(hW f).1.trans hsN, fun a => ((hW f).2 a).trans IsConvexMeasureExistsPred82⟩,
    fun α => ⟨(hΔ α).1.trans hsN, fun a => ((hΔ α).2 a).trans IsConvexMeasureExistsPred82⟩,
    fun α i => ⟨(h_mem_hyp_2504 α i).1.trans hsN, fun a => ((h_mem_hyp_2504 α i).2 a).trans IsConvexMeasureExistsPred82⟩⟩

private lemma abelian_heights_eq_lem_390 (g : ℕ) (hg : 2 ≤ g) :
    ((g * abelianHeightsDef_282 g - 2 : ℕ) : ℝ) = (g : ℝ) * abelianHeightsDef_282 g - 2 := by
  have h2 : 2 ≤ g * abelianHeightsDef_282 g := by
    have : 1 ≤ abelianHeightsDef_282 g := by unfold abelianHeightsDef_282; omega
    nlinarith
  push_cast [h2]
  ring

private lemma computable_eq_lem_1128 : Computable abelianHeightsDef_282 := by
  have h : Primrec (fun g : ℕ => g * (g + 1) / 2 + 1 + 2 * (g + 1)) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_div.comp (Primrec.nat_mul.comp Primrec.id Primrec.succ) (Primrec.const 2))
        (Primrec.const 1))
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.succ)
  exact h.to_comp

private def coreArithmeticDef_1328 (s b : ℕ → ℕ → ℕ) (p₀ : ℕ → ℕ → ℕ → ℕ) (F : ℕ → ℕ) (g M d : ℕ) : ℕ :=
  s g M + g + (g * abelianHeightsDef_282 g - 2) + b g M + p₀ g M (F (s g M) * d)

private lemma abelian_heights_le_lem_632 (A B E P Q : ℕ) :
    A ≤ A + B + E + P + Q ∧ B ≤ A + B + E + P + Q ∧ E ≤ A + B + E + P + Q ∧
      P ≤ A + B + E + P + Q ∧ Q ≤ A + B + E + P + Q := by
  omega

private lemma computable_eq_lem_510 {s b : ℕ → ℕ → ℕ} {p₀ : ℕ → ℕ → ℕ → ℕ} {F : ℕ → ℕ}
    (hs : Computable₂ s) (hb : Computable₂ b)
    (hp₀ : Computable (fun x : ℕ × ℕ × ℕ => p₀ x.1 x.2.1 x.2.2)) (hF : Computable F)
    {α : Type} [Primcodable α] {g M d : α → ℕ} (hg : Computable g) (hM : Computable M)
    (hd : Computable d) :
    Computable (fun a => coreArithmeticDef_1328 s b p₀ F (g a) (M a) (d a)) := by
  have matrix_linear_le_lem_250 : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hsub : Computable₂ ((· - ·) : ℕ → ℕ → ℕ) := Primrec.nat_sub.to_comp
  have hsg : Computable (fun a => s (g a) (M a)) := hs.comp hg hM
  have hD : Computable (fun a => F (s (g a) (M a)) * d a) := hmul.comp (hF.comp hsg) hd
  have hp : Computable (fun a => p₀ (g a) (M a) (F (s (g a) (M a)) * d a)) :=
    hp₀.comp (hg.pair (hM.pair hD))
  have he : Computable (fun a => g a * abelianHeightsDef_282 (g a) - 2) :=
    hsub.comp (hmul.comp hg (computable_eq_lem_1128.comp hg)) (Computable.const 2)
  exact matrix_linear_le_lem_250.comp (matrix_linear_le_lem_250.comp (matrix_linear_le_lem_250.comp (matrix_linear_le_lem_250.comp hsg hg) he) (hb.comp hg hM)) hp

theorem computable_eq_lem_1180 : IsComputableExistsPred102 := by
  rintro ⟨M₀, s, b, p₀, h_step_hyp_8892, hs, hb, hp₀, hθ⟩ ⟨LinearRecurrenceNs138, hCs, hS⟩ ⟨F, hF, hA⟩ hR
  refine ⟨M₀, fun g n M d => d * LinearRecurrenceNs138 (coreArithmeticDef_1328 s b p₀ F g M d) (F (s g M) * d) n, h_step_hyp_8892, ?_, ?_⟩
  · have hg : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.1) := Computable.fst
    have hn : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
    have hM : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hd : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
    have hN := computable_eq_lem_510 hs hb hp₀ hF hg hM hd
    have hD : Computable (fun x : ℕ × ℕ × ℕ × ℕ => F (s x.1 x.2.2.1) * x.2.2.2) :=
      hmul.comp (hF.comp (hs.comp hg hM)) hd
    exact hmul.comp hd (hCs.comp (hN.pair (hD.pair hn)))
  intro g hg
  obtain ⟨hpos, h_sum_mem_hyp_130⟩ := hθ g hg
  refine ⟨hpos, fun M hM hdvd n => ?_⟩
  obtain ⟨𝒞, h_eq_hyp_1070, hsize, h_step_hyp_7826⟩ := h_sum_mem_hyp_130 M hM hdvd
  have hg0 : 0 < g := by omega
  intro τ hτ L L' _ _ _ _ _ i y w hy hw
  obtain ⟨h_step_hyp_15222, h_step_hyp_9786, value, c, hc, zmodDef_48⟩ := h_eq_hyp_1070.2
  obtain ⟨-, -, ⟨f₀, hf₀⟩, h_eq_hyp_7034⟩ := zmodDef_48 τ hτ
  have h_exists_hyp_344 : ∃ f, matrixDetMatrixDef_8 M τ f ≠ 0 := by
    refine ⟨h_step_hyp_9786 f₀, fun h => hf₀ ?_⟩
    rw [h_eq_hyp_7034 f₀, h, mul_zero]
  have hy' : IsAbelianHeightsExistsPred10 (i.comp (algebraMap L L')) (matrixDef_668 M τ) y := by
    obtain ⟨κ, hκ⟩ := hy
    exact ⟨κ, by rw [hκ]; rfl⟩
  obtain ⟨L'', _, _, _, i'', val_fld_4770, val_fld_2292, y'', κ, hi'', IsPolyCoeffNatDegLePred6, hκ, hy0, hrel, hΔ, hW⟩ :=
    hA 𝒞 g M (s g M) h_eq_hyp_1070 hsize τ hτ h_exists_hyp_344 L (i.comp (algebraMap L L')) y hy'
  obtain ⟨h_step_hyp_16846, h_eq_hyp_8678⟩ := hw
  have h_ne_zero_hyp_848 : h_step_hyp_16846 ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf⟩ := h_exists_hyp_344
    exact hf (by rw [h_eq_hyp_8678]; simp)
  set w₁ : 𝒞.Φ → L'' := fun f => aeval (𝒞.abelianHeightsDef_86 (y ∘ val_fld_4770) y'') (𝒞.W f) with hw₁
  have h_step_hyp_41972 : abelianHeightsDef_280 L w₁ = abelianHeightsDef_280 L w := by
    refine hR L L'' L' 𝒞.Φ (Frame g M) i'' i val_fld_2292 w₁ w (κ * h_step_hyp_16846) hi'' (mul_ne_zero hκ h_ne_zero_hyp_848) ?_
    intro f
    rw [hw₁, hW f, h_eq_hyp_8678]
    simp [mul_assoc]
  set d := finrank ℚ L with hd
  have h_lt_hyp_842 : (0 : ℝ) < d := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  have h_finrank_hyp_4 : finrank ℚ L'' = d * finrank L L'' := (Module.finrank_mul_finrank ℚ L L'').symm
  have h_finrank_le_hyp_42 : finrank ℚ L'' ≤ F (s g M) * d := by
    rw [h_finrank_hyp_4, mul_comm (F (s g M))]
    exact Nat.mul_le_mul_left _ IsPolyCoeffNatDegLePred6
  have matrix_linear_exists_lem_1318 : y ∘ val_fld_4770 ≠ 0 := by
    intro h
    apply hy0
    funext a
    have := congrFun h (val_fld_4770.symm a)
    simpa using this
  obtain ⟨h1, h2, h3, h4, h5⟩ := abelian_heights_le_lem_632 (s g M) g (g * abelianHeightsDef_282 g - 2) (b g M)
    (p₀ g M (F (s g M) * d))
  have hB := hS 𝒞 g (g * abelianHeightsDef_282 g - 2) (b g M) (coreArithmeticDef_1328 s b p₀ F g M d) (p₀ g M)
    (hsize.mono' h1) hg0 h2 h3 h4 h_step_hyp_7826 (F (s g M) * d) n h5 L L'' h_finrank_le_hyp_42 (y ∘ val_fld_4770) y'' hrel hΔ matrix_linear_exists_lem_1318
  rw [logHeight_comp_equiv] at hB
  beta_reduce at hB
  rw [← hd, ← hw₁] at hB
  set K : ℝ := (LinearRecurrenceNs138 (coreArithmeticDef_1328 s b p₀ F g M d) (F (s g M) * d) n : ℝ) with hK
  have h_step_hyp_57284 : abelianHeightsDef_280 L w₁ = logHeight w₁ / finrank L L'' := rfl
  have key : (g : ℝ) * abelianHeightsDef_280 L w₁ =
      d * ((g : ℝ) * logHeight w₁ / finrank ℚ L'') := by
    have h_finrank_lt_hyp_30 : (0 : ℝ) < finrank L L'' := by exact_mod_cast Module.finrank_pos
    rw [h_step_hyp_57284, h_finrank_hyp_4]
    push_cast
    field_simp
  rw [← h_step_hyp_41972, key]
  change _ ≤ _ + ((d * LinearRecurrenceNs138 (coreArithmeticDef_1328 s b p₀ F g M d) (F (s g M) * d) n : ℕ) : ℝ)
  push_cast
  rw [← hK]
  have hB' := mul_le_mul_of_nonneg_left hB h_lt_hyp_842.le
  have matrix_linear_eq_lem_5150 : (d : ℝ) * ((((g * abelianHeightsDef_282 g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y / d +
      ((g : ℝ) * (Real.log |(discr L : ℝ)| / d) + K)) =
      (((g * abelianHeightsDef_282 g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y +
        g * Real.log |(discr L : ℝ)| + d * K := by
    field_simp
    ring
  rw [matrix_linear_eq_lem_5150, abelian_heights_eq_lem_390 g hg] at hB'
  linarith

end Arithmetic2.AbelianHeights
