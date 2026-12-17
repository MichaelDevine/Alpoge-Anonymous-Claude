module
public import Proofs.WittVector.WittIntermediateFieldNumberField

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial NumberField Height Module

private lemma Cone.AuxNs597.mono' {𝒞 : Cone} {s N : ℕ} (h : 𝒞.AuxNs597 s) (hsN : s ≤ N) :
    𝒞.AuxNs597 N := by
  have aux_sym_5944 : (s : ℤ) ≤ N := by exact_mod_cast hsN
  obtain ⟨aux_sym_1281, q, h_step_26873, hcard, h_step_27057, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, h_step_32307⟩ := h
  refine ⟨aux_sym_1281, q, h_step_26873, hcard.trans hsN,
    fun G hG => ⟨(h_step_27057 G hG).1.trans hsN, fun a => ((h_step_27057 G hG).2 a).trans aux_sym_5944⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hsN, fun k =>
      ⟨((hq y).2.2.2 k).1.trans hsN, fun a => (((hq y).2.2.2 k).2 a).trans aux_sym_5944⟩⟩,
    hθ.trans hsN, hη.trans hsN, hΦ.trans hsN, hA.trans hsN, fun y => (hwt y).trans hsN,
    hk.trans hsN, fun f => ⟨(hW f).1.trans hsN, fun a => ((hW f).2 a).trans aux_sym_5944⟩,
    fun α => ⟨(hΔ α).1.trans hsN, fun a => ((hΔ α).2 a).trans aux_sym_5944⟩,
    fun α i => ⟨(h_step_32307 α i).1.trans hsN, fun a => ((h_step_32307 α i).2 a).trans aux_sym_5944⟩⟩

private lemma aux_eq_lem_2204 (g : ℕ) (hg : 2 ≤ g) :
    ((g * auxDef_4242 g - 2 : ℕ) : ℝ) = (g : ℝ) * auxDef_4242 g - 2 := by
  have h2 : 2 ≤ g * auxDef_4242 g := by
    have : 1 ≤ auxDef_4242 g := by unfold auxDef_4242; omega
    nlinarith
  push_cast [h2]
  ring

private lemma computable_lem_754 : Computable auxDef_4242 := by
  have h : Primrec (fun g : ℕ => g * (g + 1) / 2 + 1 + 2 * (g + 1)) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_div.comp (Primrec.nat_mul.comp Primrec.id Primrec.succ) (Primrec.const 2))
        (Primrec.const 1))
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.succ)
  exact h.to_comp

private def auxDef_6303 (s b : ℕ → ℕ → ℕ) (p₀ : ℕ → ℕ → ℕ → ℕ) (F : ℕ → ℕ) (g M d : ℕ) : ℕ :=
  s g M + g + (g * auxDef_4242 g - 2) + b g M + p₀ g M (F (s g M) * d)

private lemma aux_le_lem_5870 (A B E P Q : ℕ) :
    A ≤ A + B + E + P + Q ∧ B ≤ A + B + E + P + Q ∧ E ≤ A + B + E + P + Q ∧
      P ≤ A + B + E + P + Q ∧ Q ≤ A + B + E + P + Q := by
  omega

private lemma computable_lem_317 {s b : ℕ → ℕ → ℕ} {p₀ : ℕ → ℕ → ℕ → ℕ} {F : ℕ → ℕ}
    (hs : Computable₂ s) (hb : Computable₂ b)
    (hp₀ : Computable (fun x : ℕ × ℕ × ℕ => p₀ x.1 x.2.1 x.2.2)) (hF : Computable F)
    {α : Type} [Primcodable α] {g M d : α → ℕ} (hg : Computable g) (hM : Computable M)
    (hd : Computable d) :
    Computable (fun a => auxDef_6303 s b p₀ F (g a) (M a) (d a)) := by
  have aux_sym_1264 : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hsub : Computable₂ ((· - ·) : ℕ → ℕ → ℕ) := Primrec.nat_sub.to_comp
  have hsg : Computable (fun a => s (g a) (M a)) := hs.comp hg hM
  have hD : Computable (fun a => F (s (g a) (M a)) * d a) := hmul.comp (hF.comp hsg) hd
  have hp : Computable (fun a => p₀ (g a) (M a) (F (s (g a) (M a)) * d a)) :=
    hp₀.comp (hg.pair (hM.pair hD))
  have he : Computable (fun a => g a * auxDef_4242 (g a) - 2) :=
    hsub.comp (hmul.comp hg (computable_lem_754.comp hg)) (Computable.const 2)
  exact aux_sym_1264.comp (aux_sym_1264.comp (aux_sym_1264.comp (aux_sym_1264.comp hsg hg) he) (hb.comp hg hM)) hp

theorem aux_lem_29725 : computableDef_88 := by
  rintro ⟨M₀, s, b, p₀, h_step_7816, hs, hb, hp₀, hθ⟩ ⟨aux_sym_8737, hCs, hS⟩ ⟨F, hF, hA⟩ hR
  refine ⟨M₀, fun g n M d => d * aux_sym_8737 (auxDef_6303 s b p₀ F g M d) (F (s g M) * d) n, h_step_7816, ?_, ?_⟩
  · have hg : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.1) := Computable.fst
    have hn : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
    have hM : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hd : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
    have hN := computable_lem_317 hs hb hp₀ hF hg hM hd
    have hD : Computable (fun x : ℕ × ℕ × ℕ × ℕ => F (s x.1 x.2.2.1) * x.2.2.2) :=
      hmul.comp (hF.comp (hs.comp hg hM)) hd
    exact hmul.comp hd (hCs.comp (hN.pair (hD.pair hn)))
  intro g hg
  obtain ⟨hpos, h_step_42518⟩ := hθ g hg
  refine ⟨hpos, fun M hM hdvd n => ?_⟩
  obtain ⟨𝒞, h_step_6216, hsize, h_step_6888⟩ := h_step_42518 M hM hdvd
  have hg0 : 0 < g := by omega
  intro τ hτ L L' _ _ _ _ _ i y w hy hw
  obtain ⟨h_step_13449, h_step_8610, value, c, hc, aux_sym_1515⟩ := h_step_6216.2
  obtain ⟨-, -, ⟨f₀, hf₀⟩, h_step_40416⟩ := aux_sym_1515 τ hτ
  have h_step_42791 : ∃ f, auxDef_8630 M τ f ≠ 0 := by
    refine ⟨h_step_8610 f₀, fun h => hf₀ ?_⟩
    rw [h_step_40416 f₀, h, mul_zero]
  have hy' : ringHomComplexDef_4 (i.comp (algebraMap L L')) (matrixComplexDef_138 M τ) y := by
    obtain ⟨κ, hκ⟩ := hy
    exact ⟨κ, by rw [hκ]; rfl⟩
  obtain ⟨L'', _, _, _, i'', aux_sym_7857, aux_sym_3847, y'', κ, hi'', aux_sym_8921, hκ, hy0, hrel, hΔ, hW⟩ :=
    hA 𝒞 g M (s g M) h_step_6216 hsize τ hτ h_step_42791 L (i.comp (algebraMap L L')) y hy'
  obtain ⟨h_step_14848, h_step_49592⟩ := hw
  have h_step_24028 : h_step_14848 ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf⟩ := h_step_42791
    exact hf (by rw [h_step_49592]; simp)
  set w₁ : 𝒞.Φ → L'' := fun f => aeval (𝒞.aux_sym_1161 (y ∘ aux_sym_7857) y'') (𝒞.W f) with hw₁
  have h_step_37024 : numberFieldFinrankDef_41 L w₁ = numberFieldFinrankDef_41 L w := by
    refine hR L L'' L' 𝒞.Φ (Frame g M) i'' i aux_sym_3847 w₁ w (κ * h_step_14848) hi'' (mul_ne_zero hκ h_step_24028) ?_
    intro f
    rw [hw₁, hW f, h_step_49592]
    simp [mul_assoc]
  set d := finrank ℚ L with hd
  have h_step_21006 : (0 : ℝ) < d := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  have h_step_7012 : finrank ℚ L'' = d * finrank L L'' := (Module.finrank_mul_finrank ℚ L L'').symm
  have h_step_13311 : finrank ℚ L'' ≤ F (s g M) * d := by
    rw [h_step_7012, mul_comm (F (s g M))]
    exact Nat.mul_le_mul_left _ aux_sym_8921
  have aux_sym_9449 : y ∘ aux_sym_7857 ≠ 0 := by
    intro h
    apply hy0
    funext a
    have := congrFun h (aux_sym_7857.symm a)
    simpa using this
  obtain ⟨h1, h2, h3, h4, h5⟩ := aux_le_lem_5870 (s g M) g (g * auxDef_4242 g - 2) (b g M)
    (p₀ g M (F (s g M) * d))
  have hB := hS 𝒞 g (g * auxDef_4242 g - 2) (b g M) (auxDef_6303 s b p₀ F g M d) (p₀ g M)
    (hsize.mono' h1) hg0 h2 h3 h4 h_step_6888 (F (s g M) * d) n h5 L L'' h_step_13311 (y ∘ aux_sym_7857) y'' hrel hΔ aux_sym_9449
  rw [logHeight_comp_equiv] at hB
  beta_reduce at hB
  rw [← hd, ← hw₁] at hB
  set K : ℝ := (aux_sym_8737 (auxDef_6303 s b p₀ F g M d) (F (s g M) * d) n : ℝ) with hK
  have h_step_50696 : numberFieldFinrankDef_41 L w₁ = logHeight w₁ / finrank L L'' := rfl
  have key : (g : ℝ) * numberFieldFinrankDef_41 L w₁ =
      d * ((g : ℝ) * logHeight w₁ / finrank ℚ L'') := by
    have h_step_54757 : (0 : ℝ) < finrank L L'' := by exact_mod_cast Module.finrank_pos
    rw [h_step_50696, h_step_7012]
    push_cast
    field_simp
  rw [← h_step_37024, key]
  change _ ≤ _ + ((d * aux_sym_8737 (auxDef_6303 s b p₀ F g M d) (F (s g M) * d) n : ℕ) : ℝ)
  push_cast
  rw [← hK]
  have hB' := mul_le_mul_of_nonneg_left hB h_step_21006.le
  have aux_sym_4200 : (d : ℝ) * ((((g * auxDef_4242 g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y / d +
      ((g : ℝ) * (Real.log |(discr L : ℝ)| / d) + K)) =
      (((g * auxDef_4242 g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y +
        g * Real.log |(discr L : ℝ)| + d * K := by
    field_simp
    ring
  rw [aux_sym_4200, aux_eq_lem_2204 g hg] at hB'
  linarith

end aux_sym_5167.aux_sym_6953
