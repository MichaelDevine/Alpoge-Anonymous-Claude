module
public import Proofs.MvPolynomial.MvpolyIdealPrime4

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial NumberField Height Module

private lemma Cone.AuxNs597.aux_lem_19993 {𝒞 : Cone} {s N : ℕ} (h : 𝒞.AuxNs597 s)
    (hsN : s ≤ N) : 𝒞.AuxNs597 N := by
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

private lemma Cone.AuxNs597.aux_le_lem_2850 {𝒞 : Cone} {s : ℕ} (h : 𝒞.AuxNs597 s) : 𝒞.k₁ ≤ s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hk, -, -, -⟩ := h
  exact hk

private lemma aux_eq_lem_12329 (g : ℕ) (hg : 2 ≤ g) :
    ((g * auxDef_4242 g - 2 : ℕ) : ℝ) = (g : ℝ) * auxDef_4242 g - 2 := by
  have h2 : 2 ≤ g * auxDef_4242 g := by
    have : 1 ≤ auxDef_4242 g := by unfold auxDef_4242; omega
    nlinarith
  push_cast [h2]
  ring

private lemma aux_le_lem_5517 (G g k : ℕ) (hk : k ≤ G) :
    G ≤ G + g + g * G + 1 ∧ g ≤ G + g + g * G + 1 ∧ g * k - 2 ≤ G + g + g * G + 1 := by
  have : g * k ≤ g * G := Nat.mul_le_mul_left g hk
  refine ⟨by omega, by omega, by omega⟩

theorem aux_lem_13328 : auxDef_6255 := by
  intro G M₀ F C hθ hS hA hR g hg
  obtain ⟨hpos, h_step_42518⟩ := hθ g hg
  refine ⟨hpos, fun M hM hdvd n => ?_⟩
  obtain ⟨𝒞, b, hbG, h_step_6216, hsize, h_step_6888⟩ := h_step_42518 M hM hdvd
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
    hA 𝒞 g M (G (g + M)) h_step_6216 hsize τ hτ h_step_42791 L (i.comp (algebraMap L L')) y hy'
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
  have h_step_13311 : finrank ℚ L'' ≤ F (G (g + M)) * d := by
    rw [h_step_7012, mul_comm (F (G (g + M)))]
    exact Nat.mul_le_mul_left _ aux_sym_8921
  have aux_sym_9449 : y ∘ aux_sym_7857 ≠ 0 := by
    intro h
    apply hy0
    funext a
    have := congrFun h (aux_sym_7857.symm a)
    simpa using this
  have hk : auxDef_4242 g ≤ G (g + M) := h_step_6216.1 ▸ hsize.aux_le_lem_2850
  obtain ⟨h1, h2, h3⟩ := aux_le_lem_5517 (G (g + M)) g (auxDef_4242 g) hk
  have hB := hS 𝒞 g (g * auxDef_4242 g - 2) b (G (g + M) + g + g * G (g + M) + 1)
    (fun _ => G (g + M)) (hsize.aux_lem_19993 h1) hg0 h2 h3 (hbG.trans h1) h_step_6888
    (F (G (g + M)) * d) n h1 L L'' h_step_13311 (y ∘ aux_sym_7857) y'' hrel hΔ aux_sym_9449
  rw [logHeight_comp_equiv] at hB
  beta_reduce at hB
  rw [← hd, ← hw₁] at hB
  set K : ℝ := (C (G (g + M) + g + g * G (g + M) + 1) (F (G (g + M)) * d) n : ℝ) with hK
  have h_step_50696 : numberFieldFinrankDef_41 L w₁ = logHeight w₁ / finrank L L'' := rfl
  have key : (g : ℝ) * numberFieldFinrankDef_41 L w₁ =
      d * ((g : ℝ) * logHeight w₁ / finrank ℚ L'') := by
    have h_step_54757 : (0 : ℝ) < finrank L L'' := by exact_mod_cast Module.finrank_pos
    rw [h_step_50696, h_step_7012]
    push_cast
    field_simp
  rw [← h_step_37024, key]
  change _ ≤ _ + ((d * C (G (g + M) + g + g * G (g + M) + 1) (F (G (g + M)) * d) n : ℕ) : ℝ)
  push_cast
  rw [← hK]
  have hB' := mul_le_mul_of_nonneg_left hB h_step_21006.le
  have aux_sym_4200 : (d : ℝ) * ((((g * auxDef_4242 g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y / d +
      ((g : ℝ) * (Real.log |(discr L : ℝ)| / d) + K)) =
      (((g * auxDef_4242 g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y +
        g * Real.log |(discr L : ℝ)| + d * K := by
    field_simp
    ring
  rw [aux_sym_4200, aux_eq_lem_12329 g hg] at hB'
  linarith

end aux_sym_5167.aux_sym_6953
