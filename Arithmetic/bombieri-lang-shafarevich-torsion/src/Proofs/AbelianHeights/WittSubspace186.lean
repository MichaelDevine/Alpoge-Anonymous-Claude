module
public import Proofs.AbelianHeights.DataWittPoly

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial NumberField Height Module SharpForm CoreArithmeticNs3828

private lemma witt_subspace_prop_lem_186 {𝒞 : Cone} {L L' : Type} [Field L] [Field L']
    [Algebra L L'] {D : CoreArithmeticNs3828 𝒞 L L'} {C C' : ℝ}
    {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hC : C ≤ C') (hD : D.IsExpNormExistsPred14 C t y) :
    D.IsExpNormExistsPred14 C' t y := by
  have h₁ : Real.exp C ≤ Real.exp C' := Real.exp_le_exp.mpr hC
  have h₂ : Real.exp (-C') ≤ Real.exp (-C) := Real.exp_le_exp.mpr (neg_le_neg hC)
  obtain ⟨b₁, b₂, b₃, b₄, h_le_hyp_11920, b₆, h_le_hyp_15390⟩ := hD
  refine ⟨fun φ => (b₁ φ).trans h₁, fun φ ψ h => h₂.trans (b₂ φ ψ h), fun φ => (b₃ φ).trans h₁,
    fun φ ψ h => h₂.trans (b₄ φ ψ h), fun φ => ?_, fun φ => ?_, fun φ f => (h_le_hyp_15390 φ f).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, core_arithmetic_eq_lem_7230⟩ := h_le_hyp_11920 φ
    exact ⟨⟨i, h₂.trans hi⟩, fun v => (core_arithmetic_eq_lem_7230 v).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, core_arithmetic_eq_lem_7230⟩ := b₆ φ
    exact ⟨⟨i, h₂.trans hi⟩, fun f => (core_arithmetic_eq_lem_7230 f).trans h₁⟩

private lemma abelian_heights_le_lem_910 {x c c' j : ℝ} (hj : 0 ≤ j) (hc : c ≤ c') (h : x ≤ c * j) :
    x ≤ c' * j :=
  h.trans (mul_le_mul_of_nonneg_right hc hj)

private lemma log_le_lem_400 {n : ℤ} (hn : 0 < n) : Arithmetic2.artinGaloisDef n = Real.log n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold Arithmetic2.artinGaloisDef
  rw [abs_of_pos (by linarith), max_eq_right hn₁]

private lemma log_le_of_exp_abs_lem_2 {x n : ℤ} {c : ℝ} (hn : 0 < n) (hx : |(x : ℝ)| ≤ n * Real.exp c) :
    Arithmetic2.artinGaloisDef x ≤ Real.log n + max c 0 := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : Real.exp c ≤ Real.exp (max c 0) := Real.exp_le_exp.mpr (le_max_left _ _)
  have he₁ : 1 ≤ Real.exp (max c 0) := Real.one_le_exp (le_max_right _ _)
  unfold Arithmetic2.artinGaloisDef
  rw [← Real.log_exp (max c 0), ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  apply max_le
  · nlinarith
  · exact hx.trans (mul_le_mul_of_nonneg_left he (by linarith))

private lemma witt_subspace_lt_of_prime_lem_2 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    0 < padicValProdDef S A :=
  Finset.prod_pos fun q hq => pow_pos (hS q hq).pos _

private lemma abelian_heights_eq_lem_2012 {𝒞 : Cone} {d₀ d' : ℕ} {X : ℚ} {S : Finset ℕ}
    {ζ : SharpForm 𝒞 d₀ d' → ℤ} (h : IsCoprimeLePred2 d₀ d' X S ζ) : ζ (norm_iff_lem 0) = X.num := by
  obtain ⟨h₁, hc, hX, -⟩ := h
  rw [← hX]
  exact (Rat.num_div_eq_of_coprime h₁ (Int.isCoprime_iff_gcd_eq_one.mp hc)).symm

private def absDef_118 {𝒞 : Cone} {d₀ d' : ℕ} (h_step_hyp_52278 h_step_hyp_46276 h_step_hyp_56776 : SharpForm 𝒞 d₀ d' → ℤ)
    (h_step_hyp_56660 : Fin 6 → ℤ) : SharpForm 𝒞 d₀ d' → ℤ
  | Sum.inl (true, l) => h_step_hyp_52278 (Sum.inl (true, l))
  | Sum.inl (false, l) => h_step_hyp_46276 (Sum.inl (false, l))
  | Sum.inr (Sum.inl l) => h_step_hyp_56776 (Sum.inr (Sum.inl l))
  | Sum.inr (Sum.inr i) => h_step_hyp_56660 i

theorem abelian_heights_eq_lem_102 : IsAbelianHeightsEqPred458 := by
  intro h_le_hyp_1434 h_step_hyp_50488 h_le_hyp_1160 h_step_hyp_36616 h_step_hyp_12364 h_step_hyp_50318 h_step_hyp_23234 h_card_le_hyp_284 h_step_hyp_62780 val_fld_656 h_step_hyp_34446 𝒞 g e d ε hg hε
  refine ⟨⌈2 / ε⌉₊ + 1, fun a ha d₀ d' a' a₀ α => ?_⟩
  obtain ⟨CoreArithmeticNs812, h_card_hyp_78⟩ := h_le_hyp_1434 𝒞
  obtain ⟨C₁, hC₁⟩ := h_step_hyp_50488 𝒞 g d (max (max (𝒞.k₁ : ℝ) CoreArithmeticNs812) 0) a₀ α
  obtain ⟨C₂, hC₂⟩ := h_le_hyp_1160 𝒞 g d (max (max (𝒞.k₁ : ℝ) CoreArithmeticNs812) 0) C₁ a₀ α
  obtain ⟨C₃, h_lt_hyp_1176⟩ := h_step_hyp_36616 𝒞 g d (max (max (𝒞.k₁ : ℝ) CoreArithmeticNs812) 0) (max C₁ C₂) a₀ α
  obtain ⟨c₀, C₄, -, h_le_hyp_8496⟩ := h_step_hyp_12364 𝒞 g d (max (max (𝒞.k₁ : ℝ) CoreArithmeticNs812) 0) (max (max C₁ C₂) C₃) a₀ α
  obtain ⟨C₅, h_le_hyp_6276⟩ := h_step_hyp_50318 𝒞 g d (max (max (𝒞.k₁ : ℝ) CoreArithmeticNs812) 0) C₄ c₀ a₀ α
  obtain ⟨C₆, h_le_hyp_10510⟩ := h_step_hyp_23234 𝒞 g d (max (max (𝒞.k₁ : ℝ) CoreArithmeticNs812) 0) (max C₁ C₄) a₀ α
  obtain ⟨C₇, h_le_hyp_13794⟩ :=
    h_step_hyp_62780 𝒞 g e d (max (max (𝒞.k₁ : ℝ) CoreArithmeticNs812) 0) (max (max C₁ C₄) (max C₂ C₅)) a₀ α
  obtain ⟨C₈, h_step_hyp_9992⟩ := val_fld_656 𝒞 g e d (max (max (𝒞.k₁ : ℝ) CoreArithmeticNs812) 0) C₁ c₀ a₀ α
  have hsum : (0 : ℝ) ≤ a + a' + 1 := by positivity
  obtain ⟨C, hC₀, h_step_hyp_50374, h_step_hyp_58590, h_step_hyp_4146, h_step_hyp_21494, h_step_hyp_41112⟩ : ∃ C : ℝ, 0 ≤ C ∧ 2 * |C₂| ≤ C ∧ C₅ ≤ C ∧
      C₆ ≤ C ∧ 2 * |C₇| * (a + a' + 1) + 1 ≤ C ∧ |C₈| * (a + a' + 1) ≤ C := by
    have h₇ : 0 ≤ 2 * |C₇| * (a + a' + 1) + 1 := by positivity
    have h₈ : 0 ≤ |C₈| * (a + a' + 1) := by positivity
    refine ⟨2 * |C₂| + |C₅| + |C₆| + (2 * |C₇| * (a + a' + 1) + 1) + |C₈| * (a + a' + 1),
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith [abs_nonneg C₂, abs_nonneg C₅, abs_nonneg C₆, le_abs_self C₅, le_abs_self C₆]
  refine ⟨C, ?_⟩
  intro L L' _ _ _ _ _ hL hL' hd t y hadj hrel hΔ ht h_step_hyp_43232
  subst hL hL'
  set K : ℝ := max (max (𝒞.k₁ : ℝ) CoreArithmeticNs812) 0 with hK
  have hN : logHeightFinrankDef_4 t = logHeight t / (finrank ℚ L : ℝ) := rfl
  rw [← hN] at h_step_hyp_43232
  have matrix_eq_zero_lem_168 : 0 ≤ logHeightFinrankDef_4 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hJ₁ : 0 ≤ logHeightFinrankDef_4 t + 1 := by linarith
  have hg₀ : (0 : ℝ) < g := by exact_mod_cast hg
  have hδ : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
    have h₁ : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    have h₂ : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
    rw [← h₂]
    exact_mod_cast h₁
  have h_le_hyp_12090 : 0 ≤ ((e : ℝ) + ε) * logHeightFinrankDef_4 t := mul_nonneg (by positivity) matrix_eq_zero_lem_168
  have h_le_hyp_2484 : 0 ≤ (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) := mul_nonneg hg₀.le hδ
  have hW : ∃ f, aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h₀ : (fun f => aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f)) = 0 := funext hcon
    rw [h₀, logHeight_zero, zero_div, mul_zero] at h_step_hyp_43232
    linarith
  have h_log_abs_hyp_18 : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ K * (logHeightFinrankDef_4 t + 1) := by
    have h_step_hyp_44912 := h_card_hyp_78 L L' t y hrel
    rw [mul_div_assoc, ← hN] at h_step_hyp_44912
    have h₁ := mul_le_mul_of_nonneg_left h_step_hyp_44912 hg₀.le
    have h₂ : (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) <
        g * (𝒞.k₁ * logHeightFinrankDef_4 t + CoreArithmeticNs812) := by linarith
    have h₃ := lt_of_mul_lt_mul_left h₂ hg₀.le
    have hk : (𝒞.k₁ : ℝ) ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
    have hch : CoreArithmeticNs812 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith [mul_le_mul_of_nonneg_right hk matrix_eq_zero_lem_168]
  have h_step_hyp_58940 : 𝒞.IsAbelianHeightsPropPred26 d K a₀ α t y := ⟨hd, hadj, hrel, hΔ, ht, hW, h_log_abs_hyp_18⟩
  obtain ⟨D, h_step_hyp_43102, h_step_hyp_52604, h_le_hyp_11480, h_le_hyp_440, h_le_hyp_740, h_step_hyp_13614, h_step_hyp_6422⟩ := hC₁ L L' t y h_step_hyp_58940
  obtain ⟨h_step_hyp_52278, h_norm_lt_hyp_52, h_step_hyp_40092, h_step_hyp_3540⟩ := hC₂ L L' t y D h_step_hyp_58940 h_step_hyp_43102 h_step_hyp_52604 h_le_hyp_11480 h_le_hyp_440 h_le_hyp_740 h_step_hyp_13614 h_step_hyp_6422
  have hn : 0 < h_step_hyp_52278 (den true) := h_norm_lt_hyp_52.1
  have m₁₂ : C₁ ≤ max C₁ C₂ := le_max_left _ _
  obtain ⟨S, hSp, h_mem_hyp_4102, h_mem_hyp_4196⟩ := h_lt_hyp_1176 L L' t y D (h_step_hyp_52278 (den true)) h_step_hyp_58940 h_step_hyp_43102
    (witt_subspace_prop_lem_186 m₁₂ h_step_hyp_52604) (abelian_heights_le_lem_910 hJ₁ m₁₂ h_le_hyp_11480)
    (abelian_heights_le_lem_910 hJ₁ m₁₂ h_le_hyp_440) (fun v => abelian_heights_le_lem_910 hJ₁ m₁₂ (h_le_hyp_740 v))
    (abelian_heights_le_lem_910 hJ₁ m₁₂ h_step_hyp_13614) hn (abelian_heights_le_lem_910 hJ₁ (le_max_right _ _) h_step_hyp_40092)
  have h_le_hyp_11394 : C₁ ≤ max (max C₁ C₂) C₃ := le_trans m₁₂ (le_max_left _ _)
  obtain ⟨IsMvpolyPolyExistsPred176, h_eq_hyp_9568, h_step_hyp_24134, hS₁, hS₂, h_mvpoly_poly_eq_hyp_42, h_prime_abs_exists_hyp, h_step_hyp_28038, h_step_hyp_45568⟩ := h_le_hyp_8496 L L' t y D (h_step_hyp_52278 (den true)) S h_step_hyp_58940
    h_step_hyp_43102 (witt_subspace_prop_lem_186 h_le_hyp_11394 h_step_hyp_52604) (fun v => abelian_heights_le_lem_910 hJ₁ h_le_hyp_11394 (h_le_hyp_740 v)) hSp h_mem_hyp_4102
    (abelian_heights_le_lem_910 hJ₁ (le_max_right _ _) h_mem_hyp_4196)
  obtain ⟨h_step_hyp_46276, h_step_hyp_45898, h_step_hyp_15560, h_step_hyp_47038, h_step_hyp_36346⟩ := h_le_hyp_6276 L L' t y IsMvpolyPolyExistsPred176 S hSp h_step_hyp_58940 h_eq_hyp_9568 h_step_hyp_24134 hS₁ hS₂ h_prime_abs_exists_hyp h_step_hyp_28038 h_step_hyp_45568
  have hnS : 0 < h_step_hyp_46276 (den false) := h_step_hyp_45898.1
  obtain ⟨h_step_hyp_56776, h_step_hyp_9010, h_step_hyp_3620⟩ := h_le_hyp_10510 L L' t y D IsMvpolyPolyExistsPred176 h_step_hyp_58940 h_step_hyp_43102 h_eq_hyp_9568
    (abelian_heights_le_lem_910 hJ₁ (le_max_left _ _) h_le_hyp_11480) (abelian_heights_le_lem_910 hJ₁ (le_max_right _ _) hS₁)
    (abelian_heights_le_lem_910 hJ₁ (le_max_left _ _) h_le_hyp_440) (abelian_heights_le_lem_910 hJ₁ (le_max_right _ _) h_mvpoly_poly_eq_hyp_42)
  have m₁ : C₁ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_left _ _) (le_max_left _ _)
  have m₄ : C₄ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_right _ _) (le_max_left _ _)
  have m₂ : C₂ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_eq_hyp_8108 : C₅ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨h_step_hyp_40824, h_step_hyp_25070⟩ := h_le_hyp_13794 a a' L L' t y D IsMvpolyPolyExistsPred176 (h_step_hyp_52278 (den true)) (h_step_hyp_46276 (den false)) h_step_hyp_58940 h_step_hyp_43102 h_eq_hyp_9568
    (abelian_heights_le_lem_910 hJ₁ m₁ h_le_hyp_440) (abelian_heights_le_lem_910 hJ₁ m₄ hS₂)
    (abelian_heights_le_lem_910 hJ₁ m₁ h_step_hyp_13614) (abelian_heights_le_lem_910 hJ₁ m₄ h_step_hyp_28038)
    (abelian_heights_le_lem_910 hJ₁ m₄ h_mvpoly_poly_eq_hyp_42) hn hnS (abelian_heights_le_lem_910 hJ₁ m₂ h_step_hyp_40092)
    (abelian_heights_le_lem_910 hJ₁ h_eq_hyp_8108 h_step_hyp_47038)
  obtain ⟨h_step_hyp_56660, h_step_hyp_40630⟩ := h_card_le_hyp_284 𝒞 (finrank ℚ L) (finrank ℚ L')
    (abelianHeightsDef_436 D IsMvpolyPolyExistsPred176 (h_step_hyp_52278 (den true)) (h_step_hyp_46276 (den false)) g e a a') S h_step_hyp_40824 hSp
  let ζ : SharpForm 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ := absDef_118 h_step_hyp_52278 h_step_hyp_46276 h_step_hyp_56776 h_step_hyp_56660
  obtain ⟨h_step_hyp_56208, h_step_hyp_40486⟩ := h_step_hyp_40630 ζ fun _ => rfl
  have h_step_hyp_47382 : D.ArtinGaloisNs138 _ _ true t y ζ := h_norm_lt_hyp_52
  have h_step_hyp_31228 : IsMvpolyPolyExistsPred176.ArtinGaloisNs138 _ _ false t y ζ := h_step_hyp_45898
  have h_step_hyp_38106 : IsAbelianHeightsLtPred6 _ _ D IsMvpolyPolyExistsPred176 ζ := h_step_hyp_9010
  have h_step_hyp_35658 : IsCoprimeLePred2 _ _ (abelianHeightsDef_436 D IsMvpolyPolyExistsPred176 (ζ (den true)) (ζ (den false)) g e a a') S ζ :=
    h_step_hyp_56208
  obtain ⟨h_step_hyp_20072, hunit⟩ := h_step_hyp_34446 𝒞 g e d a a' K a₀ α L L' t y D IsMvpolyPolyExistsPred176 S ζ h_step_hyp_58940 h_step_hyp_43102 h_eq_hyp_9568 h_step_hyp_47382 h_step_hyp_31228 h_step_hyp_38106 h_step_hyp_35658
  have hu : ζ (norm_iff_lem 2) = (padicValProdDef S (abelianHeightsDef_436 D IsMvpolyPolyExistsPred176 (h_step_hyp_52278 (den true)) (h_step_hyp_46276 (den false))
      g e a a').num : ℤ) := by
    rw [h_step_hyp_56208.2.2.2.1, abelian_heights_eq_lem_2012 h_step_hyp_56208]
  have ha₁ : 2 ≤ (a : ℝ) * ε := by
    have h₁ : 2 / ε ≤ (a : ℝ) := by
      have := Nat.le_ceil (2 / ε)
      have h₂ : ((⌈2 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ a := by exact_mod_cast ha
      push_cast at h₂
      linarith
    exact (div_le_iff₀ hε).mp h₁
  have ha₀ : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at ha₁; linarith
    · exact h
  have h_eq_hyp_1620 := h_step_hyp_9992 a a' ha₀ L L' t y D IsMvpolyPolyExistsPred176 (h_step_hyp_52278 (den true)) (h_step_hyp_46276 (den false)) S h_step_hyp_58940 h_step_hyp_43102 h_step_hyp_52604 hSp h_mem_hyp_4102
    hn h_eq_hyp_9568 h_step_hyp_24134 hnS h_step_hyp_15560
  have h_step_hyp_5078 : Arithmetic2.artinGaloisDef (h_step_hyp_52278 (den true)) = Real.log (h_step_hyp_52278 (den true)) := log_le_lem_400 hn
  have hd₁ : (1 : ℝ) ≤ finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have ha₂ : (1 : ℝ) ≤ a := by exact_mod_cast ha₀
  have h_abs_le_hyp_212 : max C₂ 0 ≤ |C₂| := max_le (le_abs_self _) (abs_nonneg _)
  refine ⟨ζ, h_step_hyp_20072, hunit, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact_mod_cast witt_subspace_lt_of_prime_lem_2 hSp _
  · intro l
    change Arithmetic2.artinGaloisDef (ζ l) ≤ C * (logHeightFinrankDef_4 t + 1)
    rcases l with ⟨c, l⟩ | l | i
    · cases c
      · exact abelian_heights_le_lem_910 hJ₁ h_step_hyp_58590 (h_step_hyp_36346 _ rfl)
      · have h₁ := log_le_of_exp_abs_lem_2 hn (h_step_hyp_3540 (Sum.inl (true, l)) rfl)
        have h₂ := mul_le_mul_of_nonneg_right (le_abs_self C₂) hJ₁
        have h₃ := mul_le_mul_of_nonneg_right h_step_hyp_50374 hJ₁
        change Arithmetic2.artinGaloisDef (h_step_hyp_52278 _) ≤ C * (logHeightFinrankDef_4 t + 1)
        linarith [mul_nonneg (abs_nonneg C₂) matrix_eq_zero_lem_168]
    · exact abelian_heights_le_lem_910 hJ₁ h_step_hyp_4146 (h_step_hyp_3620 l)
    · have h₁ := h_step_hyp_40486 i
      have h₂ := mul_le_mul_of_nonneg_right (le_abs_self C₇)
        (mul_nonneg hsum hJ₁)
      have h₃ := mul_le_mul_of_nonneg_right h_step_hyp_21494 hJ₁
      change Arithmetic2.artinGaloisDef (h_step_hyp_56660 i) ≤ C * (logHeightFinrankDef_4 t + 1)
      linarith
  · intro l hl
    rcases l with ⟨c, l⟩ | l
    · cases c
      · exact absurd hl (by simp [absDef_4])
      · have h₁ := log_le_of_exp_abs_lem_2 hn (h_step_hyp_3540 (Sum.inl (true, l)) rfl)
        change Arithmetic2.artinGaloisDef (h_step_hyp_52278 _) ≤ Arithmetic2.artinGaloisDef (h_step_hyp_52278 (den true)) + C
        rw [h_step_hyp_5078]
        linarith [abs_nonneg C₂]
    · exact absurd hl (by simp [absDef_4])
  · change (a' : ℝ) * Arithmetic2.artinGaloisDef (h_step_hyp_52278 (den true)) + ε * a * (logHeight t / finrank ℚ L) / 2 ≤
      Real.log ((ζ (norm_iff_lem 2) : ℤ) : ℝ)
    rw [hu, h_step_hyp_5078, ← hN, Int.cast_natCast]
    set Q := (g : ℝ) * (logHeight (fun f => aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f)) / finrank ℚ L') -
      e * logHeightFinrankDef_4 t - g * (Real.log |(discr L : ℝ)| / finrank ℚ L) with hQ
    have hQ₁ : ε * logHeightFinrankDef_4 t + C < Q := by rw [hQ]; linarith
    have matrix_det_le_of_cont_lem : (1 : ℝ) ≤ a * finrank ℚ L' := one_le_mul_of_one_le_of_one_le ha₂ hd₁
    have h₁ := mul_le_mul_of_nonneg_left hQ₁.le (by positivity : (0 : ℝ) ≤ a * finrank ℚ L')
    have h₂ : (a : ℝ) * ε / 2 ≤ finrank ℚ L' * ((a : ℝ) * ε - 1) := by
      have h := mul_le_mul_of_nonneg_right hd₁ (by linarith : (0 : ℝ) ≤ a * ε - 1)
      linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ matrix_eq_zero_lem_168
    have h₄ := mul_le_mul_of_nonneg_right matrix_det_le_of_cont_lem hC₀
    have h₅ := mul_le_mul_of_nonneg_right (le_abs_self C₈) hsum
    linarith

end Arithmetic2.AbelianHeights
