module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly37

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial NumberField Height Module AuxNs1303 aux_sym_10522

private lemma aux_lem_6268 {𝒞 : Cone} {L L' : Type} [Field L] [Field L']
    [Algebra L L'] {D : aux_sym_10522 𝒞 L L'} {C C' : ℝ}
    {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hC : C ≤ C') (hD : D.ringHomComplexNormDef_10 C t y) :
    D.ringHomComplexNormDef_10 C' t y := by
  have h₁ : Real.exp C ≤ Real.exp C' := Real.exp_le_exp.mpr hC
  have h₂ : Real.exp (-C') ≤ Real.exp (-C) := Real.exp_le_exp.mpr (neg_le_neg hC)
  obtain ⟨b₁, b₂, b₃, b₄, h_step_42786, b₆, h_step_55852⟩ := hD
  refine ⟨fun φ => (b₁ φ).trans h₁, fun φ ψ h => h₂.trans (b₂ φ ψ h), fun φ => (b₃ φ).trans h₁,
    fun φ ψ h => h₂.trans (b₄ φ ψ h), fun φ => ?_, fun φ => ?_, fun φ f => (h_step_55852 φ f).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, aux_sym_3246⟩ := h_step_42786 φ
    exact ⟨⟨i, h₂.trans hi⟩, fun v => (aux_sym_3246 v).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, aux_sym_3246⟩ := b₆ φ
    exact ⟨⟨i, h₂.trans hi⟩, fun f => (aux_sym_3246 f).trans h₁⟩

private lemma aux_le_lem_8240 {x c c' j : ℝ} (hj : 0 ≤ j) (hc : c ≤ c') (h : x ≤ c * j) :
    x ≤ c' * j :=
  h.trans (mul_le_mul_of_nonneg_right hc hj)

private lemma log_eq_lem_30 {n : ℤ} (hn : 0 < n) : aux_sym_5167.aux_sym_17 n = Real.log n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold aux_sym_5167.aux_sym_17
  rw [abs_of_pos (by linarith), max_eq_right hn₁]

private lemma log_le_of_exp_lem_14 {x n : ℤ} {c : ℝ} (hn : 0 < n) (hx : |(x : ℝ)| ≤ n * Real.exp c) :
    aux_sym_5167.aux_sym_17 x ≤ Real.log n + max c 0 := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : Real.exp c ≤ Real.exp (max c 0) := Real.exp_le_exp.mpr (le_max_left _ _)
  have he₁ : 1 ≤ Real.exp (max c 0) := Real.one_le_exp (le_max_right _ _)
  unfold aux_sym_5167.aux_sym_17
  rw [← Real.log_exp (max c 0), ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  apply max_le
  · nlinarith
  · exact hx.trans (mul_le_mul_of_nonneg_left he (by linarith))

private lemma lt_of_prime_finset_lem {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    0 < finsetProdDef_21 S A :=
  Finset.prod_pos fun q hq => pow_pos (hS q hq).pos _

private lemma eq_of_finset_lem_259 {𝒞 : Cone} {d₀ d' : ℕ} {X : ℚ} {S : Finset ℕ}
    {ζ : AuxNs1303 𝒞 d₀ d' → ℤ} (h : finsetDef_112 d₀ d' X S ζ) : ζ (aux_sym_195 0) = X.num := by
  obtain ⟨h₁, hc, hX, -⟩ := h
  rw [← hX]
  exact (Rat.num_div_eq_of_coprime h₁ (Int.isCoprime_iff_gcd_eq_one.mp hc)).symm

private def auxDef_2699 {𝒞 : Cone} {d₀ d' : ℕ} (h_step_46274 h_step_40858 h_step_50263 : AuxNs1303 𝒞 d₀ d' → ℤ)
    (h_step_50171 : Fin 6 → ℤ) : AuxNs1303 𝒞 d₀ d' → ℤ
  | Sum.inl (true, l) => h_step_46274 (Sum.inl (true, l))
  | Sum.inl (false, l) => h_step_40858 (Sum.inl (false, l))
  | Sum.inr (Sum.inl l) => h_step_50263 (Sum.inr (Sum.inl l))
  | Sum.inr (Sum.inr i) => h_step_50171 i

theorem aux_lem_1306 : auxDef_5381 := by
  intro h_step_5293 h_step_44682 h_step_4202 h_step_32314 h_step_10899 h_step_44540 h_step_20556 h_step_34356 h_step_55575 aux_sym_1388 h_step_30363 𝒞 g e d ε hg hε
  refine ⟨⌈2 / ε⌉₊ + 1, fun a ha d₀ d' a' a₀ α => ?_⟩
  obtain ⟨AuxStruct76, h_step_24630⟩ := h_step_5293 𝒞
  obtain ⟨C₁, hC₁⟩ := h_step_44682 𝒞 g d (max (max (𝒞.k₁ : ℝ) AuxStruct76) 0) a₀ α
  obtain ⟨C₂, hC₂⟩ := h_step_4202 𝒞 g d (max (max (𝒞.k₁ : ℝ) AuxStruct76) 0) C₁ a₀ α
  obtain ⟨C₃, h_step_28926⟩ := h_step_32314 𝒞 g d (max (max (𝒞.k₁ : ℝ) AuxStruct76) 0) (max C₁ C₂) a₀ α
  obtain ⟨c₀, C₄, -, h_step_30400⟩ := h_step_10899 𝒞 g d (max (max (𝒞.k₁ : ℝ) AuxStruct76) 0) (max (max C₁ C₂) C₃) a₀ α
  obtain ⟨C₅, h_step_22597⟩ := h_step_44540 𝒞 g d (max (max (𝒞.k₁ : ℝ) AuxStruct76) 0) C₄ c₀ a₀ α
  obtain ⟨C₆, h_step_37439⟩ := h_step_20556 𝒞 g d (max (max (𝒞.k₁ : ℝ) AuxStruct76) 0) (max C₁ C₄) a₀ α
  obtain ⟨C₇, h_step_49988⟩ :=
    h_step_55575 𝒞 g e d (max (max (𝒞.k₁ : ℝ) AuxStruct76) 0) (max (max C₁ C₄) (max C₂ C₅)) a₀ α
  obtain ⟨C₈, h_step_8787⟩ := aux_sym_1388 𝒞 g e d (max (max (𝒞.k₁ : ℝ) AuxStruct76) 0) C₁ c₀ a₀ α
  have hsum : (0 : ℝ) ≤ a + a' + 1 := by positivity
  obtain ⟨C, hC₀, h_step_44590, h_step_51862, h_step_3649, h_step_19010, h_step_36300⟩ : ∃ C : ℝ, 0 ≤ C ∧ 2 * |C₂| ≤ C ∧ C₅ ≤ C ∧
      C₆ ≤ C ∧ 2 * |C₇| * (a + a' + 1) + 1 ≤ C ∧ |C₈| * (a + a' + 1) ≤ C := by
    have h₇ : 0 ≤ 2 * |C₇| * (a + a' + 1) + 1 := by positivity
    have h₈ : 0 ≤ |C₈| * (a + a' + 1) := by positivity
    refine ⟨2 * |C₂| + |C₅| + |C₆| + (2 * |C₇| * (a + a' + 1) + 1) + |C₈| * (a + a' + 1),
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith [abs_nonneg C₂, abs_nonneg C₅, abs_nonneg C₆, le_abs_self C₅, le_abs_self C₆]
  refine ⟨C, ?_⟩
  intro L L' _ _ _ _ _ hL hL' hd t y hadj hrel hΔ ht h_step_38176
  subst hL hL'
  set K : ℝ := max (max (𝒞.k₁ : ℝ) AuxStruct76) 0 with hK
  have hN : numberFieldFinrankDef_40 t = logHeight t / (finrank ℚ L : ℝ) := rfl
  rw [← hN] at h_step_38176
  have aux_sym_5952 : 0 ≤ numberFieldFinrankDef_40 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hJ₁ : 0 ≤ numberFieldFinrankDef_40 t + 1 := by linarith
  have hg₀ : (0 : ℝ) < g := by exact_mod_cast hg
  have hδ : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
    have h₁ : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    have h₂ : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
    rw [← h₂]
    exact_mod_cast h₁
  have h_step_43513 : 0 ≤ ((e : ℝ) + ε) * numberFieldFinrankDef_40 t := mul_nonneg (by positivity) aux_sym_5952
  have h_step_9098 : 0 ≤ (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) := mul_nonneg hg₀.le hδ
  have hW : ∃ f, aeval (𝒞.aux_sym_1161 t y) (𝒞.W f) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h₀ : (fun f => aeval (𝒞.aux_sym_1161 t y) (𝒞.W f)) = 0 := funext hcon
    rw [h₀, logHeight_zero, zero_div, mul_zero] at h_step_38176
    linarith
  have h_step_44582 : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ K * (numberFieldFinrankDef_40 t + 1) := by
    have h_step_39649 := h_step_24630 L L' t y hrel
    rw [mul_div_assoc, ← hN] at h_step_39649
    have h₁ := mul_le_mul_of_nonneg_left h_step_39649 hg₀.le
    have h₂ : (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) <
        g * (𝒞.k₁ * numberFieldFinrankDef_40 t + AuxStruct76) := by linarith
    have h₃ := lt_of_mul_lt_mul_left h₂ hg₀.le
    have hk : (𝒞.k₁ : ℝ) ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
    have hch : AuxStruct76 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith [mul_le_mul_of_nonneg_right hk aux_sym_5952]
  have h_step_52168 : 𝒞.intermediateFieldNumberFieldFinrankDef_53 d K a₀ α t y := ⟨hd, hadj, hrel, hΔ, ht, hW, h_step_44582⟩
  obtain ⟨D, h_step_38058, h_step_46571, h_step_41229, h_step_1551, h_step_2732, h_step_12007, h_step_5618⟩ := hC₁ L L' t y h_step_52168
  obtain ⟨h_step_46274, h_step_29215, h_step_35378, h_step_3112⟩ := hC₂ L L' t y D h_step_52168 h_step_38058 h_step_46571 h_step_41229 h_step_1551 h_step_2732 h_step_12007 h_step_5618
  have hn : 0 < h_step_46274 (den true) := h_step_29215.1
  have m₁₂ : C₁ ≤ max C₁ C₂ := le_max_left _ _
  obtain ⟨S, hSp, h_step_52683, h_step_54115⟩ := h_step_28926 L L' t y D (h_step_46274 (den true)) h_step_52168 h_step_38058
    (aux_lem_6268 m₁₂ h_step_46571) (aux_le_lem_8240 hJ₁ m₁₂ h_step_41229)
    (aux_le_lem_8240 hJ₁ m₁₂ h_step_1551) (fun v => aux_le_lem_8240 hJ₁ m₁₂ (h_step_2732 v))
    (aux_le_lem_8240 hJ₁ m₁₂ h_step_12007) hn (aux_le_lem_8240 hJ₁ (le_max_right _ _) h_step_35378)
  have h_step_40906 : C₁ ≤ max (max C₁ C₂) C₃ := le_trans m₁₂ (le_max_left _ _)
  obtain ⟨aux_sym_6401, h_step_54617, h_step_21382, hS₁, hS₂, h_step_40384, h_step_28270, h_step_24784, h_step_40224⟩ := h_step_30400 L L' t y D (h_step_46274 (den true)) S h_step_52168
    h_step_38058 (aux_lem_6268 h_step_40906 h_step_46571) (fun v => aux_le_lem_8240 hJ₁ h_step_40906 (h_step_2732 v)) hSp h_step_52683
    (aux_le_lem_8240 hJ₁ (le_max_right _ _) h_step_54115)
  obtain ⟨h_step_40858, h_step_40534, h_step_13739, h_step_41565, h_step_32067⟩ := h_step_22597 L L' t y aux_sym_6401 S hSp h_step_52168 h_step_54617 h_step_21382 hS₁ hS₂ h_step_28270 h_step_24784 h_step_40224
  have hnS : 0 < h_step_40858 (den false) := h_step_40534.1
  obtain ⟨h_step_50263, h_step_7928, h_step_3179⟩ := h_step_37439 L L' t y D aux_sym_6401 h_step_52168 h_step_38058 h_step_54617
    (aux_le_lem_8240 hJ₁ (le_max_left _ _) h_step_41229) (aux_le_lem_8240 hJ₁ (le_max_right _ _) hS₁)
    (aux_le_lem_8240 hJ₁ (le_max_left _ _) h_step_1551) (aux_le_lem_8240 hJ₁ (le_max_right _ _) h_step_40384)
  have m₁ : C₁ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_left _ _) (le_max_left _ _)
  have m₄ : C₄ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_right _ _) (le_max_left _ _)
  have m₂ : C₂ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_step_46514 : C₅ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨h_step_36059, h_step_22194⟩ := h_step_49988 a a' L L' t y D aux_sym_6401 (h_step_46274 (den true)) (h_step_40858 (den false)) h_step_52168 h_step_38058 h_step_54617
    (aux_le_lem_8240 hJ₁ m₁ h_step_1551) (aux_le_lem_8240 hJ₁ m₄ hS₂)
    (aux_le_lem_8240 hJ₁ m₁ h_step_12007) (aux_le_lem_8240 hJ₁ m₄ h_step_24784)
    (aux_le_lem_8240 hJ₁ m₄ h_step_40384) hn hnS (aux_le_lem_8240 hJ₁ m₂ h_step_35378)
    (aux_le_lem_8240 hJ₁ h_step_46514 h_step_41565)
  obtain ⟨h_step_50171, h_step_35904⟩ := h_step_34356 𝒞 (finrank ℚ L) (finrank ℚ L')
    (algHomNormDef D aux_sym_6401 (h_step_46274 (den true)) (h_step_40858 (den false)) g e a a') S h_step_36059 hSp
  let ζ : AuxNs1303 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ := auxDef_2699 h_step_46274 h_step_40858 h_step_50263 h_step_50171
  obtain ⟨h_step_49761, h_step_35751⟩ := h_step_35904 ζ fun _ => rfl
  have h_step_41879 : D.AuxNs566 _ _ true t y ζ := h_step_29215
  have h_step_27553 : aux_sym_6401.AuxNs566 _ _ false t y ζ := h_step_40534
  have h_step_33648 : auxDef_1908 _ _ D aux_sym_6401 ζ := h_step_7928
  have h_step_31462 : finsetDef_112 _ _ (algHomNormDef D aux_sym_6401 (ζ (den true)) (ζ (den false)) g e a a') S ζ :=
    h_step_49761
  obtain ⟨h_step_17762, hunit⟩ := h_step_30363 𝒞 g e d a a' K a₀ α L L' t y D aux_sym_6401 S ζ h_step_52168 h_step_38058 h_step_54617 h_step_41879 h_step_27553 h_step_33648 h_step_31462
  have hu : ζ (aux_sym_195 2) = (finsetProdDef_21 S (algHomNormDef D aux_sym_6401 (h_step_46274 (den true)) (h_step_40858 (den false))
      g e a a').num : ℤ) := by
    rw [h_step_49761.2.2.2.1, eq_of_finset_lem_259 h_step_49761]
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
  have h_step_9445 := h_step_8787 a a' ha₀ L L' t y D aux_sym_6401 (h_step_46274 (den true)) (h_step_40858 (den false)) S h_step_52168 h_step_38058 h_step_46571 hSp h_step_52683
    hn h_step_54617 h_step_21382 hnS h_step_13739
  have h_step_4471 : aux_sym_5167.aux_sym_17 (h_step_46274 (den true)) = Real.log (h_step_46274 (den true)) := log_eq_lem_30 hn
  have hd₁ : (1 : ℝ) ≤ finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have ha₂ : (1 : ℝ) ≤ a := by exact_mod_cast ha₀
  have h_step_44848 : max C₂ 0 ≤ |C₂| := max_le (le_abs_self _) (abs_nonneg _)
  refine ⟨ζ, h_step_17762, hunit, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact_mod_cast lt_of_prime_finset_lem hSp _
  · intro l
    change aux_sym_5167.aux_sym_17 (ζ l) ≤ C * (numberFieldFinrankDef_40 t + 1)
    rcases l with ⟨c, l⟩ | l | i
    · cases c
      · exact aux_le_lem_8240 hJ₁ h_step_51862 (h_step_32067 _ rfl)
      · have h₁ := log_le_of_exp_lem_14 hn (h_step_3112 (Sum.inl (true, l)) rfl)
        have h₂ := mul_le_mul_of_nonneg_right (le_abs_self C₂) hJ₁
        have h₃ := mul_le_mul_of_nonneg_right h_step_44590 hJ₁
        change aux_sym_5167.aux_sym_17 (h_step_46274 _) ≤ C * (numberFieldFinrankDef_40 t + 1)
        linarith [mul_nonneg (abs_nonneg C₂) aux_sym_5952]
    · exact aux_le_lem_8240 hJ₁ h_step_3649 (h_step_3179 l)
    · have h₁ := h_step_35751 i
      have h₂ := mul_le_mul_of_nonneg_right (le_abs_self C₇)
        (mul_nonneg hsum hJ₁)
      have h₃ := mul_le_mul_of_nonneg_right h_step_19010 hJ₁
      change aux_sym_5167.aux_sym_17 (h_step_50171 i) ≤ C * (numberFieldFinrankDef_40 t + 1)
      linarith
  · intro l hl
    rcases l with ⟨c, l⟩ | l
    · cases c
      · exact absurd hl (by simp [aux_sym_107])
      · have h₁ := log_le_of_exp_lem_14 hn (h_step_3112 (Sum.inl (true, l)) rfl)
        change aux_sym_5167.aux_sym_17 (h_step_46274 _) ≤ aux_sym_5167.aux_sym_17 (h_step_46274 (den true)) + C
        rw [h_step_4471]
        linarith [abs_nonneg C₂]
    · exact absurd hl (by simp [aux_sym_107])
  · change (a' : ℝ) * aux_sym_5167.aux_sym_17 (h_step_46274 (den true)) + ε * a * (logHeight t / finrank ℚ L) / 2 ≤
      Real.log ((ζ (aux_sym_195 2) : ℤ) : ℝ)
    rw [hu, h_step_4471, ← hN, Int.cast_natCast]
    set Q := (g : ℝ) * (logHeight (fun f => aeval (𝒞.aux_sym_1161 t y) (𝒞.W f)) / finrank ℚ L') -
      e * numberFieldFinrankDef_40 t - g * (Real.log |(discr L : ℝ)| / finrank ℚ L) with hQ
    have hQ₁ : ε * numberFieldFinrankDef_40 t + C < Q := by rw [hQ]; linarith
    have aux_sym_5150 : (1 : ℝ) ≤ a * finrank ℚ L' := one_le_mul_of_one_le_of_one_le ha₂ hd₁
    have h₁ := mul_le_mul_of_nonneg_left hQ₁.le (by positivity : (0 : ℝ) ≤ a * finrank ℚ L')
    have h₂ : (a : ℝ) * ε / 2 ≤ finrank ℚ L' * ((a : ℝ) * ε - 1) := by
      have h := mul_le_mul_of_nonneg_right hd₁ (by linarith : (0 : ℝ) ≤ a * ε - 1)
      linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ aux_sym_5952
    have h₄ := mul_le_mul_of_nonneg_right aux_sym_5150 hC₀
    have h₅ := mul_le_mul_of_nonneg_right (le_abs_self C₈) hsum
    linarith

end aux_sym_5167.aux_sym_6953
