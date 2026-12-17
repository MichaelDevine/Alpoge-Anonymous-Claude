module
public import Proofs.WittVector.WittIntermediateFieldNumberField

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial NumberField Height Module AuxNs1303 aux_sym_10522

private def auxDef_7723 (F : ℕ → ℕ) (M : ℕ) : ℕ := max M (F M)

private lemma aux_le_lem_5950 (F : ℕ → ℕ) (M : ℕ) : M ≤ auxDef_7723 F M := le_max_left _ _

private lemma aux_le_lem_3212 (F : ℕ → ℕ) (M : ℕ) : F M ≤ auxDef_7723 F M := le_max_right _ _

private def auxDef_5461 (h_step_34927 F₁ F₂ F₃ c₀ F₄ h_step_9000 h_step_8114 : ℕ → ℕ) (h_step_47971 h_step_53969 : ℕ → ℕ → ℕ)
    (N a a' : ℕ) : ℕ :=
  let M₁ := auxDef_7723 F₁ (auxDef_7723 h_step_34927 N)
  let M₃ := auxDef_7723 F₃ (auxDef_7723 F₂ M₁)
  let M₄ := auxDef_7723 F₄ M₃
  let M₅ := max M₄ (h_step_47971 M₄ (c₀ M₃))
  2 * F₂ M₁ + h_step_47971 M₄ (c₀ M₃) + h_step_9000 M₅ + (2 * h_step_8114 M₅ * (a + a' + 1) + 1) +
    h_step_53969 M₅ (c₀ M₃) * (a + a' + 1)

private lemma computable_lem_813 {h_step_34927 F₁ F₂ F₃ c₀ F₄ h_step_9000 h_step_8114 : ℕ → ℕ}
    {h_step_47971 h_step_53969 : ℕ → ℕ → ℕ} (h_step_22562 : Computable h_step_34927) (h_step_20573 : Computable F₁) (h_step_42971 : Computable F₂)
    (h_step_33975 : Computable F₃) (h_step_17664 : Computable c₀) (h_step_11585 : Computable F₄) (h_step_28001 : Computable h_step_9000)
    (h_step_48727 : Computable h_step_8114) (h_step_10450 : Computable₂ h_step_47971) (h_step_27207 : Computable₂ h_step_53969) :
    Computable (fun x : ℕ × ℕ × ℕ × ℕ =>
      auxDef_5461 h_step_34927 F₁ F₂ F₃ c₀ F₄ h_step_9000 h_step_8114 h_step_47971 h_step_53969 x.1 x.2.2.1 x.2.2.2) := by
  have aux_sym_10502 : ∀ {f h : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable f → Computable h →
      Computable fun x => f x + h x := fun hf hh => Primrec.nat_add.to_comp.comp hf hh
  have aux_sym_828 : ∀ {f h : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable f → Computable h →
      Computable fun x => f x * h x := fun hf hh => Primrec.nat_mul.to_comp.comp hf hh
  have h_step_14721 : ∀ {f h : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable f → Computable h →
      Computable fun x => max (f x) (h x) := fun hf hh => Primrec.nat_max.to_comp.comp hf hh
  have cS : ∀ {F : ℕ → ℕ} {f : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable F → Computable f →
      Computable fun x => auxDef_7723 F (f x) := fun hF hf => h_step_14721 hf (hF.comp hf)
  have aux_sym_435 : ∀ k : ℕ, Computable fun _ : ℕ × ℕ × ℕ × ℕ => k := fun k => Computable.const k
  have hN : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hA : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 + x.2.2.2 + 1 :=
    aux_sym_10502 (aux_sym_10502 (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd))) (aux_sym_435 1)
  have hM₁ := cS h_step_20573 (cS h_step_22562 hN)
  have h_step_10582 := cS h_step_33975 (cS h_step_42971 hM₁)
  have hc := h_step_17664.comp h_step_10582
  have h_step_6531 := cS h_step_11585 h_step_10582
  have h₅ := h_step_10450.comp h_step_6531 hc
  have h_step_43023 := h_step_14721 h_step_6531 h₅
  exact aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_828 (aux_sym_435 2) (h_step_42971.comp hM₁)) h₅) (h_step_28001.comp h_step_43023))
    (aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_435 2) (h_step_48727.comp h_step_43023)) hA) (aux_sym_435 1))) (aux_sym_828 (h_step_27207.comp h_step_43023 hc) hA)

private lemma aux_lem_29778 {𝒞 : Cone} {N M : ℕ} (h : 𝒞.AuxNs597 N) (hNM : N ≤ M) :
    𝒞.AuxNs597 M := by
  obtain ⟨aux_sym_1281, q, h_step_26873, hcard, hG, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, heq⟩ := h
  have aux_sym_5944 : (N : ℤ) ≤ M := by exact_mod_cast hNM
  refine ⟨aux_sym_1281, q, h_step_26873, hcard.trans hNM,
    fun G hG' => ⟨(hG G hG').1.trans hNM, fun a => ((hG G hG').2 a).trans aux_sym_5944⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hNM,
      fun k => ⟨((hq y).2.2.2 k).1.trans hNM, fun a => (((hq y).2.2.2 k).2 a).trans aux_sym_5944⟩⟩,
    hθ.trans hNM, hη.trans hNM, hΦ.trans hNM, hA.trans hNM, fun y => (hwt y).trans hNM,
    hk.trans hNM, fun f => ⟨(hW f).1.trans hNM, fun a => ((hW f).2 a).trans aux_sym_5944⟩,
    fun α => ⟨(hΔ α).1.trans hNM, fun a => ((hΔ α).2 a).trans aux_sym_5944⟩,
    fun α i => ⟨(heq α i).1.trans hNM, fun a => ((heq α i).2 a).trans aux_sym_5944⟩⟩

private lemma aux_le_lem_1479 {𝒞 : Cone} {N : ℕ} (h : 𝒞.AuxNs597 N) : 𝒞.k₁ ≤ N := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hk, -⟩ := h
  exact hk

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

private lemma aux_le_lem_6140 {x j : ℝ} {c c' : ℕ} (hj : 0 ≤ j) (hc : c ≤ c') (h : x ≤ c * j) :
    x ≤ c' * j :=
  h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hj)

private lemma log_eq_lem_30 {n : ℤ} (hn : 0 < n) : aux_sym_5167.aux_sym_17 n = Real.log n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold aux_sym_5167.aux_sym_17
  rw [abs_of_pos (by linarith), max_eq_right hn₁]

private lemma log_le_of_exp_lem_14 {x n : ℤ} {c : ℝ} (hn : 0 < n) (hc : 0 ≤ c)
    (hx : |(x : ℝ)| ≤ n * Real.exp c) : aux_sym_5167.aux_sym_17 x ≤ Real.log n + c := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he₁ : 1 ≤ Real.exp c := Real.one_le_exp hc
  unfold aux_sym_5167.aux_sym_17
  rw [← Real.log_exp c, ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  apply max_le
  · nlinarith
  · exact hx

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

theorem aux_lem_28117 : auxDef_6231 := by
  rintro ⟨h_step_34927, h_step_22562, h_step_5293⟩ ⟨F₁, h_step_20573, h_step_44682⟩ ⟨F₂, h_step_42971, h_step_4202⟩ ⟨F₃, h_step_33975, h_step_32314⟩ ⟨h_step_34271, F₄, h_step_17664, h_step_11585, h_step_10899⟩
    ⟨h_step_47971, h_step_10450, h_step_44540⟩ ⟨h_step_9000, h_step_28001, h_step_20556⟩ h_step_34356 ⟨h_step_8114, h_step_48727, h_step_55575⟩ ⟨h_step_53969, h_step_27207, aux_sym_1388⟩ h_step_30363
  refine ⟨fun n => 2 * (n + 1), fun N _ a a' => auxDef_5461 h_step_34927 F₁ F₂ F₃ h_step_34271 F₄ h_step_9000 h_step_8114 h_step_47971 h_step_53969
    N a a', (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ)).to_comp,
    computable_lem_813 h_step_22562 h_step_20573 h_step_42971 h_step_33975 h_step_17664 h_step_11585 h_step_28001 h_step_48727 h_step_10450 h_step_27207, ?_⟩
  intro 𝒞 N g e d n h𝒞 hg h_step_26496 heN h_step_27621 a ha d₀ d' a' a₀ α L L' _ _ _ _ _ hL hL' hd t y hadj hrel
    hΔ ht h_step_38176
  subst hL hL'
  obtain ⟨M₀, h_step_7816⟩ : ∃ M, M = auxDef_7723 h_step_34927 N := ⟨_, rfl⟩
  obtain ⟨M₁, hM₁⟩ : ∃ M, M = auxDef_7723 F₁ M₀ := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M, M = auxDef_7723 F₂ M₁ := ⟨_, rfl⟩
  obtain ⟨M₃, h_step_10582⟩ : ∃ M, M = auxDef_7723 F₃ M₂ := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c, c = h_step_34271 M₃ := ⟨_, rfl⟩
  obtain ⟨M₄, h_step_6531⟩ : ∃ M, M = auxDef_7723 F₄ M₃ := ⟨_, rfl⟩
  obtain ⟨M₅, h_step_43023⟩ : ∃ M, M = max M₄ (h_step_47971 M₄ c₀) := ⟨_, rfl⟩
  have h_step_29206 : auxDef_5461 h_step_34927 F₁ F₂ F₃ h_step_34271 F₄ h_step_9000 h_step_8114 h_step_47971 h_step_53969 N a a' =
      2 * F₂ M₁ + h_step_47971 M₄ c₀ + h_step_9000 M₅ + (2 * h_step_8114 M₅ * (a + a' + 1) + 1) +
        h_step_53969 M₅ c₀ * (a + a' + 1) := by
    subst h_step_7816 hM₁ hM₂ h_step_10582 hc₀ h_step_6531 h_step_43023; rfl
  obtain ⟨C₁, hC₁⟩ : ∃ C, C = F₁ M₀ := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C, C = F₂ M₁ := ⟨_, rfl⟩
  obtain ⟨C₃, h_step_28926⟩ : ∃ C, C = F₃ M₂ := ⟨_, rfl⟩
  obtain ⟨C₄, h_step_30400⟩ : ∃ C, C = F₄ M₃ := ⟨_, rfl⟩
  obtain ⟨C₅, h_step_22597⟩ : ∃ C, C = h_step_47971 M₄ c₀ := ⟨_, rfl⟩
  obtain ⟨C₆, h_step_37439⟩ : ∃ C, C = h_step_9000 M₅ := ⟨_, rfl⟩
  obtain ⟨C₇, h_step_49988⟩ : ∃ C, C = h_step_8114 M₅ := ⟨_, rfl⟩
  obtain ⟨C₈, h_step_8787⟩ : ∃ C, C = h_step_53969 M₅ c₀ := ⟨_, rfl⟩
  have n₀ : N ≤ M₀ := h_step_7816 ▸ aux_le_lem_5950 _ _
  have h₀ : h_step_34927 N ≤ M₀ := h_step_7816 ▸ aux_le_lem_3212 _ _
  have n₁ : M₀ ≤ M₁ := hM₁ ▸ aux_le_lem_5950 _ _
  have k₁ : C₁ ≤ M₁ := hC₁ ▸ hM₁ ▸ aux_le_lem_3212 _ _
  have n₂ : M₁ ≤ M₂ := hM₂ ▸ aux_le_lem_5950 _ _
  have k₂ : C₂ ≤ M₂ := hC₂ ▸ hM₂ ▸ aux_le_lem_3212 _ _
  have n₃ : M₂ ≤ M₃ := h_step_10582 ▸ aux_le_lem_5950 _ _
  have k₃ : C₃ ≤ M₃ := h_step_28926 ▸ h_step_10582 ▸ aux_le_lem_3212 _ _
  have n₄ : M₃ ≤ M₄ := h_step_6531 ▸ aux_le_lem_5950 _ _
  have k₄ : C₄ ≤ M₄ := h_step_30400 ▸ h_step_6531 ▸ aux_le_lem_3212 _ _
  have h_step_18959 : M₄ ≤ M₅ := h_step_43023 ▸ le_max_left _ _
  have h_step_22847 : C₅ ≤ M₅ := h_step_22597 ▸ h_step_43023 ▸ le_max_right _ _
  set K : ℕ := max 𝒞.k₁ (h_step_34927 N) with hK
  have h_step_32262 : K ≤ M₀ := max_le ((aux_le_lem_1479 h𝒞).trans n₀) h₀
  have hN : numberFieldFinrankDef_40 t = logHeight t / (finrank ℚ L : ℝ) := rfl
  rw [← hN] at h_step_38176
  set ε : ℝ := 1 / ((n : ℝ) + 1) with h_step_14735
  have hε : 0 < ε := by positivity
  have aux_sym_5952 : 0 ≤ numberFieldFinrankDef_40 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hJ₁ : 0 ≤ numberFieldFinrankDef_40 t + 1 := by linarith
  have hg₀ : (0 : ℝ) < g := by exact_mod_cast hg
  have hδ : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
    have h₁ : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    have h₂ : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
    rw [← h₂]
    exact_mod_cast h₁
  have hC₀ : (0 : ℝ) ≤ (auxDef_5461 h_step_34927 F₁ F₂ F₃ h_step_34271 F₄ h_step_9000 h_step_8114 h_step_47971 h_step_53969 N a a' : ℕ) :=
    Nat.cast_nonneg _
  have h_step_43513 : 0 ≤ ((e : ℝ) + ε) * numberFieldFinrankDef_40 t := mul_nonneg (by positivity) aux_sym_5952
  have h_step_9098 : 0 ≤ (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) := mul_nonneg hg₀.le hδ
  have hW : ∃ f, aeval (𝒞.aux_sym_1161 t y) (𝒞.W f) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h₀ : (fun f => aeval (𝒞.aux_sym_1161 t y) (𝒞.W f)) = 0 := funext hcon
    rw [h₀, logHeight_zero, zero_div, mul_zero] at h_step_38176
    linarith
  have h_step_44582 : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ (K : ℝ) * (numberFieldFinrankDef_40 t + 1) := by
    have h_step_39649 := h_step_5293 𝒞 N h𝒞 L L' t y hrel
    rw [mul_div_assoc, ← hN] at h_step_39649
    have h₁ := mul_le_mul_of_nonneg_left h_step_39649 hg₀.le
    have h₂ : (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) <
        g * (𝒞.k₁ * numberFieldFinrankDef_40 t + h_step_34927 N) := by linarith
    have h₃ := lt_of_mul_lt_mul_left h₂ hg₀.le
    have hk : (𝒞.k₁ : ℝ) ≤ K := by exact_mod_cast le_max_left _ _
    have hch : (h_step_34927 N : ℝ) ≤ K := by exact_mod_cast le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hk aux_sym_5952]
  have h_step_52168 : 𝒞.intermediateFieldNumberFieldFinrankDef_53 d (K : ℝ) a₀ α t y := ⟨hd, hadj, hrel, hΔ, ht, hW, h_step_44582⟩
  have s₀ := aux_lem_29778 h𝒞 n₀
  have s₁ := aux_lem_29778 h𝒞 (n₀.trans n₁)
  have s₂ := aux_lem_29778 h𝒞 (n₀.trans (n₁.trans n₂))
  have s₃ := aux_lem_29778 h𝒞 (n₀.trans (n₁.trans (n₂.trans n₃)))
  have s₄ := aux_lem_29778 h𝒞 (n₀.trans (n₁.trans (n₂.trans (n₃.trans n₄))))
  have s₅ := aux_lem_29778 h𝒞 (n₀.trans (n₁.trans (n₂.trans (n₃.trans (n₄.trans h_step_18959)))))
  obtain ⟨D, h_step_38058, h_step_46571, h_step_41229, h_step_1551, h_step_2732, h_step_12007, h_step_5618⟩ :=
    h_step_44682 𝒞 M₀ g d K a₀ α s₀ (by omega) (by omega) h_step_32262 L L' t y h_step_52168
  rw [← hC₁] at h_step_46571 h_step_41229 h_step_1551 h_step_2732 h_step_12007 h_step_5618
  obtain ⟨h_step_46274, h_step_29215, h_step_35378, h_step_3112⟩ := h_step_4202 𝒞 M₁ g d K C₁ a₀ α s₁ (by omega) (by omega) (by omega) k₁
    L L' t y D h_step_52168 h_step_38058 h_step_46571 h_step_41229 h_step_1551 h_step_2732 h_step_12007 h_step_5618
  rw [← hC₂] at h_step_35378 h_step_3112
  have hn : 0 < h_step_46274 (den true) := h_step_29215.1
  have b₁₂ : (C₁ : ℝ) ≤ M₂ := by exact_mod_cast k₁.trans n₂
  obtain ⟨S, hSp, h_step_52683, h_step_54115⟩ := h_step_32314 𝒞 M₂ g d K M₂ a₀ α s₂ (by omega) (by omega) (by omega) le_rfl
    L L' t y D (h_step_46274 (den true)) h_step_52168 h_step_38058 (aux_lem_6268 b₁₂ h_step_46571)
    (aux_le_lem_6140 hJ₁ (k₁.trans n₂) h_step_41229) (aux_le_lem_6140 hJ₁ (k₁.trans n₂) h_step_1551)
    (fun v => aux_le_lem_6140 hJ₁ (k₁.trans n₂) (h_step_2732 v)) (aux_le_lem_6140 hJ₁ (k₁.trans n₂) h_step_12007)
    hn (aux_le_lem_6140 hJ₁ k₂ h_step_35378)
  rw [← h_step_28926] at h_step_54115
  have b₁₃ : (C₁ : ℝ) ≤ M₃ := by exact_mod_cast k₁.trans (n₂.trans n₃)
  obtain ⟨-, h_step_55059⟩ := h_step_10899 𝒞 M₃ g d K M₃ a₀ α s₃ (by omega) (by omega) (by omega) le_rfl
  obtain ⟨aux_sym_6401, h_step_54617, h_step_21382, hS₁, hS₂, h_step_40384, h_step_28270, h_step_24784, h_step_40224⟩ := h_step_55059 L L' t y D (h_step_46274 (den true)) S
    h_step_52168 h_step_38058 (aux_lem_6268 b₁₃ h_step_46571)
    (fun v => aux_le_lem_6140 hJ₁ (k₁.trans (n₂.trans n₃)) (h_step_2732 v)) hSp h_step_52683
    (aux_le_lem_6140 hJ₁ k₃ h_step_54115)
  rw [← hc₀] at h_step_21382
  rw [← h_step_30400] at hS₁ hS₂ h_step_40384 h_step_28270 h_step_24784 h_step_40224
  obtain ⟨h_step_40858, h_step_40534, h_step_13739, h_step_41565, h_step_32067⟩ := h_step_44540 𝒞 M₄ g d K M₄ c₀ a₀ α s₄ (by omega) (by omega)
    (by omega) le_rfl L L' t y aux_sym_6401 S hSp h_step_52168 h_step_54617 h_step_21382 (aux_le_lem_6140 hJ₁ k₄ hS₁)
    (aux_le_lem_6140 hJ₁ k₄ hS₂) (fun v => aux_le_lem_6140 hJ₁ k₄ (h_step_28270 v))
    (aux_le_lem_6140 hJ₁ k₄ h_step_24784) (fun f => aux_le_lem_6140 hJ₁ k₄ (h_step_40224 f))
  rw [← h_step_22597] at h_step_41565 h_step_32067
  have hnS : 0 < h_step_40858 (den false) := h_step_40534.1
  have h_step_33322 : C₁ ≤ M₅ := by omega
  have h_step_32245 : C₂ ≤ M₅ := by omega
  have h_step_35732 : C₄ ≤ M₅ := by omega
  obtain ⟨h_step_50263, h_step_7928, h_step_3179⟩ := h_step_20556 𝒞 M₅ g d K M₅ a₀ α s₅ (by omega) (by omega) (by omega) le_rfl
    L L' t y D aux_sym_6401 h_step_52168 h_step_38058 h_step_54617 (aux_le_lem_6140 hJ₁ h_step_33322 h_step_41229) (aux_le_lem_6140 hJ₁ h_step_35732 hS₁)
    (aux_le_lem_6140 hJ₁ h_step_33322 h_step_1551) (aux_le_lem_6140 hJ₁ h_step_35732 h_step_40384)
  rw [← h_step_37439] at h_step_3179
  obtain ⟨h_step_36059, h_step_22194⟩ := h_step_55575 𝒞 M₅ g e d K M₅ a₀ α s₅ (by omega) (by omega) (by omega) (by omega)
    le_rfl a a' L L' t y D aux_sym_6401 (h_step_46274 (den true)) (h_step_40858 (den false)) h_step_52168 h_step_38058 h_step_54617
    (aux_le_lem_6140 hJ₁ h_step_33322 h_step_1551) (aux_le_lem_6140 hJ₁ h_step_35732 hS₂)
    (aux_le_lem_6140 hJ₁ h_step_33322 h_step_12007) (aux_le_lem_6140 hJ₁ h_step_35732 h_step_24784)
    (aux_le_lem_6140 hJ₁ h_step_35732 h_step_40384) hn hnS (aux_le_lem_6140 hJ₁ h_step_32245 h_step_35378)
    (aux_le_lem_6140 hJ₁ h_step_22847 h_step_41565)
  rw [← h_step_49988] at h_step_22194
  obtain ⟨h_step_50171, h_step_35904⟩ := h_step_34356 𝒞 (finrank ℚ L) (finrank ℚ L')
    (algHomNormDef D aux_sym_6401 (h_step_46274 (den true)) (h_step_40858 (den false)) g e a a') S h_step_36059 hSp
  let ζ : AuxNs1303 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ := auxDef_2699 h_step_46274 h_step_40858 h_step_50263 h_step_50171
  obtain ⟨h_step_49761, h_step_35751⟩ := h_step_35904 ζ fun _ => rfl
  have h_step_41879 : D.AuxNs566 _ _ true t y ζ := h_step_29215
  have h_step_27553 : aux_sym_6401.AuxNs566 _ _ false t y ζ := h_step_40534
  have h_step_33648 : auxDef_1908 _ _ D aux_sym_6401 ζ := h_step_7928
  have h_step_31462 : finsetDef_112 _ _ (algHomNormDef D aux_sym_6401 (ζ (den true)) (ζ (den false)) g e a a') S ζ :=
    h_step_49761
  obtain ⟨h_step_17762, hunit⟩ := h_step_30363 𝒞 g e d a a' K a₀ α L L' t y D aux_sym_6401 S ζ h_step_52168 h_step_38058 h_step_54617 h_step_41879 h_step_27553 h_step_33648
    h_step_31462
  have hu : ζ (aux_sym_195 2) = (finsetProdDef_21 S (algHomNormDef D aux_sym_6401 (h_step_46274 (den true)) (h_step_40858 (den false))
      g e a a').num : ℤ) := by
    rw [h_step_49761.2.2.2.1, eq_of_finset_lem_259 h_step_49761]
  have ha₁ : 2 ≤ (a : ℝ) * ε := by
    have ha' : 2 * (n + 1) ≤ a := ha
    have h₂ : ((2 * (n + 1) : ℕ) : ℝ) ≤ a := by exact_mod_cast ha'
    push_cast at h₂
    rw [h_step_14735, mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  have ha₀ : 0 < a := by
    have ha' : 2 * (n + 1) ≤ a := ha
    omega
  have h_step_9445 := aux_sym_1388 𝒞 M₅ g e d K M₅ c₀ a₀ α s₅ (by omega) (by omega) (by omega) (by omega) le_rfl
    a a' ha₀ L L' t y D aux_sym_6401 (h_step_46274 (den true)) (h_step_40858 (den false)) S h_step_52168 h_step_38058
    (aux_lem_6268 (by exact_mod_cast h_step_33322) h_step_46571) hSp h_step_52683 hn h_step_54617 h_step_21382 hnS h_step_13739
  rw [← h_step_8787] at h_step_9445
  have h_step_4471 : aux_sym_5167.aux_sym_17 (h_step_46274 (den true)) = Real.log (h_step_46274 (den true)) := log_eq_lem_30 hn
  have hd₁ : (1 : ℝ) ≤ finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have ha₂ : (1 : ℝ) ≤ a := by exact_mod_cast ha₀
  have hsum : (0 : ℝ) ≤ a + a' + 1 := by positivity
  have h_step_31245 : ((auxDef_5461 h_step_34927 F₁ F₂ F₃ h_step_34271 F₄ h_step_9000 h_step_8114 h_step_47971 h_step_53969 N a a' : ℕ) : ℝ) =
      2 * (C₂ : ℝ) + C₅ + C₆ + (2 * C₇ * ((a : ℝ) + a' + 1) + 1) + C₈ * ((a : ℝ) + a' + 1) := by
    rw [h_step_29206, ← hC₂, ← h_step_22597, ← h_step_37439, ← h_step_49988, ← h_step_8787]
    push_cast
    ring
  have c₂ : (0 : ℝ) ≤ C₂ := Nat.cast_nonneg _
  have h_step_17870 : (0 : ℝ) ≤ C₅ := Nat.cast_nonneg _
  have c₆ : (0 : ℝ) ≤ C₆ := Nat.cast_nonneg _
  have h_step_6337 : (0 : ℝ) ≤ C₇ := Nat.cast_nonneg _
  have h_step_28687 : (0 : ℝ) ≤ C₈ := Nat.cast_nonneg _
  have h_step_44049 : (0 : ℝ) ≤ C₇ * ((a : ℝ) + a' + 1) := mul_nonneg h_step_6337 hsum
  have h_step_37052 : (0 : ℝ) ≤ C₈ * ((a : ℝ) + a' + 1) := mul_nonneg h_step_28687 hsum
  refine ⟨ζ, h_step_17762, hunit, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact_mod_cast lt_of_prime_finset_lem hSp _
  · intro l
    change aux_sym_5167.aux_sym_17 (ζ l) ≤ ((auxDef_5461 h_step_34927 F₁ F₂ F₃ h_step_34271 F₄ h_step_9000 h_step_8114 h_step_47971 h_step_53969 N a a' : ℕ) : ℝ) *
      (numberFieldFinrankDef_40 t + 1)
    rw [h_step_31245]
    set s : ℝ := (a : ℝ) + a' + 1 with hs
    set T : ℝ := 2 * (C₂ : ℝ) + C₅ + C₆ + (2 * C₇ * s + 1) + C₈ * s with hT
    rcases l with ⟨c, l⟩ | l | i
    · cases c
      · have h₁ : aux_sym_5167.aux_sym_17 (h_step_40858 (Sum.inl (false, l))) ≤ C₅ * (numberFieldFinrankDef_40 t + 1) :=
          h_step_32067 (Sum.inl (false, l)) rfl
        change aux_sym_5167.aux_sym_17 (h_step_40858 _) ≤ _
        exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
      · have h₁ := log_le_of_exp_lem_14 hn (Nat.cast_nonneg _) (h_step_3112 (Sum.inl (true, l)) rfl)
        have h₂ : (C₂ : ℝ) ≤ C₂ * (numberFieldFinrankDef_40 t + 1) :=
          le_mul_of_one_le_right c₂ (by linarith)
        have h₃ : aux_sym_5167.aux_sym_17 (h_step_46274 (Sum.inl (true, l))) ≤ (2 * C₂) * (numberFieldFinrankDef_40 t + 1) := by
          linarith
        change aux_sym_5167.aux_sym_17 (h_step_46274 _) ≤ _
        exact h₃.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
    · have h₁ := h_step_3179 l
      change aux_sym_5167.aux_sym_17 (h_step_50263 _) ≤ _
      exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
    · have h₁ := h_step_35751 i
      have h₂ : aux_sym_5167.aux_sym_17 (h_step_50171 i) ≤ (2 * C₇ * s + 1) * (numberFieldFinrankDef_40 t + 1) := by
        calc aux_sym_5167.aux_sym_17 (h_step_50171 i) ≤ 2 * (C₇ * s * (numberFieldFinrankDef_40 t + 1)) + 1 * (numberFieldFinrankDef_40 t + 1) := by
              linarith
          _ = (2 * C₇ * s + 1) * (numberFieldFinrankDef_40 t + 1) := by ring
      change aux_sym_5167.aux_sym_17 (h_step_50171 i) ≤ _
      exact h₂.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
  · intro l hl
    change aux_sym_5167.aux_sym_17 (ζ l) ≤ aux_sym_5167.aux_sym_17 (ζ (den true)) +
      ((auxDef_5461 h_step_34927 F₁ F₂ F₃ h_step_34271 F₄ h_step_9000 h_step_8114 h_step_47971 h_step_53969 N a a' : ℕ) : ℝ)
    rw [h_step_31245]
    rcases l with ⟨c, l⟩ | l
    · cases c
      · exact absurd hl (by simp [aux_sym_107])
      · have h₁ := log_le_of_exp_lem_14 hn (Nat.cast_nonneg _) (h_step_3112 (Sum.inl (true, l)) rfl)
        change aux_sym_5167.aux_sym_17 (h_step_46274 _) ≤ aux_sym_5167.aux_sym_17 (h_step_46274 (den true)) + _
        rw [h_step_4471]
        linarith
    · exact absurd hl (by simp [aux_sym_107])
  · change (a' : ℝ) * aux_sym_5167.aux_sym_17 (h_step_46274 (den true)) +
        a * (logHeight t / finrank ℚ L) / (2 * ((n : ℝ) + 1)) ≤
      Real.log ((ζ (aux_sym_195 2) : ℤ) : ℝ)
    rw [hu, h_step_4471, ← hN, Int.cast_natCast]
    have h_step_34576 : (a : ℝ) * numberFieldFinrankDef_40 t / (2 * ((n : ℝ) + 1)) = ε * a * numberFieldFinrankDef_40 t / 2 := by
      rw [h_step_14735]
      field_simp
    rw [h_step_34576]
    set Q := (g : ℝ) * (logHeight (fun f => aeval (𝒞.aux_sym_1161 t y) (𝒞.W f)) / finrank ℚ L') -
      e * numberFieldFinrankDef_40 t - g * (Real.log |(discr L : ℝ)| / finrank ℚ L) with hQ
    have hQ₁ : ε * numberFieldFinrankDef_40 t + ((auxDef_5461 h_step_34927 F₁ F₂ F₃ h_step_34271 F₄ h_step_9000 h_step_8114 h_step_47971 h_step_53969 N a a' : ℕ) :
        ℝ) < Q := by rw [hQ]; linarith
    rw [h_step_31245] at hQ₁
    have aux_sym_5150 : (1 : ℝ) ≤ a * finrank ℚ L' := one_le_mul_of_one_le_of_one_le ha₂ hd₁
    have h₁ := mul_le_mul_of_nonneg_left hQ₁.le (by positivity : (0 : ℝ) ≤ a * finrank ℚ L')
    have h₂ : (a : ℝ) * ε / 2 ≤ finrank ℚ L' * ((a : ℝ) * ε - 1) := by
      have h := mul_le_mul_of_nonneg_right hd₁ (by linarith : (0 : ℝ) ≤ a * ε - 1)
      linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ aux_sym_5952
    have h_step_9951 : (0 : ℝ) ≤ 2 * (C₂ : ℝ) + C₅ + C₆ + (2 * C₇ * ((a : ℝ) + a' + 1) + 1) +
        C₈ * ((a : ℝ) + a' + 1) := by linarith only [c₂, h_step_17870, c₆, h_step_44049, h_step_37052]
    have h₄ := mul_le_mul_of_nonneg_right aux_sym_5150 h_step_9951
    linarith only [h_step_9445, h₁, h₃, h₄, c₂, h_step_17870, c₆, h_step_44049, h_step_37052]

end aux_sym_5167.aux_sym_6953
