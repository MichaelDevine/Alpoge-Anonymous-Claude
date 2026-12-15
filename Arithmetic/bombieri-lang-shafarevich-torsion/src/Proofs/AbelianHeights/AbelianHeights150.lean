module
public import Proofs.AbelianHeights.LogHeightDiscrPart2
public import Proofs.WittSubspace.AbelianHeightsAbelianHeightsNs38
public import Proofs.AbelianHeights.LogHeightDiscr

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField Height Module

def abelianHeightsDef_150 (g n : ℕ) : ℕ := 2 * (g + 1) * ((n + 1) * g + 1) - 1

def abelianHeightsDef_222 (g n : ℕ) : ℕ := 2 * ((n + 1) * g + 1) - 1

def abelianHeightsDef_236 (M₁ : ℕ → ℕ → ℕ) (M₂ h_step_hyp_29460 : ℕ → ℕ) (g n : ℕ) : ℕ :=
  M₁ g (abelianHeightsDef_150 g n) * M₂ g * h_step_hyp_29460 g

def abelianHeightsDef_122 (C₁ C₈ : ℕ → ℕ → ℕ → ℕ → ℕ) (g n M d : ℕ) : ℕ :=
  2 * (C₈ g (abelianHeightsDef_222 g n) M d + g * C₁ g (abelianHeightsDef_150 g n) M d)

def abelianHeightsDef_784 (M₁ : ℕ → ℕ → ℕ) (M₂ h_step_hyp_29460 : ℕ → ℕ) (g n : ℕ) : ℕ :=
  if g = 0 then 1 else if g = 1 then abelianHeightsDef_236 M₁ M₂ h_step_hyp_29460 2 n
  else abelianHeightsDef_236 M₁ M₂ h_step_hyp_29460 g n

def abelianHeightsDef_794 (C₁ C₈ : ℕ → ℕ → ℕ → ℕ → ℕ) (g n M d : ℕ) : ℕ :=
  if g = 0 then 0 else if g = 1 then abelianHeightsDef_122 C₁ C₈ 2 n M d
  else abelianHeightsDef_122 C₁ C₈ g n M d

private lemma abelian_heights_eq_lem_352 (g n : ℕ) :
    ((abelianHeightsDef_150 g n : ℕ) : ℝ) + 1 = 2 * (g + 1) * ((n + 1) * g + 1) := by
  unfold abelianHeightsDef_150
  have h : 1 ≤ 2 * (g + 1) * ((n + 1) * g + 1) := (by positivity : 0 < 2 * (g + 1) * ((n + 1) * g + 1))
  rw [Nat.cast_sub h]
  push_cast
  ring

private lemma abelian_heights_eq_lem_2646 (g n : ℕ) :
    ((abelianHeightsDef_222 g n : ℕ) : ℝ) + 1 = 2 * ((n + 1) * g + 1) := by
  unfold abelianHeightsDef_222
  have h : 1 ≤ 2 * ((n + 1) * g + 1) := (by positivity : 0 < 2 * ((n + 1) * g + 1))
  rw [Nat.cast_sub h]
  push_cast
  ring

theorem finrank_matrix_eq_lem_10 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ h_step_hyp_29460 : ℕ → ℕ}
    {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ} (h₁ : IsAbelianHeightsLePred86 M₁ C₁) (h₂ : IsWittSubspaceLePred126 M₂)
    (h₈ : IsAbelianHeightsLePred92 h_step_hyp_29460 C₈) (g : ℕ) (hg2 : 2 ≤ g) (n : ℕ) :
    0 < abelianHeightsDef_236 M₁ M₂ h_step_hyp_29460 g n ∧ ∀ M : ℕ, 0 < M → abelianHeightsDef_236 M₁ M₂ h_step_hyp_29460 g n ∣ M →
      ∀ d : ℕ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
        finrank ℚ L = d → IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
          2 * logHeight y ≤ (g + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| +
            abelianHeightsDef_122 C₁ C₈ g n M d := by
  obtain ⟨hM₁, h_eq_hyp_1620⟩ := h₁ g hg2 (abelianHeightsDef_150 g n)
  obtain ⟨hM₂, halg⟩ := h₂ g hg2
  obtain ⟨h_step_hyp_13570, h_step_hyp_7254⟩ := h₈ g hg2
  refine ⟨by unfold abelianHeightsDef_236; positivity, fun M h_lt_hyp_2154 hM d τ hτ L _ _ i y hd hy => ?_⟩
  unfold abelianHeightsDef_236 at hM
  have d₁ : M₁ g (abelianHeightsDef_150 g n) ∣ M := Dvd.dvd.trans ⟨M₂ g * h_step_hyp_29460 g, by ring⟩ hM
  have d₂ : M₂ g ∣ M := Dvd.dvd.trans ⟨M₁ g (abelianHeightsDef_150 g n) * h_step_hyp_29460 g, by ring⟩ hM
  have h_dvd_hyp_258 : h_step_hyp_29460 g ∣ M := Dvd.dvd.trans ⟨M₁ g (abelianHeightsDef_150 g n) * M₂ g, by ring⟩ hM
  set q : ℝ := ((n : ℝ) + 1) * g + 1 with hq
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have polynomial_rings_eq_lem_774 : 1 ≤ q := by rw [hq]; nlinarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set ε : ℝ := 1 / ((n : ℝ) + 1) with h_step_hyp_16728
  set η : ℝ := 1 / q with h_step_hyp_62146
  have hε : 0 < ε := by positivity
  have val_fld_4128 : 0 ≤ η := by positivity
  have hη : η * (g + ε) ≤ ε := by
    rw [h_step_hyp_62146, h_step_hyp_16728, hq]
    apply le_of_eq
    field_simp
  obtain ⟨L', _, _, _, i', w, hi', hw⟩ := halg M h_lt_hyp_2154 d₂ τ hτ L i y hy
  have hy' : IsAbelianHeightsExistsPred10 i' (matrixDef_668 M τ) (algebraMap L L' ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi']
    rfl
  have a₁ := h_eq_hyp_1620 M h_lt_hyp_2154 d₁ τ hτ L L' i' y w hy' hw
  have a₈ := h_step_hyp_7254 M h_lt_hyp_2154 h_dvd_hyp_258 (abelianHeightsDef_222 g n) τ hτ L L' i' y w hy' hw
  rw [hd] at a₁ a₈
  have e₁ : 1 / ((abelianHeightsDef_150 g n : ℕ) + 1 : ℝ) = η / (2 * (g + 1)) := by
    rw [abelian_heights_eq_lem_352, h_step_hyp_62146, hq]
    field_simp
  have e₈ : 1 / ((abelianHeightsDef_222 g n : ℕ) + 1 : ℝ) = η / 2 := by
    rw [abelian_heights_eq_lem_2646, h_step_hyp_62146, hq]
    field_simp
  rw [e₁] at a₁
  rw [e₈] at a₈
  have ha₁ := mul_le_mul_of_nonneg_left a₁ hg
  have hε₁ : (g : ℝ) * (η / (2 * (g + 1))) ≤ η / 2 := by
    rw [mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  set K : ℝ := (C₈ g (abelianHeightsDef_222 g n) M d : ℝ) + g * (C₁ g (abelianHeightsDef_150 g n) M d : ℝ)
    with hK
  have h_eq_hyp_1326 : (2 - η) * logHeight y ≤ g * Real.log |(discr L : ℝ)| + K := by
    have h0 := logHeight_nonneg y
    nlinarith
  have key := abs_le_lem_1654 (discr_abs_le_lem_22 L) hg hε val_fld_4128 hη h_eq_hyp_1326
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  rw [abs_of_nonneg hK0] at key
  have : (abelianHeightsDef_122 C₁ C₈ g n M d : ℝ) = 2 * K := by
    rw [hK]
    unfold abelianHeightsDef_122
    push_cast
    ring
  rw [this]
  exact key

theorem core_arithmetic_prop_lem_566 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ h_step_hyp_29460 : ℕ → ℕ}
    {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ} (h₁ : IsAbelianHeightsLePred86 M₁ C₁) (h₂ : IsWittSubspaceLePred126 M₂)
    (h₈ : IsAbelianHeightsLePred92 h_step_hyp_29460 C₈) (hd : IsMatrixExistsPred28) :
    IsLogHeightDiscrFinrankLePred2 (abelianHeightsDef_784 M₁ M₂ h_step_hyp_29460) (abelianHeightsDef_794 C₁ C₈) := by
  intro g n
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g
    · refine ⟨by simp [abelianHeightsDef_784], fun M _ _ d τ _ L _ _ i y _ _ => ?_⟩
      rw [logHeight_eq_zero_of_subsingleton]
      have := discr_abs_le_lem_22 L
      simp only [abelianHeightsDef_794, ↓reduceIte]
      push_cast
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      nlinarith
    · obtain ⟨hpos, h2⟩ := finrank_matrix_eq_lem_10 h₁ h₂ h₈ 2 le_rfl n
      simp only [abelianHeightsDef_784, abelianHeightsDef_794, one_ne_zero, ↓reduceIte]
      refine ⟨hpos, fun M hM hdvd d τ hτ L _ _ i y IsPolyCoeffNatDegLePred6 hy => ?_⟩
      have hD := discr_abs_le_lem_22 L
      have val_fld_5594 : (0 : ℝ) ≤ (abelianHeightsDef_122 C₁ C₈ 2 n M d : ℝ) := Nat.cast_nonneg _
      by_cases hy0 : y = 0
      · rw [hy0, logHeight_zero]
        have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        push_cast
        nlinarith
      obtain ⟨hs, mvpoly_poly_tot_deg_le_lem_206⟩ := hd M τ hM hτ
      obtain ⟨κ, hκ⟩ := hy
      set Y : CoreArithmeticNs3768 2 M → L :=
        (fun q : CoreArithmeticNs3768 1 M × CoreArithmeticNs3768 1 M => y q.1 * y q.2) ∘
          abelianHeightsDef_672 M with hY
      have hY' : IsAbelianHeightsExistsPred10 i (matrixDef_668 M (matrixMatrixDef_146 τ)) Y := by
        refine ⟨κ ^ 2, funext fun c => ?_⟩
        rw [mvpoly_poly_tot_deg_le_lem_206 c, hκ]
        simp only [hY, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      have hb := h2 M hM hdvd d (matrixMatrixDef_146 τ) hs L i Y IsPolyCoeffNatDegLePred6 hY'
      have hh : logHeight Y = 2 * logHeight y := by
        rw [hY, logHeight_comp_equiv, logHeight_fun_mul_eq hy0 hy0]
        ring
      rw [hh] at hb
      have hε0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      push_cast at hb ⊢
      nlinarith
  · have hg0 : g ≠ 0 := by omega
    have hg1 : g ≠ 1 := by omega
    simp only [abelianHeightsDef_784,     abelianHeightsDef_794, hg0, hg1, ↓reduceIte]
    exact finrank_matrix_eq_lem_10           h₁ h₂ h₈ g hg n

private lemma abelian_heights_eq_lem_1550 : Primrec₂ abelianHeightsDef_150 := by
  have : Primrec fun p : ℕ × ℕ => 2 * (p.1 + 1) * ((p.2 + 1) * p.1 + 1) - 1 :=
    Primrec.nat_sub.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp Primrec.fst))
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) Primrec.fst)))
      (Primrec.const 1)
  exact this.of_eq fun p => rfl

private lemma abelian_heights_eq_lem_1264 : Primrec₂ abelianHeightsDef_222 := by
  have : Primrec fun p : ℕ × ℕ => 2 * ((p.2 + 1) * p.1 + 1) - 1 :=
    Primrec.nat_sub.comp
      (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) Primrec.fst)))
      (Primrec.const 1)
  exact this.of_eq fun p => rfl

private lemma computable_prop_lem_44 {M₁ : ℕ → ℕ → ℕ} {M₂ h_step_hyp_29460 : ℕ → ℕ} (h₁ : Computable₂ M₁)
    (h₂ : Computable M₂) (h₈ : Computable h_step_hyp_29460) : Computable₂ (abelianHeightsDef_236 M₁ M₂ h_step_hyp_29460) := by
  have a : Computable fun p : ℕ × ℕ => M₁ p.1 (abelianHeightsDef_150 p.1 p.2) :=
    h₁.comp Computable.fst (abelian_heights_eq_lem_1550.to_comp)
  have b : Computable fun p : ℕ × ℕ => M₂ p.1 := h₂.comp Computable.fst
  have c : Computable fun p : ℕ × ℕ => h_step_hyp_29460 p.1 := h₈.comp Computable.fst
  exact (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp a b) c).of_eq fun p => rfl

private lemma abelian_heights_eq_of_computable_lem (k : ℕ) : Computable fun p : ℕ × ℕ => decide (p.1 = k) :=
  (PrimrecRel.decide (Primrec.eq (α := ℕ)) |>.comp Primrec.fst (Primrec.const k)).to_comp

theorem computable_prop_lem_90 {M₁ : ℕ → ℕ → ℕ} {M₂ h_step_hyp_29460 : ℕ → ℕ} (h₁ : Computable₂ M₁)
    (h₂ : Computable M₂) (h₈ : Computable h_step_hyp_29460) : Computable₂ (abelianHeightsDef_784 M₁ M₂ h_step_hyp_29460) := by
  have L := computable_prop_lem_44 h₁ h₂ h₈
  have L2 : Computable fun p : ℕ × ℕ => abelianHeightsDef_236 M₁ M₂ h_step_hyp_29460 2 p.2 :=
    L.comp (Computable.const 2) Computable.snd
  have e := Computable.cond (abelian_heights_eq_of_computable_lem 0) (Computable.const 1)
    (Computable.cond (abelian_heights_eq_of_computable_lem 1) L2 L)
  refine e.of_eq fun p => ?_
  unfold abelianHeightsDef_784
  by_cases h0 : p.1 = 0 <;> by_cases h1 : p.1 = 1 <;> simp_all

theorem abelian_heights_eq_of_computable_lem_4 {C₁ C₈ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (h₁ : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (h₈ : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₈ x.1 x.2.1 x.2.2.1 x.2.2.2) :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => abelianHeightsDef_794 C₁ C₈ x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have two : ∀ {g : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable g →
      Computable fun x : ℕ × ℕ × ℕ × ℕ => abelianHeightsDef_122 C₁ C₈ (g x) x.2.1 x.2.2.1 x.2.2.2 := by
    intro g hg
    have n := (Computable.fst.comp Computable.snd : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.1)
    have M := (Computable.fst.comp (Computable.snd.comp Computable.snd) :
      Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1)
    have d := (Computable.snd.comp (Computable.snd.comp Computable.snd) :
      Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2)
    have computable_fld_2 : Computable fun x : ℕ × ℕ × ℕ × ℕ => abelianHeightsDef_222 (g x) x.2.1 :=
      abelian_heights_eq_lem_1264.to_comp.comp hg n
    have i₁ : Computable fun x : ℕ × ℕ × ℕ × ℕ => abelianHeightsDef_150 (g x) x.2.1 :=
      abelian_heights_eq_lem_1550.to_comp.comp hg n
    have h_computable_hyp_50 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₈ (g x) (abelianHeightsDef_222 (g x) x.2.1) x.2.2.1 x.2.2.2 :=
      h₈.comp (hg.pair (computable_fld_2.pair (M.pair d)))
    have c₁ : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ (g x) (abelianHeightsDef_150 (g x) x.2.1) x.2.2.1 x.2.2.2 :=
      h₁.comp (hg.pair (i₁.pair (M.pair d)))
    exact (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Primrec.nat_add.to_comp.comp h_computable_hyp_50 (Primrec.nat_mul.to_comp.comp hg c₁))).of_eq fun x => rfl
  have matrixLinearDef_936 : Computable fun x : ℕ × ℕ × ℕ × ℕ => decide (x.1 = 0) :=
    (PrimrecRel.decide (Primrec.eq (α := ℕ)) |>.comp Primrec.fst (Primrec.const 0)).to_comp
  have g1 : Computable fun x : ℕ × ℕ × ℕ × ℕ => decide (x.1 = 1) :=
    (PrimrecRel.decide (Primrec.eq (α := ℕ)) |>.comp Primrec.fst (Primrec.const 1)).to_comp
  have e := Computable.cond matrixLinearDef_936 (Computable.const 0)
    (Computable.cond g1 (two (Computable.const 2)) (two Computable.fst))
  refine e.of_eq fun x => ?_
  unfold abelianHeightsDef_794
  by_cases h0 : x.1 = 0 <;> by_cases h1 : x.1 = 1 <;> simp_all

theorem abelian_heights_prop_of_computable_lem {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ h_step_hyp_29460 : ℕ → ℕ}
    {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ} (h_computable_hyp_86 : Computable₂ M₁)
    (h_computable_hyp_20 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (h_computable_hyp_60 : Computable M₂) (h_computable_hyp_42 : Computable h_step_hyp_29460)
    (h_computable_hyp_68 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₈ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (h₁ : IsAbelianHeightsLePred86 M₁ C₁) (h₂ : IsWittSubspaceLePred126 M₂) (h₈ : IsAbelianHeightsLePred92 h_step_hyp_29460 C₈)
    (hd : IsMatrixExistsPred28) : IsComputableExistsPred2 :=
  ⟨_, _, computable_prop_lem_90 h_computable_hyp_86 h_computable_hyp_60 h_computable_hyp_42, abelian_heights_eq_of_computable_lem_4 h_computable_hyp_20 h_computable_hyp_68,
    core_arithmetic_prop_lem_566 h₁ h₂ h₈ hd⟩

end Arithmetic2.AbelianHeights
