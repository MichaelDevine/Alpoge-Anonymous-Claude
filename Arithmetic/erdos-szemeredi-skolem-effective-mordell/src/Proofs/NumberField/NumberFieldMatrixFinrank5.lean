module
public import Proofs.NumberField.NumberFieldMvpolyMatrix69
public import Proofs.WittVector.WittMvpolyPoly38
public import Proofs.NumberField.NumberFieldMatrixFinrank16

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField Height Module

def auxDef_2122 (g n : ℕ) : ℕ := 2 * (g + 1) * ((n + 1) * g + 1) - 1

def auxDef_3247 (g n : ℕ) : ℕ := 2 * ((n + 1) * g + 1) - 1

def auxDef_3523 (M₁ : ℕ → ℕ → ℕ) (M₂ h_step_26023 : ℕ → ℕ) (g n : ℕ) : ℕ :=
  M₁ g (auxDef_2122 g n) * M₂ g * h_step_26023 g

def auxDef_1709 (C₁ C₈ : ℕ → ℕ → ℕ → ℕ → ℕ) (g n M d : ℕ) : ℕ :=
  2 * (C₈ g (auxDef_3247 g n) M d + g * C₁ g (auxDef_2122 g n) M d)

def auxDef_13071 (M₁ : ℕ → ℕ → ℕ) (M₂ h_step_26023 : ℕ → ℕ) (g n : ℕ) : ℕ :=
  if g = 0 then 1 else if g = 1 then auxDef_3523 M₁ M₂ h_step_26023 2 n
  else auxDef_3523 M₁ M₂ h_step_26023 g n

def auxDef_13170 (C₁ C₈ : ℕ → ℕ → ℕ → ℕ → ℕ) (g n M d : ℕ) : ℕ :=
  if g = 0 then 0 else if g = 1 then auxDef_1709 C₁ C₈ 2 n M d
  else auxDef_1709 C₁ C₈ g n M d

private lemma aux_eq_lem_2001 (g n : ℕ) :
    ((auxDef_2122 g n : ℕ) : ℝ) + 1 = 2 * (g + 1) * ((n + 1) * g + 1) := by
  unfold auxDef_2122
  have h : 1 ≤ 2 * (g + 1) * ((n + 1) * g + 1) := (by positivity : 0 < 2 * (g + 1) * ((n + 1) * g + 1))
  rw [Nat.cast_sub h]
  push_cast
  ring

private lemma aux_eq_lem_13740 (g n : ℕ) :
    ((auxDef_3247 g n : ℕ) : ℝ) + 1 = 2 * ((n + 1) * g + 1) := by
  unfold auxDef_3247
  have h : 1 ≤ 2 * ((n + 1) * g + 1) := (by positivity : 0 < 2 * ((n + 1) * g + 1))
  rw [Nat.cast_sub h]
  push_cast
  ring

theorem number_field_matrix_le_lem_11 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ h_step_26023 : ℕ → ℕ}
    {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ} (h₁ : auxDef_11085 M₁ C₁) (h₂ : auxDef_8392 M₂)
    (h₈ : auxDef_11753 h_step_26023 C₈) (g : ℕ) (hg2 : 2 ≤ g) (n : ℕ) :
    0 < auxDef_3523 M₁ M₂ h_step_26023 g n ∧ ∀ M : ℕ, 0 < M → auxDef_3523 M₁ M₂ h_step_26023 g n ∣ M →
      ∀ d : ℕ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
        finrank ℚ L = d → ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
          2 * logHeight y ≤ (g + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| +
            auxDef_1709 C₁ C₈ g n M d := by
  obtain ⟨hM₁, h_step_9445⟩ := h₁ g hg2 (auxDef_2122 g n)
  obtain ⟨hM₂, halg⟩ := h₂ g hg2
  obtain ⟨h_step_11977, h_step_6366⟩ := h₈ g hg2
  refine ⟨by unfold auxDef_3523; positivity, fun M h_step_52482 hM d τ hτ L _ _ i y hd hy => ?_⟩
  unfold auxDef_3523 at hM
  have d₁ : M₁ g (auxDef_2122 g n) ∣ M := Dvd.dvd.trans ⟨M₂ g * h_step_26023 g, by ring⟩ hM
  have d₂ : M₂ g ∣ M := Dvd.dvd.trans ⟨M₁ g (auxDef_2122 g n) * h_step_26023 g, by ring⟩ hM
  have h_step_54986 : h_step_26023 g ∣ M := Dvd.dvd.trans ⟨M₁ g (auxDef_2122 g n) * M₂ g, by ring⟩ hM
  set q : ℝ := ((n : ℝ) + 1) * g + 1 with hq
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have aux_sym_1386 : 1 ≤ q := by rw [hq]; nlinarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set ε : ℝ := 1 / ((n : ℝ) + 1) with h_step_14735
  set η : ℝ := 1 / q with h_step_55017
  have hε : 0 < ε := by positivity
  have aux_sym_6897 : 0 ≤ η := by positivity
  have hη : η * (g + ε) ≤ ε := by
    rw [h_step_55017, h_step_14735, hq]
    apply le_of_eq
    field_simp
  obtain ⟨L', _, _, _, i', w, hi', hw⟩ := halg M h_step_52482 d₂ τ hτ L i y hy
  have hy' : ringHomComplexDef_4 i' (matrixComplexDef_138 M τ) (algebraMap L L' ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi']
    rfl
  have a₁ := h_step_9445 M h_step_52482 d₁ τ hτ L L' i' y w hy' hw
  have a₈ := h_step_6366 M h_step_52482 h_step_54986 (auxDef_3247 g n) τ hτ L L' i' y w hy' hw
  rw [hd] at a₁ a₈
  have e₁ : 1 / ((auxDef_2122 g n : ℕ) + 1 : ℝ) = η / (2 * (g + 1)) := by
    rw [aux_eq_lem_2001, h_step_55017, hq]
    field_simp
  have e₈ : 1 / ((auxDef_3247 g n : ℕ) + 1 : ℝ) = η / 2 := by
    rw [aux_eq_lem_13740, h_step_55017, hq]
    field_simp
  rw [e₁] at a₁
  rw [e₈] at a₈
  have ha₁ := mul_le_mul_of_nonneg_left a₁ hg
  have hε₁ : (g : ℝ) * (η / (2 * (g + 1))) ≤ η / 2 := by
    rw [mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  set K : ℝ := (C₈ g (auxDef_3247 g n) M d : ℝ) + g * (C₁ g (auxDef_2122 g n) M d : ℝ)
    with hK
  have h_step_7688 : (2 - η) * logHeight y ≤ g * Real.log |(discr L : ℝ)| + K := by
    have h0 := logHeight_nonneg y
    nlinarith
  have key := aux_le_lem_7323 (log_le_lem_384 L) hg hε aux_sym_6897 hη h_step_7688
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  rw [abs_of_nonneg hK0] at key
  have : (auxDef_1709 C₁ C₈ g n M d : ℝ) = 2 * K := by
    rw [hK]
    unfold auxDef_1709
    push_cast
    ring
  rw [this]
  exact key

theorem aux_lem_4629 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ h_step_26023 : ℕ → ℕ}
    {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ} (h₁ : auxDef_11085 M₁ C₁) (h₂ : auxDef_8392 M₂)
    (h₈ : auxDef_11753 h_step_26023 C₈) (hd : matrixComplexDef_21) :
    numberFieldMatrixFinrankDef_7 (auxDef_13071 M₁ M₂ h_step_26023) (auxDef_13170 C₁ C₈) := by
  intro g n
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g
    · refine ⟨by simp [auxDef_13071], fun M _ _ d τ _ L _ _ i y _ _ => ?_⟩
      rw [logHeight_eq_zero_of_subsingleton]
      have := log_le_lem_384 L
      simp only [auxDef_13170, ↓reduceIte]
      push_cast
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      nlinarith
    · obtain ⟨hpos, h2⟩ := number_field_matrix_le_lem_11 h₁ h₂ h₈ 2 le_rfl n
      simp only [auxDef_13071, auxDef_13170, one_ne_zero, ↓reduceIte]
      refine ⟨hpos, fun M hM hdvd d τ hτ L _ _ i y aux_sym_8921 hy => ?_⟩
      have hD := log_le_lem_384 L
      have aux_sym_9176 : (0 : ℝ) ≤ (auxDef_1709 C₁ C₈ 2 n M d : ℝ) := Nat.cast_nonneg _
      by_cases hy0 : y = 0
      · rw [hy0, logHeight_zero]
        have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        push_cast
        nlinarith
      obtain ⟨hs, aux_sym_8200⟩ := hd M τ hM hτ
      obtain ⟨κ, hκ⟩ := hy
      set Y : aux_sym_10374 2 M → L :=
        (fun q : aux_sym_10374 1 M × aux_sym_10374 1 M => y q.1 * y q.2) ∘
          auxDef_11128 M with hY
      have hY' : ringHomComplexDef_4 i (matrixComplexDef_138 M (matrixComplexDef_90 τ)) Y := by
        refine ⟨κ ^ 2, funext fun c => ?_⟩
        rw [aux_sym_8200 c, hκ]
        simp only [hY, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      have hb := h2 M hM hdvd d (matrixComplexDef_90 τ) hs L i Y aux_sym_8921 hY'
      have hh : logHeight Y = 2 * logHeight y := by
        rw [hY, logHeight_comp_equiv, logHeight_fun_mul_eq hy0 hy0]
        ring
      rw [hh] at hb
      have hε0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      push_cast at hb ⊢
      nlinarith
  · have hg0 : g ≠ 0 := by omega
    have hg1 : g ≠ 1 := by omega
    simp only [auxDef_13071,     auxDef_13170, hg0, hg1, ↓reduceIte]
    exact number_field_matrix_le_lem_11           h₁ h₂ h₈ g hg n

private lemma computable_lem_405 : Primrec₂ auxDef_2122 := by
  have : Primrec fun p : ℕ × ℕ => 2 * (p.1 + 1) * ((p.2 + 1) * p.1 + 1) - 1 :=
    Primrec.nat_sub.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp Primrec.fst))
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) Primrec.fst)))
      (Primrec.const 1)
  exact this.of_eq fun p => rfl

private lemma computable_lem_327 : Primrec₂ auxDef_3247 := by
  have : Primrec fun p : ℕ × ℕ => 2 * ((p.2 + 1) * p.1 + 1) - 1 :=
    Primrec.nat_sub.comp
      (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) Primrec.fst)))
      (Primrec.const 1)
  exact this.of_eq fun p => rfl

private lemma computable_lem_231 {M₁ : ℕ → ℕ → ℕ} {M₂ h_step_26023 : ℕ → ℕ} (h₁ : Computable₂ M₁)
    (h₂ : Computable M₂) (h₈ : Computable h_step_26023) : Computable₂ (auxDef_3523 M₁ M₂ h_step_26023) := by
  have a : Computable fun p : ℕ × ℕ => M₁ p.1 (auxDef_2122 p.1 p.2) :=
    h₁.comp Computable.fst (computable_lem_405.to_comp)
  have b : Computable fun p : ℕ × ℕ => M₂ p.1 := h₂.comp Computable.fst
  have c : Computable fun p : ℕ × ℕ => h_step_26023 p.1 := h₈.comp Computable.fst
  exact (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp a b) c).of_eq fun p => rfl

private lemma computable_eq_lem_5 (k : ℕ) : Computable fun p : ℕ × ℕ => decide (p.1 = k) :=
  (PrimrecRel.decide (Primrec.eq (α := ℕ)) |>.comp Primrec.fst (Primrec.const k)).to_comp

theorem computable_lem_411 {M₁ : ℕ → ℕ → ℕ} {M₂ h_step_26023 : ℕ → ℕ} (h₁ : Computable₂ M₁)
    (h₂ : Computable M₂) (h₈ : Computable h_step_26023) : Computable₂ (auxDef_13071 M₁ M₂ h_step_26023) := by
  have L := computable_lem_231 h₁ h₂ h₈
  have L2 : Computable fun p : ℕ × ℕ => auxDef_3523 M₁ M₂ h_step_26023 2 p.2 :=
    L.comp (Computable.const 2) Computable.snd
  have e := Computable.cond (computable_eq_lem_5 0) (Computable.const 1)
    (Computable.cond (computable_eq_lem_5 1) L2 L)
  refine e.of_eq fun p => ?_
  unfold auxDef_13071
  by_cases h0 : p.1 = 0 <;> by_cases h1 : p.1 = 1 <;> simp_all

theorem computable_lem_401 {C₁ C₈ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (h₁ : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (h₈ : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₈ x.1 x.2.1 x.2.2.1 x.2.2.2) :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => auxDef_13170 C₁ C₈ x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have two : ∀ {g : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable g →
      Computable fun x : ℕ × ℕ × ℕ × ℕ => auxDef_1709 C₁ C₈ (g x) x.2.1 x.2.2.1 x.2.2.2 := by
    intro g hg
    have n := (Computable.fst.comp Computable.snd : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.1)
    have M := (Computable.fst.comp (Computable.snd.comp Computable.snd) :
      Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1)
    have d := (Computable.snd.comp (Computable.snd.comp Computable.snd) :
      Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2)
    have h_step_30932 : Computable fun x : ℕ × ℕ × ℕ × ℕ => auxDef_3247 (g x) x.2.1 :=
      computable_lem_327.to_comp.comp hg n
    have i₁ : Computable fun x : ℕ × ℕ × ℕ × ℕ => auxDef_2122 (g x) x.2.1 :=
      computable_lem_405.to_comp.comp hg n
    have h_step_28687 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₈ (g x) (auxDef_3247 (g x) x.2.1) x.2.2.1 x.2.2.2 :=
      h₈.comp (hg.pair (h_step_30932.pair (M.pair d)))
    have c₁ : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ (g x) (auxDef_2122 (g x) x.2.1) x.2.2.1 x.2.2.2 :=
      h₁.comp (hg.pair (i₁.pair (M.pair d)))
    exact (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Primrec.nat_add.to_comp.comp h_step_28687 (Primrec.nat_mul.to_comp.comp hg c₁))).of_eq fun x => rfl
  have aux_sym_6713 : Computable fun x : ℕ × ℕ × ℕ × ℕ => decide (x.1 = 0) :=
    (PrimrecRel.decide (Primrec.eq (α := ℕ)) |>.comp Primrec.fst (Primrec.const 0)).to_comp
  have g1 : Computable fun x : ℕ × ℕ × ℕ × ℕ => decide (x.1 = 1) :=
    (PrimrecRel.decide (Primrec.eq (α := ℕ)) |>.comp Primrec.fst (Primrec.const 1)).to_comp
  have e := Computable.cond aux_sym_6713 (Computable.const 0)
    (Computable.cond g1 (two (Computable.const 2)) (two Computable.fst))
  refine e.of_eq fun x => ?_
  unfold auxDef_13170
  by_cases h0 : x.1 = 0 <;> by_cases h1 : x.1 = 1 <;> simp_all

theorem of_computable_lem_5 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ h_step_26023 : ℕ → ℕ}
    {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ} (h_step_52385 : Computable₂ M₁)
    (h_step_14357 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (h_step_34146 : Computable M₂) (h_step_25621 : Computable h_step_26023)
    (h_step_38574 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₈ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (h₁ : auxDef_11085 M₁ C₁) (h₂ : auxDef_8392 M₂) (h₈ : auxDef_11753 h_step_26023 C₈)
    (hd : matrixComplexDef_21) : computableDef_2 :=
  ⟨_, _, computable_lem_411 h_step_52385 h_step_34146 h_step_25621, computable_lem_401 h_step_14357 h_step_38574,
    aux_lem_4629 h₁ h₂ h₈ hd⟩

end aux_sym_5167.aux_sym_6953
