module
public import Proofs.Measure.MeasureLogSqrt18
public import Proofs.Measure.MeasureLogSqrt16
public import Proofs.Measure.MeasureDistNnreal16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

def logSqrtCardDef_11 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e aux_sym_1409 S₁ h_step_27043 z : ℝ} {R₀ : ℕ} {Θ h_step_38513 US zc : ℝ} {ε : ℝ},
    aux_sym_25 h η β r k₀ → aux_sym_7357.auxDef_12108 sc →
    ∀ s : AuxNs259.AuxNs5245 w sc h η β r Φ q q₁ h_step_51540 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    AuxNs207.AuxStruct74 aux_sym_1409 S₁ h_step_27043 → Real.log q ≤ z → h_step_38513 ≤ Real.log q → 1 ≤ z →
    aux_sym_9400 h * aux_sym_3513 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (aux_sym_637 β r + 1) + C * Real.sqrt (aux_sym_637 β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * aux_sym_3513 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (aux_sym_637 β r + 1) ≤ S₁ → aux_sym_3513 β r * (aux_sym_637 β r + 1) ^ 2 * D ≤ aux_sym_1409 / 10 ^ 10 →
    AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc δ δ₁ o e Λ →
    10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (q' : ℝ) →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.AuxNs3805 sc q ((h_step_51540 α).aux_sym_3831 h η),
      aux_sym_7087 s.y (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
      ∀ J' : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc q' ((auxDef_6766 (β := β) h η h_step_51540 x).aux_sym_3831 h η),
        aux_sym_7087 (auxDef_9483 h q' R₀ (aux_decl_291 (β := β) s.y)) (AuxStruct302.aux_decl_151 fun x => (J' x).toAuxStruct96.toAuxStruct302)
          ((C * ε + C * aux_sym_7357.aux_decl_302 sc 7 + C * η * Real.sqrt (r * Θ) + C * Real.sqrt (aux_sym_637 β r + 1) * o + C * h_step_27043) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) + C * (Real.sqrt (aux_sym_637 β r + 1) * (o + h_step_27043) + 1 / (aux_sym_9400 h * aux_sym_3513 β r) + aux_sym_7357.aux_decl_302 sc 7))

set_option maxHeartbeats 800000 in
theorem aux_lem_10717 : logSqrtCardDef_11 := by
  obtain ⟨c₁, C₁, hI⟩ := aux_lem_10786
  obtain ⟨C₂, hC₂, hL⟩ := AuxNs6707.log_sqrt_le_lem_89
  refine ⟨max c₁ 2000, 4 * C₂ + max C₁ 0 + 10, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ h_step_51540 k₀ D R o ν lo U δ δ₁ S Λ e aux_sym_1409 S₁ h_step_27043 z R₀ Θ h_step_38513 US zc ε
    hN hT s hq h_step_5398 h_step_10213 hz h_step_23366 aux_sym_10234 hR₀ h_step_52922 hS₁ hD h_step_5876 h_step_9267 J hε J'
  set C : ℝ := 4 * C₂ + max C₁ 0 + 10 with hC
  have h_step_43606 : C₁ ≤ C := by have := le_max_left C₁ 0; linarith
  have h_step_30673 : C₂ ≤ C := by have := le_max_right C₁ 0; linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_32195 := h_step_5876.env
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
  have h_step_23650 : 1 ≤ h := le_trans (one_le_pow₀ aux_sym_9572) h_step_32195.aux_sym_10381
  have hρ : (aux_sym_3513 β r : ℝ) = aux_sym_637 β r + 2 * r := by unfold aux_sym_3513; push_cast; ring
  have h_step_36804 : (1 : ℝ) ≤ aux_sym_3513 β r := by rw [hρ]; have := (Nat.cast_nonneg (aux_sym_637 β r) : (0 : ℝ) ≤ _); linarith
  have ht : (0 : ℝ) < aux_sym_9400 h * aux_sym_3513 β r := mul_pos (by unfold aux_sym_9400; linarith) (by linarith)
  set t : ℝ≥0 := Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r) with h_step_26333
  have h_step_41314 : (t : ℝ) = aux_sym_9400 h * aux_sym_3513 β r := Real.coe_toNNReal _ ht.le
  have h_step_12154 : 0 < t := Real.toNNReal_pos.mpr ht
  have aux_sym_2202 : auxDef_4804 auxDef_8627 (0, 1) := ⟨by simp, fun v => by fin_cases v <;> norm_num [auxDef_8627]⟩
  obtain ⟨X₀, -, -, h_step_36059, -⟩ := aux_lem_31689 (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have h_step_13855 : 0 ≤ ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) := le_trans dist_nonneg (hε X₀ h_step_36059)
  have ho : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := s.rat X₀ h_step_36059
    exact le_trans dist_nonneg hu
  have hδr : 0 ≤ h_step_27043 := le_trans (by have := h_step_10213.fld_2679; positivity) h_step_10213.fld_1423
  have hW : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * (aux_sym_637 β r + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)) (Fin (aux_sym_637 β r + 1)), Fintype.card_fin]; push_cast; ring
  have h_step_22832 : Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) =
      Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt (aux_sym_637 β r + 1) := by
    rw [hW, Real.sqrt_mul (Nat.cast_nonneg _)]
  have h_step_25060 : 0 ≤ ε * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by
    rw [h_step_22832, ← mul_assoc]; exact mul_nonneg h_step_13855 (Real.sqrt_nonneg _)
  have hwt : ∀ l : Fin (aux_sym_637 β r + 1), (nnrealDef_89 β r l : ℝ) ≤ 1 := by
    intro l
    have : nnrealDef_89 β r l ≤ 1 := by
      unfold nnrealDef_89
      refine div_le_one_of_le₀ ?_ (by positivity)
      exact_mod_cast (show aux_sym_637 β r - (l : ℕ) + r ≤ aux_sym_3513 β r by unfold aux_sym_3513; omega)
    exact_mod_cast this
  have h_step_48818 : Real.sqrt (∑ l : Fin (aux_sym_637 β r + 1),
      ((nnrealDef_89 β r l : ℝ) * (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1))))) ^ 2) ≤
      ε * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨h_step_25060, ?_⟩
    calc ∑ l : Fin (aux_sym_637 β r + 1), ((nnrealDef_89 β r l : ℝ) * (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1))))) ^ 2
        ≤ ∑ _l : Fin (aux_sym_637 β r + 1), (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) ^ 2 := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _)
            (pow_le_one₀ (NNReal.coe_nonneg _) (hwt l))
      _ = (ε * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), hW]
          push_cast; ring
  have hw : aux_sym_7087 (aux_decl_291 (β := β) s.y) (aux_decl_291 (β := β) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302))
      (ε * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))) := by
    have h0 : aux_sym_7087 (aux_decl_291 (β := β) s.y) (aux_decl_291 (β := β) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)) _ :=
      aux_sym_7087.aux_sym_254 _ (aux_sym_7087.aux_decl_151 fun l : Fin (aux_sym_637 β r + 1) => aux_sym_7087.smul (nnrealDef_89 β r l) hε)
    intro X hX
    exact (h0 X hX).trans h_step_48818
  have h_step_22640 : (aux_sym_3513 β r : ℝ) ≠ 0 := by linarith
  have h_step_3829 : ∀ i : Fin 3, aux_sym_7087 (aux_sym_9018 (β := β) (some (auxDef_8627 i)) q' (aux_decl_291 (β := β) s.y))
      (aux_sym_9018 (β := β) (some (auxDef_8627 i)) q' (aux_decl_291 (β := β) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)))
      (ε * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))) := by
    intro i
    have h3 := aux_sym_7087.smul ((aux_sym_3513 β r : ℝ≥0)⁻¹)
      (aux_sym_86.of_zmod_nnreal_lem_5 (q' := fun _ : aux_sym_4585 Φ β r => q') (some (auxDef_8627 i)) (2 * r : ℝ≥0)
        (aux_sym_7087.smul (aux_sym_3513 β r : ℝ≥0) hw))
    intro X hX
    refine (h3 X hX).trans (le_of_eq ?_)
    push_cast
    exact inv_mul_cancel_left₀ h_step_22640 _
  set R₀' : ℕ := max R₀ (⌈aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2⌉₊ + 2) with h_step_30779
  have h_step_14898 : R₀ ≤ R₀' := le_max_left _ _
  have h_step_36435 : 100 ≤ h * sc.T := by nlinarith
  have aux_sym_7803 : (h * sc.T) ^ 2 ≤ sc.G :=
    le_trans (pow_le_pow_right₀ (by linarith) (by have := le_max_right c₁ 2000; omega)) h_step_32195.fld_2759
  have h_step_298 : 100 * (h * sc.T) ≤ sc.G :=
    calc 100 * (h * sc.T) ≤ (h * sc.T) * (h * sc.T) :=
          mul_le_mul_of_nonneg_right h_step_36435 (by linarith)
      _ = (h * sc.T) ^ 2 := by ring
      _ ≤ sc.G := aux_sym_7803
  have aux_sym_4939 : 1 ≤ sc.G := by linarith
  have h_step_4301 : (r : ℝ) ≤ aux_sym_637 β r := by
    unfold aux_sym_637
    refine le_trans ?_ (Nat.le_ceil _)
    rw [le_div_iff₀ hN.fld_2271]
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have := mul_le_mul_of_nonneg_left hN.fld_1526 hr0
    linarith
  have h_step_36657 : 1 ≤ Θ := le_trans (by linarith) h_step_5876.fld_2346
  have aux_sym_7601 : Θ ≤ sc.T :=
    le_trans (le_self_pow₀ h_step_36657 (by have := le_max_right c₁ 2000; omega)) h_step_32195.fld_1300
  have h_step_46069 : Θ ^ (2000 : ℕ) ≤ sc.T :=
    le_trans (pow_le_pow_right₀ h_step_36657 (le_max_right c₁ 2000)) h_step_32195.fld_1300
  have h_step_10300 : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h0 : 0 ≤ Θ := by linarith
    have e : (1 / 2000 : ℝ) = ((2000 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [e]
    calc Θ = (Θ ^ (2000 : ℕ)) ^ (((2000 : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast h0 (by norm_num)).symm
      _ ≤ sc.T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h_step_46069 (by positivity)
  have h_step_23486 : 2 * Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 := h_step_5876.aux_sym_9825
    have h2 := h_step_5876.log_fld_14
    have h3 := h_step_5876.fld_2164
    have h4 := h_step_5876.aux_sym_7790
    have h5 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
    linarith
  have h_step_46942 : aux_sym_9400 h * aux_sym_3513 β r ≤ 5 * (h * sc.T) := by
    rw [hρ]; unfold aux_sym_9400
    have hx : (aux_sym_637 β r : ℝ) + 2 * r ≤ 3 * sc.T := by linarith [h_step_5876.fld_2346]
    have := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ h)
    linarith
  have hR1 : aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2 + 2 ≤ (R₀' : ℝ) := by
    rw [h_step_30779, Nat.cast_max]
    refine le_max_of_le_right ?_
    push_cast
    linarith [Nat.le_ceil (aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2)]
  have h_step_2433 : (R₀' : ℝ) ≤ sc.G ^ 4 := by
    rw [h_step_30779, Nat.cast_max]
    have aux_sym_4670 : sc.G ≤ sc.G ^ 4 := le_self_pow₀ aux_sym_4939 (by norm_num)
    refine max_le (by linarith) ?_
    push_cast
    have hx0 : 0 ≤ aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2 := by positivity
    have := Nat.ceil_lt_add_one hx0
    have ha : aux_sym_9400 h * aux_sym_3513 β r ≤ sc.G := by linarith
    have hx1 : aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    have aux_sym_7114 : sc.G ≤ sc.G ^ 3 := le_self_pow₀ aux_sym_4939 (by norm_num)
    have h_step_51804 : 2 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have aux_sym_7858 : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
    have aux_sym_755 : sc.G * sc.G ^ 3 = sc.G ^ 4 := by ring
    linarith
  set A : ℝ := R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁ with hA
  have hs1 : 0 ≤ Real.sqrt (aux_sym_637 β r + 1) := Real.sqrt_nonneg _
  have h_step_8222 : (0 : ℝ) ≤ aux_sym_637 β r + 1 := by positivity
  have h_step_33277 : C₂ * aux_sym_3513 β r * A * (aux_sym_637 β r + 1) ≤ S₁ := by
    have hS1 := h_step_10213.fld_2679
    rcases le_or_gt 0 A with h_step_37854 | h_step_37854
    · have aux_sym_9176 : 0 ≤ C := by linarith [le_max_right C₁ 0]
      have h2 : 0 ≤ aux_sym_3513 β r * A * (aux_sym_637 β r + 1) := by
        have : (0 : ℝ) ≤ aux_sym_3513  β r := by linarith
        exact mul_nonneg (mul_nonneg this h_step_37854) h_step_8222
      have := mul_le_mul_of_nonneg_right h_step_30673 h2
      linarith
    · have h_step_26751 : (0 : ℝ) < aux_sym_3513 β r := by linarith
      have := mul_le_mul_of_nonneg_right
        (mul_neg_of_pos_of_neg (mul_pos hC₂       h_step_26751) h_step_37854).le h_step_8222
      linarith
  have h_step_33797 : C₂ * A * (aux_sym_637 β r + 1) ≤ (R₀ : ℝ) / (t : ℝ) := by
    rw [h_step_41314, le_div_iff₀ ht]
    have hB : 0 ≤ C * Real.sqrt (aux_sym_637 β r + 1) * (o + 1) := by
      have : 0 ≤ C := by linarith
      positivity
    rcases le_or_gt 0 A with h_step_37854 | h_step_37854
    · have h2 : 0 ≤ A * (aux_sym_637 β r + 1) := mul_nonneg h_step_37854 h_step_8222
      have k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_30673 h2) ht.le
      have aux_sym_5555 := mul_nonneg ht.le hB
      linarith
    · have k := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_neg_of_pos_of_neg hC₂ h_step_37854).le h_step_8222) ht.le
      have : 0 ≤ (R₀ : ℝ) := Nat.cast_nonneg _
      linarith
  have aux_sym_7472 := fun i => hL (q' := q') hN s.rat ho h_step_10213 hz aux_sym_10234 h_step_33277 hD h_step_33797 i
  have hc1 : aux_sym_7087 (auxDef_9483 h q' R₀ (aux_decl_291 (β := β) s.y)) (auxDef_9483 h q' R₀' (aux_decl_291 (β := β) s.y))
      (4 * (C₂ * (Real.sqrt (aux_sym_637 β r + 1) * (o + h_step_27043))) + 4 / t) :=
    of_nnreal_lem_19 aux_injective_lem_52 aux_sym_2202 (by norm_num) h_step_12154 h_step_14898 _ aux_sym_7472
  have aux_sym_514 : aux_sym_7087 (auxDef_9483 h q' R₀' (aux_decl_291 (β := β) s.y))
      (auxDef_9483 h q' R₀' (aux_decl_291 (β := β) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)))
      (ε * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) + 2 / t) :=
    aux_sym_7087.aux_sym_5632 aux_injective_lem_52 aux_sym_2202 (by norm_num) h_step_12154 R₀' h_step_3829
  have h_step_27071 : AuxNs1240 c₁ Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 :=
    { h_step_5876 with
      env := aux_sym_5838.aux_sym_6649.mono (le_max_left c₁ 2000) h_step_5876.env
      fld_2500 := le_rfl
      fld_2953 := le_rfl
      fld_2075 := le_rfl
      aux_sym_3324 := le_rfl
      fld_2153 := le_rfl }
  have h_step_26800 : sc.T ^ C₁ ≤ (q' : ℝ) := le_trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 h_step_43606) h_step_5398
  have hUS : Real.log q ≤ US := by
    have h1 := h_step_5876.aux_sym_9825
    have h2 := h_step_5876.log_fld_14
    have h3 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
    have h4 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
    linarith only [hz, h1, h2, h3, h4]
  have hc3 := hI (Q := q) (Q' := q') (R₀ := R₀') hN h_step_27071 s.fld_1735 s.fld_497 s.fld_2099 s.fld_1798 hq h_step_26800
    h_step_23366 hUS h_step_9267 h_step_23486 hR1 h_step_2433 J J'
  intro X hX
  have d1 := hc1 X hX
  have d2 := aux_sym_514 X hX
  have d3 := hc3 X hX
  clear hc1 aux_sym_514 hc3 aux_sym_7472 h_step_3829 hw hε hI hL h_step_27071
  have aux_sym_9176 : 0 ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
  have h_step_40939 : 0 ≤ aux_sym_7357.aux_decl_302 sc 7 := by unfold aux_sym_7357.aux_decl_302; positivity
  have h_step_12165 : 0 ≤ Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := Real.sqrt_nonneg _
  have h_step_50033 : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.fld_2681.le (Real.sqrt_nonneg _)
  have hinv : 0 < 1 / (aux_sym_9400 h * aux_sym_3513 β r) := one_div_pos.mpr ht
  have dt := dist_triangle4 ((auxDef_9483 h q' R₀ (aux_decl_291 (β := β) s.y)).Y X)
    ((auxDef_9483 h q' R₀' (aux_decl_291 (β := β) s.y)).Y X)
    ((auxDef_9483 h q' R₀' (aux_decl_291 (β := β) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302))).Y X)
    ((AuxStruct302.aux_decl_151 fun x => (J' x).toAuxStruct96.toAuxStruct302).Y X)
  rw [h_step_41314] at d1 d2
  have aux_sym_5336 : 4 * (C₂ * (Real.sqrt (aux_sym_637 β r + 1) * (o + h_step_27043))) ≤ C * (Real.sqrt (aux_sym_637 β r + 1) * (o + h_step_27043)) := by
    have hX : 0 ≤ Real.sqrt (aux_sym_637 β r + 1) * (o + h_step_27043) := by positivity
    have h4 : 4 * C₂ ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
    have := mul_le_mul_of_nonneg_right h4 hX
    linarith only [this]
  have aux_sym_5555 : C₁ * (1 / (aux_sym_9400 h * aux_sym_3513 β r)) + 6 * (1 / (aux_sym_9400 h * aux_sym_3513 β r)) ≤ C * (1 / (aux_sym_9400 h * aux_sym_3513 β r)) := by
    have aux_sym_10106 : C₁ + 6 ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
    have := mul_le_mul_of_nonneg_right aux_sym_10106 hinv.le
    linarith only [this]
  have aux_sym_9620 : 4 / (aux_sym_9400 h * aux_sym_3513 β r) = 4 * (1 / (aux_sym_9400 h * aux_sym_3513 β r)) := by ring
  have aux_sym_1492 : 2 / (aux_sym_9400 h * aux_sym_3513 β r) = 2 * (1 / (aux_sym_9400 h * aux_sym_3513 β r)) := by ring
  have aux_sym_5202 : C₁ / (aux_sym_9400 h * aux_sym_3513 β r) = C₁ * (1 / (aux_sym_9400 h * aux_sym_3513 β r)) := by ring
  have aux_sym_3657 : ε * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) ≤ C * ε * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by
    rw [mul_assoc]
    have h_step_16677 : 1 ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
    have := mul_le_mul_of_nonneg_right h_step_16677 h_step_25060
    linarith only [this]
  have aux_sym_9236 : C₁ * aux_sym_7357.aux_decl_302 sc 7 ≤ C * aux_sym_7357.aux_decl_302 sc 7 := mul_le_mul_of_nonneg_right h_step_43606 h_step_40939
  have aux_sym_4183 : C₁ * η * Real.sqrt (r * Θ) ≤ C * η * Real.sqrt (r * Θ) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right h_step_43606 h_step_50033
  have aux_sym_7150 : 0 ≤ (C * Real.sqrt (aux_sym_637 β r + 1) * o + C * h_step_27043) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by
    positivity
  have aux_sym_9378 : (C₁ * aux_sym_7357.aux_decl_302 sc 7 + C₁ * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) ≤
      (C * aux_sym_7357.aux_decl_302 sc 7 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) :=
    mul_le_mul_of_nonneg_right (by linarith only [aux_sym_9236, aux_sym_4183]) h_step_12165
  calc dist _ _ ≤ _ := dt
    _ ≤ _ := add_le_add (add_le_add d1 d2) d3
    _ ≤ _ := by linarith only [aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_7150, aux_sym_9378, aux_sym_9620, aux_sym_1492, aux_sym_5202, h_step_40939, hinv, aux_sym_9176, h_step_12165, h_step_25060, h_step_50033, h_step_43606]

end aux_sym_10207.AuxNs200
