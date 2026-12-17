module
public import Proofs.Measure.MeasureExpLog14
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.Measure.MeasureDistLogEq5
public import Proofs.General.SqrtLe10
import Proofs.Topology.EventuallyFilterDistDefs3
import Proofs.Topology.SubgroupFilterDistLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6707

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

theorem aux_lem_11380 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {y : AuxStruct302 w Γ} {R D o : ℝ} (h : AuxNs243 y R D o) :
    AuxNs5581 y R o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.range, hd⟩

theorem log_le_lem_544 {aux_sym_1409 S₁ δ : ℝ} (hr : AuxStruct74 aux_sym_1409 S₁ δ) (B P E : ℝ) (hP : 0 ≤ P) :
    ∃ S S₂ : ℝ, AuxStruct74 S S₂ δ ∧ S₁ ≤ S₂ ∧ B ≤ S₂ ∧
      P * E + P * (S₂ ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by
  set S₂ : ℝ := max S₁ B with hS₂
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.fld_2679
  have h1 : S₁ ≤ S₂ := le_max_left _ _
  have h_step_21749 : 1 ≤ S₂ := by linarith
  set A : ℝ := 10 ^ 10 * P * max E 0 + 2 * 10 ^ 10 * P * S₂ ^ 6 + S₂ ^ 4 + 10 ^ 6 with hA
  have h_step_4308 : 0 ≤ max E 0 := le_max_right _ _
  have h_step_23579 : 0 ≤ S₂ ^ 6 := by positivity
  have h_step_36498 : 0 ≤ P * max E 0 := mul_nonneg hP h_step_4308
  have h_step_32314 : 0 ≤ P * S₂ ^ 6 := mul_nonneg hP h_step_23579
  have h_step_55556 : (10 : ℝ) ^ 6 ≤ A := by rw [hA]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ S₂) 4]
  have hA1 : 1 ≤ A := by linarith
  have aux_sym_9466 : S₂ ^ 4 ≤ A := by rw [hA]; nlinarith
  have h_step_4384 : S₂ ≤ S₂ ^ 4 := by
    calc S₂ = S₂ ^ 1 := (pow_one _).symm
      _ ≤ S₂ ^ 4 := pow_le_pow_right₀ h_step_21749 (by norm_num)
  refine ⟨A ^ 2, S₂, ⟨?_, ?_, ?_, ?_, ?_, hr.fld_2776, ?_⟩, h1, le_max_right _ _, ?_⟩
  · nlinarith
  · linarith
  · nlinarith
  · have : S₂ ^ 8 = (S₂ ^ 4) ^ 2 := by ring
    rw [this]
    exact pow_le_pow_left₀ (by positivity) aux_sym_9466 2
  · calc 1 / S₂ ≤ 1 / S₁ := one_div_le_one_div_of_le (by linarith) h1
      _ ≤ δ := hr.fld_1423
  · obtain ⟨ω, -, -, hω, -⟩ := aux_sym_9833.log_sum_iff_lem (x := max (10 ^ 6) ((A ^ 2) ^ 140)) (le_max_left _ _)
    exact ⟨ω, le_trans (le_max_right _ _) hω⟩
  · have h_step_46586 : Real.log A ≤ A := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < A)
      linarith
    have aux_sym_5417 : Real.log (A ^ 2) ≤ 2 * A := by
      rw [Real.log_pow]; push_cast; linarith
    have h_step_46413 : 0 ≤ Real.log (A ^ 2) := Real.log_nonneg (by nlinarith)
    have e1 : P * E ≤ P * max E 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hP
    have e2 : P * (S₂ ^ 6 * Real.log (A ^ 2)) ≤ (P * S₂ ^ 6) * (2 * A) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left aux_sym_5417 h_step_32314
    have aux_sym_7858 : 10 ^ 10 * (P * max E 0) ≤ A := by rw [hA]; nlinarith
    have aux_sym_755 : 2 * 10 ^ 10 * (P * S₂ ^ 6) ≤ A := by rw [hA]; nlinarith
    have aux_sym_6595 : 10 ^ 10 * (P * max E 0) ≤ A ^ 2 := by nlinarith
    have aux_sym_8197 : 10 ^ 10 * ((P * S₂ ^ 6) * (2 * A)) ≤ A ^ 2 := by nlinarith
    nlinarith

theorem sum_le_lem_372 (β : ℝ) (r : ℕ) : ∑ l : Fin (aux_sym_637 β r + 1), (nnrealDef_89 β r l : ℝ) ≤ (aux_sym_637 β r : ℝ) + 1 := by
  have h1 : ∀ l : Fin (aux_sym_637 β r + 1), (nnrealDef_89 β r l : ℝ) ≤ 1 := by
    intro l
    have hρ : (0 : ℝ) < (aux_sym_3513 β r : ℝ) ∨ (aux_sym_3513 β r : ℝ) = 0 := by
      rcases Nat.eq_zero_or_pos (aux_sym_3513 β r) with h | h
      · right; simp [h]
      · left; exact_mod_cast h
    unfold nnrealDef_89
    push_cast
    rcases hρ with hρ | hρ
    · rw [div_le_one hρ]
      have : (aux_sym_637 β r - (l : ℕ) + r : ℕ) ≤ aux_sym_3513 β r := by unfold aux_sym_3513; omega
      exact_mod_cast this
    · rw [hρ, div_zero]; norm_num
  calc ∑ l : Fin (aux_sym_637 β r + 1), (nnrealDef_89 β r l : ℝ) ≤ ∑ _l : Fin (aux_sym_637 β r + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun l _ => h1 l
    _ = (aux_sym_637 β r : ℝ) + 1 := by simp

theorem aux_eq_zero_lem_176 {w : aux_sym_9833.AuxNs1686} {Γ : Type} (c : Γ) {p : w.A.M.F} (hm : p.aux_sym_181 = 0)
    (hf : aux_sym_34 (fun _ : aux_sym_1797 => c) p) : p = 0 := by
  have h1 : aux_decl_921 (fun _ : aux_sym_1797 => c) p = p :=
    AuxNs6234.aux_eq_lem_5884 (aux_lem_5172 _).1 (aux_lem_5172 _).2 hf (fun v _ => le_rfl) (aux_sym_2604 _).ge
  rw [aux_eq_lem_8332] at h1
  rw [← h1]
  exact (aux_iff_lem_2107 _).1 (aux_lem_25551 w.A.prod hm)

theorem sqrt_of_log_card_lem {w : aux_sym_9833.AuxNs1686} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    [IsEmpty Φ] {q q' : ℕ} [NeZero q] [NeZero q'] {y : AuxStruct302 w (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q)}
    {R D o aux_sym_1409 S₁ h_step_27043 z aux_sym_6930 : ℝ} (hy : AuxNs243 y R D o) (ho : 0 ≤ o) (h_step_10213 : AuxNs207.AuxStruct74 aux_sym_1409 S₁ h_step_27043)
    (h_step_33797 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (aux_sym_637 β r + 1) ≤ aux_sym_6930)
    (v : AuxNs269) : AuxNs5581 (aux_sym_9018 (β := β) v q' (aux_decl_291 (β := β) y)) aux_sym_6930 (200 * (Real.sqrt (aux_sym_637 β r + 1) * (o + h_step_27043))) := by
  obtain ⟨X₀, -, -, h_step_36059, -⟩ := aux_lem_31689 (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have h_step_12408 : 0 ≤ R := by
    obtain ⟨u, hu, -⟩ := hy X₀ h_step_36059
    exact aux_sym_4249.aux_sym_1256.AuxNs57.IsRat.aux_le_lem_620 hu
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := h_step_10213.fld_2679
  have hδ : 0 ≤ h_step_27043 := le_trans (by positivity) h_step_10213.fld_1423
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have hs : 0 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) := Real.sqrt_nonneg _
  have hW : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
  have h_step_14898 : R ≤ aux_sym_6930 := by
    have e1 : 0 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁ := mul_nonneg hs hL
    have e2 : R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁ ≤
        200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (aux_sym_637 β r + 1) := by
      have aux_sym_7858 : 0 ≤ R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁ := by linarith
      have aux_sym_755 : (1 : ℝ) ≤ 200 * ((aux_sym_637 β r : ℝ) + 1) := by linarith
      nlinarith
    linarith
  have h_step_23859 : o ≤ 200 * (Real.sqrt (aux_sym_637 β r + 1) * (o + h_step_27043)) := by
    have hn : 1 ≤ Real.sqrt ((aux_sym_637 β r : ℝ) + 1) := by rw [Real.one_le_sqrt]; linarith
    have e1 : o + h_step_27043 ≤ Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * (o + h_step_27043) := le_mul_of_one_le_left (by linarith) hn
    linarith
  have hy' := AuxNs207.aux_lem_32701 hy h_step_14898 le_rfl h_step_23859
  have hy0 : y.Y X₀ = 0 := by
    have hX : X₀ = fun _ => default := funext fun _ => Subsingleton.elim _ _
    have hm := y.mean X₀ h_step_36059
    have hf := y.fix X₀ h_step_36059
    rw [hX] at hm hf ⊢
    exact aux_eq_zero_lem_176 _ hm hf
  intro X hX
  have h_step_17229 : (aux_sym_9018 (β := β) v q' (aux_decl_291 (β := β) y)).Y X = 0 := by
    have h_step_18364 : X = fun _ => default := funext fun _ => Subsingleton.elim _ _
    have hm := (aux_sym_9018 (β := β) v q' (aux_decl_291 (β := β) y)).mean X hX
    have hf := (aux_sym_9018 (β := β) v q' (aux_decl_291 (β := β) y)).fix X hX
    rw [h_step_18364] at hm hf ⊢
    exact aux_eq_zero_lem_176 _ hm hf
  obtain ⟨u, hu, hd⟩ := hy' X₀ h_step_36059
  refine ⟨u, hu.range, ?_⟩
  rw [h_step_17229, ← hy0]
  exact hd

theorem sqrt_of_log_card_lem_2 {w : aux_sym_9833.AuxNs1686} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] [Nonempty Φ] {q q' : ℕ} [NeZero q] [NeZero q'] {k₀ : ℤ}
    {y : AuxStruct302 w (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q)} {R D o aux_sym_1409 S₁ h_step_27043 z aux_sym_6930 : ℝ}
    (hN : aux_sym_25 h η β r k₀) (hy : AuxNs243 y R D o) (ho : 0 ≤ o) (h_step_10213 : AuxNs207.AuxStruct74 aux_sym_1409 S₁ h_step_27043)
    (hz : Real.log q ≤ z) (aux_sym_10234 : 1 ≤ z)
    (hS : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (aux_sym_637 β r + 1) ≤ S₁)
    (h_step_33797 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (aux_sym_637 β r + 1) ≤ aux_sym_6930)
    (i : Fin 3) : AuxNs5581 (aux_sym_9018 (β := β) (some (auxDef_8627 i)) q' (aux_decl_291 (β := β) y)) aux_sym_6930
      (200 * (Real.sqrt (aux_sym_637 β r + 1) * (o + h_step_27043))) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
  have h_step_30850 : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
  have hρ : ((aux_sym_3513 β r : ℕ) : ℝ) = aux_sym_637 β r + 2 * r := by unfold aux_sym_3513; push_cast; ring
  have h_step_36804 : (1 : ℝ) ≤ aux_sym_3513 β r := by rw [hρ]; linarith
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := h_step_10213.fld_2679
  have h_step_45509 : 0 < S₁ := by linarith
  have hδ : 0 < h_step_27043 := lt_of_lt_of_le (by positivity) h_step_10213.fld_1423
  have hδ1 : h_step_27043 ≤ 1 := h_step_10213.fld_2776
  have h_step_21803 : 1 ≤ h_step_27043 * S₁ := by
    have := h_step_10213.fld_1423
    rw [div_le_iff₀ h_step_45509] at this
    linarith
  have aux_sym_9303 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le h_step_45509]
    have := Real.exp_one_lt_d9
    linarith
  have hM1 : (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) := by
    have : 0 < Fintype.card (Φ × Fin (r + 1)) := Fintype.card_pos
    exact_mod_cast this
  obtain ⟨X₀, -, -, h_step_36059, -⟩ := aux_lem_31689 (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have h_step_12408 : 0 ≤ R := by
    obtain ⟨u, hu, -⟩ := hy X₀ h_step_36059
    exact aux_sym_4249.aux_sym_1256.AuxNs57.IsRat.aux_le_lem_620 hu
  have h_step_6503 : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((aux_sym_637 β r : ℝ) + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)) (Fin (aux_sym_637 β r + 1)), Fintype.card_fin]; push_cast; ring
  obtain ⟨M, h_step_20107⟩ : ∃ M : ℝ, M = (Fintype.card (Φ × Fin (r + 1)) : ℝ) := ⟨_, rfl⟩
  rw [← h_step_20107] at hS h_step_33797 hM1 h_step_6503
  obtain ⟨s, h_step_2211⟩ : ∃ s : ℝ, s = Real.sqrt (M * z) := ⟨_, rfl⟩
  rw [← h_step_2211] at hS h_step_33797
  have aux_sym_4074 : s ^ 2 = M * z := by rw [h_step_2211]; exact Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := by rw [h_step_2211]; exact Real.sqrt_nonneg _
  obtain ⟨σ, h_step_55035⟩ : ∃ σ : ℝ, σ = Real.sqrt (M * ((aux_sym_637 β r : ℝ) + 1) * z) := ⟨_, rfl⟩
  have h_step_39326 : 1 ≤ M * ((aux_sym_637 β r : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hM1 (by linarith)
  have hσ2 : σ ^ 2 = M * ((aux_sym_637 β r : ℝ) + 1) * z := by rw [h_step_55035]; exact Real.sq_sqrt (by positivity)
  have hσ1 : 1 ≤ σ := by rw [h_step_55035, Real.one_le_sqrt]; exact one_le_mul_of_one_le_of_one_le h_step_39326 aux_sym_10234
  have h_step_34880 : σ ≤ s * ((aux_sym_637 β r : ℝ) + 1) := by
    have h_step_12873 : 0 ≤ M * z := by positivity
    have e1 : σ ^ 2 ≤ (s * ((aux_sym_637 β r : ℝ) + 1)) ^ 2 := by
      rw [hσ2, mul_pow, aux_sym_4074]
      have e2 : ((aux_sym_637 β r : ℝ) + 1) ≤ ((aux_sym_637 β r : ℝ) + 1) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left e2 h_step_12873
      linarith
    have h_step_41279 : 0 ≤ σ := by linarith
    have aux_sym_9449 : 0 ≤ s * ((aux_sym_637 β r : ℝ) + 1) := by positivity
    nlinarith
  have h_step_45445 : s * ((aux_sym_637 β r : ℝ) + 1) ≤ S₁ := by
    have e0 : s ≤ s * Real.log S₁ := le_mul_of_one_le_right hs0 aux_sym_9303
    have e : s * ((aux_sym_637 β r : ℝ) + 1) ≤ 200 * (R + 1 + s * Real.log S₁) * ((aux_sym_637 β r : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have h_step_23319 : σ ≤ S₁ := le_trans h_step_34880 h_step_45445
  have h_step_6812 : 0 ≤ Real.log (σ / h_step_27043) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hℓ : Real.log (σ / h_step_27043) ≤ 2 * Real.log S₁ := by
    have h1 : σ / h_step_27043 ≤ S₁ ^ 2 := by
      rw [div_le_iff₀ hδ]
      have e : S₁ ≤ S₁ * (h_step_27043 * S₁) := le_mul_of_one_le_right h_step_45509.le h_step_21803
      have e' : S₁ * (h_step_27043 * S₁) = S₁ ^ 2 * h_step_27043 := by ring
      linarith
    calc Real.log (σ / h_step_27043) ≤ Real.log (S₁ ^ 2) := Real.log_le_log (div_pos (by linarith) hδ) h1
      _ = 2 * Real.log S₁ := by rw [Real.log_pow]; push_cast; ring
  obtain ⟨S, S₂, h_step_2433, -, h_step_34204, h_step_43670⟩ := log_le_lem_544 h_step_10213
    ((aux_sym_3513 β r : ℝ) * (((aux_sym_637 β r : ℝ) + 1) * (R + 1)) + 1 +
      20 * ((aux_sym_3513 β r : ℝ) + 1) * σ * (1 + Real.log (σ / h_step_27043)) + aux_sym_637 β r + 2 + aux_sym_3513 β r + σ)
    (((aux_sym_3513 β r : ℝ) + 1) * ((aux_sym_637 β r : ℝ) + 1 + 1) * ((aux_sym_637 β r : ℝ) + 4)) (max D 0) (by positivity)
  obtain ⟨f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362, aux_sym_6272⟩ := aux_le_lem_2515 hρ hr1 h_step_30850 h_step_12408 hδ1 hσ1 h_step_6812 h_step_34204
  have hS0 : 0 ≤ S := by have := h_step_2433.fld_1307; linarith
  have h_step_26543 : 0 ≤ S₂ ^ 6 := by have := h_step_2433.fld_2679; positivity
  have h_step_39578 : 0 ≤ Real.log S := Real.log_nonneg (by have := h_step_2433.fld_1307; linarith)
  obtain ⟨g1, g2, aux_sym_8244⟩ := aux_le_lem_2590 (a := S₂ ^ 6) (b := Real.log S) h_step_36804 h_step_30850 (le_max_left D 0)
    (le_max_right D 0) h_step_26543 h_step_39578 hS0 h_step_43670
  have h1 := MeasureDistNs20.log_sqrt_lem_4 (β := β) h_step_2433 f1 g1 hy
  have hsum := sum_le_lem_372 β r
  have h_step_1239 : 0 ≤ ∑ l : Fin (aux_sym_637 β r + 1), (nnrealDef_89 β r l : ℝ) :=
    Finset.sum_nonneg fun l _ => NNReal.coe_nonneg _
  have h_step_37703 : (∑ l : Fin (aux_sym_637 β r + 1), (nnrealDef_89 β r l : ℝ)) * D + ((aux_sym_637 β r : ℝ) + 1) * S₂ ^ 6 * Real.log S ≤
      ((aux_sym_637 β r : ℝ) + 1) * max D 0 + ((aux_sym_637 β r : ℝ) + 1) * S₂ ^ 6 * Real.log S := by
    have : (∑ l : Fin (aux_sym_637 β r + 1), (nnrealDef_89 β r l : ℝ)) * D ≤ ((aux_sym_637 β r : ℝ) + 1) * max D 0 :=
      calc (∑ l : Fin (aux_sym_637 β r + 1), (nnrealDef_89 β r l : ℝ)) * D
          ≤ (∑ l : Fin (aux_sym_637 β r + 1), (nnrealDef_89 β r l : ℝ)) * max D 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) h_step_1239
        _ ≤ ((aux_sym_637 β r : ℝ) + 1) * max D 0 := mul_le_mul_of_nonneg_right hsum (le_max_right _ _)
    linarith
  have h_step_48525 := AuxNs207.aux_lem_32701 h1 le_rfl h_step_37703 le_rfl
  have h2 := AuxNs207.aux_lem_31831 h_step_2433 (aux_sym_3513 β r : ℝ≥0) (by rw [NNReal.coe_natCast]; exact aux_sym_2616) f2 g2 h_step_48525
  simp only [NNReal.coe_natCast] at h2
  have hH : Real.log (∏ _α : aux_sym_4585 Φ β r, (q : ℝ)) ≤ σ ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hσ2, h_step_6503]
    have aux_sym_2439 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ M * ((aux_sym_637 β r : ℝ) + 1))
    linarith
  have h3 := aux_sym_86.log_lem_4 (Φ := Φ × Fin (r + 1)) (r := aux_sym_637 β r) (q := fun _ => q) (q' := fun _ => q')
    h_step_2433 (some (auxDef_8627 i)) (2 * r : ℝ≥0) (by push_cast; exact aux_sym_9157) hσ1 aux_sym_3991 hH
    (by push_cast; linarith [aux_sym_2362]) (by linarith [aux_sym_8244]) h2
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast] at h3
  have h4 := AuxNs207.aux_lem_31831 h_step_2433 ((aux_sym_3513 β r : ℝ≥0)⁻¹) (by rw [NNReal.coe_inv, NNReal.coe_natCast]; exact aux_sym_6272)
    (by linarith [aux_sym_2362]) (by linarith [aux_sym_8244]) h3
  have h5 := AuxNs207.aux_lem_32701 h4 (R' := aux_sym_6930) (D' := _) (o' := 200 * (Real.sqrt (aux_sym_637 β r + 1) * (o + h_step_27043)))
    (by
      rw [NNReal.coe_inv, NNReal.coe_natCast, hρ]
      exact aux_le_lem_1820 h_step_30850 hr1 h_step_12408 hδ1 hσ1 h_step_34880 h_step_6812 hℓ aux_sym_9303 hs0 h_step_33797)
    le_rfl
    (by
      rw [NNReal.coe_inv, NNReal.coe_natCast, hρ]
      exact sqrt_le_lem_101 h_step_30850 hr1 ho hδ.le)
  exact aux_lem_11380 h5

theorem log_sqrt_le_lem_89 : ∃ C : ℝ, 0 < C ∧ ∀ {w : aux_sym_9833.AuxNs1686} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {q q' : ℕ} [NeZero q] [NeZero q'] {k₀ : ℤ}
    {y : AuxStruct302 w (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q)} {R D o aux_sym_1409 S₁ h_step_27043 z aux_sym_6930 : ℝ},
    aux_sym_25 h η β r k₀ → AuxNs243 y R D o → 0 ≤ o → AuxNs207.AuxStruct74 aux_sym_1409 S₁ h_step_27043 → Real.log q ≤ z → 1 ≤ z →
    C * aux_sym_3513 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (aux_sym_637 β r + 1) ≤ S₁ →
    aux_sym_3513 β r * (aux_sym_637 β r + 1) ^ 2 * D ≤ aux_sym_1409 / 10 ^ 10 →
    C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (aux_sym_637 β r + 1) ≤ aux_sym_6930 →
    ∀ i : Fin 3, AuxNs5581 (aux_sym_9018 (β := β) (some (auxDef_8627 i)) q' (aux_decl_291 (β := β) y)) aux_sym_6930
      (C * (Real.sqrt (aux_sym_637 β r + 1) * (o + h_step_27043))) := by
  refine ⟨200, by norm_num, ?_⟩
  intro w h η β r Φ _ _ q q' _ _ k₀ y R D o aux_sym_1409 S₁ h_step_27043 z aux_sym_6930 hN hy ho h_step_10213 hz aux_sym_10234 hS _ h_step_33797 i
  obtain ⟨X₀, -, -, h_step_36059, -⟩ := aux_lem_31689 (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have h_step_12408 : 0 ≤ R := by
    obtain ⟨u, hu, -⟩ := hy X₀ h_step_36059
    exact aux_sym_4249.aux_sym_1256.AuxNs57.IsRat.aux_le_lem_620 hu
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
  have h_step_30850 : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
  have hρ : ((aux_sym_3513 β r : ℕ) : ℝ) = aux_sym_637 β r + 2 * r := by unfold aux_sym_3513; push_cast; ring
  have h_step_36804 : (1 : ℝ) ≤ aux_sym_3513 β r := by rw [hρ]; linarith
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith [h_step_10213.fld_2679])
  have hsq : Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) ≤
      Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) := Real.sqrt_le_sqrt (by linarith)
  have hS0 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) *
      (aux_sym_637 β r + 1) ≤ S₁ :=
    aux_le_lem_251 h_step_36804 hsq (Real.sqrt_nonneg _) hL h_step_12408 h_step_30850 hS
  have h_step_21030 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) *
      (aux_sym_637 β r + 1) ≤ aux_sym_6930 :=
    aux_le_lem_251 (ρ := 1) le_rfl hsq (Real.sqrt_nonneg _) hL h_step_12408 h_step_30850 (by linarith [h_step_33797])
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  · exact sqrt_of_log_card_lem hy ho h_step_10213 h_step_21030 _
  · exact sqrt_of_log_card_lem_2 hN hy ho h_step_10213 hz aux_sym_10234 hS0 h_step_21030 i

end aux_sym_10207.AuxNs200.AuxNs6707
