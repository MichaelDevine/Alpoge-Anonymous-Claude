module
public import Proofs.Measure.MeasureExpNnrealLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs4777.AuxNs4210
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs4777

def auxDef_6662 (N r M' : ℕ) : (Fin N × Fin r × Fin M') ⊕ (Fin N × Fin M') ≃ (Fin N × Fin M') × Fin (r + 1) where
  toFun := Sum.elim (fun a => ((a.1, a.2.2), ⟨r - (a.2.1 : ℕ), by omega⟩)) (fun b => (b, 0))
  invFun := fun c => if hc : (c.2 : ℕ) = 0 then Sum.inr c.1
    else Sum.inl (c.1.1, ⟨r - (c.2 : ℕ), by have := c.2.2; omega⟩, c.1.2)
  left_inv := by
    rintro (⟨t, k, u⟩ | ⟨t, u⟩)
    · have hk := k.2
      have h1 : r - (k : ℕ) ≠ 0 := by omega
      have h2 : r - (r - (k : ℕ)) = k := by omega
      simp [h1, h2]
    · simp
  right_inv := by
    rintro ⟨⟨t, u⟩, s⟩
    by_cases hs : (s : ℕ) = 0
    · have h0 : s = 0 := Fin.ext hs
      subst h0
      simp
    · have := s.2
      have h2 : r - (r - (s : ℕ)) = s := by omega
      simp [hs, h2]

theorem aux_eq_lem_8522 {N r M' : ℕ} (a : Fin N × Fin r × Fin M') :
    auxDef_6662 N r M' (Sum.inl a) = ((a.1, a.2.2), ⟨r - (a.2.1 : ℕ), by omega⟩) := rfl

theorem aux_lem_5460 {N r M' : ℕ} (g : Fin N → ℤ → ℕ) (a : Fin N × Fin r × Fin M') :
    auxDef_4878 r (fun α : Fin N × Fin M' => g α.1) (auxDef_6662 N r M' (Sum.inl a)) =
      aux_sym_2427.aux_decl_583 fun k => g a.1 k - (a.2.1 : ℕ) := by
  have hk := a.2.1.2
  rw [aux_eq_lem_8522]
  unfold auxDef_4878 auxDef_13315
  congr 1
  funext k
  show g a.1 k + (r - (a.2.1 : ℕ)) - r = g a.1 k - (a.2.1 : ℕ)
  omega

theorem aux_eq_lem_9978 {N r M' : ℕ} (e₀ aux_sym_991 : ℕ) (a : Fin N × Fin r × Fin M') :
    aux_sym_7643 r (auxDef_4550 e₀ aux_sym_991) (auxDef_6662 N r M' (Sum.inl a)) = 2 ^ aux_sym_991 := by
  have hk := a.2.1.2
  have h1 : r - (a.2.1 : ℕ) ≠ 0 := by omega
  rw [aux_eq_lem_8522]
  show 2 ^ (if r - (a.2.1 : ℕ) = 0 then e₀ else aux_sym_991) = 2 ^ aux_sym_991
  simp [h1]

theorem aux_lem_29396 {η : ℝ} (hη : 0 < η) {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ}
    (h_step_3053 : AuxNs6111 η f) (hf : ∀ ℓ k, f ℓ k ≤ m) (α : Λ × Fin (m + 1)) :
    (auxDef_4878 m f α).AuxNs149 m 0 (logDef_54 η) := by
  have hs : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp α.2.isLt
  unfold aux_sym_2427.AuxNs149 auxDef_4878 auxDef_13315 aux_sym_2427.aux_decl_583
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' h_step_34372
    dsimp only
    by_cases h1 : j' < f α.1 k + (α.2 : ℕ) - m
    · have h2 : j < f α.1 k + (α.2 : ℕ) - m := lt_of_le_of_lt h_step_34372 h1
      simp [h1, h2]
    · simp [h1]
  · intro j k
    dsimp only
    split_ifs <;> simp
  · intro j k hj
    dsimp only
    have h_step_40333 := hf α.1 k
    have hn : ¬ j < f α.1 k + (α.2 : ℕ) - m := by omega
    simp [hn]
  · intro j k aux_sym_8036
    dsimp only at aux_sym_8036
    have hj : j < f α.1 k + (α.2 : ℕ) - m := by
      by_contra hc
      simp [hc] at aux_sym_8036
    have aux_sym_706 : f α.1 k ≠ 0 := by omega
    obtain ⟨aux_sym_6142, aux_sym_4200⟩ := h_step_3053 α.1 k aux_sym_706
    refine ⟨aux_sym_6142, ?_⟩
    have hl := Real.log_le_log (Real.exp_pos _) aux_sym_4200
    rw [Real.log_exp] at hl
    have hk : ((k : ℝ) + 1) ≤ Real.log 1.8 / η := by rw [le_div_iff₀ hη]; exact hl
    unfold logDef_54
    exact Int.lt_ceil.mpr (by linarith)

theorem aux_le_lem_4738 {η : ℝ} (hη : 0 < η) : 0 ≤ logDef_54 η := by
  unfold logDef_54
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem aux_le_lem_8289 {η : ℝ} (hη : 0 < η) (h_step_21851 : η ≤ 1 / 100) : (logDef_54 η : ℝ) * η ≤ 1 := by
  unfold logDef_54
  have h1 := Int.ceil_lt_add_one (Real.log 1.8 / η)
  have h2 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  calc (⌈Real.log 1.8 / η⌉ : ℝ) * η ≤ (Real.log 1.8 / η + 1) * η := mul_le_mul_of_nonneg_right h1.le hη.le
    _ = Real.log 1.8 + η := by field_simp
    _ ≤ 1 := by linarith

theorem aux_le_lem_9226 {η : ℝ} (hη : 0 < η) (h_step_21851 : η ≤ 1 / 100) {m : ℕ} {Λ : Type} (f : Λ → ℤ → ℕ)
    (hf : ∀ ℓ k, f ℓ k ≤ m) (α : Λ × Fin (m + 1)) :
    aux_sym_2427.wt (auxDef_4878 m f α) η m 0 (logDef_54 η) ≤ 3 * m := by
  have hd : ∀ k, auxDef_13315 m f α k ≤ m := fun k => by
    unfold auxDef_13315
    have := hf α.1 k
    have := α.2.isLt
    omega
  have h_step_30850 := aux_le_lem_4738 hη
  have h_step_28164 := aux_le_lem_8289 hη h_step_21851
  have hc : (((logDef_54 η).toNat : ℕ) : ℝ) = (logDef_54 η : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h_step_30850
  have hsum := MeasureExpNs.sum_lem_53 η (logDef_54 η).toNat
  rw [Int.toNat_of_nonneg h_step_30850, hc] at hsum
  have he : Real.exp ((logDef_54 η : ℝ) * η) ≤ 3 :=
    (Real.exp_le_exp.mpr h_step_28164).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  unfold auxDef_4878
  rw [MeasureExpNs.exp_finset_mem_lem_5 _ η m 0 (logDef_54 η) hd]
  calc ∑ k ∈ Finset.Ico 0 (logDef_54 η), (auxDef_13315 m f α k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η))
      ≤ ∑ k ∈ Finset.Ico 0 (logDef_54 η), (m : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast hd k) (MeasureExpNs.aux_sym_596 hη.le k)
    _ = m * (Real.exp ((logDef_54 η : ℝ) * η) - 1) := by rw [← Finset.mul_sum, hsum]
    _ ≤ 3 * m := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        nlinarith

theorem card_lem_20 {h η : ℝ} (hh : 0 ≤ h) (hη : 0 < η) (h_step_21851 : η ≤ 1 / 100) {m : ℕ} {Λ : Type} [Fintype Λ]
    (f : Λ → ℤ → ℕ) (hf : ∀ ℓ k, f ℓ k ≤ m) (e : ℕ → ℕ) (E L : ℝ) (hL : ∀ s, (e s : ℝ) * Real.log 2 ≤ L) :
    logCardSumDef_2 h η m f e E ≤ h * (Fintype.card (Λ × Fin (m + 1)) * (3 * m * L + E)) := by
  unfold logCardSumDef_2
  have aux_sym_7560 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_step_14704 : 0 ≤ L := le_trans (mul_nonneg (Nat.cast_nonneg _) aux_sym_7560) (hL 0)
  have h_step_12338 : ∀ α : Λ × Fin (m + 1), aux_sym_2427.wt (auxDef_4878 m f α) η m 0 (logDef_54 η) * e α.2 * Real.log 2 ≤ 3 * m * L := by
    intro α
    have h1 := aux_le_lem_9226 hη h_step_21851 f hf α
    have h3 : 0 ≤ (e α.2 : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) aux_sym_7560
    calc aux_sym_2427.wt (auxDef_4878 m f α) η m 0 (logDef_54 η) * e α.2 * Real.log 2
        = aux_sym_2427.wt (auxDef_4878 m f α) η m 0 (logDef_54 η) * ((e α.2 : ℝ) * Real.log 2) := by ring
      _ ≤ (3 * m) * L := mul_le_mul h1 (hL _) h3 (by positivity)
  have hsum : ∑ α : Λ × Fin (m + 1), aux_sym_2427.wt (auxDef_4878 m f α) η m 0 (logDef_54 η) * e α.2 * Real.log 2 ≤
      (Fintype.card (Λ × Fin (m + 1)) : ℝ) * (3 * m * L) := by
    calc _ ≤ ∑ _α : Λ × Fin (m + 1), 3 * (m : ℝ) * L := Finset.sum_le_sum fun α _ => h_step_12338 α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_left hsum hh
  linarith

end aux_sym_10207.AuxNs4777.AuxNs4210
