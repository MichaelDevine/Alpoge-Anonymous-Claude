module
public import Proofs.Prime.PrimeCoprimeFinset5

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509

private theorem aux_le_lem_5363 (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) :
    aux_sym_9248 A B ≤ auxDef_7081 f A B :=
  Nat.le_mul_of_pos_left _ (by positivity)

private theorem of_finset_card_lem_20 {s : Set (ℤ × ℤ)} (c : ℝ)
    (h : ∀ t : Finset (ℤ × ℤ), ↑t ⊆ s → (t.card : ℝ) ≤ c) : s.Finite := by
  by_contra hs
  obtain ⟨t, aux_sym_1270, ht⟩ := Set.Infinite.exists_subset_card_eq hs (⌊c⌋₊ + 1)
  have hc := h t aux_sym_1270
  rw [ht] at hc
  push_cast at hc
  linarith [Nat.lt_floor_add_one c]

private theorem aux_eq_lem_8841 {X : ℝ} (hX : 0 < X) :
    (X ^ ((1 : ℝ) / 90)) ^ 14 * X ^ ((2 : ℝ) / 3) = X ^ ((37 : ℝ) / 45) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le, ← Real.rpow_add hX]
  norm_num

private theorem aux_eq_lem_10220 {X : ℝ} (hX : 0 ≤ X) :
    (X ^ ((1 : ℝ) / 90)) ^ (-(1 : ℝ) / 36) = X ^ (-(1 : ℝ) / 3240) := by
  rw [← Real.rpow_mul hX]
  norm_num

theorem aux_lem_24664 : auxDef_13016 := by
  intro h_step_14236 h_step_28906 C₁ C₂ h_step_53000 h_step_5210 h_step_40455 f hf n X hX
  classical
  have h_step_36059 : (0 : ℝ) < X := by linarith
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hsub : ∀ q ∈ auxDef_9055 f X, aux_sym_1463 q.1 q.2 ∧ aux_sym_2112 q.1 q.2 ≠ 0 ∧
      (aux_sym_9248 q.1 q.2 : ℝ) ≤ X := fun q ⟨hr, hd, hc⟩ =>
    ⟨hr, hd, le_trans (by exact_mod_cast aux_le_lem_5363 f q.1 q.2) hc⟩
  have hfin : (auxDef_9055 f X).Finite :=
    of_finset_card_lem_20 _ fun t ht => h_step_53000 0 X hX t fun q hq => hsub q (ht hq)
  refine ⟨hfin, ?_⟩
  let low : ℤ × ℤ → Prop := fun q => ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2
  have hcard : ((auxDef_9055 f X).ncard : ℝ) =
      (hfin.toFinset.filter low).card + (hfin.toFinset.filter fun q => ¬ low q).card := by
    rw [Set.ncard_eq_toFinset_card _ hfin,
      ← Finset.card_filter_add_card_filter_not (s := hfin.toFinset) low]
    push_cast
    rfl
  set Y : ℝ := X ^ ((1 : ℝ) / 90) with h_step_47949
  have hY : 1 ≤ Y := Real.one_le_rpow hX (by norm_num)
  have hYX : Y ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (1 : ℝ) / 90 ≤ 1)).trans_eq
      (Real.rpow_one X)
  have aux_sym_8976 := h_step_40455 f hf (3 * n + 2) X Y hY hYX (hfin.toFinset.filter low) fun q => by
    simp [low]
  have h_step_30432 := h_step_5210 n X hX (hfin.toFinset.filter fun q => ¬ low q) fun q hq => by
    obtain ⟨h_step_32101, hq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hr, hd, hc⟩ := hsub q (hfin.mem_toFinset.mp h_step_32101)
    exact ⟨hr, hd, hc, not_le.mp hq⟩
  have htail := (h_step_14236 f hf).2 Y hY
  obtain ⟨-, hA₁, h_step_37486, -⟩ := h_step_28906 1 (Or.inl rfl)
  obtain ⟨-, hA₂, h_step_11002, -⟩ := h_step_28906 (-1) (Or.inr rfl)
  have aux_sym_4200 : (5 : ℝ) / 6 + 3 / (((3 * n + 2 : ℕ) : ℝ) + 1) = 5 / 6 + 1 / ((n : ℝ) + 1) := by
    push_cast
    field_simp
    ring
  set E : ℝ := X ^ ((5 : ℝ) / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1))
  have hle : ∀ a : ℝ, a ≤ 5 / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1) → X ^ a ≤ E :=
    fun a ha => Real.rpow_le_rpow_of_exponent_le hX ha
  have h_step_5316 : Y ^ 14 * X ^ ((2 : ℝ) / 3) ≤ E := by
    rw [h_step_47949, aux_eq_lem_8841 h_step_36059]
    exact hle _ (by linarith)
  have h_step_39974 : X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) = E := by
    rw [h_step_47949, aux_eq_lem_10220 h_step_36059.le, ← Real.rpow_add h_step_36059]
    congr 1
    ring
  have hhead : Y ^ (-(1 : ℝ) / 36) * X ^ ((5 : ℝ) / 6) ≤ E := by
    rw [h_step_47949, aux_eq_lem_10220 h_step_36059.le, ← Real.rpow_add h_step_36059]
    exact hle _ (by linarith)
  have h_step_26491 : X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) ≤ E := hle _ (by linarith)
  rw [aux_sym_4200, mul_assoc _ (X ^ _) (Y ^ _), h_step_39974] at aux_sym_8976
  have hmid : |auxDef_3035 * ((∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, auxDef_8328 f m) -
      ∏' p : Nat.Primes, auxDef_427 f p) * X ^ ((5 : ℝ) / 6)| ≤ 2 * auxDef_1803 * E := by
    have hT : 0 ≤ auxDef_3035 := by unfold auxDef_3035; linarith
    rw [abs_mul, abs_mul, abs_of_nonneg hT, abs_of_nonneg (Real.rpow_nonneg h_step_36059.le _)]
    calc auxDef_3035 * |(∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, auxDef_8328 f m) -
          ∏' p : Nat.Primes, auxDef_427 f p| * X ^ ((5 : ℝ) / 6)
        ≤ 2 * (auxDef_1803 * Y ^ (-(1 : ℝ) / 36)) * X ^ ((5 : ℝ) / 6) := by
          gcongr
          unfold auxDef_3035
          linarith
      _ = 2 * auxDef_1803 * (Y ^ (-(1 : ℝ) / 36) * X ^ ((5 : ℝ) / 6)) := by ring
      _ ≤ 2 * auxDef_1803 * E := mul_le_mul_of_nonneg_left hhead (by positivity)
  have h_step_39942 := h_step_30432.trans (mul_le_mul_of_nonneg_left h_step_26491 (by positivity))
  rw [hcard, auxDef_3162]
  push_cast [auxDef_4026]
  rw [abs_le] at aux_sym_8976 hmid ⊢
  constructor <;> nlinarith [aux_sym_8976.1, aux_sym_8976.2, hmid.1, hmid.2, h_step_39942, h_step_5316,
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((Finset.filter (fun q => ¬ low q) hfin.toFinset).card : ℝ))]

end AuxNs3019.AuxNs531
