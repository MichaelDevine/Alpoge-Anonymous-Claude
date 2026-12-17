module

public import Proofs.Prime.PrimeFinsetCard4

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509

private theorem finset_sum_le_lem_127 {Y : ℝ} (hY : 0 ≤ Y) :
    ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (m : ℝ) ^ 13 ≤ Y ^ 14 :=
  calc ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (m : ℝ) ^ 13 ≤ ∑ _m ∈ Finset.Icc 1 ⌊Y⌋₊, Y ^ 13 :=
        Finset.sum_le_sum fun m hm => pow_le_pow_left₀ (Nat.cast_nonneg m)
          ((Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans (Nat.floor_le hY)) 13
    _ = ⌊Y⌋₊ * Y ^ 13 := by simp
    _ ≤ Y * Y ^ 13 := by gcongr; exact Nat.floor_le hY
    _ = Y ^ 14 := by ring

open Classical in
private theorem card_sum_eq_of_finset_lem_9 {α : Type*} (U : Finset α) (P : α → Prop) :
    ∑ q ∈ U, aux_sym_9688 (P q) = ((U.filter P).card : ℝ) := by
  simp [aux_sym_9688, Finset.sum_boole]

theorem aux_lem_9047 : auxDef_4190 := by
  classical
  intro h_step_44540 h_step_7097 aux_sym_7634 h_step_33947 C₁ C₂ h_step_13802 f hf n X Y hY hYX S hS
  have hX : 1 ≤ X := hY.trans hYX
  set U : Finset (ℤ × ℤ) := S ∪ (aux_sym_7634 1 (Y * X) (X ^ 2)).toFinset ∪
    (aux_sym_7634 (-1) (Y * X) (X ^ 2)).toFinset with hU
  have h_step_34530 : ∀ q ∈ U, aux_sym_2112 q.1 q.2 ≠ 0 ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 := by
    intro q hq
    simp only [hU, Finset.mem_union, Set.Finite.mem_toFinset, auxDef_12425,
      Set.mem_ofPred_eq] at hq
    rcases hq with (hq | hq) | hq
    · obtain ⟨⟨-, hD, -⟩, hA⟩ := (hS q).1 hq
      exact ⟨hD, hA⟩
    · exact ⟨fun h => by linarith [hq.1, h], hq.2.2⟩
    · exact ⟨fun h => by linarith [hq.1, h], hq.2.2⟩
  have h_step_2229 : ∀ m ∈ Finset.Icc 1 ⌊Y⌋₊, ∀ q : ℤ × ℤ, aux_sym_2112 q.1 q.2 ≠ 0 →
      ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 → ((|aux_sym_2112 q.1 q.2| : ℤ) : ℝ) ≤ m * X → q ∈ U := by
    intro m hm q hD hA hle
    have h_step_50965 : (m : ℝ) ≤ Y :=
      (Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans (Nat.floor_le (by linarith))
    have hle' : ((|aux_sym_2112 q.1 q.2| : ℤ) : ℝ) ≤ Y * X :=
      hle.trans (mul_le_mul_of_nonneg_right h_step_50965 (by linarith))
    simp only [hU, Finset.mem_union, Set.Finite.mem_toFinset, auxDef_12425, Set.mem_ofPred_eq]
    rcases hD.lt_or_gt with hneg | hpos
    · exact Or.inr ⟨by linarith, by simpa [abs_of_neg hneg] using hle', hA⟩
    · exact Or.inl (Or.inr ⟨by linarith, by simpa [abs_of_pos hpos] using hle', hA⟩)
  have hcard : (S.card : ℝ) =
      ∑ q ∈ U, aux_sym_9688 (aux_sym_1463 q.1 q.2 ∧ (auxDef_7081 f q.1 q.2 : ℝ) ≤ X) := by
    rw [card_sum_eq_of_finset_lem_9]
    congr 2
    ext q
    simp only [Finset.mem_filter]
    constructor
    · intro hq
      obtain ⟨⟨hR, -, hN⟩, -⟩ := (hS q).1 hq
      exact ⟨by simp [hU, hq], hR, hN⟩
    · rintro ⟨hq, hR, hN⟩
      exact (hS q).2 ⟨⟨hR, (h_step_34530 q hq).1, hN⟩, (h_step_34530 q hq).2⟩
  have htail : |∑ q ∈ U, (aux_sym_9688 (aux_sym_1463 q.1 q.2 ∧
        (auxDef_7081 f q.1 q.2 : ℝ) ≤ X) -
        ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, auxDef_12064 f X m q.1 q.2)| ≤
      9 * (auxDef_12130 n : ℝ) ^ 2 * auxDef_7498 C₁ C₂ n *
        X ^ ((5 : ℝ) / 6 + 3 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) := by
    have hW : ∀ q ∈ U, aux_sym_9688 (auxDef_12102 f X Y q.1 q.2) *
          (9 * 3 ^ (aux_sym_9248 q.1 q.2).primeFactors.card) ≤
        aux_sym_9688 (auxDef_12102 f X Y q.1 q.2) *
          (9 * ((auxDef_12130 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := by
      intro q _
      unfold aux_sym_9688
      split_ifs with h
      · gcongr
        exact h_step_33947 f n X Y hX hY q.1 q.2 h
      · simp
    have h_step_40890 := h_step_13802 f n X Y hY hYX (U.filter fun q => auxDef_12102 f X Y q.1 q.2)
      fun q hq => (Finset.mem_filter.1 hq).2
    have aux_sym_4200 : X ^ ((5 : ℝ) / 6 + 3 / ((n : ℝ) + 1)) =
        X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * X ^ (2 / ((n : ℝ) + 1)) := by
      rw [← Real.rpow_add (by linarith)]
      ring_nf
    calc _ ≤ ∑ q ∈ U, |aux_sym_9688 (aux_sym_1463 q.1 q.2 ∧
            (auxDef_7081 f q.1 q.2 : ℝ) ≤ X) -
            ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, auxDef_12064 f X m q.1 q.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ U, aux_sym_9688 (auxDef_12102 f X Y q.1 q.2) *
            (9 * 3 ^ (aux_sym_9248 q.1 q.2).primeFactors.card) :=
          Finset.sum_le_sum fun q hq => h_step_44540 f X Y hY q.1 q.2 (h_step_34530 q hq).1
      _ ≤ ∑ q ∈ U, aux_sym_9688 (auxDef_12102 f X Y q.1 q.2) *
            (9 * ((auxDef_12130 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := Finset.sum_le_sum hW
      _ = ((U.filter fun q => auxDef_12102 f X Y q.1 q.2).card : ℝ) *
            (9 * ((auxDef_12130 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := by
          rw [← Finset.sum_mul, card_sum_eq_of_finset_lem_9]
      _ ≤ auxDef_7498 C₁ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) *
            (9 * ((auxDef_12130 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := by gcongr
      _ = _ := by rw [aux_sym_4200]; ring
  have h_step_8076 : |∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (∑ q ∈ U, auxDef_12064 f X m q.1 q.2 -
        auxDef_3035 * auxDef_8328 f m * X ^ ((5 : ℝ) / 6))| ≤ 48 * Y ^ 14 * X ^ ((2 : ℝ) / 3) :=
    calc _ ≤ ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, |∑ q ∈ U, auxDef_12064 f X m q.1 q.2 -
            auxDef_3035 * auxDef_8328 f m * X ^ ((5 : ℝ) / 6)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, 48 * (m : ℝ) ^ 13 * X ^ ((2 : ℝ) / 3) := by
          refine Finset.sum_le_sum fun m hm => h_step_7097 f hf m X (Finset.mem_Icc.1 hm).1 ?_ U h_step_34530
            (h_step_2229 m hm)
          exact (Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans
            ((Nat.floor_le (by linarith)).trans hYX)
      _ = 48 * (∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (m : ℝ) ^ 13) * X ^ ((2 : ℝ) / 3) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ 48 * Y ^ 14 * X ^ ((2 : ℝ) / 3) := by
          gcongr
          exact finset_sum_le_lem_127 (by linarith)
  have hsplit : (S.card : ℝ) -
      auxDef_3035 * (∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, auxDef_8328 f m) * X ^ ((5 : ℝ) / 6) =
      ∑ q ∈ U, (aux_sym_9688 (aux_sym_1463 q.1 q.2 ∧ (auxDef_7081 f q.1 q.2 : ℝ) ≤ X) -
        ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, auxDef_12064 f X m q.1 q.2) +
      ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (∑ q ∈ U, auxDef_12064 f X m q.1 q.2 -
        auxDef_3035 * auxDef_8328 f m * X ^ ((5 : ℝ) / 6)) := by
    rw [hcard, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm (s := U),
      Finset.mul_sum, Finset.sum_mul]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

end AuxNs3019.AuxNs531
