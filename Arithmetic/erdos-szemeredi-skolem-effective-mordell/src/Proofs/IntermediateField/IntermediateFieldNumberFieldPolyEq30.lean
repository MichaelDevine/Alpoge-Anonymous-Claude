module
public import Proofs.NumberField.NumberFieldPolyFinsetEqZero
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLt2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceNeZero4
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe41

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_5167.V aux_sym_4157 AuxNs3019.AuxNs6255

theorem aux_eq_lem_2756 {F : Type} [Field F] [NumberField F] (S : Set F) :
    IntermediateField.adjoin ℚ (((↑) : IntermediateField.adjoin ℚ S → F) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
  congr 1
  ext z
  exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun hz => ⟨⟨z, IntermediateField.subset_adjoin ℚ S hz⟩, hz, rfl⟩⟩

private theorem aux_le_lem_3525 {F : Type} [Field F] [NumberField F] (z : F) : 0 ≤ ht z :=
  div_nonneg (zero_le_logHeight₁ z) (Nat.cast_nonneg _)

private theorem card_lem_94 (aux_sym_6661 : numberFieldRingHomDef_6) (facts : AuxNs4628)
    (sum : ∀ d, numberFieldPlaceFinrankDef_10 {d} fun C L => L + C) (d c : ℕ) (hc : c ≠ 0) : ∃ L : ℕ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ a b : F, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      ∀ s : Finset (F × F), (∀ p ∈ s, p ∈ auxDef_13824 a b (c : F) ∧ p.1 * p.2 ≠ 0) →
        s.card ≤ d * (L + 1) := by
  obtain ⟨AuxStruct76, h_step_24630, hh⟩ := id aux_sym_6661
  obtain ⟨L, hL⟩ := intermediate_field_number_field_ne_zero_of_sum_lem aux_sym_6661 facts sum d c hc (AuxStruct76 + AuxStruct76 ^ 2)
  refine ⟨L, fun F _ _ hd a b hΔ s hs => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨P, h_step_1538, hPs, h_step_49131⟩ := card_mem_of_finset_lem (fun p : F × F => auxDef_8140 a b p.1) s
  have hn : 0 < s.card := by omega
  have h_step_44488 : ∀ i, (P i).2 ^ 2 = (P i).1 ^ 3 + a * (P i).1 + b := fun i => (hs _ (hPs i)).1.1
  have h_step_39703 : ∀ i j, i ≤ j → auxDef_8140 a b (P i).1 ≤ auxDef_8140 a b (P j).1 :=
    fun i j hij => h_step_49131 hij
  set u := (P ⟨0, hn⟩).1 / (P ⟨0, hn⟩).2 with h_step_24134
  have hu : u ≠ 0 := by
    have h0 := (hs _ (hPs ⟨0, hn⟩)).2
    exact div_ne_zero (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
  set a' := u ^ 4 * a with h_step_28545
  set b' := u ^ 6 * b with h_step_37857
  have h_step_45935 : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0 := by
    have : 4 * a' ^ 3 + 27 * b' ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  let Q : Fin s.card → F × F := fun i => (u ^ 2 * (P i).1, u ^ 3 * (P i).2)
  have h_step_52439 : ∀ i, (Q i).2 ^ 2 = (Q i).1 ^ 3 + a' * (Q i).1 + b' := fun i => by
    simp only [Q, a', b']
    linear_combination u ^ 6 * h_step_44488 i
  have h_step_37359 : ∀ i, auxDef_8140 a' b' (Q i).1 = auxDef_8140 a b (P i).1 := fun i =>
    (hh F a b _ _ (h_step_44488 i) hΔ).2.2.1 u hu
  have h_step_6774 : ∀ H, auxDef_8140 a b (P ⟨0, hn⟩).1 ≤ H → ht a' + ht b' ≤ AuxStruct76 * (1 + H) := by
    intro H hH
    calc ht a' + ht b' ≤ AuxStruct76 * (1 + auxDef_8140 a b (P ⟨0, hn⟩).1) :=
          (hh F a b _ _ (h_step_44488 ⟨0, hn⟩) hΔ).2.2.2.1
      _ ≤ AuxStruct76 * (1 + H) := mul_le_mul_of_nonneg_left (by linarith) h_step_24630
  have h_step_25221 : ∀ i H, auxDef_8140 a b (P ⟨0, hn⟩).1 ≤ H → auxDef_8140 a b (P i).1 ≤ H →
      ht (Q i).1 + ht (Q i).2 ≤ (AuxStruct76 + AuxStruct76 ^ 2) * (1 + H) := by
    intro i H h0 hi
    have h := (hh F a' b' _ _ (h_step_52439 i) h_step_45935).2.1
    rw [h_step_37359] at h
    have hm := h_step_6774 H h0
    calc ht (Q i).1 + ht (Q i).2 ≤ AuxStruct76 * (1 + ht a' + ht b' + auxDef_8140 a b (P i).1) := h
      _ ≤ AuxStruct76 * (1 + AuxStruct76 * (1 + H) + H) := mul_le_mul_of_nonneg_left (by linarith) h_step_24630
      _ = (AuxStruct76 + AuxStruct76 ^ 2) * (1 + H) := by ring
  let S : ℕ → Set F := fun i => {a', b'} ∪ {z | ∃ j : Fin s.card, j.val < i ∧ (z = (Q j).1 ∨ z = (Q j).2)}
  let aux_sym_2312 : ℕ → IntermediateField ℚ F := fun i => IntermediateField.adjoin ℚ (S i)
  have hmono : Monotone aux_sym_2312 := by
    intro i i' hii'
    apply IntermediateField.adjoin.mono
    rintro z (hz | ⟨j, hj, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨j, lt_of_lt_of_le hj hii', hz⟩
  obtain ⟨j, hj, h_step_26⟩ := finrank_lt_of_intermediate_field_number_field_lem aux_sym_2312 hmono (L + 1)
  rw [hd] at hj
  have h2 : j * (L + 1) + L + 1 = (j + 1) * (L + 1) := by ring
  have h1 : (j + 1) * (L + 1) ≤ d * (L + 1) := Nat.mul_le_mul_right _ hj
  set i₀ := j * (L + 1) with h_step_40881
  have hi₀ : i₀ + L < s.card := by omega
  set K := aux_sym_2312 i₀ with h_step_19517
  have h_step_5455 : ∀ i : Fin s.card, i.val ≤ i₀ + L → (Q i).1 ∈ K ∧ (Q i).2 ∈ K := by
    intro i hi
    have hlt : i.val < (j + 1) * (L + 1) := by omega
    have hm : (Q i).1 ∈ aux_sym_2312 ((j + 1) * (L + 1)) ∧ (Q i).2 ∈ aux_sym_2312 ((j + 1) * (L + 1)) :=
      ⟨IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, hlt, Or.inl rfl⟩),
        IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, hlt, Or.inr rfl⟩)⟩
    rw [← h_step_26] at hm
    exact hm
  have h_step_27132 : a' ∈ K := IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert _ _))
  have h_step_44142 : b' ∈ K := IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert_of_mem _ rfl))
  let h_step_42480 : K := ⟨a', h_step_27132⟩
  let aux_sym_9925 : K := ⟨b', h_step_44142⟩
  let idx : Fin (L + 1) → Fin s.card := fun k => ⟨i₀ + k.val, by have := k.isLt; omega⟩
  have hidx : ∀ k, (idx k).val ≤ i₀ + L := fun k => by have := k.isLt; simp only [idx]; omega
  let pt : Fin (L + 1) → K × K := fun k =>
    (⟨(Q (idx k)).1, (h_step_5455 _ (hidx k)).1⟩, ⟨(Q (idx k)).2, (h_step_5455 _ (hidx k)).2⟩)
  have hinj : Function.Injective pt := by
    intro k k' h
    simp only [pt, Prod.mk.injEq, Subtype.mk.injEq, Q] at h
    have e1 : (P (idx k)).1 = (P (idx k')).1 := mul_left_cancel₀ (pow_ne_zero 2 hu) h.1
    have e2 : (P (idx k)).2 = (P (idx k')).2 := mul_left_cancel₀ (pow_ne_zero 3 hu) h.2
    have := congrArg Fin.val (h_step_1538 (Prod.ext e1 e2))
    simp only [idx] at this
    exact Fin.ext (by omega)
  set H := auxDef_8140 a b (P (idx 0)).1 with h_step_13139
  have h_step_22051 : auxDef_8140 a b (P ⟨0, hn⟩).1 ≤ H := h_step_39703 _ _ (by simp [Fin.le_def, idx])
  have h_step_7695 : ∀ k, H ≤ auxDef_8140 a b (P (idx k)).1 := fun k => h_step_39703 _ _ (by simp [Fin.le_def, idx])
  have aux_sym_9582 : ∀ z : K, ht z = ht (z : F) := fun z => (facts.2.2 K F (algebraMap K F) z).symm
  have hab : ht h_step_42480 + ht aux_sym_9925 ≤ (AuxStruct76 + AuxStruct76 ^ 2) * (1 + H) := by
    rw [aux_sym_9582, aux_sym_9582]
    have := h_step_6774 H h_step_22051
    nlinarith [sq_nonneg AuxStruct76, aux_le_lem_3525 (F := F) a', (hh F a b _ _ (h_step_44488 (idx 0)) hΔ).1]
  have h_step_39671 : 4 * h_step_42480 ^ 3 + 27 * aux_sym_9925 ^ 2 ≠ 0 := by
    intro h
    apply h_step_45935
    have hnum (m : ℕ) [m.AtLeastTwo] : ((OfNat.ofNat m : K) : F) = OfNat.ofNat m :=
      map_ofNat (algebraMap K F) m
    have h' := congrArg (fun z : K => (z : F)) h
    push_cast at h'
    rw [hnum, hnum] at h'
    exact h'
  have key := hL K h_step_42480 aux_sym_9925 (((↑) : K → F) ⁻¹' S i₀) (Set.range pt) H
    (hd ▸ Submodule.finrank_le K.toSubalgebra.toSubmodule) h_step_39671 (aux_eq_lem_2756 (S i₀))
    (hh F a b _ _ (h_step_44488 (idx 0)) hΔ).1 ?_ hab ?_
  · rw [hinj.encard_range] at key
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at key
    norm_cast at key
    omega
  ·
    intro z hz
    rw [aux_sym_9582]
    rcases hz with hz | ⟨i, hi, hz | hz⟩
    · have hm := h_step_6774 H h_step_22051
      have h_step_8519 := (hh F a b _ _ (h_step_44488 (idx 0)) hΔ).1
      rcases hz with hz | hz <;> rw [hz] <;>
        nlinarith [sq_nonneg AuxStruct76, aux_le_lem_3525 a', aux_le_lem_3525 b']
    · have hq := h_step_25221 i H h_step_22051 (h_step_39703 _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [aux_le_lem_3525 (Q i).2]
    · have hq := h_step_25221 i H h_step_22051 (h_step_39703 _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [aux_le_lem_3525 (Q i).1]
  ·
    rintro _ ⟨k, rfl⟩
    have h_step_28457 : (pt k).2 ^ 2 = (pt k).1 ^ 3 + h_step_42480 * (pt k).1 + aux_sym_9925 := by
      apply Subtype.ext
      simpa [pt, h_step_42480, aux_sym_9925] using h_step_52439 (idx k)
    refine ⟨h_step_28457, ?_, fun w aux_sym_10106 h_step_19795 ha hb h_step_4790 => ?_⟩
    · have hw := (hh K h_step_42480 aux_sym_9925 _ _ h_step_28457 h_step_39671).2.2.2.2 F (algebraMap K F)
      rw [← hw]
      change H ≤ auxDef_8140 a' b' (Q (idx k)).1
      rw [h_step_37359]
      exact h_step_7695 k
    · exact le_of_intermediate_field_number_field_lem_6 K (hs _ (hPs (idx k))).1.2 (a' := h_step_42480) (b' := aux_sym_9925) (x' := (pt k).1)
        rfl rfl (by simp) rfl w aux_sym_10106 h_step_19795 ha hb h_step_4790

theorem aux_lem_14042 : auxDef_2372 := by
  intro aux_sym_6661 facts sum d c hc
  obtain ⟨L, hL⟩ := card_lem_94 aux_sym_6661 facts sum d c hc
  refine ⟨d * (L + 1) + 5, fun F _ _ hd a b hΔ => ?_⟩
  have hsub : auxDef_13824 a b (c : F) ⊆ {p ∈ auxDef_13824 a b (c : F) | p.1 * p.2 ≠ 0} ∪
      {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0} := by
    intro p hp
    by_cases h : p.1 * p.2 = 0
    · exact Or.inr ⟨hp.1, h⟩
    · exact Or.inl ⟨hp, h⟩
  have h_step_7688 : {p ∈ auxDef_13824 a b (c : F) | p.1 * p.2 ≠ 0}.encard ≤ (d * (L + 1) : ℕ) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨t, aux_sym_1270, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have htf : t.Finite := Set.finite_of_encard_eq_coe htc
    have hcard := hL F hd a b hΔ htf.toFinset (fun p hp => aux_sym_1270 ((Set.Finite.mem_toFinset htf).mp hp))
    have he : t.encard = (htf.toFinset.card : ℕ∞) := htf.encard_eq_coe_toFinset_card
    rw [htc] at he
    norm_cast at he
    omega
  calc (auxDef_13824 a b (c : F)).encard
      ≤ ({p ∈ auxDef_13824 a b (c : F) | p.1 * p.2 ≠ 0} ∪
          {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0}).encard := Set.encard_mono hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (d * (L + 1) : ℕ) + 5 := add_le_add h_step_7688 (aux_eq_zero_lem_1171 a b)
    _ = ((d * (L + 1) + 5 : ℕ) : ℕ∞) := by push_cast; ring

end AuxNs3019.Integral
