module
public import Proofs.NumberField.NumberFieldPolyRingHomEq2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe42
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq30

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892 AuxNs3019.AuxNs6255

private theorem finrank_card_le_of_number_field_lem_5 (aux_sym_6661 : numberFieldRingHomDef_6) (h_step_34971 : numberFieldDef_128)
    (sum : numberFieldPlaceFinrankDef_14) {G : ℕ → ℕ} (hG : aux_sym_8606 G) (facts : intermediateFieldNumberFieldFinrankDef_5 G) (fibre : auxDef_8823 G)
    {F : Type} [Field F] [NumberField F] (a b c : F) (H : ℕ) (hc : c ≠ 0) (h_step_39626 : ht c ≤ H)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (s : Finset (F × F))
    (hs : ∀ p ∈ s, p ∈ auxDef_13824 a b c ∧ p.1 * p.2 ≠ 0) :
    s.card ≤ finrank ℚ F * (auxDef_10657 G (finrank ℚ F) H + 1) := by
  obtain ⟨AuxStruct76, h_step_24630, hh⟩ := id aux_sym_6661
  set d := finrank ℚ F with hd
  set L := auxDef_10657 G d H with hL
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
  have hnn : ∀ z : F, 0 ≤ ht z := fun z => div_nonneg (zero_le_logHeight₁ z) (Nat.cast_nonneg _)
  have h_step_6774 : ∀ W, auxDef_8140 a b (P ⟨0, hn⟩).1 ≤ W → ht a' + ht b' ≤ 100 * (1 + W) := by
    intro W hW
    calc ht a' + ht b' ≤ 100 * (1 + auxDef_8140 a b (P ⟨0, hn⟩).1) :=
          (h_step_34971 F a b _ _ (h_step_44488 ⟨0, hn⟩) hΔ).2
      _ ≤ 100 * (1 + W) := by linarith
  have h_step_25221 : ∀ i W, auxDef_8140 a b (P ⟨0, hn⟩).1 ≤ W → auxDef_8140 a b (P i).1 ≤ W →
      ht (Q i).1 + ht (Q i).2 ≤ 10100 * (1 + W) := by
    intro i W h0 hi
    have h := (h_step_34971 F a' b' _ _ (h_step_52439 i) h_step_45935).1
    rw [h_step_37359] at h
    have hm := h_step_6774 W h0
    linarith
  let S : ℕ → Set F := fun i => {a', b', c} ∪ {z | ∃ j : Fin s.card, j.val < i ∧ (z = (Q j).1 ∨ z = (Q j).2)}
  let aux_sym_2312 : ℕ → IntermediateField ℚ F := fun i => IntermediateField.adjoin ℚ (S i)
  have hmono : Monotone aux_sym_2312 := by
    intro i i' hii'
    apply IntermediateField.adjoin.mono
    rintro z (hz | ⟨j, hj, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨j, lt_of_lt_of_le hj hii', hz⟩
  obtain ⟨j, hj, h_step_26⟩ := finrank_lt_of_intermediate_field_number_field_lem aux_sym_2312 hmono (L + 1)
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
  have h_step_44142 : b' ∈ K :=
    IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have h_step_55273 : c ∈ K :=
    IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  let h_step_42480 : K := ⟨a', h_step_27132⟩
  let aux_sym_9925 : K := ⟨b', h_step_44142⟩
  let aux_sym_1123 : K := ⟨c, h_step_55273⟩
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
  set W := auxDef_8140 a b (P (idx 0)).1 with h_step_19561
  have h_step_30850 : 0 ≤ W := (hh F a b _ _ (h_step_44488 (idx 0)) hΔ).1
  have h_step_20727 : auxDef_8140 a b (P ⟨0, hn⟩).1 ≤ W := h_step_39703 _ _ (by simp [Fin.le_def, idx])
  have h_step_47706 : ∀ k, W ≤ auxDef_8140 a b (P (idx k)).1 := fun k => h_step_39703 _ _ (by simp [Fin.le_def, idx])
  have aux_sym_9582 : ∀ z : K, ht z = ht (z : F) := fun z => (eq_of_number_field_ring_hom_lem_8 aux_sym_6661 (algebraMap K F) z).symm
  have hm := h_step_6774 W h_step_20727
  have hab : ht h_step_42480 + ht aux_sym_9925 ≤ 10100 * (1 + W) := by
    rw [aux_sym_9582, aux_sym_9582]
    change ht a' + ht b' ≤ _
    linarith
  have h_step_39671 : 4 * h_step_42480 ^ 3 + 27 * aux_sym_9925 ^ 2 ≠ 0 := by
    intro h
    apply h_step_45935
    have hnum (m : ℕ) [m.AtLeastTwo] : ((OfNat.ofNat m : K) : F) = OfNat.ofNat m :=
      map_ofNat (algebraMap K F) m
    have h' := congrArg (fun z : K => (z : F)) h
    push_cast at h'
    rw [hnum, hnum] at h'
    exact h'
  have h_step_15968 : aux_sym_1123 ≠ 0 := fun h => hc (congrArg Subtype.val h)
  have h_step_40665 : ht aux_sym_1123 ≤ H := by rw [aux_sym_9582]; exact h_step_39626
  have key := le_of_intermediate_field_number_field_lem_5 h_step_34971 sum hG facts fibre d H h_step_42480 aux_sym_9925 aux_sym_1123 (((↑) : K → F) ⁻¹' S i₀)
    (Set.range pt) W (Submodule.finrank_le K.toSubalgebra.toSubmodule) h_step_15968 h_step_40665 h_step_39671
    (aux_eq_lem_2756 (S i₀)) h_step_30850 ?_ hab ?_
  · rw [hinj.encard_range] at key
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at key
    norm_cast at key
    omega
  ·
    intro z hz
    rw [aux_sym_9582]
    have h_step_8519 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    rcases hz with hz | ⟨i, hi, hz | hz⟩
    · rcases hz with hz | hz | hz <;> rw [hz]
      · linarith [hnn b']
      · linarith [hnn a']
      · linarith
    · have hq := h_step_25221 i W h_step_20727 (h_step_39703 _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [hnn (Q i).2]
    · have hq := h_step_25221 i W h_step_20727 (h_step_39703 _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [hnn (Q i).1]
  ·
    rintro _ ⟨k, rfl⟩
    have h_step_28457 : (pt k).2 ^ 2 = (pt k).1 ^ 3 + h_step_42480 * (pt k).1 + aux_sym_9925 := by
      apply Subtype.ext
      simpa [pt, h_step_42480, aux_sym_9925] using h_step_52439 (idx k)
    refine ⟨h_step_28457, ?_, fun w aux_sym_10106 h_step_19795 ha hb h_step_4790 => ?_⟩
    · have hw := (hh K h_step_42480 aux_sym_9925 _ _ h_step_28457 h_step_39671).2.2.2.2 F (algebraMap K F)
      rw [← hw]
      change W ≤ auxDef_8140 a' b' (Q (idx k)).1
      rw [h_step_37359]
      exact h_step_47706 k
    · exact le_of_intermediate_field_number_field_lem_6 K (hs _ (hPs (idx k))).1.2 (a' := h_step_42480) (b' := aux_sym_9925) (c' := aux_sym_1123)
        (x' := (pt k).1) rfl rfl rfl rfl w aux_sym_10106 h_step_19795 ha hb h_step_4790

theorem aux_lem_1584 : auxDef_6159 := by
  intro aux_sym_6661 h_step_34971 sum G G' hGG' facts fibre F _ _ a b c H hc h_step_39626 hΔ
  set L := auxDef_10657 G (finrank ℚ F) H with hL
  have hsub : auxDef_13824 a b c ⊆ {p ∈ auxDef_13824 a b c | p.1 * p.2 ≠ 0} ∪
      {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0} := by
    intro p hp
    by_cases h : p.1 * p.2 = 0
    · exact Or.inr ⟨hp.1, h⟩
    · exact Or.inl ⟨hp, h⟩
  have h_step_7688 : {p ∈ auxDef_13824 a b c | p.1 * p.2 ≠ 0}.encard ≤ (finrank ℚ F * (L + 1) : ℕ) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨t, aux_sym_1270, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have htf : t.Finite := Set.finite_of_encard_eq_coe htc
    have hcard : htf.toFinset.card ≤ finrank ℚ F * (L + 1) := finrank_card_le_of_number_field_lem_5 aux_sym_6661 h_step_34971 sum hGG'.1 facts fibre a b c H hc h_step_39626 hΔ htf.toFinset
      (fun p hp => aux_sym_1270 ((Set.Finite.mem_toFinset htf).mp hp))
    have he : t.encard = (htf.toFinset.card : ℕ∞) := htf.encard_eq_coe_toFinset_card
    rw [htc] at he
    norm_cast at he
    omega
  calc (auxDef_13824 a b c).encard
      ≤ ({p ∈ auxDef_13824 a b c | p.1 * p.2 ≠ 0} ∪
          {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0}).encard := Set.encard_mono hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (finrank ℚ F * (L + 1) : ℕ) + 5 := add_le_add h_step_7688 (aux_eq_zero_lem_1171 a b)
    _ = ((finrank ℚ F * (L + 1) + 5 : ℕ) : ℕ∞) := by push_cast; ring
    _ ≤ (G' (finrank ℚ F + H) : ℕ∞) := Nat.cast_le.mpr (aux_le_lem_7422 hGG' _ H)

end AuxNs3019.Integral
