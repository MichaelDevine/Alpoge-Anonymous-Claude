import Proofs.Valuation.ValuationFinrankSubmodule4
import Proofs.Submodule.SubmoduleAlgHomFinsetEq4

namespace aux_sym_5167.AuxNs6291.Height

open scoped Classical

namespace AuxNs5981

variable {L : Type} [Field L] (S : AuxNs5357 L)

noncomputable def auxDef_10169 (i : S.ι) : AuxNs84 L (S.K i) := (3 : ℤ) • (S.X i).K + (3 : ℤ) • S.aux_sym_5043 i

theorem aux_ne_zero_lem_1005 (hC : AuxNs2638) (hM : AuxNs5595) (i : S.ι) (P : aux_sym_9762 L (S.K i)) :
    S.gen ⟨i, P⟩ ^ (3 : ℤ) ≠ 0 ∧ P.aux_sym_61 (S.gen ⟨i, P⟩ ^ (3 : ℤ)) = auxDef_10169 S i P := by
  obtain ⟨h0, h_step_26621⟩ := (hM.skel L S).2.2.1 ⟨i, P⟩
  refine ⟨zpow_ne_zero _ h0, ?_⟩
  rw [P.aux_eq_lem_11419 hC.aux_sym_7194 h0, h_step_26621]
  simp [auxDef_10169]
  ring

theorem aux_eq_lem_9125 (hM : AuxNs5595) (i : S.ι) : ∀ P ∈ (S.aux_sym_5043 i).support, S.aux_sym_5043 i P = 1 := by
  intro P hP
  rw [Finsupp.mem_support_iff, (hM.skel L S).2.1 i P] at hP
  rw [(hM.skel L S).2.1 i P]
  split_ifs at hP ⊢ <;> simp_all

theorem aux_mem_lem_881 (hM : AuxNs5595) {δ : S.aux_sym_10325} (hδ : δ ∈ S.aux_decl_114) : δ.2 ∈ (S.aux_sym_5043 δ.1).support := by
  rw [Finsupp.mem_support_iff, (hM.skel L S).2.1 δ.1 δ.2]
  simp [hδ]

theorem aux_mem_lem_1424 (y : ∀ i, S.K i) (hy : ∀ i, y i ∈ aux_sym_2217 L (auxDef_10169 S i))
    (hnd : ∀ δ ∈ S.aux_decl_114, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) =
      (-1) ^ (3 : ℤ) * (S.aux_sym_2786 δ).2.val (y (S.aux_sym_2786 δ).1 * S.gen (S.aux_sym_2786 δ) ^ (3 : ℤ))) : y ∈ S.aux_sym_4509 3 0 :=
  Submodule.subset_span ⟨fun i => by simpa [Frame.R, auxDef_10169] using hy i, hnd⟩

theorem aux_eq_lem_10740 (hC : AuxNs2638) (hM : AuxNs5595) (i : S.ι) (hi : 0 < S.d i) (B : AuxNs84 L (S.K i))
    (hB : ∀ P ∈ B.support, B P = 1) (h_step_14542 : B.aux_sym_377 ≤ (S.aux_sym_5043 i).aux_sym_377 + 1) (c : aux_sym_9762 L (S.K i) → L) :
    ∃ f ∈ aux_sym_2217 L (auxDef_10169 S i), ∀ P ∈ B.support, P.aux_decl_218 0 (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) ∧
      P.val (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) = c P :=
  aux_eq_lem_14620 hC (auxDef_10169 S i) B hB (by
    have hK := hC.fld_1093 L (S.K i) (S.X i)
    have hd : S.d i = ((S.X i).K).aux_sym_377 + (S.aux_sym_5043 i).aux_sym_377 := AuxNs84.aux_lem_25787 _ _
    rw [auxDef_10169, AuxNs84.aux_lem_22815, AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, AuxNs84.aux_lem_9692]
    omega) (fun P => S.gen ⟨i, P⟩ ^ (3 : ℤ)) (fun P _ => aux_ne_zero_lem_1005 S hC hM i P) c

theorem aux_sym_8699 (hC : AuxNs2638) (hM : AuxNs5595) (hS : S.auxDef_3918) (j : S.ι) (hj : S.d j = 0) :
    ∃ y ∈ S.aux_sym_4509 3 0, (∀ i (P : aux_sym_9762 L (S.K i)), P.aux_decl_218 0 (y i * S.gen ⟨i, P⟩ ^ (3 : ℤ))) ∧
      (∀ δ ∈ S.aux_decl_114, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) =
        (-1) ^ (3 : ℤ) * (S.aux_sym_2786 δ).2.val (y (S.aux_sym_2786 δ).1 * S.gen (S.aux_sym_2786 δ) ^ (3 : ℤ))) ∧
      y j ≠ 0 ∧ ∀ P : aux_sym_9762 L (S.K j), P.aux_sym_61 (y j * S.gen ⟨j, P⟩ ^ (3 : ℤ)) = 0 := by
  obtain ⟨hd, aux_sym_10268⟩ := hS
  obtain ⟨s, hs, hs0, hsP⟩ := aux_lem_7493 hC (auxDef_10169 S j) ((hd j).2 hj) (by
    have h : S.d j = ((S.X j).K).aux_sym_377 + (S.aux_sym_5043 j).aux_sym_377 := AuxNs84.aux_lem_25787 _ _
    rw [auxDef_10169, AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, AuxNs84.aux_lem_9692]
    omega)
  let z : ∀ i, S.K i := Pi.single j s
  have aux_sym_6589 : ∀ i, ∃ f : S.K i, 0 < S.d i → f ∈ aux_sym_2217 L (auxDef_10169 S i) ∧ ∀ P ∈ (S.aux_sym_5043 i).support,
      P.aux_decl_218 0 (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) ∧ P.val (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) =
        -(S.aux_sym_2786 ⟨i, P⟩).2.val (z (S.aux_sym_2786 ⟨i, P⟩).1 * S.gen (S.aux_sym_2786 ⟨i, P⟩) ^ (3 : ℤ)) := fun i => by
    by_cases hi : 0 < S.d i
    · obtain ⟨f, hf, hfv⟩ := aux_eq_lem_10740 S hC hM i hi (S.aux_sym_5043 i) (aux_eq_lem_9125 S hM i) (by omega) _
      exact ⟨f, fun _ => ⟨hf, hfv⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose f hf using aux_sym_6589
  let y : ∀ i, S.K i := fun i => if 0 < S.d i then f i else z i
  have h_step_36044 : ∀ i, y i ∈ aux_sym_2217 L (auxDef_10169 S i) := fun i => by
    by_cases hi : 0 < S.d i
    · simp only [y, hi, ↓reduceIte]
      exact (hf i hi).1
    · simp only [y, hi, z, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simpa using hs
      · rw [Pi.single_eq_of_ne hij]
        exact Submodule.zero_mem _
  have h_step_52459 : y j = s := by simp [y, hj, z]
  have hnd : ∀ δ ∈ S.aux_decl_114, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) =
      (-1) ^ (3 : ℤ) * (S.aux_sym_2786 δ).2.val (y (S.aux_sym_2786 δ).1 * S.gen (S.aux_sym_2786 δ) ^ (3 : ℤ)) := by
    intro δ hδ
    by_cases hi : 0 < S.d δ.1
    · have h_step_19063 : ¬ 0 < S.d (S.aux_sym_2786 δ).1 := fun h => by have := (aux_sym_10268 δ hδ).mpr h; omega
      have := ((hf δ.1 hi).2 δ.2 (aux_mem_lem_881 S hM hδ)).2
      simp only [y, hi, h_step_19063, ↓reduceIte]
      rw [this]
      norm_num
    · have h_step_24935 : S.d δ.1 = 0 := le_antisymm (not_lt.mp hi) (hd δ.1).1
      have h_step_19063 : 0 < S.d (S.aux_sym_2786 δ).1 := (aux_sym_10268 δ hδ).mp h_step_24935
      have := ((hf _ h_step_19063).2 _ (aux_mem_lem_881 S hM (S.aux_sym_1375.mpr hδ))).2
      simp only [y, hi, h_step_19063, ↓reduceIte]
      rw [this, S.aux_sym_5386]
      norm_num
  refine ⟨y, aux_mem_lem_1424 S y h_step_36044 hnd, fun i P => aux_lem_3547 hC (h_step_36044 i) (aux_ne_zero_lem_1005 S hC hM i P).2, hnd,
    h_step_52459 ▸ hs0, fun P => ?_⟩
  rw [h_step_52459, hC.aux_sym_7194 L (S.K j) P _ _ hs0 (aux_ne_zero_lem_1005 S hC hM j P).1, hsP, (aux_ne_zero_lem_1005 S hC hM j P).2]
  ring

end AuxNs5981

open AuxNs5981 in
theorem aux_lem_29802 : auxDef_517 := by
  intro hC hM L _ S hS β
  obtain ⟨hd, aux_sym_10268⟩ := hS
  have h3 : S.gen β ^ 3 = S.gen β ^ (3 : ℤ) := (zpow_ofNat _ 3).symm
  rw [h3]
  by_cases aux_sym_989 : S.d β.1 = 0
  · obtain ⟨y, hy, -, -, hy0, hyo⟩ := aux_sym_8699 S hC hM ⟨hd, aux_sym_10268⟩ β.1 aux_sym_989
    exact ⟨y, hy, hy0, hyo β.2⟩
  by_cases hn : β ∈ S.aux_decl_114
  · have hj : S.d (S.aux_sym_2786 β).1 = 0 := by
      have h2 := aux_sym_10268 β hn
      have := (hd (S.aux_sym_2786 β).1).1
      by_contra h
      exact aux_sym_989 (h2.mpr (lt_of_le_of_ne this (Ne.symm h)))
    obtain ⟨y, hy, hreg, hnd, hy0, hyo⟩ := aux_sym_8699 S hC hM ⟨hd, aux_sym_10268⟩ _ hj
    have aux_sym_8036 : (S.aux_sym_2786 β).2.val (y (S.aux_sym_2786 β).1 * S.gen (S.aux_sym_2786 β) ^ (3 : ℤ)) ≠ 0 := by
      have hp := hyo (S.aux_sym_2786 β).2
      have h0 : y (S.aux_sym_2786 β).1 * S.gen (S.aux_sym_2786 β) ^ (3 : ℤ) ≠ 0 :=
        mul_ne_zero hy0 (aux_ne_zero_lem_1005 S hC hM _ (S.aux_sym_2786 β).2).1
      exact ((S.aux_sym_2786 β).2.aux_iff_lem_31 hC h0 (Or.inr hp.ge)).mpr hp
    have aux_sym_1515 : β.2.val (y β.1 * S.gen β ^ (3 : ℤ)) ≠ 0 := by
      rw [hnd β hn]
      simpa using aux_sym_8036
    have h0 : y β.1 * S.gen β ^ (3 : ℤ) ≠ 0 := fun h => aux_sym_1515 (by rw [h]; exact aux_sym_290 hC _)
    exact ⟨y, hy, left_ne_zero_of_mul h0, (β.2.aux_iff_lem_31 hC h0 (hreg β.1 β.2)).mp aux_sym_1515⟩
  have hi : 0 < S.d β.1 := lt_of_le_of_ne (hd β.1).1 (Ne.symm aux_sym_989)
  have h_step_45916 : S.aux_sym_5043 β.1 β.2 = 0 := by
    rw [(hM.skel L S).2.1 β.1 β.2]
    simp [hn]
  set B : AuxNs84 L (S.K β.1) := S.aux_sym_5043 β.1 + Finsupp.single β.2 1 with h_step_18648
  have hB : ∀ P ∈ B.support, B P = 1 := by
    intro P hP
    by_cases h_step_27423 : P = β.2
    · subst h_step_27423
      simp [h_step_18648, h_step_45916]
    · rw [Finsupp.mem_support_iff] at hP
      simp only [h_step_18648, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Ne.symm h_step_27423, ↓reduceIte,
        add_zero] at hP ⊢
      exact aux_eq_lem_9125 S hM β.1 P (Finsupp.mem_support_iff.mpr hP)
  obtain ⟨f, hf, hfv⟩ := aux_eq_lem_10740 S hC hM β.1 hi _ hB
    (by rw [h_step_18648, AuxNs84.aux_lem_25787, finsupp_eq_lem_38]) (fun P => if P = β.2 then 1 else 0)
  have hsupp : ∀ P, S.aux_sym_5043 β.1 P ≠ 0 → P ∈ B.support := by
    intro P hP
    by_cases h_step_27423 : P = β.2
    · subst h_step_27423; simp [h_step_18648, h_step_45916]
    · rw [Finsupp.mem_support_iff]
      simpa [h_step_18648, Finsupp.single_apply, Ne.symm h_step_27423] using hP
  let y : ∀ i, S.K i := Pi.single β.1 f
  have aux_sym_6647 : ∀ δ ∈ S.aux_decl_114, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) = 0 := by
    rintro ⟨j, P⟩ hδ
    obtain rfl | hj := eq_or_ne j β.1
    · have hP : P ≠ β.2 := fun h => hn (by subst h; exact hδ)
      have hc := (hfv P (hsupp P (by rw [aux_eq_lem_9125 S hM _ P (aux_mem_lem_881 S hM hδ)]; norm_num))).2
      simp only [y, Pi.single_eq_same]
      simp only [hc, hP, ↓reduceIte]
    · simp only [y, Pi.single_eq_of_ne hj, zero_mul]
      exact aux_sym_290 hC _
  have h_step_36044 : ∀ i, y i ∈ aux_sym_2217 L (auxDef_10169 S i) := fun i => by
    obtain rfl | hij := eq_or_ne i β.1
    · simpa [y] using hf
    · simp only [y, Pi.single_eq_of_ne hij]
      exact Submodule.zero_mem _
  have hy := aux_mem_lem_1424 S y h_step_36044 fun δ hδ => by
    rw [aux_sym_6647 δ hδ, aux_sym_6647 _ (S.aux_sym_1375.mpr hδ), mul_zero]
  have h_step_42946 : β.2 ∈ B.support := by simp [h_step_18648, h_step_45916]
  obtain ⟨hreg, aux_sym_1515⟩ := hfv β.2 h_step_42946
  simp only [↓reduceIte] at aux_sym_1515
  have h0 : f * S.gen β ^ (3 : ℤ) ≠ 0 := fun h => by rw [h, aux_sym_290 hC] at aux_sym_1515; exact zero_ne_one aux_sym_1515
  refine ⟨y, hy, ?_, ?_⟩
  · simpa [y] using left_ne_zero_of_mul h0
  · simp only [y, Pi.single_eq_same]
    exact (β.2.aux_iff_lem_31 hC h0 hreg).mp (by rw [aux_sym_1515]; exact one_ne_zero)

end aux_sym_5167.AuxNs6291.Height
