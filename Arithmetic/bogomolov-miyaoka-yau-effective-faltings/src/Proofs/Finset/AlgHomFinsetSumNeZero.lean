import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

open scoped Classical

namespace AlgHomFinsetNs2

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (P : aux_sym_9762 k F)

private theorem aux_ne_zero_lem_882 {z : F} (hz : P.aux_sym_61 z = 1) : z ≠ 0 := by
  rintro rfl
  rw [P.aux_sym_210] at hz
  exact absurd hz (by norm_num)

private theorem alg_hom_lem_135 (hM : auxDef_6758) (hC : algHomDef_173) {z : F} (hz : P.aux_sym_61 z = 1) (c : k)
    {n i : ℤ} (hi : n ≤ i) : P.aux_decl_218 n (algebraMap k F c * z ^ i) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  · refine Or.inr ?_
    rw [P.alg_hom_eq_lem_51 hM hC hc, P.aux_eq_lem_11419 hM (aux_ne_zero_lem_882 P hz), hz, mul_one]
    exact hi

private theorem aux_lem_26850 (hM : auxDef_6758) {z g : F} (hz : P.aux_sym_61 z = 1) (hg : P.aux_decl_218 0 g) {n N : ℤ}
    (hN : n ≤ N) : P.aux_decl_218 n (z ^ N * g) := by
  have h1 : P.aux_decl_218 N (z ^ N) :=
    Or.inr (by rw [P.aux_eq_lem_11419 hM (aux_ne_zero_lem_882 P hz), hz, mul_one])
  exact P.aux_lem_27824 hN (by simpa using P.aux_sym_1014 hM h1 hg)

private theorem alg_hom_finset_mem_lem (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) {z g : F} (hz : P.aux_sym_61 z = 1)
    (c : ℤ → k) (hg : P.aux_decl_218 0 g) {m N : ℤ} (hmN : m ≤ N) :
    P.aux_decl_218 m ((∑ i ∈ Finset.Ico m N, algebraMap k F (c i) * z ^ i) + z ^ N * g) :=
  hA k F P m _ _ (P.sum_mem_of_finset_lem_38 hA _ m _ fun i hi =>
      alg_hom_lem_135 P hM hC hz (c i) (Finset.mem_Ico.mp hi).1)
    (aux_lem_26850 P hM hz hg hmN)

private theorem alg_hom_finset_eq_zero_lem_3 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) {z g : F}
    (hz : P.aux_sym_61 z = 1) (c : ℤ → k) (hg : P.aux_decl_218 0 g) (n : ℕ) :
    ∀ m N : ℤ, N - m = n →
      (∑ i ∈ Finset.Ico m N, algebraMap k F (c i) * z ^ i) + z ^ N * g = 0 →
      ∀ i ∈ Finset.Ico m N, c i = 0 := by
  have h_step_18726 := aux_ne_zero_lem_882 P hz
  induction n with
  | zero =>
    intro m N hn _ i hi
    rw [Finset.mem_Ico] at hi
    omega
  | succ n ih =>
    intro m N hn hsum
    have hmN : m < N := by omega
    rw [← Finset.insert_Ico_add_one_left_eq_Ico hmN, Finset.sum_insert (by simp),
      add_assoc] at hsum
    have h_step_12352 := alg_hom_finset_mem_lem P hM hA hC hz c hg (show m + 1 ≤ N by omega)
    have aux_sym_7610 : c m = 0 := by
      by_contra hc
      have h1 := eq_neg_of_add_eq_zero_left hsum
      have h2 := P.aux_sym_7075 hM h_step_12352
      rw [← h1] at h2
      have aux_sym_8036 : algebraMap k F (c m) * z ^ m ≠ 0 :=
        mul_ne_zero ((map_ne_zero _).mpr hc) (zpow_ne_zero _ h_step_18726)
      rw [P.aux_iff_lem_967 aux_sym_8036, P.alg_hom_eq_lem_51 hM hC hc, P.aux_eq_lem_11419 hM h_step_18726, hz] at h2
      omega
    rw [aux_sym_7610, map_zero, zero_mul, zero_add] at hsum
    intro i hi
    by_cases aux_sym_6739 : i = m
    · rw [aux_sym_6739]
      exact aux_sym_7610
    · exact ih (m + 1) N (by omega) hsum i (by rw [Finset.mem_Ico] at hi ⊢; omega)

private theorem alg_hom_finset_eq_lem_2 (hM : auxDef_6758) (hV : algHomDef_121) {z : F}
    (hz : P.aux_sym_61 z = 1) (f : F) (n : ℕ) :
    P.aux_decl_218 0 (P.aux_decl_320 z f n) ∧
      f = (∑ i ∈ Finset.Ico (P.aux_sym_61 f) (P.aux_sym_61 f + n), algebraMap k F (P.aux_decl_4 z i f) * z ^ i) +
        z ^ (P.aux_sym_61 f + n) * P.aux_decl_320 z f n := by
  have h_step_18726 := aux_ne_zero_lem_882 P hz
  induction n with
  | zero =>
    have hr : P.aux_decl_320 z f 0 = f * z ^ (-P.aux_sym_61 f) := rfl
    refine ⟨?_, ?_⟩
    · by_cases hf : f = 0
      · exact Or.inl (by rw [hr, hf, zero_mul])
      · refine Or.inr ?_
        rw [hr, hM k F P _ _ hf (zpow_ne_zero _ h_step_18726), P.aux_eq_lem_11419 hM h_step_18726, hz]
        omega
    · rw [hr, Nat.cast_zero, add_zero, Finset.Ico_self, Finset.sum_empty, zero_add, zpow_neg,
        mul_comm f, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ h_step_18726), one_mul]
  | succ n ih =>
    obtain ⟨h0, hf⟩ := ih
    have hr : P.aux_decl_320 z f (n + 1) =
        (P.aux_decl_320 z f n - algebraMap k F (P.val (P.aux_decl_320 z f n))) / z := rfl
    have h_step_36023 : P.aux_decl_4 z (P.aux_sym_61 f + n) f = P.val (P.aux_decl_320 z f n) := by
      have hn : ¬P.aux_sym_61 f + n < P.aux_sym_61 f := by omega
      unfold aux_sym_9762.aux_decl_4
      simp only [hn, ↓reduceIte]
      congr 2
      omega
    refine ⟨?_, ?_⟩
    · rw [hr, div_eq_mul_inv]
      have hi : P.aux_decl_218 (-1) z⁻¹ := Or.inr (by rw [P.aux_eq_lem_15486 hM h_step_18726, hz])
      simpa using P.aux_sym_1014 hM (P.aux_sym_1310 hV h0) hi
    · rw [Nat.cast_succ, ← add_assoc,
        ← Finset.insert_Ico_right_eq_Ico_add_one (by omega : P.aux_sym_61 f ≤ P.aux_sym_61 f + n),
        Finset.sum_insert Finset.right_notMem_Ico, h_step_36023, hr, zpow_add_one₀ h_step_18726]
      conv_lhs => rw [hf]
      field_simp
      ring

private theorem aux_lem_1574 (hM : auxDef_6758) (hV : algHomDef_121) {z f : F}
    (hz : P.aux_sym_61 z = 1) (hf : f ≠ 0) {m : ℤ} (hm : m ≤ P.aux_sym_61 f) (N : ℤ) :
    ∃ g, P.aux_decl_218 0 g ∧
      f = (∑ i ∈ Finset.Ico m N, algebraMap k F (P.aux_decl_4 z i f) * z ^ i) + z ^ N * g := by
  have h_step_18726 := aux_ne_zero_lem_882 P hz
  have aux_sym_8976 : ∀ i < P.aux_sym_61 f, P.aux_decl_4 z i f = 0 := fun i hi => by
    unfold aux_sym_9762.aux_decl_4
    simp only [hi, ↓reduceIte]
  by_cases hN : N ≤ P.aux_sym_61 f
  · refine ⟨f * z ^ (-N), Or.inr ?_, ?_⟩
    · rw [hM k F P _ _ hf (zpow_ne_zero _ h_step_18726), P.aux_eq_lem_11419 hM h_step_18726, hz]
      omega
    · rw [Finset.sum_eq_zero fun i hi => by
          rw [aux_sym_8976 i (by rw [Finset.mem_Ico] at hi; omega), map_zero, zero_mul],
        zero_add, zpow_neg, mul_comm f, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ h_step_18726),
        one_mul]
  · obtain ⟨h0, aux_sym_4200⟩ := alg_hom_finset_eq_lem_2 P hM hV hz f (N - P.aux_sym_61 f).toNat
    have hN' : P.aux_sym_61 f + ((N - P.aux_sym_61 f).toNat : ℤ) = N := by omega
    rw [hN'] at aux_sym_4200
    refine ⟨_, h0, ?_⟩
    rw [← Finset.sum_subset (Finset.Ico_subset_Ico_left hm) fun i hi hi' => by
      rw [aux_sym_8976 i (by rw [Finset.mem_Ico] at hi hi'; omega), map_zero, zero_mul]]
    exact aux_sym_4200

private theorem aux_eq_zero_lem_971 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (hV : algHomDef_121) (z : F) (n : ℕ) :
    P.aux_decl_320 z 0 n = 0 := by
  induction n with
  | zero => exact zero_mul _
  | succ n ih =>
    have hr : P.aux_decl_320 z 0 (n + 1) =
        (P.aux_decl_320 z 0 n - algebraMap k F (P.val (P.aux_decl_320 z 0 n))) / z := rfl
    have aux_sym_6589 : P.val (0 : F) = 0 := by
      simpa using P.alg_hom_eq_lem_71 hM hA hC hV (0 : k)
    rw [hr, ih, aux_sym_6589, map_zero, sub_zero, zero_div]

end AlgHomFinsetNs2

theorem aux_lem_17166 : auxDef_5390 := by
  intro hM hA hC _ hV _
  refine ⟨?_, ?_⟩
  · intro k F _ _ _ _ P z f hz hf
    refine ⟨fun i hi => by unfold aux_sym_9762.aux_decl_4; simp only [hi, ↓reduceIte], ?_⟩
    unfold aux_sym_9762.aux_decl_4
    simp only [lt_irrefl, ↓reduceIte, sub_self, Int.toNat_zero]
    intro aux_sym_6589
    have h0 := (AlgHomFinsetNs2.alg_hom_finset_eq_lem_2 P hM hV hz f 0).1
    have h1 := P.aux_sym_1310 hV h0
    rw [aux_sym_6589, map_zero, sub_zero] at h1
    have h_step_18726 := AlgHomFinsetNs2.aux_ne_zero_lem_882 P hz
    have hr : P.aux_decl_320 z f 0 = f * z ^ (-P.aux_sym_61 f) := rfl
    have aux_sym_8036 : P.aux_decl_320 z f 0 ≠ 0 := by
      rw [hr]
      exact mul_ne_zero hf (zpow_ne_zero _ h_step_18726)
    rw [P.aux_iff_lem_967 aux_sym_8036, hr, hM k F P _ _ hf (zpow_ne_zero _ h_step_18726), P.aux_eq_lem_11419 hM h_step_18726, hz] at h1
    omega
  · intro k F _ _ _ _ P z f g m N c hz hg hmN hf
    have aux_sym_8976 : ∀ i < P.aux_sym_61 f, P.aux_decl_4 z i f = 0 := fun i hi => by
      unfold aux_sym_9762.aux_decl_4
      simp only [hi, ↓reduceIte]
    by_cases aux_sym_706 : f = 0
    · have h_step_36023 : ∀ i, P.aux_decl_4 z i f = 0 := fun i => by
        unfold aux_sym_9762.aux_decl_4
        split_ifs
        · rfl
        · rw [aux_sym_706, AlgHomFinsetNs2.aux_eq_zero_lem_971 P hM hA hC hV]
          simpa using P.alg_hom_eq_lem_71 hM hA hC hV (0 : k)
      have hsum := hf.symm.trans aux_sym_706
      refine ⟨fun i _ => h_step_36023 i, fun i hi => ?_⟩
      rw [h_step_36023 i, eq_comm]
      exact AlgHomFinsetNs2.alg_hom_finset_eq_zero_lem_3 P hM hA hC hz c hg (N - m).toNat m N
        (by omega) hsum i hi
    · have aux_sym_1561 : P.aux_decl_218 m f := by
        rw [hf]
        exact AlgHomFinsetNs2.alg_hom_finset_mem_lem P hM hA hC hz c hg hmN
      have hm : m ≤ P.aux_sym_61 f := (P.aux_iff_lem_967 aux_sym_706).mp aux_sym_1561
      refine ⟨fun i hi => aux_sym_8976 i (by omega), fun i hi => ?_⟩
      obtain ⟨g', hg', aux_sym_4200⟩ := AlgHomFinsetNs2.aux_lem_1574 P hM hV hz aux_sym_706 hm N
      have hdiff : (∑ j ∈ Finset.Ico m N, algebraMap k F (P.aux_decl_4 z j f - c j) * z ^ j) +
          z ^ N * (g' - g) = 0 := by
        have h : (∑ j ∈ Finset.Ico m N, algebraMap k F (P.aux_decl_4 z j f - c j) * z ^ j) +
            z ^ N * (g' - g) =
            ((∑ j ∈ Finset.Ico m N, algebraMap k F (P.aux_decl_4 z j f) * z ^ j) + z ^ N * g') -
            ((∑ j ∈ Finset.Ico m N, algebraMap k F (c j) * z ^ j) + z ^ N * g) := by
          simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
          ring
        rw [h, ← aux_sym_4200, ← hf, sub_self]
      exact sub_eq_zero.mp (AlgHomFinsetNs2.alg_hom_finset_eq_zero_lem_3 P hM hA hC hz _
        (P.aux_sym_3675 hM hA hg' hg) (N - m).toNat m N (by omega) hdiff i hi)

end aux_sym_5167.AuxNs6291
