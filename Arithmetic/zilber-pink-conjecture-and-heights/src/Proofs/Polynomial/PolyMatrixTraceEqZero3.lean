import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyDefs3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix

section h_step_52433
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] {T : Submodule K (aux_sym_3583 n K)} (R : AuxNs2394 L T)

theorem aux_sym_3700 (k : Fin R.m) {s : aux_sym_3583 n K} (hs : s ∈ T) : R.π k *ᵥ s = 0 := (R.aux_sym_3763 k).2.2.2 s hs

theorem aux_eq_lem_9363 (k j : Fin R.m) : R.π k *ᵥ R.z j = if k = j then R.z j else 0 := by
  split_ifs with h
  · subst h; exact (R.aux_sym_3763 k).2.1
  · exact (R.aux_sym_3763 j).2.2.1 k h

theorem aux_eq_lem_4626 (k : Fin R.m) (y : aux_sym_3583 n K) : ∃ c : K, R.π k *ᵥ y = c • R.z k := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 k)
  exact ⟨c, hc.symm⟩

theorem aux_eq_lem_13571 (k j : Fin R.m) (y : aux_sym_3583 n K) :
    R.π k *ᵥ (R.π j *ᵥ y) = if k = j then R.π j *ᵥ y else 0 := by
  obtain ⟨c, hc⟩ := aux_eq_lem_4626 R j y
  rw [hc, mulVec_smul, aux_eq_lem_9363]
  split_ifs <;> simp

theorem aux_iff_lem_301 (y : aux_sym_3583 n K) : y ∈ T ↔ ∀ k, R.π k *ᵥ y = 0 := by
  constructor
  · intro hy k; exact aux_sym_3700 R k hy
  · intro h
    have := (R.dec y).1
    simpa [h] using this

theorem sum_eq_lem_525 {s : aux_sym_3583 n K} (hs : s ∈ T) (y : aux_sym_3583 n K) :
    ad L K s *ᵥ y = ∑ j, R.α j s • (R.π j *ᵥ y) := by
  have ht := (R.dec y).1
  have e1 : y = (y - ∑ j, R.π j *ᵥ y) + ∑ j, R.π j *ᵥ y := by abel
  conv_lhs => rw [e1]
  rw [mulVec_add, (R.aux_sym_7358 s hs).1 _ ht, zero_add, mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨c, hc⟩ := aux_eq_lem_4626 R j y
  rw [hc, mulVec_smul, ((R.aux_sym_7358 s hs).2 j).1, smul_comm]

theorem aux_eq_lem_9393 {s : aux_sym_3583 n K} (hs : s ∈ T) (k : Fin R.m) (y : aux_sym_3583 n K) :
    R.π k *ᵥ (ad L K s *ᵥ y) = R.α k s • (R.π k *ᵥ y) := by
  rw [sum_eq_lem_525 R hs, mulVec_sum]
  simp_rw [mulVec_smul, aux_eq_lem_13571]
  simp

theorem aux_mem_lem_2639 (i : Fin R.m) : R.c i ∈ T := (R.co i).1
theorem aux_eq_lem_1046 (i j : Fin R.m) : R.α j (R.c i) = (R.A i j : K) := ((R.co i).2.2 j).1
theorem aux_ne_zero_lem_548 (i : Fin R.m) : R.z i ≠ 0 := (R.aux_sym_3763 i).1

theorem aux_eq_lem_7623 [CharZero K] (i : Fin R.m) : R.α i (R.c i) = 2 := by
  rw [aux_eq_lem_1046, (R.co i).2.1]; norm_num

theorem aux_ne_zero_lem_814 [CharZero K] (i : Fin R.m) : ∃ s ∈ T, R.α i s ≠ 0 :=
  ⟨R.c i, aux_mem_lem_2639 R i, by rw [aux_eq_lem_7623]; norm_num⟩

theorem aux_ne_lem_59 (i j : Fin R.m) (h : i ≠ j) : ∃ s ∈ T, R.α i s ≠ R.α j s := by
  by_contra hc
  push_neg at hc
  exact h (R.inj i j hc)

theorem aux_eq_lem_12617 [CharZero K] (i : Fin R.m) {y : aux_sym_3583 n K} (hy : ∀ s ∈ T, ad L K s *ᵥ y = R.α i s • y) :
    ∃ c : K, y = c • R.z i := by
  have hk : ∀ k, k ≠ i → R.π k *ᵥ y = 0 := by
    intro k hk
    obtain ⟨s, hs, aux_sym_8036⟩ := aux_ne_lem_59 R k i hk
    have h1 := aux_eq_lem_9393 R hs k y
    rw [hy s hs, mulVec_smul] at h1
    have : (R.α i s - R.α k s) • (R.π k *ᵥ y) = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h).symm aux_sym_8036
    · exact h
  obtain ⟨c, hc⟩ := aux_eq_lem_4626 R i y
  refine ⟨c, ?_⟩
  obtain ⟨s, hs, aux_sym_8036⟩ := aux_ne_zero_lem_814 R i
  have e1 := hy s hs
  have e2 : ad L K s *ᵥ y = R.α i s • (R.π i *ᵥ y) := by
    rw [sum_eq_lem_525 R hs, Finset.sum_eq_single i (fun k _ hki => by rw [hk k hki, smul_zero])
      (fun h => absurd (Finset.mem_univ i) h)]
  have : R.α i s • (y - R.π i *ᵥ y) = 0 := by rw [smul_sub, ← e1, ← e2, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · exact absurd h aux_sym_8036
  · rw [← hc]; exact sub_eq_zero.1 h

theorem aux_eq_lem_12133 (i : Fin R.m) : R.aux_sym_6568 (R.aux_sym_6568 i) = i :=
  R.inj _ _ fun s hs => by rw [((R.aux_sym_7358 s hs).2 (R.aux_sym_6568 i)).2, ((R.aux_sym_7358 s hs).2 i).2, neg_neg]

theorem aux_ne_lem_47 [CharZero K] (i : Fin R.m) : R.aux_sym_6568 i ≠ i := by
  intro h
  obtain ⟨s, hs, aux_sym_8036⟩ := aux_ne_zero_lem_814 R i
  have := ((R.aux_sym_7358 s hs).2 i).2
  rw [h] at this
  exact aux_sym_8036 (by linear_combination this / 2)

end h_step_52433

section h_step_13212
variable {K : Type} [Field K] {N : ℕ}

theorem aux_eq_lem_640 {M : ℕ} (c : K) (A : aux_sym_5046 M K) (x : aux_sym_3583 M K) : (c • A) *ᵥ x = c • (A *ᵥ x) := by
  ext i; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem aux_eq_lem_12154 {M : ℕ} {A B : aux_sym_5046 M K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simp only [Matrix.toLin'_apply, h])

theorem eq_of_matrix_lem_183 {M M' : ℕ} {A B : Matrix (Fin M') (Fin M) K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simp only [Matrix.toLin'_apply, h])

theorem aux_eq_lem_15838 {M : ℕ} {A e : aux_sym_5046 M K} (h : A * e = e * A) (y : aux_sym_3583 M K) : A *ᵥ (e *ᵥ y) = e *ᵥ (A *ᵥ y) := by
  rw [mulVec_mulVec, h, ← mulVec_mulVec]

theorem aux_eq_zero_lem_610 [CharZero K] {H E F : aux_sym_5046 N K} (hef : E * F - F * E = H) (h_step_45416 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : aux_sym_3583 N K} (aux_sym_6589 : H *ᵥ v = 0) (h1 : E *ᵥ (E *ᵥ v) = 0)
    (h2 : F *ᵥ (F *ᵥ v) = 0) (h3 : F *ᵥ (F *ᵥ (E *ᵥ v)) = 0) : E *ᵥ v = 0 := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) h_step_45416
    simp only [sub_mulVec, ← mulVec_mulVec, aux_eq_lem_640] at this
    exact sub_eq_iff_eq_add'.1 this
  have C : ∀ x, H *ᵥ (F *ᵥ x) = F *ᵥ (H *ᵥ x) + (-2 : K) • (F *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) hhf
    simp only [sub_mulVec, ← mulVec_mulVec, aux_eq_lem_640] at this
    exact sub_eq_iff_eq_add'.1 this
  have hu : H *ᵥ (F *ᵥ v) = (-2 : K) • (F *ᵥ v) := by rw [C, aux_sym_6589, mulVec_zero, zero_add]
  have h_step_9403 : F *ᵥ (E *ᵥ v) = E *ᵥ (F *ᵥ v) := by rw [A v, aux_sym_6589, add_zero]
  have A' := A (F *ᵥ v)
  rw [h2, mulVec_zero, hu] at A'
  have h_step_16324 : F *ᵥ (F *ᵥ (E *ᵥ v)) = (2 : K) • (F *ᵥ v) := by
    rw [h_step_9403, eq_sub_of_add_eq A'.symm]; simp
  have hu0 : F *ᵥ v = 0 := by
    rw [h3] at h_step_16324
    exact (smul_eq_zero.1 h_step_16324.symm).resolve_left two_ne_zero
  have h_step_27723 : F *ᵥ (E *ᵥ v) = 0 := by rw [h_step_9403, hu0, mulVec_zero]
  have h_step_9457 : H *ᵥ (E *ᵥ v) = (2 : K) • (E *ᵥ v) := by rw [B, aux_sym_6589, mulVec_zero, zero_add]
  have A2 := A (E *ᵥ v)
  rw [h_step_27723, mulVec_zero, h1, mulVec_zero, zero_add, h_step_9457] at A2
  exact (smul_eq_zero.1 A2.symm).resolve_left two_ne_zero

end h_step_13212


section h_step_5137
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] [CharZero K] {T : Submodule K (aux_sym_3583 n K)} (R : AuxNs2394 L T)

include R in
theorem aux_sym_3887 {e : aux_sym_5046 n K} (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {s : aux_sym_3583 n K} (hs : s ∈ T) :
    e *ᵥ s ∈ T := by
  rw [aux_iff_lem_301 R]
  intro k
  have h0 : ad L K (R.c k) *ᵥ (e *ᵥ s) = 0 := by
    rw [aux_eq_lem_15838 (hT _ (aux_mem_lem_2639 R k)), (R.aux_sym_7358 _ (aux_mem_lem_2639 R k)).1 s hs, mulVec_zero]
  have := aux_eq_lem_9393 R (aux_mem_lem_2639 R k) k (e *ᵥ s)
  rw [h0, mulVec_zero, aux_eq_lem_7623] at this
  exact (smul_eq_zero.1 this.symm).resolve_left two_ne_zero

theorem aux_sym_3177 {e : aux_sym_5046 n K} (he : e * e = e) (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) (i : Fin R.m) :
    e *ᵥ R.z i = R.z i ∨ e *ᵥ R.z i = 0 := by
  obtain ⟨c, hc⟩ := aux_eq_lem_12617 R i (y := e *ᵥ R.z i) fun s hs => by
    rw [aux_eq_lem_15838 (hT s hs), ((R.aux_sym_7358 s hs).2 i).1, mulVec_smul]
  have h2 : e *ᵥ (e *ᵥ R.z i) = e *ᵥ R.z i := by rw [mulVec_mulVec, he]
  rw [hc, mulVec_smul, hc, smul_smul] at h2
  have : (c * c - c) • R.z i = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · have : c * (c - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h0 | h1
    · right; rw [hc, h0, zero_smul]
    · left; rw [hc, sub_eq_zero.1 h1, one_smul]
  · exact absurd h (aux_ne_zero_lem_548 R i)

theorem aux_eq_lem_8627 {e : aux_sym_5046 n K} (h_step_50760 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) {s : aux_sym_3583 n K} (hs : s ∈ T) :
    R.α i (e *ᵥ s) = R.α i s := by
  have aux_sym_2136 := aux_sym_3887 R hT hs
  have h1 : ad L K (e *ᵥ s) *ᵥ R.z i = R.α i s • R.z i := by
    rw [aux_sym_6671.L.aux_eq_lem_10312 (L := L) (e *ᵥ s) (R.z i), aux_eq_lem_15838 (h_step_50760 _ hi) s, aux_sym_6671.L.aux_eq_lem_10312 (L := L) (R.z i) s,
      ((R.aux_sym_7358 s hs).2 i).1, mulVec_neg, neg_neg, mulVec_smul, hi]
  have h2 := ((R.aux_sym_7358 _ aux_sym_2136).2 i).1
  rw [h1] at h2
  have : (R.α i s - R.α i (e *ᵥ s)) • R.z i = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · exact (sub_eq_zero.1 h).symm
  · exact absurd h (aux_ne_zero_lem_548 R i)

theorem aux_eq_lem_6969 {e : aux_sym_5046 n K} (he : e * e = e) (h_step_50760 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    e *ᵥ R.z (R.aux_sym_6568 i) = R.z (R.aux_sym_6568 i) := by
  rcases aux_sym_3177 R he hT (R.aux_sym_6568 i) with h | h
  · exact h
  · exfalso
    have h0 : e *ᵥ R.c i = 0 := by
      show e *ᵥ (ad L K (R.z i) *ᵥ R.z (R.aux_sym_6568 i)) = 0
      rw [← aux_eq_lem_15838 (h_step_50760 _ hi), h, mulVec_zero]
    have := aux_eq_lem_8627 R h_step_50760 hT hi (aux_mem_lem_2639 R i)
    rw [h0, map_zero, aux_eq_lem_7623] at this
    exact two_ne_zero this.symm

theorem aux_eq_lem_15537 {e : aux_sym_5046 n K} (he : e * e = e) (h_step_50760 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    e *ᵥ R.c i = R.c i := by
  show e *ᵥ (ad L K (R.z i) *ᵥ R.z (R.aux_sym_6568 i)) = ad L K (R.z i) *ᵥ R.z (R.aux_sym_6568 i)
  rw [← aux_eq_lem_15838 (h_step_50760 _ hi), aux_eq_lem_6969 R he h_step_50760 hT hi]

theorem sum_ne_zero_lem_23 {β : aux_sym_3583 n K → K} {y : aux_sym_3583 n K} (hy : ∀ s ∈ T, ad L K s *ᵥ y = β s • y) {s₀ : aux_sym_3583 n K}
    (hs₀ : s₀ ∈ T) (hb : β s₀ ≠ 0) :
    y = ∑ k, R.π k *ᵥ y ∧ ∀ k, R.π k *ᵥ y ≠ 0 → ∀ s ∈ T, R.α k s = β s := by
  have hk : ∀ k, R.π k *ᵥ y ≠ 0 → ∀ s ∈ T, R.α k s = β s := by
    intro k hk s hs
    have h1 := aux_eq_lem_9393 R hs k y
    rw [hy s hs, mulVec_smul] at h1
    have : (β s - R.α k s) • (R.π k *ᵥ y) = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact (sub_eq_zero.1 h).symm
    · exact absurd h hk
  refine ⟨?_, hk⟩
  have e1 := hy s₀ hs₀
  rw [sum_eq_lem_525 R hs₀] at e1
  have e2 : ∑ j, R.α j s₀ • (R.π j *ᵥ y) = β s₀ • ∑ j, R.π j *ᵥ y := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : R.π j *ᵥ y = 0
    · rw [h, smul_zero, smul_zero]
    · rw [hk j h s₀ hs₀]
  rw [e2] at e1
  have : β s₀ • (y - ∑ j, R.π j *ᵥ y) = 0 := by rw [smul_sub, e1, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hb)

theorem aux_eq_lem_3352 (i : Fin R.m) :
    ad L K (R.z i) * ad L K (R.z (R.aux_sym_6568 i)) - ad L K (R.z (R.aux_sym_6568 i)) * ad L K (R.z i) = ad L K (R.c i) ∧
    ad L K (R.c i) * ad L K (R.z i) - ad L K (R.z i) * ad L K (R.c i) = (2 : K) • ad L K (R.z i) ∧
    ad L K (R.c i) * ad L K (R.z (R.aux_sym_6568 i)) - ad L K (R.z (R.aux_sym_6568 i)) * ad L K (R.c i) = (-2 : K) • ad L K (R.z (R.aux_sym_6568 i)) := by
  refine ⟨(aux_sym_6671.L.aux_eq_lem_5927 _ _).symm, ?_, ?_⟩
  · rw [← aux_sym_6671.L.aux_eq_lem_5927, ((R.aux_sym_7358 _ (aux_mem_lem_2639 R i)).2 i).1, aux_eq_lem_7623, aux_sym_6671.L.aux_sym_8511]
  · rw [← aux_sym_6671.L.aux_eq_lem_5927, ((R.aux_sym_7358 _ (aux_mem_lem_2639 R i)).2 (R.aux_sym_6568 i)).1, ((R.aux_sym_7358 _ (aux_mem_lem_2639 R i)).2 i).2, aux_eq_lem_7623, aux_sym_6671.L.aux_sym_8511]
    all_goals norm_num

theorem aux_eq_zero_lem_33 {e : aux_sym_5046 n K} (he : e * e = e) (h_step_50760 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (aux_sym_8119 : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.aux_sym_6568 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    (i : Fin R.m) (h : ∀ s ∈ T, R.α i (e *ᵥ s) = 0) : ad L K (R.z i) * e = 0 := by
  have hi : e *ᵥ R.z i = 0 := by
    rcases aux_sym_3177 R he hT i with h1 | h1
    · have := aux_eq_lem_8627 R h_step_50760 hT h1 (aux_mem_lem_2639 R i)
      rw [h (R.c i) (aux_mem_lem_2639 R i), aux_eq_lem_7623] at this
      exact absurd this.symm two_ne_zero
    · exact h1
  have hz : ∀ j, e *ᵥ R.z j = R.z j → ad L K (R.z i) *ᵥ R.z j = 0 := by
    intro j hj
    have hng := aux_eq_lem_6969 R he h_step_50760 hT hj
    have hij : i ≠ j := fun h' => aux_ne_zero_lem_548 R i (by rw [← h'] at hj; rw [← hj, hi])
    have hinj : i ≠ R.aux_sym_6568 j := fun h' => aux_ne_zero_lem_548 R i (by rw [← h'] at hng; rw [← hng, hi])
    have hcj : R.α i (R.c j) = 0 := by rw [← aux_eq_lem_15537 R he h_step_50760 hT hj]; exact h _ (aux_mem_lem_2639 R j)
    obtain ⟨t1, t2, aux_sym_9222⟩ := aux_eq_lem_3352 R j
    have aux_sym_6589 : ad L K (R.c j) *ᵥ R.z i = 0 := by rw [((R.aux_sym_7358 _ (aux_mem_lem_2639 R j)).2 i).1, hcj, zero_smul]
    have h1 : ad L K (R.z j) *ᵥ (ad L K (R.z j) *ᵥ R.z i) = 0 := aux_sym_8119 j i hj hij hinj
    have h2 : ad L K (R.z (R.aux_sym_6568 j)) *ᵥ (ad L K (R.z (R.aux_sym_6568 j)) *ᵥ R.z i) = 0 :=
      aux_sym_8119 (R.aux_sym_6568 j) i hng hinj (by rw [aux_eq_lem_12133]; exact hij)
    set w := ad L K (R.z j) *ᵥ R.z i with hw
    have hwt : ∀ s ∈ T, ad L K s *ᵥ w = (R.α i s + R.α j s) • w := by
      intro s hs
      rw [hw, aux_sym_6671.L.aux_sym_211, ((R.aux_sym_7358 s hs).2 j).1, aux_sym_6671.L.aux_sym_8511, aux_eq_lem_640, ((R.aux_sym_7358 s hs).2 i).1, mulVec_smul,
        add_smul]
      abel
    have h3 : ad L K (R.z (R.aux_sym_6568 j)) *ᵥ (ad L K (R.z (R.aux_sym_6568 j)) *ᵥ w) = 0 := by
      have hb : R.α i (R.c j) + R.α j (R.c j) ≠ 0 := by rw [hcj, aux_eq_lem_7623]; norm_num
      obtain ⟨d1, d2⟩ := sum_ne_zero_lem_23 R hwt (aux_mem_lem_2639 R j) hb
      rw [d1, mulVec_sum, mulVec_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : R.π k *ᵥ w = 0
      · rw [hk, mulVec_zero, mulVec_zero]
      · have hak := d2 k hk
        obtain ⟨c, hc⟩ := aux_eq_lem_4626 R k w
        have hkj : k ≠ R.aux_sym_6568 j := by
          intro h'
          have := hak _ (aux_mem_lem_2639 R j)
          rw [h', ((R.aux_sym_7358 _ (aux_mem_lem_2639 R j)).2 j).2, hcj, aux_eq_lem_7623] at this
          norm_num at this
        have hkj' : k ≠ R.aux_sym_6568 (R.aux_sym_6568 j) := by
          rw [aux_eq_lem_12133]
          intro h'
          obtain ⟨s, hs, aux_sym_8036⟩ := aux_ne_zero_lem_814 R i
          have := hak s hs
          rw [h'] at this
          exact aux_sym_8036 (by linear_combination -this)
        rw [hc, mulVec_smul, mulVec_smul, aux_sym_8119 (R.aux_sym_6568 j) k hng hkj hkj', smul_zero]
    rw [aux_sym_6671.L.aux_eq_lem_10312 (L := L) (R.z i) (R.z j), aux_eq_zero_lem_610 t1 t2 aux_sym_9222 aux_sym_6589 h1 h2 h3, neg_zero]
  refine aux_eq_lem_12154 fun y => ?_
  rw [← mulVec_mulVec, zero_mulVec]
  have hd : e *ᵥ y = e *ᵥ (y - ∑ j, R.π j *ᵥ y) + ∑ j, e *ᵥ (R.π j *ᵥ y) := by
    rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
  rw [hd, mulVec_add, mulVec_sum]
  have ht : ad L K (R.z i) *ᵥ (e *ᵥ (y - ∑ j, R.π j *ᵥ y)) = 0 := by
    have hT' := aux_sym_3887 R hT (R.dec y).1
    rw [aux_sym_6671.L.aux_eq_lem_10312, ((R.aux_sym_7358 _ hT').2 i).1, h _ (R.dec y).1, zero_smul, neg_zero]
  rw [ht, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨c, hc⟩ := aux_eq_lem_4626 R j y
  rw [hc, mulVec_smul, mulVec_smul]
  rcases aux_sym_3177 R he hT j with hj | hj
  · rw [hj, hz j hj, smul_zero]
  · rw [hj, mulVec_zero, smul_zero]

end h_step_5137

section h_step_45085
variable {K : Type} [Field K] [CharZero K] {N : ℕ}

theorem aux_lem_16647 {H : aux_sym_5046 N K} (a : K) (w : ℕ → aux_sym_3583 N K) (hw : ∀ j, w j ≠ 0) (hH : ∀ j : ℕ, H *ᵥ w j = (a + 2 * j) • w j) :
    False := by
  have hli : LinearIndependent K w := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' H) (fun j : ℕ => a + 2 * j) ?_ w fun j => ?_
    · intro i j hij
      have : (2 : K) * i = 2 * j := by simpa using hij
      exact_mod_cast (mul_right_injective₀ (two_ne_zero : (2 : K) ≠ 0) this)
    · exact ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply, hH]), hw j⟩
  have := hli.finite
  exact not_finite ℕ

theorem aux_lem_33074 {H E F : aux_sym_5046 N K} (hef : E * F - F * E = H) (h_step_45416 : H * E - E * H = (2 : K) • E)
    {u : aux_sym_3583 N K} (hu : u ≠ 0) (lam : K) (hH : H *ᵥ u = lam • u) (hF : F *ᵥ u = 0)
    (hl : ∀ j : ℕ, ((j : K) + 1) * (lam + j) ≠ 0) : False := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) h_step_45416
    simp only [sub_mulVec, ← mulVec_mulVec, aux_eq_lem_640] at this
    exact sub_eq_iff_eq_add'.1 this
  let w : ℕ → aux_sym_3583 N K := fun j => (E ^ j) *ᵥ u
  have h_step_35127 : ∀ j, w (j + 1) = E *ᵥ w j := fun j => by
    simp only [w]; rw [pow_succ', ← mulVec_mulVec]
  have h_step_9457 : ∀ j : ℕ, H *ᵥ w j = (lam + 2 * j) • w j := by
    intro j
    induction j with
    | zero => simpa [w] using hH
    | succ j ih =>
      rw [h_step_35127, B, ih, mulVec_smul, ← add_smul]
      congr 1; push_cast; ring
  have h_step_9403 : ∀ j : ℕ, F *ᵥ w (j + 1) = (-(((j : K) + 1) * (lam + j))) • w j := by
    intro j
    induction j with
    | zero =>
      rw [h_step_35127]
      have := A (w 0)
      simp only [w, pow_zero, one_mulVec] at this ⊢
      rw [hF, mulVec_zero] at this
      rw [hH] at this
      have h2 : F *ᵥ (E *ᵥ u) = -(lam • u) := by rw [eq_neg_iff_add_eq_zero, ← this]
      rw [h2]; simp
    | succ j ih =>
      rw [h_step_35127 (j + 1)]
      have := A (w (j + 1))
      rw [ih, mulVec_smul, ← h_step_35127 j, h_step_9457] at this
      have h2 : F *ᵥ (E *ᵥ w (j + 1)) = (-(((j : K) + 1) * (lam + j))) • w (j + 1) - (lam + 2 * ((j + 1 : ℕ) : K)) • w (j + 1) := by
        rw [this]; abel
      rw [h2, ← sub_smul]
      congr 1
      push_cast; ring
  have hnz : ∀ j, w j ≠ 0 := by
    intro j
    induction j with
    | zero => simpa [w] using hu
    | succ j ih =>
      intro h0
      have := h_step_9403 j
      rw [h0, mulVec_zero] at this
      exact ih ((smul_eq_zero.1 this.symm).resolve_left (neg_ne_zero.2 (hl j)))
  exact aux_lem_16647 lam w hnz h_step_9457

theorem aux_le_lem_2980 {H E F : aux_sym_5046 N K} (hef : E * F - F * E = H) (h_step_45416 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : aux_sym_3583 N K} (aux_sym_10642 : v ≠ 0) (m : ℤ) (aux_sym_6589 : H *ᵥ v = (m : K) • v)
    (h1 : E *ᵥ (E *ᵥ v) = 0) (h2 : F *ᵥ (F *ᵥ v) = 0) : m ≤ 1 := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) h_step_45416
    simp only [sub_mulVec, ← mulVec_mulVec, aux_eq_lem_640] at this
    exact sub_eq_iff_eq_add'.1 this
  have C : ∀ x, H *ᵥ (F *ᵥ x) = F *ᵥ (H *ᵥ x) + (-2 : K) • (F *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) hhf
    simp only [sub_mulVec, ← mulVec_mulVec, aux_eq_lem_640] at this
    exact sub_eq_iff_eq_add'.1 this
  by_contra hm
  push_neg at hm
  have aux_sym_6910 : ∀ (k : ℤ), 1 ≤ k → ∀ j : ℕ, ((j : K) + 1) * ((k : K) + j) ≠ 0 := by
    intro k hk j
    have e1 : ((j : K) + 1) * ((k : K) + j) = (((j + 1 : ℤ) * (k + j) : ℤ) : K) := by push_cast; ring
    rw [e1, Int.cast_ne_zero]
    have : (0 : ℤ) < (j + 1) * (k + j) := by apply mul_pos <;> omega
    exact this.ne'
  have h_step_43642 : H *ᵥ (F *ᵥ v) = ((m - 2 : ℤ) : K) • (F *ᵥ v) := by
    rw [C, aux_sym_6589, mulVec_smul, ← add_smul]; congr 1; push_cast; ring
  by_cases hu : F *ᵥ v = 0
  · exact aux_lem_33074 hef h_step_45416 aux_sym_10642 (m : K) aux_sym_6589 hu (aux_sym_6910 m (by omega))
  by_cases aux_sym_1236 : 3 ≤ m
  · exact aux_lem_33074 hef h_step_45416 hu _ h_step_43642 h2 (aux_sym_6910 (m - 2) (by omega))
  have aux_sym_3668 : m = 2 := by omega
  subst aux_sym_3668
  have h_step_6702 : H *ᵥ (F *ᵥ v) = 0 := by rw [h_step_43642]; all_goals norm_num
  have h_step_4752 : F *ᵥ (E *ᵥ (F *ᵥ v)) = 0 := by
    have := A (F *ᵥ v)
    rw [h2, mulVec_zero, h_step_6702, add_zero] at this
    exact this.symm
  have h_step_10303 : H *ᵥ (E *ᵥ (F *ᵥ v)) = ((2 : ℤ) : K) • (E *ᵥ (F *ᵥ v)) := by
    rw [B, h_step_6702, mulVec_zero, zero_add]; all_goals norm_num
  have h_step_50981 : E *ᵥ (F *ᵥ v) = 0 := by
    by_contra aux_sym_8036
    exact aux_lem_33074 hef h_step_45416 aux_sym_8036 _ h_step_10303 h_step_4752 (aux_sym_6910 2 (by norm_num))
  have h_step_9403 : F *ᵥ (E *ᵥ v) = (-2 : K) • v := by
    have := A v
    rw [h_step_50981, aux_sym_6589] at this
    have h' : F *ᵥ (E *ᵥ v) = -(((2 : ℤ) : K) • v) := by rw [eq_neg_iff_add_eq_zero, ← this]
    rw [h']; all_goals norm_num
  have h_step_9457 : H *ᵥ (E *ᵥ v) = (4 : K) • (E *ᵥ v) := by
    rw [B, aux_sym_6589, mulVec_smul, ← add_smul]; all_goals norm_num
  have h_step_17500 : E *ᵥ (F *ᵥ (E *ᵥ v)) = (4 : K) • (E *ᵥ v) := by rw [A, h1, mulVec_zero, zero_add, h_step_9457]
  have h_step_48881 : H *ᵥ (F *ᵥ (E *ᵥ v)) = (2 : K) • (F *ᵥ (E *ᵥ v)) := by
    rw [C, h_step_9457, mulVec_smul, ← add_smul]; all_goals norm_num
  have h_step_13807 : E *ᵥ (F *ᵥ (F *ᵥ (E *ᵥ v))) = (6 : K) • (F *ᵥ (E *ᵥ v)) := by
    rw [A, h_step_17500, mulVec_smul, h_step_48881, ← add_smul]; all_goals norm_num
  have h0 : E *ᵥ (F *ᵥ (F *ᵥ (E *ᵥ v))) = 0 := by
    rw [h_step_9403, mulVec_smul, mulVec_smul, h_step_50981, smul_zero]
  rw [h0, h_step_9403, smul_smul] at h_step_13807
  have := (smul_eq_zero.1 h_step_13807.symm).resolve_right aux_sym_10642
  norm_num at this

theorem aux_le_lem_4061 {H E F : aux_sym_5046 N K} (hef : E * F - F * E = H) (h_step_45416 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : aux_sym_3583 N K} (aux_sym_10642 : v ≠ 0) (m : ℤ) (aux_sym_6589 : H *ᵥ v = (m : K) • v)
    (h1 : E *ᵥ (E *ᵥ v) = 0) (h2 : F *ᵥ (F *ᵥ v) = 0) : |m| ≤ 1 := by
  have a1 := aux_le_lem_2980 hef h_step_45416 hhf aux_sym_10642 m aux_sym_6589 h1 h2
  have a2 := aux_le_lem_2980 (H := -H) (E := F) (F := E) (by rw [← hef]; abel)
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hhf, neg_smul, neg_neg])
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, h_step_45416, neg_smul])
    aux_sym_10642 (-m) (by rw [neg_mulVec, aux_sym_6589]; push_cast; rw [neg_smul]) h2 h1
  rw [abs_le]; constructor <;> omega

end h_step_45085

section h_step_38796
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] [CharZero K] {T : Submodule K (aux_sym_3583 n K)} (R : AuxNs2394 L T)

theorem aux_le_lem_10527 {e : aux_sym_5046 n K} (he : e * e = e) (h_step_50760 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (aux_sym_8119 : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.aux_sym_6568 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) (j : Fin R.m) (h1 : j ≠ i) (h2 : j ≠ R.aux_sym_6568 i) : |R.A i j| ≤ 1 := by
  obtain ⟨t1, t2, aux_sym_9222⟩ := aux_eq_lem_3352 R i
  have hng := aux_eq_lem_6969 R he h_step_50760 hT hi
  refine aux_le_lem_4061 t1 t2 aux_sym_9222 (aux_ne_zero_lem_548 R j) (R.A i j) ?_ (aux_sym_8119 i j hi h1 h2) (aux_sym_8119 (R.aux_sym_6568 i) j hng ?_ ?_)
  · rw [((R.aux_sym_7358 _ (aux_mem_lem_2639 R i)).2 j).1, aux_eq_lem_1046]
  · exact h2
  · rw [aux_eq_lem_12133]; exact h1

theorem aux_eq_lem_14267 (i : Fin R.m) : R.A i (R.aux_sym_6568 i) = -2 := by
  have h := aux_eq_lem_1046 R i (R.aux_sym_6568 i)
  rw [((R.aux_sym_7358 _ (aux_mem_lem_2639 R i)).2 i).2, aux_eq_lem_7623] at h
  exact_mod_cast h.symm

theorem aux_eq_lem_5987 (i : Fin R.m) : R.A i i = 2 := (R.co i).2.1

theorem aux_lem_19437 {e : aux_sym_5046 n K} (he : e * e = e) (h_step_50760 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (aux_sym_8119 : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.aux_sym_6568 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) : aux_sym_9732 L 2 (R.c i) := by
  have hA : ∀ j, R.A i j ∈ Set.Icc (-(2 : ℕ) : ℤ) (2 : ℕ) := by
    intro j
    by_cases h1 : j = i
    · subst h1; rw [aux_eq_lem_5987]; norm_num
    by_cases h2 : j = R.aux_sym_6568 i
    · subst h2; rw [aux_eq_lem_14267]; norm_num
    have := aux_le_lem_10527 R he h_step_50760 hT aux_sym_8119 hi j h1 h2
    rw [abs_le] at this
    constructor <;> push_cast <;> omega
  rw [aux_sym_9732, eq_top_iff]
  intro y _
  have hy : y = (y - ∑ j, R.π j *ᵥ y) + ∑ j, R.π j *ᵥ y := by abel
  rw [hy]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun j _ => ?_)
  · refine Submodule.mem_iSup_of_mem (0 : ℤ) (Submodule.mem_iSup_of_mem (by norm_num) ?_)
    rw [wt, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, (R.aux_sym_7358 _ (aux_mem_lem_2639 R i)).1 _ (R.dec y).1]
    simp
  · refine Submodule.mem_iSup_of_mem (R.A i j) (Submodule.mem_iSup_of_mem (hA j) ?_)
    rw [wt, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    obtain ⟨c, hc⟩ := aux_eq_lem_4626 R j y
    rw [hc, mulVec_smul, ((R.aux_sym_7358 _ (aux_mem_lem_2639 R i)).2 j).1, aux_eq_lem_1046, smul_comm]

end h_step_38796

section h_step_17394
variable {n n' : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct n'} {K : Type} [Field K] [CharZero K]

theorem eq_zero_of_matrix_lem_9 {e : aux_sym_5046 n K} {e' : aux_sym_5046 n' K} {ψ : Matrix (Fin n') (Fin n) K} (hp : AuxNs30 L L' e e' ψ) :
    ∀ a, e *ᵥ a = a → ψ *ᵥ a = 0 → a = 0 := by
  obtain ⟨⟨he, -, h_step_50760, -, h_step_46083⟩, ⟨-, -, -, ⟨a', ha'⟩, -⟩, hpe, hr, hpa⟩ := hp
  let V : Submodule K (aux_sym_3583 n K) := LinearMap.ker ψ.mulVecLin ⊓ LinearMap.range e.mulVecLin
  have hV : V ≤ LinearMap.range e.mulVecLin := inf_le_right
  have hinv : ∀ a, ∀ y ∈ V, ad L K (e *ᵥ a) *ᵥ y ∈ V := by
    intro a y hy
    obtain ⟨hy1, ⟨y', hy'⟩⟩ := hy
    have h_step_20705 : ψ *ᵥ y = 0 := hy1
    have h_step_23510 : e *ᵥ y' = y := hy'
    have h_step_15935 : e *ᵥ (e *ᵥ a) = e *ᵥ a := by rw [mulVec_mulVec, he]
    refine ⟨?_, ⟨ad L K (e *ᵥ a) *ᵥ y', ?_⟩⟩
    · show ψ *ᵥ (ad L K (e *ᵥ a) *ᵥ y) = 0
      rw [mulVec_mulVec, hpa, ← mulVec_mulVec, h_step_20705, mulVec_zero]
    · show e *ᵥ (ad L K (e *ᵥ a) *ᵥ y') = ad L K (e *ᵥ a) *ᵥ y
      rw [← aux_eq_lem_15838 (h_step_50760 _ h_step_15935), h_step_23510]
  rcases h_step_46083 V hV hinv with h0 | h1
  · intro a ha h_step_38817
    have : a ∈ V := ⟨h_step_38817, ⟨a, ha⟩⟩
    rw [h0] at this
    exact (Submodule.mem_bot K).1 this
  · exfalso
    have hψ : ψ = 0 := by
      refine eq_of_matrix_lem_183 fun y => ?_
      have : e *ᵥ y ∈ V := by rw [h1]; exact ⟨y, rfl⟩
      have h2 : ψ *ᵥ (e *ᵥ y) = 0 := this.1
      rw [← hpe, ← mulVec_mulVec, h2, zero_mulVec]
    have aux_sym_7719 : e' = 0 := by
      refine eq_of_matrix_lem_183 fun y => ?_
      have : e' *ᵥ y ∈ LinearMap.range e'.mulVecLin := ⟨y, rfl⟩
      rw [← hr, hψ] at this
      obtain ⟨x, hx⟩ := this
      have hx' : (0 : Matrix (Fin n') (Fin n) K) *ᵥ x = e' *ᵥ y := hx
      rw [zero_mulVec] at hx'
      rw [← hx', zero_mulVec]
    apply ha'
    rw [aux_sym_7719, zero_mulVec, aux_sym_6671.L.aux_eq_zero_lem_1359, zero_mul]

end h_step_17394

section h_step_18953
variable {K : Type} [Field K] [CharZero K] {N : ℕ}

theorem aux_eq_lem_15349 {H E : aux_sym_5046 N K} (h_step_45416 : H * E - E * H = (2 : K) • E) {v : aux_sym_3583 N K} {μ : K} (aux_sym_6589 : H *ᵥ v = μ • v) :
    ∀ j : ℕ, H *ᵥ ((E ^ j) *ᵥ v) = (μ + 2 * j) • ((E ^ j) *ᵥ v) := by
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) h_step_45416
    simp only [sub_mulVec, ← mulVec_mulVec, aux_eq_lem_640] at this
    exact sub_eq_iff_eq_add'.1 this
  intro j
  induction j with
  | zero => simpa using aux_sym_6589
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec, B, ih, mulVec_smul, ← add_smul]
    congr 1; push_cast; ring

theorem aux_eq_lem_3399 {H E F : aux_sym_5046 N K} (hef : E * F - F * E = H) (h_step_45416 : H * E - E * H = (2 : K) • E)
    {u : aux_sym_3583 N K} (lam : K) (hH : H *ᵥ u = lam • u) (hF : F *ᵥ u = 0) :
    ∀ j : ℕ, F *ᵥ ((E ^ (j + 1)) *ᵥ u) = (-(((j : K) + 1) * (lam + j))) • ((E ^ j) *ᵥ u) := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have h_step_9457 := aux_eq_lem_15349 h_step_45416 hH
  have h_step_35127 : ∀ j : ℕ, (E ^ (j + 1)) *ᵥ u = E *ᵥ ((E ^ j) *ᵥ u) := fun j => by rw [pow_succ', ← mulVec_mulVec]
  intro j
  induction j with
  | zero =>
    rw [h_step_35127]
    have := A u
    simp only [pow_zero, one_mulVec] at this ⊢
    rw [hF, mulVec_zero, hH] at this
    have h2 : F *ᵥ (E *ᵥ u) = -(lam • u) := by rw [eq_neg_iff_add_eq_zero, ← this]
    rw [h2]; simp
  | succ j ih =>
    rw [h_step_35127 (j + 1)]
    have := A ((E ^ (j + 1)) *ᵥ u)
    rw [ih, mulVec_smul, ← h_step_35127 j, h_step_9457] at this
    have h2 : F *ᵥ (E *ᵥ ((E ^ (j + 1)) *ᵥ u)) = (-(((j : K) + 1) * (lam + j))) • ((E ^ (j + 1)) *ᵥ u) -
        (lam + 2 * ((j + 1 : ℕ) : K)) • ((E ^ (j + 1)) *ᵥ u) := by
      rw [this]; abel
    rw [h2, ← sub_smul]
    congr 1
    push_cast; ring

theorem aux_ne_zero_lem_274 {H E : aux_sym_5046 N K} (h_step_45416 : H * E - E * H = (2 : K) • E) {v : aux_sym_3583 N K} (aux_sym_10642 : v ≠ 0) (μ : K)
    (aux_sym_6589 : H *ᵥ v = μ • v) : ∃ k : ℕ, (E ^ k) *ᵥ v ≠ 0 ∧ E *ᵥ ((E ^ k) *ᵥ v) = 0 := by
  classical
  have hex : ∃ j, (E ^ j) *ᵥ v = 0 := by
    by_contra h
    push_neg at h
    exact aux_lem_16647 μ (fun j => (E ^ j) *ᵥ v) h (aux_eq_lem_15349 h_step_45416 aux_sym_6589)
  have hj0 : (E ^ Nat.find hex) *ᵥ v = 0 := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    rw [h, pow_zero, one_mulVec] at hj0
    exact aux_sym_10642 hj0
  refine ⟨Nat.find hex - 1, Nat.find_min hex (by omega), ?_⟩
  rw [mulVec_mulVec, ← pow_succ', Nat.sub_add_cancel (by omega)]
  exact hj0

theorem aux_le_lem_4854 {H E F : aux_sym_5046 N K} (hef : E * F - F * E = H) (h_step_45416 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : aux_sym_3583 N K} (aux_sym_10642 : v ≠ 0) (μ : K) (aux_sym_6589 : H *ᵥ v = μ • v) :
    ∃ k : ℤ, μ = k ∧ k + 1 ≤ N := by
  obtain ⟨k, aux_sym_6142, aux_sym_6640⟩ := aux_ne_zero_lem_274 h_step_45416 aux_sym_10642 μ aux_sym_6589
  have h_step_9457 : H *ᵥ ((E ^ k) *ᵥ v) = (μ + 2 * k) • ((E ^ k) *ᵥ v) := aux_eq_lem_15349 h_step_45416 aux_sym_6589 k
  have h_step_37243 : F * E - E * F = -H := by rw [← hef]; abel
  have h_step_40611 : (-H) * F - F * (-H) = (2 : K) • F := by
    rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hhf, neg_smul, neg_neg]
  have h_step_9503 : (-H) *ᵥ ((E ^ k) *ᵥ v) = (-(μ + 2 * k)) • ((E ^ k) *ᵥ v) := by rw [neg_mulVec, h_step_9457, neg_smul]
  have c2 := aux_eq_lem_3399 h_step_37243 h_step_40611 (-(μ + 2 * k)) h_step_9503 aux_sym_6640
  obtain ⟨J, h_step_35628, hJ1⟩ := aux_ne_zero_lem_274 h_step_40611 aux_sym_6142 _ h_step_9503
  have h_step_6871 : (F ^ (J + 1)) *ᵥ ((E ^ k) *ᵥ v) = 0 := by rw [pow_succ', ← mulVec_mulVec]; exact hJ1
  have hc := c2 J
  rw [h_step_6871, mulVec_zero] at hc
  have h_step_36023 : ((J : K) + 1) * (-(μ + 2 * k) + J) = 0 := by
    have := (smul_eq_zero.1 hc.symm).resolve_right h_step_35628
    linear_combination -this
  have h_step_17796 : (J : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero J
  have hμ : μ = (J : K) - 2 * k := by
    have := (mul_eq_zero.1 h_step_36023).resolve_left h_step_17796
    linear_combination -this
  have hnz : ∀ j : Fin (J + 1), (F ^ (j : ℕ)) *ᵥ ((E ^ k) *ᵥ v) ≠ 0 := by
    intro j h0
    apply h_step_35628
    have hj : (j : ℕ) ≤ J := Nat.lt_succ_iff.1 j.2
    rw [show J = (J - j) + j by omega, pow_add, ← mulVec_mulVec, h0, mulVec_zero]
  have hli : LinearIndependent K (fun j : Fin (J + 1) => (F ^ (j : ℕ)) *ᵥ ((E ^ k) *ᵥ v)) := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' (-H))
      (fun j : Fin (J + 1) => -(μ + 2 * k) + 2 * (j : ℕ)) ?_ _ fun j => ?_
    · intro i j hij
      have : (2 : K) * (i : ℕ) = 2 * (j : ℕ) := by simpa using hij
      have := mul_right_injective₀ (two_ne_zero : (2 : K) ≠ 0) this
      exact Fin.ext (by exact_mod_cast this)
    · exact ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply, aux_eq_lem_15349 h_step_40611 h_step_9503]), hnz j⟩
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hcard
  refine ⟨(J : ℤ) - 2 * k, by rw [hμ]; push_cast; ring, by omega⟩

theorem aux_le_lem_8919 {H E F : aux_sym_5046 N K} (hef : E * F - F * E = H) (h_step_45416 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : aux_sym_3583 N K} (aux_sym_10642 : v ≠ 0) (μ : K) (aux_sym_6589 : H *ᵥ v = μ • v) :
    ∃ k : ℤ, μ = k ∧ |k| + 1 ≤ N := by
  obtain ⟨k, hk, aux_sym_6640⟩ := aux_le_lem_4854 hef h_step_45416 hhf aux_sym_10642 μ aux_sym_6589
  obtain ⟨k', hk', h_step_12079⟩ := aux_le_lem_4854 (H := -H) (E := F) (F := E) (by rw [← hef]; abel)
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hhf, neg_smul, neg_neg])
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, h_step_45416, neg_smul])
    aux_sym_10642 (-μ) (by rw [neg_mulVec, aux_sym_6589, neg_smul])
  have : k' = -k := by
    have : ((k' : ℤ) : K) = ((-k : ℤ) : K) := by push_cast; rw [← hk', hk]
    exact_mod_cast this
  refine ⟨k, hk, ?_⟩
  rcases abs_cases k with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega

theorem card_multiset_le_lem_4 {F : Type} [Field F] [CharZero F] (D : ℕ) (s : Multiset F) (h : ∀ ρ ∈ s, ∃ t : ℕ, t ≤ D ∧ ρ = t) :
    ∃ q : ℕ, s.sum = q ∧ q ≤ Multiset.card s * D ∧ ((4 : F) ∈ s → 4 ≤ q) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | cons a s ih =>
    obtain ⟨q, hq, h_step_45902, hq4⟩ := ih fun ρ hρ => h ρ (Multiset.mem_cons_of_mem hρ)
    obtain ⟨t, h_step_13995, rfl⟩ := h a (by simp)
    refine ⟨t + q, by rw [Multiset.sum_cons, hq]; push_cast; ring, ?_, ?_⟩
    · rw [Multiset.card_cons]
      calc t + q ≤ D + Multiset.card s * D := Nat.add_le_add h_step_13995 h_step_45902
        _ = (Multiset.card s + 1) * D := by ring
    · intro h4
      rcases Multiset.mem_cons.1 h4 with h4 | h4
      · have : t = 4 := by exact_mod_cast h4.symm
        omega
      · have := hq4 h4
        omega

theorem eq_of_ring_hom_lem_304 {F : Type} [Field F] (f : K →+* F) {M : ℕ} (S : aux_sym_5046 M K) (v : aux_sym_3583 M K) :
    S.map f *ᵥ (f ∘ v) = f ∘ (S *ᵥ v) := by
  funext i; simp [mulVec, dotProduct, map_sum]

theorem trace_ne_zero_of_alg_hom_lem (S : aux_sym_5046 N K) (D : ℕ)
    (hS : ∀ (ρ : AlgebraicClosure K) (v : aux_sym_3583 N (AlgebraicClosure K)), v ≠ 0 →
      S.map (algebraMap K (AlgebraicClosure K)) *ᵥ v = ρ • v → ∃ t : ℕ, t ≤ D ∧ ρ = t) :
    ∃ q : ℕ, S.trace = q ∧ q ≤ N * D ∧ ((∃ v : aux_sym_3583 N K, v ≠ 0 ∧ S *ᵥ v = (4 : K) • v) → 4 ≤ q) := by
  classical
  haveI : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  set f := algebraMap K (AlgebraicClosure K)
  set S' := S.map f
  have aux_sym_398 : ∀ ρ : AlgebraicClosure K, S'.charpoly.IsRoot ρ → ∃ v, v ≠ 0 ∧ S' *ᵥ v = ρ • v := by
    intro ρ hρ
    rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hρ
    obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hρ
    refine ⟨v, aux_sym_10642, ?_⟩
    rw [sub_mulVec, sub_eq_zero] at aux_sym_6589
    rw [← aux_sym_6589]
    ext i
    simp [Matrix.scalar_apply, mulVec_diagonal]
  have aux_sym_5102 : ∀ ρ ∈ S'.charpoly.roots, ∃ t : ℕ, t ≤ D ∧ ρ = t := by
    intro ρ hρ
    obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := aux_sym_398 ρ ((Polynomial.mem_roots (Matrix.charpoly_monic S').ne_zero).1 hρ)
    exact hS ρ v aux_sym_10642 aux_sym_6589
  obtain ⟨q, hq, h_step_45902, hq4⟩ := card_multiset_le_lem_4 D _ aux_sym_5102
  have hcard : Multiset.card S'.charpoly.roots = N := by
    rw [Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _), Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have aux_sym_6778 : f S.trace = q := by
    rw [← hq, ← Matrix.trace_eq_sum_roots_charpoly]
    simp [S', Matrix.trace, map_sum]
  refine ⟨q, f.injective (by rw [aux_sym_6778, map_natCast]), by rw [← hcard]; exact h_step_45902, ?_⟩
  rintro ⟨v, aux_sym_10642, aux_sym_6589⟩
  apply hq4
  have hv' : S' *ᵥ (f ∘ v) = (4 : AlgebraicClosure K) • (f ∘ v) := by
    rw [eq_of_ring_hom_lem_304, aux_sym_6589]
    funext i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_ofNat]
  have aux_sym_8036 : f ∘ v ≠ 0 := by
    intro h
    apply aux_sym_10642
    funext i
    have := congrFun h i
    simpa using this
  rw [Polynomial.mem_roots (Matrix.charpoly_monic S').ne_zero, Polynomial.IsRoot, Matrix.eval_charpoly]
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨f ∘ v, aux_sym_8036, ?_⟩
  rw [sub_mulVec, hv', sub_eq_zero]
  ext i
  simp [Matrix.scalar_apply, mulVec_diagonal]

theorem eq_of_ring_hom_lem_254 {F : Type} [Field F] (f : K →+* F) {A B C : aux_sym_5046 N K} (c : K) (h : A * B - B * A = c • C) :
    A.map f * B.map f - B.map f * A.map f = f c • C.map f := by
  ext i j
  have := congrArg (fun M => f (M i j)) h
  simpa [Matrix.mul_apply, map_sum, Matrix.sub_apply, Matrix.smul_apply] using this

theorem eq_of_ring_hom_lem_440 {F : Type} [Field F] (f : K →+* F) {A B C : aux_sym_5046 N K} (h : A * B - B * A = C) :
    A.map f * B.map f - B.map f * A.map f = C.map f := by
  ext i j
  have := congrArg (fun M => f (M i j)) h
  simpa [Matrix.mul_apply, map_sum, Matrix.sub_apply] using this

theorem trace_ne_zero_lem {H E F : aux_sym_5046 N K} (hef : E * F - F * E = H) (h_step_45416 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) :
    ∃ q : ℕ, (H * H).trace = q ∧ q ≤ N ^ 3 ∧ ((∃ v : aux_sym_3583 N K, v ≠ 0 ∧ H *ᵥ v = (2 : K) • v) → 4 ≤ q) := by
  classical
  haveI : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  set f := algebraMap K (AlgebraicClosure K)
  have t1 := eq_of_ring_hom_lem_440 f hef
  have t2 := eq_of_ring_hom_lem_254 f 2 h_step_45416
  have aux_sym_9222 := eq_of_ring_hom_lem_254 f (-2) hhf
  rw [map_ofNat] at t2
  rw [map_neg, map_ofNat] at aux_sym_9222
  obtain ⟨q, hq, h_step_45902, hq4⟩ := trace_ne_zero_of_alg_hom_lem (H * H) (N ^ 2) fun ρ v aux_sym_10642 aux_sym_6589 => by
    obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq ρ (n := 2) (by norm_num)
    rw [Matrix.map_mul, ← mulVec_mulVec] at aux_sym_6589
    set aux_sym_5258 := H.map f
    have key : ∃ μ : AlgebraicClosure K, (μ = σ ∨ μ = -σ) ∧ ∃ w, w ≠ 0 ∧ aux_sym_5258 *ᵥ w = μ • w := by
      by_cases hw : aux_sym_5258 *ᵥ v + σ • v = 0
      · refine ⟨-σ, Or.inr rfl, v, aux_sym_10642, ?_⟩
        rw [neg_smul, eq_neg_iff_add_eq_zero]; exact hw
      · refine ⟨σ, Or.inl rfl, _, hw, ?_⟩
        rw [mulVec_add, mulVec_smul, aux_sym_6589, ← hσ, smul_add, smul_smul, pow_two, add_comm]
    obtain ⟨μ, hμ, w, hw0, hw⟩ := key
    obtain ⟨k, hk, aux_sym_6640⟩ := aux_le_lem_8919 t1 t2 aux_sym_9222 hw0 μ hw
    refine ⟨k.natAbs ^ 2, ?_, ?_⟩
    · have h0 : (k.natAbs : ℤ) + 1 ≤ N := by rw [Int.natCast_natAbs]; exact aux_sym_6640
      have : k.natAbs + 1 ≤ N := by exact_mod_cast h0
      calc k.natAbs ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = N ^ 2 := rfl
    · rw [← hσ]
      have : σ ^ 2 = μ ^ 2 := by rcases hμ with h | h <;> rw [h]; ring
      rw [this, hk]
      have h1 : ((k.natAbs : ℕ) : AlgebraicClosure K) = ((|k| : ℤ) : AlgebraicClosure K) := by
        rw [← Int.cast_natCast, Int.natCast_natAbs]
      rw [Nat.cast_pow, h1, ← Int.cast_pow, ← Int.cast_pow, sq_abs]
  refine ⟨q, hq, by calc q ≤ N * N ^ 2 := h_step_45902
      _ = N ^ 3 := by ring, ?_⟩
  rintro ⟨v, aux_sym_10642, aux_sym_6589⟩
  exact hq4 ⟨v, aux_sym_10642, by rw [← mulVec_mulVec, aux_sym_6589, mulVec_smul, aux_sym_6589, smul_smul]; norm_num⟩

end h_step_18953

section h_step_55676
variable {n n' : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct n'} {K : Type} [Field K] [CharZero K]

def matrixDef_190 (L' : MatrixSumStruct n') (ψ : Matrix (Fin n') (Fin n) K) (a b : aux_sym_3583 n K) : K :=
  (ψ *ᵥ a) ⬝ᵥ aux_sym_9261 L' K *ᵥ (ψ *ᵥ b)
def traceDef_4 (L : MatrixSumStruct n) (e : aux_sym_5046 n K) (a b : aux_sym_3583 n K) : K := (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace
def matrixDef_229 (L : MatrixSumStruct n) (L' : MatrixSumStruct n') (e : aux_sym_5046 n K) (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (a b : aux_sym_3583 n K) : K :=
  (q : K) * matrixDef_190 L' ψ a b - (q' : K) * traceDef_4 L e a b

def matrixLinearMapRingHomDef_18 (L : MatrixSumStruct n) (L' : MatrixSumStruct n') (e : aux_sym_5046 n K) (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (b : aux_sym_3583 n K) :
    aux_sym_3583 n K →ₗ[K] K where
  toFun a := matrixDef_229 L L' e ψ q q' a b
  map_add' x y := by
    simp only [matrixDef_229, matrixDef_190, traceDef_4, mulVec_add, add_dotProduct, aux_sym_6671.L.aux_sym_5935, add_mul, Matrix.trace_add]
    ring
  map_smul' c x := by
    simp only [matrixDef_229, matrixDef_190, traceDef_4, mulVec_smul, smul_dotProduct, aux_sym_6671.L.aux_sym_8511, smul_mul_assoc, Matrix.trace_smul,
      smul_eq_mul, RingHom.id_apply]
    ring

theorem eq_of_matrix_lem_813 (e : aux_sym_5046 n K) (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (a b : aux_sym_3583 n K) :
    matrixLinearMapRingHomDef_18 L L' e ψ q q' b a = matrixDef_229 L L' e ψ q q' a b := rfl

theorem eq_of_matrix_lem_867 {e : aux_sym_5046 n K} {ψ : Matrix (Fin n') (Fin n) K} (he : e * e = e)
    (h_step_50760 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hpa : ∀ a, ψ * ad L K (e *ᵥ a) = ad L' K (ψ *ᵥ a) * ψ) (q q' : ℕ) (x y b : aux_sym_3583 n K) :
    matrixDef_229 L L' e ψ q q' (ad L K (e *ᵥ x) *ᵥ y) b = -matrixDef_229 L L' e ψ q q' y (ad L K (e *ᵥ x) *ᵥ b) := by
  have h1 : ∀ z, ψ *ᵥ (ad L K (e *ᵥ x) *ᵥ z) = ad L' K (ψ *ᵥ x) *ᵥ (ψ *ᵥ z) := fun z => by
    rw [mulVec_mulVec, hpa, ← mulVec_mulVec]
  have hex : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
  have hX := h_step_50760 _ hex
  have h2 : ∀ z, e *ᵥ (ad L K (e *ᵥ x) *ᵥ z) = ad L K (e *ᵥ x) *ᵥ (e *ᵥ z) := fun z => (aux_eq_lem_15838 hX z).symm
  have aux_sym_7635 : matrixDef_190 L' ψ (ad L K (e *ᵥ x) *ᵥ y) b = -matrixDef_190 L' ψ y (ad L K (e *ᵥ x) *ᵥ b) := by
    simp only [matrixDef_190]
    rw [h1, h1, aux_sym_6671.L.aux_eq_lem_8861]
  have aux_sym_4725 : traceDef_4 L e (ad L K (e *ᵥ x) *ᵥ y) b = -traceDef_4 L e y (ad L K (e *ᵥ x) *ᵥ b) := by
    simp only [traceDef_4]
    rw [h2, h2, aux_sym_6671.L.aux_eq_lem_5927, aux_sym_6671.L.aux_eq_lem_5927]
    set X := ad L K (e *ᵥ x)
    set Y := ad L K (e *ᵥ y)
    set Z := ad L K (e *ᵥ b)
    have key : (Y * (Z * (X * e))).trace = (X * (Y * (Z * e))).trace := by
      rw [hX, ← mul_assoc Z e X, ← mul_assoc Y (Z * e) X, Matrix.trace_mul_comm]
    simp only [sub_mul, mul_sub, Matrix.trace_sub, mul_assoc]
    rw [key]; ring
  simp only [matrixDef_229]
  rw [aux_sym_7635, aux_sym_4725]; ring

theorem eq_of_matrix_lem_515 {e : aux_sym_5046 n K} (ψ : Matrix (Fin n') (Fin n) K) (he : e * e = e)
    (h_step_50760 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) (q q' : ℕ) (a b : aux_sym_3583 n K) :
    matrixDef_229 L L' e ψ q q' a b = matrixDef_229 L L' e ψ q q' b a := by
  have hA := h_step_50760 _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])
  have s2 : traceDef_4 L e a b = traceDef_4 L e b a := by
    simp only [traceDef_4]
    rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc, ← hA, ← mul_assoc]
  have s1 : matrixDef_190 L' ψ a b = matrixDef_190 L' ψ b a := aux_sym_6671.L.aux_eq_lem_3627 _ _
  simp only [matrixDef_229]; rw [s1, s2]

theorem eq_of_matrix_lem_369 {e : aux_sym_5046 n K} {ψ : Matrix (Fin n') (Fin n) K} (he : e * e = e) (hpe : ψ * e = ψ) (q q' : ℕ)
    (a b : aux_sym_3583 n K) : matrixDef_229 L L' e ψ q q' (e *ᵥ a) b = matrixDef_229 L L' e ψ q q' a b := by
  have h1 : ψ *ᵥ (e *ᵥ a) = ψ *ᵥ a := by rw [mulVec_mulVec, hpe]
  have h2 : e *ᵥ (e *ᵥ a) = e *ᵥ a := by rw [mulVec_mulVec, he]
  simp only [matrixDef_229, matrixDef_190, traceDef_4]
  rw [h1, h2]

theorem eq_zero_of_matrix_lem_14 {e : aux_sym_5046 n K} (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (a : aux_sym_3583 n K) :
    matrixDef_229 L L' e ψ q q' a 0 = 0 := by
  simp [matrixDef_229, matrixDef_190, traceDef_4, aux_sym_6671.L.aux_eq_zero_lem_1359]

theorem aux_eq_lem_12690 {N : ℕ} (S : aux_sym_5046 N K) (x w : aux_sym_3583 N K) (a : K) (h1 : S *ᵥ x = a • w) (h2 : S *ᵥ w = a • w) :
    (S * S * S - (5 : K) • (S * S) + (4 : K) • S) *ᵥ x = (a * (a * a) - 5 * (a * a) + 4 * a) • w := by
  have e1 : S *ᵥ (S *ᵥ x) = (a * a) • w := by rw [h1, mulVec_smul, h2, smul_smul]
  have e2 : S *ᵥ (S *ᵥ (S *ᵥ x)) = (a * (a * a)) • w := by rw [e1, mulVec_smul, h2, smul_smul, mul_assoc]
  simp only [add_mulVec, sub_mulVec, aux_eq_lem_640, ← mulVec_mulVec]
  rw [e2, e1, h1]
  simp only [smul_smul, add_smul, sub_smul]

theorem alg_hom_ne_zero_lem_42 {N : ℕ} (S : aux_sym_5046 N K) (hP : S * S * S - (5 : K) • (S * S) + (4 : K) • S = 0) :
    ∀ (ρ : AlgebraicClosure K) (v : aux_sym_3583 N (AlgebraicClosure K)), v ≠ 0 →
      S.map (algebraMap K (AlgebraicClosure K)) *ᵥ v = ρ • v → ∃ t : ℕ, t ≤ 4 ∧ ρ = t := by
  intro ρ v aux_sym_10642 aux_sym_6589
  set f := algebraMap K (AlgebraicClosure K)
  set S' := S.map f
  have hP' : S' * S' * S' - (5 : AlgebraicClosure K) • (S' * S') + (4 : AlgebraicClosure K) • S' = 0 := by
    ext i j
    have := congrArg (fun M => f (M i j)) hP
    simpa [S', Matrix.mul_apply, map_sum, Finset.sum_mul, Finset.mul_sum, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, map_ofNat] using this
  have := aux_eq_lem_12690 S' v v ρ aux_sym_6589 aux_sym_6589
  rw [hP', zero_mulVec] at this
  have hr := (smul_eq_zero.1 this.symm).resolve_right aux_sym_10642
  have h3 : ρ * ((ρ - 1) * (ρ - 4)) = 0 := by linear_combination hr
  rcases mul_eq_zero.1 h3 with h | h
  · exact ⟨0, by norm_num, by simp [h]⟩
  rcases mul_eq_zero.1 h with h | h
  · exact ⟨1, by norm_num, by simp [sub_eq_zero.1 h]⟩
  · exact ⟨4, le_refl _, by simp [sub_eq_zero.1 h]⟩

end h_step_55676

section h_step_42271
variable {n n' : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct n'} {K : Type} [Field K] [CharZero K] {T : Submodule K (aux_sym_3583 n K)}
  (R : AuxNs2394 L T)

theorem aux_le_lem_2879 {e : aux_sym_5046 n K} (he : e * e = e) (h_step_50760 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (aux_sym_8119 : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.aux_sym_6568 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) (j : Fin R.m) : -2 ≤ R.A i j ∧ R.A i j ≤ 2 := by
  by_cases h1 : j = i
  · subst h1; rw [aux_eq_lem_5987]; norm_num
  by_cases h2 : j = R.aux_sym_6568 i
  · subst h2; rw [aux_eq_lem_14267]; norm_num
  have := aux_le_lem_10527 R he h_step_50760 hT aux_sym_8119 hi j h1 h2
  rw [abs_le] at this
  constructor <;> omega

theorem aux_eq_lem_13115 {e : aux_sym_5046 n K} (he : e * e = e) (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (hnab : ∃ a, ad L K (e *ᵥ a) * e ≠ 0) : ∃ i, e *ᵥ R.z i = R.z i := by
  by_contra h
  push_neg at h
  obtain ⟨a, ha⟩ := hnab
  apply ha
  have hy : ∀ y, e *ᵥ y ∈ T := by
    intro y
    have hd : e *ᵥ y = e *ᵥ (y - ∑ j, R.π j *ᵥ y) + ∑ j, e *ᵥ (R.π j *ᵥ y) := by
      rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
    rw [hd]
    refine Submodule.add_mem _ (aux_sym_3887 R hT (R.dec y).1) (Submodule.sum_mem _ fun j _ => ?_)
    obtain ⟨c, hc⟩ := aux_eq_lem_4626 R j y
    rw [hc, mulVec_smul, (aux_sym_3177 R he hT j).resolve_left (h j), smul_zero]
    exact Submodule.zero_mem _
  refine aux_eq_lem_12154 fun y => ?_
  rw [← mulVec_mulVec, zero_mulVec]
  exact (R.aux_sym_7358 _ (hy a)).1 _ (hy y)

theorem aux_lem_10565 {e : aux_sym_5046 n K} (he : e * e = e) (h_step_50760 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (aux_sym_8119 : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.aux_sym_6568 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    let S := ad L K (R.c i) * ad L K (R.c i) * e
    S * S * S - (5 : K) • (S * S) + (4 : K) • S = 0 := by
  intro S
  have hS : ∀ x, S *ᵥ x = ad L K (R.c i) *ᵥ (ad L K (R.c i) *ᵥ (e *ᵥ x)) := fun x => by
    simp only [S, ← mulVec_mulVec]
  have h_step_35753 : ∀ x, S *ᵥ (e *ᵥ x) = S *ᵥ x := fun x => by
    rw [hS, hS]
    have h2 : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
    rw [h2]
  refine aux_eq_lem_12154 fun y => ?_
  rw [zero_mulVec]
  have hy : y = (y - ∑ j, R.π j *ᵥ y) + ∑ j, R.π j *ᵥ y := by abel
  rw [hy, mulVec_add, mulVec_sum]
  have ht : S *ᵥ (y - ∑ j, R.π j *ᵥ y) = (0 : K) • (y - ∑ j, R.π j *ᵥ y) := by
    rw [hS, (R.aux_sym_7358 _ (aux_mem_lem_2639 R i)).1 _ (aux_sym_3887 R hT (R.dec y).1), mulVec_zero, zero_smul]
  rw [aux_eq_lem_12690 S _ _ 0 ht ht]
  simp only [mul_zero, sub_zero, add_zero, zero_smul, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨c, hc⟩ := aux_eq_lem_4626 R j y
  rw [hc, mulVec_smul]
  have h_step_45611 : ad L K (R.c i) *ᵥ (ad L K (R.c i) *ᵥ R.z j) = ((R.A i j : K) * R.A i j) • R.z j := by
    rw [((R.aux_sym_7358 _ (aux_mem_lem_2639 R i)).2 j).1, mulVec_smul, ((R.aux_sym_7358 _ (aux_mem_lem_2639 R i)).2 j).1, smul_smul, aux_eq_lem_1046]
  have h1 : S *ᵥ R.z j = ((R.A i j : K) * R.A i j) • (e *ᵥ R.z j) := by
    rw [hS]
    rcases aux_sym_3177 R he hT j with hj | hj
    · rw [hj, h_step_45611]
    · rw [hj, mulVec_zero, mulVec_zero, smul_zero]
  have h2 : S *ᵥ (e *ᵥ R.z j) = ((R.A i j : K) * R.A i j) • (e *ᵥ R.z j) := by rw [h_step_35753, h1]
  rw [aux_eq_lem_12690 S _ _ _ h1 h2]
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_le_lem_2879 R he h_step_50760 hT aux_sym_8119 hi j
  have hA : (R.A i j * R.A i j) * ((R.A i j * R.A i j) * (R.A i j * R.A i j)) - 5 * ((R.A i j * R.A i j) * (R.A i j * R.A i j)) +
      4 * (R.A i j * R.A i j) = 0 := by
    interval_cases (R.A i j) <;> norm_num
  have hA' : ((R.A i j : K) * R.A i j) * (((R.A i j : K) * R.A i j) * ((R.A i j : K) * R.A i j)) -
      5 * (((R.A i j : K) * R.A i j) * ((R.A i j : K) * R.A i j)) + 4 * ((R.A i j : K) * R.A i j) = 0 := by
    exact_mod_cast congrArg (Int.cast : ℤ → K) hA
  rw [hA', zero_smul, smul_zero]

theorem trace_le_of_matrix_lem_3 {e : aux_sym_5046 n K} {e' : aux_sym_5046 n' K} {ψ : Matrix (Fin n') (Fin n) K} (hp : AuxNs30 L L' e e' ψ) (aux_sym_8119 : R.aux_sym_9112 e) :
    ∃ q q' : ℕ, 0 < q ∧ q ≤ 4 * n ∧ 0 < q' ∧ q' ≤ n' ^ 3 ∧ ∀ a b, (q : K) * (ψ *ᵥ a) ⬝ᵥ aux_sym_9261 L' K *ᵥ ψ *ᵥ b =
      q' * (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace := by
  have hinj := eq_zero_of_matrix_lem_9 hp
  obtain ⟨⟨he, -, h_step_50760, hnab, h_step_46083⟩, -, hpe, -, hpa⟩ := hp
  obtain ⟨hT, h_step_19544, -⟩ := aux_sym_8119
  obtain ⟨i, hi⟩ := aux_eq_lem_13115 R he hT hnab
  have hng := aux_eq_lem_6969 R he h_step_50760 hT hi
  have aux_sym_7728 := aux_eq_lem_15537 R he h_step_50760 hT hi
  have hψ : ∀ a, e *ᵥ a = a → ∀ y, ψ *ᵥ (ad L K a *ᵥ y) = ad L' K (ψ *ᵥ a) *ᵥ (ψ *ᵥ y) := by
    intro a ha y
    have := hpa a
    rw [ha] at this
    rw [mulVec_mulVec, this, ← mulVec_mulVec]
  have aux_sym_514 : ad L K (R.c i) *ᵥ R.z i = (2 : K) • R.z i := by rw [((R.aux_sym_7358 _ (aux_mem_lem_2639 R i)).2 i).1, aux_eq_lem_7623]
  obtain ⟨q, hq, hqb, hq4⟩ := trace_ne_zero_of_alg_hom_lem (ad L K (R.c i) * ad L K (R.c i) * e) 4
    (alg_hom_ne_zero_lem_42 _ (aux_lem_10565 R he h_step_50760 hT h_step_19544 hi))
  have h_step_21404 : 4 ≤ q := hq4 ⟨R.z i, aux_ne_zero_lem_548 R i, by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hi, aux_sym_514, mulVec_smul, aux_sym_514, smul_smul]; norm_num⟩
  have hpc : ψ *ᵥ R.c i = ad L' K (ψ *ᵥ R.z i) *ᵥ (ψ *ᵥ R.z (R.aux_sym_6568 i)) := hψ _ hi _
  have u1 : ad L' K (ψ *ᵥ R.z i) * ad L' K (ψ *ᵥ R.z (R.aux_sym_6568 i)) - ad L' K (ψ *ᵥ R.z (R.aux_sym_6568 i)) * ad L' K (ψ *ᵥ R.z i) =
      ad L' K (ψ *ᵥ R.c i) := by rw [hpc, aux_sym_6671.L.aux_eq_lem_5927]
  have aux_sym_8753 : ad L' K (ψ *ᵥ R.c i) * ad L' K (ψ *ᵥ R.z i) - ad L' K (ψ *ᵥ R.z i) * ad L' K (ψ *ᵥ R.c i) =
      (2 : K) • ad L' K (ψ *ᵥ R.z i) := by
    rw [← aux_sym_6671.L.aux_eq_lem_5927, ← hψ _ aux_sym_7728, aux_sym_514, mulVec_smul, aux_sym_6671.L.aux_sym_8511]
  have aux_sym_10939 : ad L' K (ψ *ᵥ R.c i) * ad L' K (ψ *ᵥ R.z (R.aux_sym_6568 i)) - ad L' K (ψ *ᵥ R.z (R.aux_sym_6568 i)) * ad L' K (ψ *ᵥ R.c i) =
      (-2 : K) • ad L' K (ψ *ᵥ R.z (R.aux_sym_6568 i)) := by
    rw [← aux_sym_6671.L.aux_eq_lem_5927, ← hψ _ aux_sym_7728, ((R.aux_sym_7358 _ (aux_mem_lem_2639 R i)).2 (R.aux_sym_6568 i)).1, ((R.aux_sym_7358 _ (aux_mem_lem_2639 R i)).2 i).2, aux_eq_lem_7623,
      mulVec_smul, aux_sym_6671.L.aux_sym_8511]
  obtain ⟨q', hq', h_step_52518, h_step_186⟩ := trace_ne_zero_lem u1 aux_sym_8753 aux_sym_10939
  have h_step_2735 : 4 ≤ q' := h_step_186 ⟨ψ *ᵥ R.z i, fun h => aux_ne_zero_lem_548 R i (hinj _ hi h), by
    rw [← hψ _ aux_sym_7728, aux_sym_514, mulVec_smul]⟩
  refine ⟨q, q', by omega, by omega, by omega, h_step_52518, ?_⟩
  have hcc : matrixDef_229 L L' e ψ q q' (R.c i) (R.c i) = 0 := by
    simp only [matrixDef_229, matrixDef_190, traceDef_4]
    rw [aux_sym_6671.L.trace_eq_lem_82, hq', aux_sym_7728, hq]; ring
  have aux_sym_3037 := eq_of_matrix_lem_867 (L' := L') he h_step_50760 hpa q q'
  have h_step_23372 := eq_of_matrix_lem_515 (L' := L') ψ he h_step_50760 q q'
  have aux_sym_6205 : ∀ (c : K) a b, matrixDef_229 L L' e ψ q q' (c • a) b = c * matrixDef_229 L L' e ψ q q' a b := fun c a b => by
    rw [← eq_of_matrix_lem_813, map_smul, eq_of_matrix_lem_813, smul_eq_mul]
  have h_step_29941 : ∀ (c : K) a b, matrixDef_229 L L' e ψ q q' a (c • b) = c * matrixDef_229 L L' e ψ q q' a b := fun c a b => by
    rw [h_step_23372, aux_sym_6205, h_step_23372]
  have aux_sym_9322 : ∀ b, matrixDef_229 L L' e ψ q q' 0 b = 0 := fun b => by rw [← eq_of_matrix_lem_813, map_zero]
  have aux_sym_8433 : ∀ a b, matrixDef_229 L L' e ψ q q' a (e *ᵥ b) = matrixDef_229 L L' e ψ q q' a b := fun a b => by
    rw [h_step_23372, eq_of_matrix_lem_369 he hpe, h_step_23372]
  have hzs : ∀ s ∈ T, matrixDef_229 L L' e ψ q q' (R.z i) s = 0 := by
    intro s hs
    have h := aux_sym_3037 (R.c i) (R.z i) s
    rw [aux_sym_7728, aux_sym_514, (R.aux_sym_7358 _ (aux_mem_lem_2639 R i)).1 s hs, eq_zero_of_matrix_lem_14, neg_zero, aux_sym_6205] at h
    exact (mul_eq_zero.1 h).resolve_left two_ne_zero
  have h_step_45960 : matrixDef_229 L L' e ψ q q' (R.z i) (R.z (R.aux_sym_6568 i)) = 0 := by
    have h := aux_sym_3037 (R.z i) (R.z (R.aux_sym_6568 i)) (R.c i)
    have e0 : ad L K (R.z i) *ᵥ R.z (R.aux_sym_6568 i) = R.c i := rfl
    have e1 : ad L K (R.z i) *ᵥ R.c i = (-2 : K) • R.z i := by
      rw [aux_sym_6671.L.aux_eq_lem_10312, aux_sym_514, neg_smul]
    rw [hi, e0, hcc, e1, h_step_23372, aux_sym_6205] at h
    have h2 : (2 : K) * matrixDef_229 L L' e ψ q q' (R.z i) (R.z (R.aux_sym_6568 i)) = 0 := by linear_combination -h
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have h_step_281 : ∀ j, e *ᵥ R.z j = R.z j → j ≠ R.aux_sym_6568 i → matrixDef_229 L L' e ψ q q' (R.z i) (R.z j) = 0 := by
    intro j hj hj2
    have : ∃ s ∈ T, R.α i s + R.α j s ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hj2 (R.inj j (R.aux_sym_6568 i) fun s hs => by rw [((R.aux_sym_7358 s hs).2 i).2]; linear_combination hc s hs)
    obtain ⟨s, hs, aux_sym_8036⟩ := this
    have hs' := aux_sym_3887 R hT hs
    have h := aux_sym_3037 s (R.z i) (R.z j)
    rw [((R.aux_sym_7358 _ hs').2 i).1, ((R.aux_sym_7358 _ hs').2 j).1, aux_eq_lem_8627 R h_step_50760 hT hi hs, aux_eq_lem_8627 R h_step_50760 hT hj hs, aux_sym_6205, h_step_29941] at h
    have h2 : (R.α i s + R.α j s) * matrixDef_229 L L' e ψ q q' (R.z i) (R.z j) = 0 := by linear_combination h
    exact (mul_eq_zero.1 h2).resolve_left aux_sym_8036
  have h_step_54866 : ∀ b, matrixDef_229 L L' e ψ q q' (R.z i) b = 0 := by
    intro b
    rw [← aux_sym_8433, h_step_23372]
    have hd : e *ᵥ b = e *ᵥ (b - ∑ j, R.π j *ᵥ b) + ∑ j, e *ᵥ (R.π j *ᵥ b) := by
      rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
    rw [hd, ← eq_of_matrix_lem_813, map_add, map_sum, eq_of_matrix_lem_813, h_step_23372, hzs _ (aux_sym_3887 R hT (R.dec b).1), zero_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [eq_of_matrix_lem_813]
    obtain ⟨c, hc⟩ := aux_eq_lem_4626 R j b
    rw [hc, mulVec_smul, aux_sym_6205]
    rcases aux_sym_3177 R he hT j with hj | hj
    · rw [hj, h_step_23372]
      by_cases hj2 : j = R.aux_sym_6568 i
      · subst hj2; rw [h_step_45960, mul_zero]
      · rw [h_step_281 j hj hj2, mul_zero]
    · rw [hj, aux_sym_9322, mul_zero]
  let V : Submodule K (aux_sym_3583 n K) := LinearMap.range e.mulVecLin ⊓ ⨅ b, LinearMap.ker (matrixLinearMapRingHomDef_18 L L' e ψ q q' b)
  have h_step_54548 : ∀ y, y ∈ V ↔ e *ᵥ y = y ∧ ∀ b, matrixDef_229 L L' e ψ q q' y b = 0 := by
    intro y
    simp only [V, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.mem_range,
      Matrix.mulVecLin_apply, eq_of_matrix_lem_813]
    constructor
    · rintro ⟨⟨y', hy'⟩, h⟩
      exact ⟨by rw [← hy', mulVec_mulVec, he], h⟩
    · rintro ⟨h1, h⟩
      exact ⟨⟨y, h1⟩, h⟩
  have h_step_29619 : V ≤ LinearMap.range e.mulVecLin := inf_le_left
  have h_step_38575 : ∀ a, ∀ y ∈ V, ad L K (e *ᵥ a) *ᵥ y ∈ V := by
    intro a y hy
    obtain ⟨h_step_38403, hD⟩ := (h_step_54548 y).1 hy
    have h_step_15935 : e *ᵥ (e *ᵥ a) = e *ᵥ a := by rw [mulVec_mulVec, he]
    refine (h_step_54548 _).2 ⟨by rw [← aux_eq_lem_15838 (h_step_50760 _ h_step_15935) y, h_step_38403], fun b => ?_⟩
    rw [aux_sym_3037, hD, neg_zero]
  have h_step_47974 : R.z i ∈ V := (h_step_54548 _).2 ⟨hi, h_step_54866⟩
  rcases h_step_46083 V h_step_29619 h_step_38575 with h0 | h1
  · exfalso
    rw [h0] at h_step_47974
    exact aux_ne_zero_lem_548 R i ((Submodule.mem_bot K).1 h_step_47974)
  · intro a b
    have : e *ᵥ a ∈ V := by rw [h1]; exact ⟨a, rfl⟩
    have h2 := ((h_step_54548 _).1 this).2 b
    rw [eq_of_matrix_lem_369 he hpe] at h2
    exact sub_eq_zero.1 h2

theorem aux_lem_14673 : aux_sym_4436 := by
  intro n n' L L' K _ _ T R e e' ψ _ _ hp aux_sym_8119
  have hp' := hp
  have hsl' := aux_sym_8119
  obtain ⟨hT, h_step_19544, -⟩ := hsl'
  obtain ⟨⟨he, -, h_step_50760, -, -⟩, -, -, -, -⟩ := hp'
  exact ⟨eq_zero_of_matrix_lem_9 hp, trace_le_of_matrix_lem_3 R hp aux_sym_8119, fun s hs => aux_sym_3887 R hT hs, fun i => ⟨aux_sym_3177 R he hT i,
    aux_eq_zero_lem_33 R he h_step_50760 hT h_step_19544 i, fun hi => ⟨aux_eq_lem_6969 R he h_step_50760 hT hi, aux_lem_19437 R he h_step_50760 hT h_step_19544 hi,
      fun j h1 h2 => aux_le_lem_10527 R he h_step_50760 hT h_step_19544 hi j h1 h2⟩⟩⟩

end h_step_42271

end aux_sym_6671.aux_sym_6929
