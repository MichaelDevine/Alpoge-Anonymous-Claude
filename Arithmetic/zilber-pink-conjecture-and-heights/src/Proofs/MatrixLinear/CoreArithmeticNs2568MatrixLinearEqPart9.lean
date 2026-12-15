import Mathlib
import Proofs.ArtinGalois.CoreArithmeticNs2568MatrixLinearNs932

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix

section h_step_hyp_59258
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] {T : Submodule K (IsPolynomialRingsEqPred490 n K)} (R : MatrixLinearNs932 L T)

theorem matrix_linear_eq_zero_lem_522 (k : Fin R.m) {s : IsPolynomialRingsEqPred490 n K} (hs : s ∈ T) : R.π k *ᵥ s = 0 := (R.matrix_linear_iff_of_submodule_lem_24 k).2.2.2 s hs

theorem matrix_linear_exists_lem_834 (k j : Fin R.m) : R.π k *ᵥ R.z j = if k = j then R.z j else 0 := by
  split_ifs with h
  · subst h; exact (R.matrix_linear_iff_of_submodule_lem_24 k).2.1
  · exact (R.matrix_linear_iff_of_submodule_lem_24 j).2.2.1 k h

theorem matrix_linear_eq_lem_3856 (k : Fin R.m) (y : IsPolynomialRingsEqPred490 n K) : ∃ c : K, R.π k *ᵥ y = c • R.z k := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 k)
  exact ⟨c, hc.symm⟩

theorem matrix_linear_eq_lem_11490 (k j : Fin R.m) (y : IsPolynomialRingsEqPred490 n K) :
    R.π k *ᵥ (R.π j *ᵥ y) = if k = j then R.π j *ᵥ y else 0 := by
  obtain ⟨c, hc⟩ := matrix_linear_eq_lem_3856 R j y
  rw [hc, mulVec_smul, matrix_linear_exists_lem_834]
  split_ifs <;> simp

theorem matrix_linear_iff_lem_184 (y : IsPolynomialRingsEqPred490 n K) : y ∈ T ↔ ∀ k, R.π k *ᵥ y = 0 := by
  constructor
  · intro hy k; exact matrix_linear_eq_zero_lem_522 R k hy
  · intro h
    have := (R.dec y).1
    simpa [h] using this

theorem sum_eq_lem_1520 {s : IsPolynomialRingsEqPred490 n K} (hs : s ∈ T) (y : IsPolynomialRingsEqPred490 n K) :
    ad L K s *ᵥ y = ∑ j, R.α j s • (R.π j *ᵥ y) := by
  have ht := (R.dec y).1
  have e1 : y = (y - ∑ j, R.π j *ᵥ y) + ∑ j, R.π j *ᵥ y := by abel
  conv_lhs => rw [e1]
  rw [mulVec_add, (R.norm_le_of_matrix_abs_lem_2 s hs).1 _ ht, zero_add, mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨c, hc⟩ := matrix_linear_eq_lem_3856 R j y
  rw [hc, mulVec_smul, ((R.norm_le_of_matrix_abs_lem_2 s hs).2 j).1, smul_comm]

theorem matrix_linear_eq_lem_8000 {s : IsPolynomialRingsEqPred490 n K} (hs : s ∈ T) (k : Fin R.m) (y : IsPolynomialRingsEqPred490 n K) :
    R.π k *ᵥ (ad L K s *ᵥ y) = R.α k s • (R.π k *ᵥ y) := by
  rw [sum_eq_lem_1520 R hs, mulVec_sum]
  simp_rw [mulVec_smul, matrix_linear_eq_lem_11490]
  simp

theorem matrix_linear_mem_lem_2666 (i : Fin R.m) : R.c i ∈ T := (R.co i).1
theorem matrix_linear_ne_zero_lem_64 (i j : Fin R.m) : R.α j (R.c i) = (R.A i j : K) := ((R.co i).2.2 j).1
theorem matrix_linear_ne_zero_lem_416 (i : Fin R.m) : R.z i ≠ 0 := (R.matrix_linear_iff_of_submodule_lem_24 i).1

theorem matrix_linear_exists_lem_694 [CharZero K] (i : Fin R.m) : R.α i (R.c i) = 2 := by
  rw [matrix_linear_ne_zero_lem_64, (R.co i).2.1]; norm_num

theorem matrix_linear_exists_lem_1018 [CharZero K] (i : Fin R.m) : ∃ s ∈ T, R.α i s ≠ 0 :=
  ⟨R.c i, matrix_linear_mem_lem_2666 R i, by rw [matrix_linear_exists_lem_694]; norm_num⟩

theorem matrix_linear_exists_lem_422 (i j : Fin R.m) (h : i ≠ j) : ∃ s ∈ T, R.α i s ≠ R.α j s := by
  by_contra hc
  push_neg at hc
  exact h (R.inj i j hc)

theorem matrix_linear_eq_lem_10758 [CharZero K] (i : Fin R.m) {y : IsPolynomialRingsEqPred490 n K} (hy : ∀ s ∈ T, ad L K s *ᵥ y = R.α i s • y) :
    ∃ c : K, y = c • R.z i := by
  have hk : ∀ k, k ≠ i → R.π k *ᵥ y = 0 := by
    intro k hk
    obtain ⟨s, hs, coeff_ne_zero_of_val_lem⟩ := matrix_linear_exists_lem_422 R k i hk
    have h1 := matrix_linear_eq_lem_8000 R hs k y
    rw [hy s hs, mulVec_smul] at h1
    have : (R.α i s - R.α k s) • (R.π k *ᵥ y) = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h).symm coeff_ne_zero_of_val_lem
    · exact h
  obtain ⟨c, hc⟩ := matrix_linear_eq_lem_3856 R i y
  refine ⟨c, ?_⟩
  obtain ⟨s, hs, coeff_ne_zero_of_val_lem⟩ := matrix_linear_exists_lem_1018 R i
  have e1 := hy s hs
  have e2 : ad L K s *ᵥ y = R.α i s • (R.π i *ᵥ y) := by
    rw [sum_eq_lem_1520 R hs, Finset.sum_eq_single i (fun k _ hki => by rw [hk k hki, smul_zero])
      (fun h => absurd (Finset.mem_univ i) h)]
  have : R.α i s • (y - R.π i *ᵥ y) = 0 := by rw [smul_sub, ← e1, ← e2, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · exact absurd h coeff_ne_zero_of_val_lem
  · rw [← hc]; exact sub_eq_zero.1 h

theorem matrix_linear_ne_lem_104 (i : Fin R.m) : R.matrix_linear_eq_lem_8260 (R.matrix_linear_eq_lem_8260 i) = i :=
  R.inj _ _ fun s hs => by rw [((R.norm_le_of_matrix_abs_lem_2 s hs).2 (R.matrix_linear_eq_lem_8260 i)).2, ((R.norm_le_of_matrix_abs_lem_2 s hs).2 i).2, neg_neg]

theorem matrix_linear_ne_lem_30 [CharZero K] (i : Fin R.m) : R.matrix_linear_eq_lem_8260 i ≠ i := by
  intro h
  obtain ⟨s, hs, coeff_ne_zero_of_val_lem⟩ := matrix_linear_exists_lem_1018 R i
  have := ((R.norm_le_of_matrix_abs_lem_2 s hs).2 i).2
  rw [h] at this
  exact coeff_ne_zero_of_val_lem (by linear_combination this / 2)

end h_step_hyp_59258

section h_step_hyp_14972
variable {K : Type} [Field K] {N : ℕ}

theorem matrix_linear_eq_lem_508 {M : ℕ} (c : K) (A : CoreArithmeticNs1920 M K) (x : IsPolynomialRingsEqPred490 M K) : (c • A) *ᵥ x = c • (A *ᵥ x) := by
  ext i; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem matrix_eq_lem_2236 {M : ℕ} {A B : CoreArithmeticNs1920 M K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simp only [Matrix.toLin'_apply, h])

theorem matrix_eq_lem_574 {M M' : ℕ} {A B : Matrix (Fin M') (Fin M) K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simp only [Matrix.toLin'_apply, h])

theorem matrix_linear_eq_zero_lem_1622 {M : ℕ} {A e : CoreArithmeticNs1920 M K} (h : A * e = e * A) (y : IsPolynomialRingsEqPred490 M K) : A *ᵥ (e *ᵥ y) = e *ᵥ (A *ᵥ y) := by
  rw [mulVec_mulVec, h, ← mulVec_mulVec]

theorem matrix_linear_eq_zero_lem_438 [CharZero K] {H E F : CoreArithmeticNs1920 N K} (hef : E * F - F * E = H) (h_le_hyp_12652 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : IsPolynomialRingsEqPred490 N K} (core_arithmetic_eq_lem_15176 : H *ᵥ v = 0) (h1 : E *ᵥ (E *ᵥ v) = 0)
    (h2 : F *ᵥ (F *ᵥ v) = 0) (h3 : F *ᵥ (F *ᵥ (E *ᵥ v)) = 0) : E *ᵥ v = 0 := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) h_le_hyp_12652
    simp only [sub_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_508] at this
    exact sub_eq_iff_eq_add'.1 this
  have C : ∀ x, H *ᵥ (F *ᵥ x) = F *ᵥ (H *ᵥ x) + (-2 : K) • (F *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) hhf
    simp only [sub_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_508] at this
    exact sub_eq_iff_eq_add'.1 this
  have hu : H *ᵥ (F *ᵥ v) = (-2 : K) • (F *ᵥ v) := by rw [C, core_arithmetic_eq_lem_15176, mulVec_zero, zero_add]
  have h_step_hyp_10708 : F *ᵥ (E *ᵥ v) = E *ᵥ (F *ᵥ v) := by rw [A v, core_arithmetic_eq_lem_15176, add_zero]
  have A' := A (F *ᵥ v)
  rw [h2, mulVec_zero, hu] at A'
  have h_step_hyp_18472 : F *ᵥ (F *ᵥ (E *ᵥ v)) = (2 : K) • (F *ᵥ v) := by
    rw [h_step_hyp_10708, eq_sub_of_add_eq A'.symm]; simp
  have hu0 : F *ᵥ v = 0 := by
    rw [h3] at h_step_hyp_18472
    exact (smul_eq_zero.1 h_step_hyp_18472.symm).resolve_left two_ne_zero
  have h_step_hyp_31430 : F *ᵥ (E *ᵥ v) = 0 := by rw [h_step_hyp_10708, hu0, mulVec_zero]
  have h_step_hyp_10776 : H *ᵥ (E *ᵥ v) = (2 : K) • (E *ᵥ v) := by rw [B, core_arithmetic_eq_lem_15176, mulVec_zero, zero_add]
  have A2 := A (E *ᵥ v)
  rw [h_step_hyp_31430, mulVec_zero, h1, mulVec_zero, zero_add, h_step_hyp_10776] at A2
  exact (smul_eq_zero.1 A2.symm).resolve_left two_ne_zero

end h_step_hyp_14972


section h_step_hyp_5860
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K] {T : Submodule K (IsPolynomialRingsEqPred490 n K)} (R : MatrixLinearNs932 L T)

include R in
theorem matrix_linear_mem_lem_950 {e : CoreArithmeticNs1920 n K} (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {s : IsPolynomialRingsEqPred490 n K} (hs : s ∈ T) :
    e *ᵥ s ∈ T := by
  rw [matrix_linear_iff_lem_184 R]
  intro k
  have h0 : ad L K (R.c k) *ᵥ (e *ᵥ s) = 0 := by
    rw [matrix_linear_eq_zero_lem_1622 (hT _ (matrix_linear_mem_lem_2666 R k)), (R.norm_le_of_matrix_abs_lem_2 _ (matrix_linear_mem_lem_2666 R k)).1 s hs, mulVec_zero]
  have := matrix_linear_eq_lem_8000 R (matrix_linear_mem_lem_2666 R k) k (e *ᵥ s)
  rw [h0, mulVec_zero, matrix_linear_exists_lem_694] at this
  exact (smul_eq_zero.1 this.symm).resolve_left two_ne_zero

theorem matrix_linear_eq_zero_lem_432 {e : CoreArithmeticNs1920 n K} (he : e * e = e) (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) (i : Fin R.m) :
    e *ᵥ R.z i = R.z i ∨ e *ᵥ R.z i = 0 := by
  obtain ⟨c, hc⟩ := matrix_linear_eq_lem_10758 R i (y := e *ᵥ R.z i) fun s hs => by
    rw [matrix_linear_eq_zero_lem_1622 (hT s hs), ((R.norm_le_of_matrix_abs_lem_2 s hs).2 i).1, mulVec_smul]
  have h2 : e *ᵥ (e *ᵥ R.z i) = e *ᵥ R.z i := by rw [mulVec_mulVec, he]
  rw [hc, mulVec_smul, hc, smul_smul] at h2
  have : (c * c - c) • R.z i = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · have : c * (c - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h0 | h1
    · right; rw [hc, h0, zero_smul]
    · left; rw [hc, sub_eq_zero.1 h1, one_smul]
  · exact absurd h (matrix_linear_ne_zero_lem_416 R i)

theorem matrix_linear_eq_lem_7402 {e : CoreArithmeticNs1920 n K} (h_step_hyp_57348 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) {s : IsPolynomialRingsEqPred490 n K} (hs : s ∈ T) :
    R.α i (e *ᵥ s) = R.α i s := by
  have core_arithmetic_eq_lem_4516 := matrix_linear_mem_lem_950 R hT hs
  have h1 : ad L K (e *ᵥ s) *ᵥ R.z i = R.α i s • R.z i := by
    rw [PureShimura.L.matrix_eq_lem_1910 (L := L) (e *ᵥ s) (R.z i), matrix_linear_eq_zero_lem_1622 (h_step_hyp_57348 _ hi) s, PureShimura.L.matrix_eq_lem_1910 (L := L) (R.z i) s,
      ((R.norm_le_of_matrix_abs_lem_2 s hs).2 i).1, mulVec_neg, neg_neg, mulVec_smul, hi]
  have h2 := ((R.norm_le_of_matrix_abs_lem_2 _ core_arithmetic_eq_lem_4516).2 i).1
  rw [h1] at h2
  have : (R.α i s - R.α i (e *ᵥ s)) • R.z i = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · exact (sub_eq_zero.1 h).symm
  · exact absurd h (matrix_linear_ne_zero_lem_416 R i)

theorem matrix_linear_eq_lem_5934 {e : CoreArithmeticNs1920 n K} (he : e * e = e) (h_step_hyp_57348 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    e *ᵥ R.z (R.matrix_linear_eq_lem_8260 i) = R.z (R.matrix_linear_eq_lem_8260 i) := by
  rcases matrix_linear_eq_zero_lem_432 R he hT (R.matrix_linear_eq_lem_8260 i) with h | h
  · exact h
  · exfalso
    have h0 : e *ᵥ R.c i = 0 := by
      show e *ᵥ (ad L K (R.z i) *ᵥ R.z (R.matrix_linear_eq_lem_8260 i)) = 0
      rw [← matrix_linear_eq_zero_lem_1622 (h_step_hyp_57348 _ hi), h, mulVec_zero]
    have := matrix_linear_eq_lem_7402 R h_step_hyp_57348 hT hi (matrix_linear_mem_lem_2666 R i)
    rw [h0, map_zero, matrix_linear_exists_lem_694] at this
    exact two_ne_zero this.symm

theorem matrix_linear_eq_lem_13142 {e : CoreArithmeticNs1920 n K} (he : e * e = e) (h_step_hyp_57348 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    e *ᵥ R.c i = R.c i := by
  show e *ᵥ (ad L K (R.z i) *ᵥ R.z (R.matrix_linear_eq_lem_8260 i)) = ad L K (R.z i) *ᵥ R.z (R.matrix_linear_eq_lem_8260 i)
  rw [← matrix_linear_eq_zero_lem_1622 (h_step_hyp_57348 _ hi), matrix_linear_eq_lem_5934 R he h_step_hyp_57348 hT hi]

theorem sum_ne_zero_lem_78 {β : IsPolynomialRingsEqPred490 n K → K} {y : IsPolynomialRingsEqPred490 n K} (hy : ∀ s ∈ T, ad L K s *ᵥ y = β s • y) {s₀ : IsPolynomialRingsEqPred490 n K}
    (hs₀ : s₀ ∈ T) (hb : β s₀ ≠ 0) :
    y = ∑ k, R.π k *ᵥ y ∧ ∀ k, R.π k *ᵥ y ≠ 0 → ∀ s ∈ T, R.α k s = β s := by
  have hk : ∀ k, R.π k *ᵥ y ≠ 0 → ∀ s ∈ T, R.α k s = β s := by
    intro k hk s hs
    have h1 := matrix_linear_eq_lem_8000 R hs k y
    rw [hy s hs, mulVec_smul] at h1
    have : (β s - R.α k s) • (R.π k *ᵥ y) = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact (sub_eq_zero.1 h).symm
    · exact absurd h hk
  refine ⟨?_, hk⟩
  have e1 := hy s₀ hs₀
  rw [sum_eq_lem_1520 R hs₀] at e1
  have e2 : ∑ j, R.α j s₀ • (R.π j *ᵥ y) = β s₀ • ∑ j, R.π j *ᵥ y := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : R.π j *ᵥ y = 0
    · rw [h, smul_zero, smul_zero]
    · rw [hk j h s₀ hs₀]
  rw [e2] at e1
  have : β s₀ • (y - ∑ j, R.π j *ᵥ y) = 0 := by rw [smul_sub, e1, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hb)

theorem matrix_linear_eq_lem_2688 (i : Fin R.m) :
    ad L K (R.z i) * ad L K (R.z (R.matrix_linear_eq_lem_8260 i)) - ad L K (R.z (R.matrix_linear_eq_lem_8260 i)) * ad L K (R.z i) = ad L K (R.c i) ∧
    ad L K (R.c i) * ad L K (R.z i) - ad L K (R.z i) * ad L K (R.c i) = (2 : K) • ad L K (R.z i) ∧
    ad L K (R.c i) * ad L K (R.z (R.matrix_linear_eq_lem_8260 i)) - ad L K (R.z (R.matrix_linear_eq_lem_8260 i)) * ad L K (R.c i) = (-2 : K) • ad L K (R.z (R.matrix_linear_eq_lem_8260 i)) := by
  refine ⟨(PureShimura.L.matrix_linear_eq_lem_4996 _ _).symm, ?_, ?_⟩
  · rw [← PureShimura.L.matrix_linear_eq_lem_4996, ((R.norm_le_of_matrix_abs_lem_2 _ (matrix_linear_mem_lem_2666 R i)).2 i).1, matrix_linear_exists_lem_694, PureShimura.L.matrix_linear_eq_zero_lem_1314]
  · rw [← PureShimura.L.matrix_linear_eq_lem_4996, ((R.norm_le_of_matrix_abs_lem_2 _ (matrix_linear_mem_lem_2666 R i)).2 (R.matrix_linear_eq_lem_8260 i)).1, ((R.norm_le_of_matrix_abs_lem_2 _ (matrix_linear_mem_lem_2666 R i)).2 i).2, matrix_linear_exists_lem_694, PureShimura.L.matrix_linear_eq_zero_lem_1314]
    all_goals norm_num

theorem matrix_linear_eq_zero_lem_18 {e : CoreArithmeticNs1920 n K} (he : e * e = e) (h_step_hyp_57348 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (polynomial_rings_eq_lem_5442 : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.matrix_linear_eq_lem_8260 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    (i : Fin R.m) (h : ∀ s ∈ T, R.α i (e *ᵥ s) = 0) : ad L K (R.z i) * e = 0 := by
  have hi : e *ᵥ R.z i = 0 := by
    rcases matrix_linear_eq_zero_lem_432 R he hT i with h1 | h1
    · have := matrix_linear_eq_lem_7402 R h_step_hyp_57348 hT h1 (matrix_linear_mem_lem_2666 R i)
      rw [h (R.c i) (matrix_linear_mem_lem_2666 R i), matrix_linear_exists_lem_694] at this
      exact absurd this.symm two_ne_zero
    · exact h1
  have hz : ∀ j, e *ᵥ R.z j = R.z j → ad L K (R.z i) *ᵥ R.z j = 0 := by
    intro j hj
    have hng := matrix_linear_eq_lem_5934 R he h_step_hyp_57348 hT hj
    have hij : i ≠ j := fun h' => matrix_linear_ne_zero_lem_416 R i (by rw [← h'] at hj; rw [← hj, hi])
    have hinj : i ≠ R.matrix_linear_eq_lem_8260 j := fun h' => matrix_linear_ne_zero_lem_416 R i (by rw [← h'] at hng; rw [← hng, hi])
    have hcj : R.α i (R.c j) = 0 := by rw [← matrix_linear_eq_lem_13142 R he h_step_hyp_57348 hT hj]; exact h _ (matrix_linear_mem_lem_2666 R j)
    obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := matrix_linear_eq_lem_2688 R j
    have core_arithmetic_eq_lem_15176 : ad L K (R.c j) *ᵥ R.z i = 0 := by rw [((R.norm_le_of_matrix_abs_lem_2 _ (matrix_linear_mem_lem_2666 R j)).2 i).1, hcj, zero_smul]
    have h1 : ad L K (R.z j) *ᵥ (ad L K (R.z j) *ᵥ R.z i) = 0 := polynomial_rings_eq_lem_5442 j i hj hij hinj
    have h2 : ad L K (R.z (R.matrix_linear_eq_lem_8260 j)) *ᵥ (ad L K (R.z (R.matrix_linear_eq_lem_8260 j)) *ᵥ R.z i) = 0 :=
      polynomial_rings_eq_lem_5442 (R.matrix_linear_eq_lem_8260 j) i hng hinj (by rw [matrix_linear_ne_lem_104]; exact hij)
    set w := ad L K (R.z j) *ᵥ R.z i with hw
    have hwt : ∀ s ∈ T, ad L K s *ᵥ w = (R.α i s + R.α j s) • w := by
      intro s hs
      rw [hw, PureShimura.L.matrix_linear_eq_lem_128, ((R.norm_le_of_matrix_abs_lem_2 s hs).2 j).1, PureShimura.L.matrix_linear_eq_zero_lem_1314, matrix_linear_eq_lem_508, ((R.norm_le_of_matrix_abs_lem_2 s hs).2 i).1, mulVec_smul,
        add_smul]
      abel
    have h3 : ad L K (R.z (R.matrix_linear_eq_lem_8260 j)) *ᵥ (ad L K (R.z (R.matrix_linear_eq_lem_8260 j)) *ᵥ w) = 0 := by
      have hb : R.α i (R.c j) + R.α j (R.c j) ≠ 0 := by rw [hcj, matrix_linear_exists_lem_694]; norm_num
      obtain ⟨d1, d2⟩ := sum_ne_zero_lem_78 R hwt (matrix_linear_mem_lem_2666 R j) hb
      rw [d1, mulVec_sum, mulVec_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : R.π k *ᵥ w = 0
      · rw [hk, mulVec_zero, mulVec_zero]
      · have hak := d2 k hk
        obtain ⟨c, hc⟩ := matrix_linear_eq_lem_3856 R k w
        have hkj : k ≠ R.matrix_linear_eq_lem_8260 j := by
          intro h'
          have := hak _ (matrix_linear_mem_lem_2666 R j)
          rw [h', ((R.norm_le_of_matrix_abs_lem_2 _ (matrix_linear_mem_lem_2666 R j)).2 j).2, hcj, matrix_linear_exists_lem_694] at this
          norm_num at this
        have hkj' : k ≠ R.matrix_linear_eq_lem_8260 (R.matrix_linear_eq_lem_8260 j) := by
          rw [matrix_linear_ne_lem_104]
          intro h'
          obtain ⟨s, hs, coeff_ne_zero_of_val_lem⟩ := matrix_linear_exists_lem_1018 R i
          have := hak s hs
          rw [h'] at this
          exact coeff_ne_zero_of_val_lem (by linear_combination -this)
        rw [hc, mulVec_smul, mulVec_smul, polynomial_rings_eq_lem_5442 (R.matrix_linear_eq_lem_8260 j) k hng hkj hkj', smul_zero]
    rw [PureShimura.L.matrix_eq_lem_1910 (L := L) (R.z i) (R.z j), matrix_linear_eq_zero_lem_438 t1 t2 matrix_linear_le_lem_2088 core_arithmetic_eq_lem_15176 h1 h2 h3, neg_zero]
  refine matrix_eq_lem_2236 fun y => ?_
  rw [← mulVec_mulVec, zero_mulVec]
  have hd : e *ᵥ y = e *ᵥ (y - ∑ j, R.π j *ᵥ y) + ∑ j, e *ᵥ (R.π j *ᵥ y) := by
    rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
  rw [hd, mulVec_add, mulVec_sum]
  have ht : ad L K (R.z i) *ᵥ (e *ᵥ (y - ∑ j, R.π j *ᵥ y)) = 0 := by
    have hT' := matrix_linear_mem_lem_950 R hT (R.dec y).1
    rw [PureShimura.L.matrix_eq_lem_1910, ((R.norm_le_of_matrix_abs_lem_2 _ hT').2 i).1, h _ (R.dec y).1, zero_smul, neg_zero]
  rw [ht, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨c, hc⟩ := matrix_linear_eq_lem_3856 R j y
  rw [hc, mulVec_smul, mulVec_smul]
  rcases matrix_linear_eq_zero_lem_432 R he hT j with hj | hj
  · rw [hj, hz j hj, smul_zero]
  · rw [hj, mulVec_zero, smul_zero]

end h_step_hyp_5860

section h_step_hyp_50926
variable {K : Type} [Field K] [CharZero K] {N : ℕ}

theorem matrix_linear_not_lem_18 {H : CoreArithmeticNs1920 N K} (a : K) (w : ℕ → IsPolynomialRingsEqPred490 N K) (hw : ∀ j, w j ≠ 0) (hH : ∀ j : ℕ, H *ᵥ w j = (a + 2 * j) • w j) :
    False := by
  have hli : LinearIndependent K w := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' H) (fun j : ℕ => a + 2 * j) ?_ w fun j => ?_
    · intro i j hij
      have : (2 : K) * i = 2 * j := by simpa using hij
      exact_mod_cast (mul_right_injective₀ (two_ne_zero : (2 : K) ≠ 0) this)
    · exact ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply, hH]), hw j⟩
  have := hli.finite
  exact not_finite ℕ

theorem matrix_linear_not_lem_32 {H E F : CoreArithmeticNs1920 N K} (hef : E * F - F * E = H) (h_le_hyp_12652 : H * E - E * H = (2 : K) • E)
    {u : IsPolynomialRingsEqPred490 N K} (hu : u ≠ 0) (lam : K) (hH : H *ᵥ u = lam • u) (hF : F *ᵥ u = 0)
    (hl : ∀ j : ℕ, ((j : K) + 1) * (lam + j) ≠ 0) : False := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) h_le_hyp_12652
    simp only [sub_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_508] at this
    exact sub_eq_iff_eq_add'.1 this
  let w : ℕ → IsPolynomialRingsEqPred490 N K := fun j => (E ^ j) *ᵥ u
  have h_step_hyp_39778 : ∀ j, w (j + 1) = E *ᵥ w j := fun j => by
    simp only [w]; rw [pow_succ', ← mulVec_mulVec]
  have h_step_hyp_10776 : ∀ j : ℕ, H *ᵥ w j = (lam + 2 * j) • w j := by
    intro j
    induction j with
    | zero => simpa [w] using hH
    | succ j ih =>
      rw [h_step_hyp_39778, B, ih, mulVec_smul, ← add_smul]
      congr 1; push_cast; ring
  have h_step_hyp_10708 : ∀ j : ℕ, F *ᵥ w (j + 1) = (-(((j : K) + 1) * (lam + j))) • w j := by
    intro j
    induction j with
    | zero =>
      rw [h_step_hyp_39778]
      have := A (w 0)
      simp only [w, pow_zero, one_mulVec] at this ⊢
      rw [hF, mulVec_zero] at this
      rw [hH] at this
      have h2 : F *ᵥ (E *ᵥ u) = -(lam • u) := by rw [eq_neg_iff_add_eq_zero, ← this]
      rw [h2]; simp
    | succ j ih =>
      rw [h_step_hyp_39778 (j + 1)]
      have := A (w (j + 1))
      rw [ih, mulVec_smul, ← h_step_hyp_39778 j, h_step_hyp_10776] at this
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
      have := h_step_hyp_10708 j
      rw [h0, mulVec_zero] at this
      exact ih ((smul_eq_zero.1 this.symm).resolve_left (neg_ne_zero.2 (hl j)))
  exact matrix_linear_not_lem_18 lam w hnz h_step_hyp_10776

theorem matrix_linear_le_lem_696 {H E F : CoreArithmeticNs1920 N K} (hef : E * F - F * E = H) (h_le_hyp_12652 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : IsPolynomialRingsEqPred490 N K} (abs_sum_le_lem_246 : v ≠ 0) (m : ℤ) (core_arithmetic_eq_lem_15176 : H *ᵥ v = (m : K) • v)
    (h1 : E *ᵥ (E *ᵥ v) = 0) (h2 : F *ᵥ (F *ᵥ v) = 0) : m ≤ 1 := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) h_le_hyp_12652
    simp only [sub_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_508] at this
    exact sub_eq_iff_eq_add'.1 this
  have C : ∀ x, H *ᵥ (F *ᵥ x) = F *ᵥ (H *ᵥ x) + (-2 : K) • (F *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) hhf
    simp only [sub_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_508] at this
    exact sub_eq_iff_eq_add'.1 this
  by_contra hm
  push_neg at hm
  have val_fld_4140 : ∀ (k : ℤ), 1 ≤ k → ∀ j : ℕ, ((j : K) + 1) * ((k : K) + j) ≠ 0 := by
    intro k hk j
    have e1 : ((j : K) + 1) * ((k : K) + j) = (((j + 1 : ℤ) * (k + j) : ℤ) : K) := by push_cast; ring
    rw [e1, Int.cast_ne_zero]
    have : (0 : ℤ) < (j + 1) * (k + j) := by apply mul_pos <;> omega
    exact this.ne'
  have h_le_hyp_12138 : H *ᵥ (F *ᵥ v) = ((m - 2 : ℤ) : K) • (F *ᵥ v) := by
    rw [C, core_arithmetic_eq_lem_15176, mulVec_smul, ← add_smul]; congr 1; push_cast; ring
  by_cases hu : F *ᵥ v = 0
  · exact matrix_linear_not_lem_32 hef h_le_hyp_12652 abs_sum_le_lem_246 (m : K) core_arithmetic_eq_lem_15176 hu (val_fld_4140 m (by omega))
  by_cases prop_fld_212 : 3 ≤ m
  · exact matrix_linear_not_lem_32 hef h_le_hyp_12652 hu _ h_le_hyp_12138 h2 (val_fld_4140 (m - 2) (by omega))
  have matrix_linear_eq_zero_lem_508 : m = 2 := by omega
  subst matrix_linear_eq_zero_lem_508
  have h_lt_hyp_266 : H *ᵥ (F *ᵥ v) = 0 := by rw [h_le_hyp_12138]; all_goals norm_num
  have h_step_hyp_5418 : F *ᵥ (E *ᵥ (F *ᵥ v)) = 0 := by
    have := A (F *ᵥ v)
    rw [h2, mulVec_zero, h_lt_hyp_266, add_zero] at this
    exact this.symm
  have h_step_hyp_11704 : H *ᵥ (E *ᵥ (F *ᵥ v)) = ((2 : ℤ) : K) • (E *ᵥ (F *ᵥ v)) := by
    rw [B, h_lt_hyp_266, mulVec_zero, zero_add]; all_goals norm_num
  have h_step_hyp_57612 : E *ᵥ (F *ᵥ v) = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    exact matrix_linear_not_lem_32 hef h_le_hyp_12652 coeff_ne_zero_of_val_lem _ h_step_hyp_11704 h_step_hyp_5418 (val_fld_4140 2 (by norm_num))
  have h_step_hyp_10708 : F *ᵥ (E *ᵥ v) = (-2 : K) • v := by
    have := A v
    rw [h_step_hyp_57612, core_arithmetic_eq_lem_15176] at this
    have h' : F *ᵥ (E *ᵥ v) = -(((2 : ℤ) : K) • v) := by rw [eq_neg_iff_add_eq_zero, ← this]
    rw [h']; all_goals norm_num
  have h_step_hyp_10776 : H *ᵥ (E *ᵥ v) = (4 : K) • (E *ᵥ v) := by
    rw [B, core_arithmetic_eq_lem_15176, mulVec_smul, ← add_smul]; all_goals norm_num
  have h_step_hyp_19766 : E *ᵥ (F *ᵥ (E *ᵥ v)) = (4 : K) • (E *ᵥ v) := by rw [A, h1, mulVec_zero, zero_add, h_step_hyp_10776]
  have h_step_hyp_55208 : H *ᵥ (F *ᵥ (E *ᵥ v)) = (2 : K) • (F *ᵥ (E *ᵥ v)) := by
    rw [C, h_step_hyp_10776, mulVec_smul, ← add_smul]; all_goals norm_num
  have h_step_hyp_15644 : E *ᵥ (F *ᵥ (F *ᵥ (E *ᵥ v))) = (6 : K) • (F *ᵥ (E *ᵥ v)) := by
    rw [A, h_step_hyp_19766, mulVec_smul, h_step_hyp_55208, ← add_smul]; all_goals norm_num
  have h0 : E *ᵥ (F *ᵥ (F *ᵥ (E *ᵥ v))) = 0 := by
    rw [h_step_hyp_10708, mulVec_smul, mulVec_smul, h_step_hyp_57612, smul_zero]
  rw [h0, h_step_hyp_10708, smul_smul] at h_step_hyp_15644
  have := (smul_eq_zero.1 h_step_hyp_15644.symm).resolve_right abs_sum_le_lem_246
  norm_num at this

theorem abs_le_lem_904 {H E F : CoreArithmeticNs1920 N K} (hef : E * F - F * E = H) (h_le_hyp_12652 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : IsPolynomialRingsEqPred490 N K} (abs_sum_le_lem_246 : v ≠ 0) (m : ℤ) (core_arithmetic_eq_lem_15176 : H *ᵥ v = (m : K) • v)
    (h1 : E *ᵥ (E *ᵥ v) = 0) (h2 : F *ᵥ (F *ᵥ v) = 0) : |m| ≤ 1 := by
  have a1 := matrix_linear_le_lem_696 hef h_le_hyp_12652 hhf abs_sum_le_lem_246 m core_arithmetic_eq_lem_15176 h1 h2
  have a2 := matrix_linear_le_lem_696 (H := -H) (E := F) (F := E) (by rw [← hef]; abel)
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hhf, neg_smul, neg_neg])
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, h_le_hyp_12652, neg_smul])
    abs_sum_le_lem_246 (-m) (by rw [neg_mulVec, core_arithmetic_eq_lem_15176]; push_cast; rw [neg_smul]) h2 h1
  rw [abs_le]; constructor <;> omega

end h_step_hyp_50926

section h_step_hyp_43914
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K] {T : Submodule K (IsPolynomialRingsEqPred490 n K)} (R : MatrixLinearNs932 L T)

theorem abs_le_lem_2416 {e : CoreArithmeticNs1920 n K} (he : e * e = e) (h_step_hyp_57348 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (polynomial_rings_eq_lem_5442 : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.matrix_linear_eq_lem_8260 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) (j : Fin R.m) (h1 : j ≠ i) (h2 : j ≠ R.matrix_linear_eq_lem_8260 i) : |R.A i j| ≤ 1 := by
  obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := matrix_linear_eq_lem_2688 R i
  have hng := matrix_linear_eq_lem_5934 R he h_step_hyp_57348 hT hi
  refine abs_le_lem_904 t1 t2 matrix_linear_le_lem_2088 (matrix_linear_ne_zero_lem_416 R j) (R.A i j) ?_ (polynomial_rings_eq_lem_5442 i j hi h1 h2) (polynomial_rings_eq_lem_5442 (R.matrix_linear_eq_lem_8260 i) j hng ?_ ?_)
  · rw [((R.norm_le_of_matrix_abs_lem_2 _ (matrix_linear_mem_lem_2666 R i)).2 j).1, matrix_linear_ne_zero_lem_64]
  · exact h2
  · rw [matrix_linear_ne_lem_104]; exact h1

theorem matrix_linear_eq_lem_12064 (i : Fin R.m) : R.A i (R.matrix_linear_eq_lem_8260 i) = -2 := by
  have h := matrix_linear_ne_zero_lem_64 R i (R.matrix_linear_eq_lem_8260 i)
  rw [((R.norm_le_of_matrix_abs_lem_2 _ (matrix_linear_mem_lem_2666 R i)).2 i).2, matrix_linear_exists_lem_694] at h
  exact_mod_cast h.symm

theorem matrix_linear_eq_zero_lem_606 (i : Fin R.m) : R.A i i = 2 := (R.co i).2.1

theorem matrix_linear_prop_lem_1426 {e : CoreArithmeticNs1920 n K} (he : e * e = e) (h_step_hyp_57348 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (polynomial_rings_eq_lem_5442 : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.matrix_linear_eq_lem_8260 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) : MatrixLinearNs2588 L 2 (R.c i) := by
  have hA : ∀ j, R.A i j ∈ Set.Icc (-(2 : ℕ) : ℤ) (2 : ℕ) := by
    intro j
    by_cases h1 : j = i
    · subst h1; rw [matrix_linear_eq_zero_lem_606]; norm_num
    by_cases h2 : j = R.matrix_linear_eq_lem_8260 i
    · subst h2; rw [matrix_linear_eq_lem_12064]; norm_num
    have := abs_le_lem_2416 R he h_step_hyp_57348 hT polynomial_rings_eq_lem_5442 hi j h1 h2
    rw [abs_le] at this
    constructor <;> push_cast <;> omega
  rw [MatrixLinearNs2588, eq_top_iff]
  intro y _
  have hy : y = (y - ∑ j, R.π j *ᵥ y) + ∑ j, R.π j *ᵥ y := by abel
  rw [hy]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun j _ => ?_)
  · refine Submodule.mem_iSup_of_mem (0 : ℤ) (Submodule.mem_iSup_of_mem (by norm_num) ?_)
    rw [wt, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, (R.norm_le_of_matrix_abs_lem_2 _ (matrix_linear_mem_lem_2666 R i)).1 _ (R.dec y).1]
    simp
  · refine Submodule.mem_iSup_of_mem (R.A i j) (Submodule.mem_iSup_of_mem (hA j) ?_)
    rw [wt, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    obtain ⟨c, hc⟩ := matrix_linear_eq_lem_3856 R j y
    rw [hc, mulVec_smul, ((R.norm_le_of_matrix_abs_lem_2 _ (matrix_linear_mem_lem_2666 R i)).2 j).1, matrix_linear_ne_zero_lem_64, smul_comm]

end h_step_hyp_43914

section h_step_hyp_19644
variable {n n' : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct n'} {K : Type} [Field K] [CharZero K]

theorem matrix_linear_eq_zero_of_matrix_lem_20 {e : CoreArithmeticNs1920 n K} {e' : CoreArithmeticNs1920 n' K} {ψ : Matrix (Fin n') (Fin n) K} (hp : PolynomialRingsNs8 L L' e e' ψ) :
    ∀ a, e *ᵥ a = a → ψ *ᵥ a = 0 → a = 0 := by
  obtain ⟨⟨he, -, h_step_hyp_57348, -, h_step_hyp_52034⟩, ⟨-, -, -, ⟨a', ha'⟩, -⟩, hpe, hr, hpa⟩ := hp
  let V : Submodule K (IsPolynomialRingsEqPred490 n K) := LinearMap.ker ψ.mulVecLin ⊓ LinearMap.range e.mulVecLin
  have hV : V ≤ LinearMap.range e.mulVecLin := inf_le_right
  have hinv : ∀ a, ∀ y ∈ V, ad L K (e *ᵥ a) *ᵥ y ∈ V := by
    intro a y hy
    obtain ⟨hy1, ⟨y', hy'⟩⟩ := hy
    have h_step_hyp_23390 : ψ *ᵥ y = 0 := hy1
    have h_step_hyp_26576 : e *ᵥ y' = y := hy'
    have h_dvd_hyp_70 : e *ᵥ (e *ᵥ a) = e *ᵥ a := by rw [mulVec_mulVec, he]
    refine ⟨?_, ⟨ad L K (e *ᵥ a) *ᵥ y', ?_⟩⟩
    · show ψ *ᵥ (ad L K (e *ᵥ a) *ᵥ y) = 0
      rw [mulVec_mulVec, hpa, ← mulVec_mulVec, h_step_hyp_23390, mulVec_zero]
    · show e *ᵥ (ad L K (e *ᵥ a) *ᵥ y') = ad L K (e *ᵥ a) *ᵥ y
      rw [← matrix_linear_eq_zero_lem_1622 (h_step_hyp_57348 _ h_dvd_hyp_70), h_step_hyp_26576]
  rcases h_step_hyp_52034 V hV hinv with h0 | h1
  · intro a ha h_abs_ne_zero_hyp_6
    have : a ∈ V := ⟨h_abs_ne_zero_hyp_6, ⟨a, ha⟩⟩
    rw [h0] at this
    exact (Submodule.mem_bot K).1 this
  · exfalso
    have hψ : ψ = 0 := by
      refine matrix_eq_lem_574 fun y => ?_
      have : e *ᵥ y ∈ V := by rw [h1]; exact ⟨y, rfl⟩
      have h2 : ψ *ᵥ (e *ᵥ y) = 0 := this.1
      rw [← hpe, ← mulVec_mulVec, h2, zero_mulVec]
    have matrix_linear_eq_zero_lem_1192 : e' = 0 := by
      refine matrix_eq_lem_574 fun y => ?_
      have : e' *ᵥ y ∈ LinearMap.range e'.mulVecLin := ⟨y, rfl⟩
      rw [← hr, hψ] at this
      obtain ⟨x, hx⟩ := this
      have hx' : (0 : Matrix (Fin n') (Fin n) K) *ᵥ x = e' *ᵥ y := hx
      rw [zero_mulVec] at hx'
      rw [← hx', zero_mulVec]
    apply ha'
    rw [matrix_linear_eq_zero_lem_1192, zero_mulVec, PureShimura.L.sum_eq_zero_lem_176, zero_mul]

end h_step_hyp_19644

section h_step_hyp_21430
variable {K : Type} [Field K] [CharZero K] {N : ℕ}

theorem matrix_linear_eq_lem_12976 {H E : CoreArithmeticNs1920 N K} (h_le_hyp_12652 : H * E - E * H = (2 : K) • E) {v : IsPolynomialRingsEqPred490 N K} {μ : K} (core_arithmetic_eq_lem_15176 : H *ᵥ v = μ • v) :
    ∀ j : ℕ, H *ᵥ ((E ^ j) *ᵥ v) = (μ + 2 * j) • ((E ^ j) *ᵥ v) := by
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) h_le_hyp_12652
    simp only [sub_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_508] at this
    exact sub_eq_iff_eq_add'.1 this
  intro j
  induction j with
  | zero => simpa using core_arithmetic_eq_lem_15176
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec, B, ih, mulVec_smul, ← add_smul]
    congr 1; push_cast; ring

theorem matrix_linear_eq_lem_2738 {H E F : CoreArithmeticNs1920 N K} (hef : E * F - F * E = H) (h_le_hyp_12652 : H * E - E * H = (2 : K) • E)
    {u : IsPolynomialRingsEqPred490 N K} (lam : K) (hH : H *ᵥ u = lam • u) (hF : F *ᵥ u = 0) :
    ∀ j : ℕ, F *ᵥ ((E ^ (j + 1)) *ᵥ u) = (-(((j : K) + 1) * (lam + j))) • ((E ^ j) *ᵥ u) := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have h_step_hyp_10776 := matrix_linear_eq_lem_12976 h_le_hyp_12652 hH
  have h_step_hyp_39778 : ∀ j : ℕ, (E ^ (j + 1)) *ᵥ u = E *ᵥ ((E ^ j) *ᵥ u) := fun j => by rw [pow_succ', ← mulVec_mulVec]
  intro j
  induction j with
  | zero =>
    rw [h_step_hyp_39778]
    have := A u
    simp only [pow_zero, one_mulVec] at this ⊢
    rw [hF, mulVec_zero, hH] at this
    have h2 : F *ᵥ (E *ᵥ u) = -(lam • u) := by rw [eq_neg_iff_add_eq_zero, ← this]
    rw [h2]; simp
  | succ j ih =>
    rw [h_step_hyp_39778 (j + 1)]
    have := A ((E ^ (j + 1)) *ᵥ u)
    rw [ih, mulVec_smul, ← h_step_hyp_39778 j, h_step_hyp_10776] at this
    have h2 : F *ᵥ (E *ᵥ ((E ^ (j + 1)) *ᵥ u)) = (-(((j : K) + 1) * (lam + j))) • ((E ^ (j + 1)) *ᵥ u) -
        (lam + 2 * ((j + 1 : ℕ) : K)) • ((E ^ (j + 1)) *ᵥ u) := by
      rw [this]; abel
    rw [h2, ← sub_smul]
    congr 1
    push_cast; ring

theorem matrix_linear_ne_zero_lem_242 {H E : CoreArithmeticNs1920 N K} (h_le_hyp_12652 : H * E - E * H = (2 : K) • E) {v : IsPolynomialRingsEqPred490 N K} (abs_sum_le_lem_246 : v ≠ 0) (μ : K)
    (core_arithmetic_eq_lem_15176 : H *ᵥ v = μ • v) : ∃ k : ℕ, (E ^ k) *ᵥ v ≠ 0 ∧ E *ᵥ ((E ^ k) *ᵥ v) = 0 := by
  classical
  have hex : ∃ j, (E ^ j) *ᵥ v = 0 := by
    by_contra h
    push_neg at h
    exact matrix_linear_not_lem_18 μ (fun j => (E ^ j) *ᵥ v) h (matrix_linear_eq_lem_12976 h_le_hyp_12652 core_arithmetic_eq_lem_15176)
  have hj0 : (E ^ Nat.find hex) *ᵥ v = 0 := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    rw [h, pow_zero, one_mulVec] at hj0
    exact abs_sum_le_lem_246 hj0
  refine ⟨Nat.find hex - 1, Nat.find_min hex (by omega), ?_⟩
  rw [mulVec_mulVec, ← pow_succ', Nat.sub_add_cancel (by omega)]
  exact hj0

theorem matrix_linear_le_lem_1128 {H E F : CoreArithmeticNs1920 N K} (hef : E * F - F * E = H) (h_le_hyp_12652 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : IsPolynomialRingsEqPred490 N K} (abs_sum_le_lem_246 : v ≠ 0) (μ : K) (core_arithmetic_eq_lem_15176 : H *ᵥ v = μ • v) :
    ∃ k : ℤ, μ = k ∧ k + 1 ≤ N := by
  obtain ⟨k, core_arithmetic_exists_lem_758, schemes_curves_mem_lem_272⟩ := matrix_linear_ne_zero_lem_242 h_le_hyp_12652 abs_sum_le_lem_246 μ core_arithmetic_eq_lem_15176
  have h_step_hyp_10776 : H *ᵥ ((E ^ k) *ᵥ v) = (μ + 2 * k) • ((E ^ k) *ᵥ v) := matrix_linear_eq_lem_12976 h_le_hyp_12652 core_arithmetic_eq_lem_15176 k
  have h_eq_hyp_6462 : F * E - E * F = -H := by rw [← hef]; abel
  have h_eq_hyp_7064 : (-H) * F - F * (-H) = (2 : K) • F := by
    rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hhf, neg_smul, neg_neg]
  have h_eq_hyp_1634 : (-H) *ᵥ ((E ^ k) *ᵥ v) = (-(μ + 2 * k)) • ((E ^ k) *ᵥ v) := by rw [neg_mulVec, h_step_hyp_10776, neg_smul]
  have c2 := matrix_linear_eq_lem_2738 h_eq_hyp_6462 h_eq_hyp_7064 (-(μ + 2 * k)) h_eq_hyp_1634 schemes_curves_mem_lem_272
  obtain ⟨J, h_lt_hyp_1466, hJ1⟩ := matrix_linear_ne_zero_lem_242 h_eq_hyp_7064 core_arithmetic_exists_lem_758 _ h_eq_hyp_1634
  have h_le_hyp_1856 : (F ^ (J + 1)) *ᵥ ((E ^ k) *ᵥ v) = 0 := by rw [pow_succ', ← mulVec_mulVec]; exact hJ1
  have hc := c2 J
  rw [h_le_hyp_1856, mulVec_zero] at hc
  have h_step_hyp_40776 : ((J : K) + 1) * (-(μ + 2 * k) + J) = 0 := by
    have := (smul_eq_zero.1 hc.symm).resolve_right h_lt_hyp_1466
    linear_combination -this
  have h_ne_zero_hyp_622 : (J : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero J
  have hμ : μ = (J : K) - 2 * k := by
    have := (mul_eq_zero.1 h_step_hyp_40776).resolve_left h_ne_zero_hyp_622
    linear_combination -this
  have hnz : ∀ j : Fin (J + 1), (F ^ (j : ℕ)) *ᵥ ((E ^ k) *ᵥ v) ≠ 0 := by
    intro j h0
    apply h_lt_hyp_1466
    have hj : (j : ℕ) ≤ J := Nat.lt_succ_iff.1 j.2
    rw [show J = (J - j) + j by omega, pow_add, ← mulVec_mulVec, h0, mulVec_zero]
  have hli : LinearIndependent K (fun j : Fin (J + 1) => (F ^ (j : ℕ)) *ᵥ ((E ^ k) *ᵥ v)) := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' (-H))
      (fun j : Fin (J + 1) => -(μ + 2 * k) + 2 * (j : ℕ)) ?_ _ fun j => ?_
    · intro i j hij
      have : (2 : K) * (i : ℕ) = 2 * (j : ℕ) := by simpa using hij
      have := mul_right_injective₀ (two_ne_zero : (2 : K) ≠ 0) this
      exact Fin.ext (by exact_mod_cast this)
    · exact ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply, matrix_linear_eq_lem_12976 h_eq_hyp_7064 h_eq_hyp_1634]), hnz j⟩
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hcard
  refine ⟨(J : ℤ) - 2 * k, by rw [hμ]; push_cast; ring, by omega⟩

theorem abs_le_lem_2086 {H E F : CoreArithmeticNs1920 N K} (hef : E * F - F * E = H) (h_le_hyp_12652 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : IsPolynomialRingsEqPred490 N K} (abs_sum_le_lem_246 : v ≠ 0) (μ : K) (core_arithmetic_eq_lem_15176 : H *ᵥ v = μ • v) :
    ∃ k : ℤ, μ = k ∧ |k| + 1 ≤ N := by
  obtain ⟨k, hk, schemes_curves_mem_lem_272⟩ := matrix_linear_le_lem_1128 hef h_le_hyp_12652 hhf abs_sum_le_lem_246 μ core_arithmetic_eq_lem_15176
  obtain ⟨k', hk', h_le_hyp_3308⟩ := matrix_linear_le_lem_1128 (H := -H) (E := F) (F := E) (by rw [← hef]; abel)
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hhf, neg_smul, neg_neg])
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, h_le_hyp_12652, neg_smul])
    abs_sum_le_lem_246 (-μ) (by rw [neg_mulVec, core_arithmetic_eq_lem_15176, neg_smul])
  have : k' = -k := by
    have : ((k' : ℤ) : K) = ((-k : ℤ) : K) := by push_cast; rw [← hk', hk]
    exact_mod_cast this
  refine ⟨k, hk, ?_⟩
  rcases abs_cases k with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega

theorem card_le_lem_1164 {F : Type} [Field F] [CharZero F] (D : ℕ) (s : Multiset F) (h : ∀ ρ ∈ s, ∃ t : ℕ, t ≤ D ∧ ρ = t) :
    ∃ q : ℕ, s.sum = q ∧ q ≤ Multiset.card s * D ∧ ((4 : F) ∈ s → 4 ≤ q) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | cons a s ih =>
    obtain ⟨q, hq, h_le_hyp_12776, hq4⟩ := ih fun ρ hρ => h ρ (Multiset.mem_cons_of_mem hρ)
    obtain ⟨t, h_le_hyp_3840, rfl⟩ := h a (by simp)
    refine ⟨t + q, by rw [Multiset.sum_cons, hq]; push_cast; ring, ?_, ?_⟩
    · rw [Multiset.card_cons]
      calc t + q ≤ D + Multiset.card s * D := Nat.add_le_add h_le_hyp_3840 h_le_hyp_12776
        _ = (Multiset.card s + 1) * D := by ring
    · intro h4
      rcases Multiset.mem_cons.1 h4 with h4 | h4
      · have : t = 4 := by exact_mod_cast h4.symm
        omega
      · have := hq4 h4
        omega

theorem matrix_linear_eq_lem_9522 {F : Type} [Field F] (f : K →+* F) {M : ℕ} (S : CoreArithmeticNs1920 M K) (v : IsPolynomialRingsEqPred490 M K) :
    S.map f *ᵥ (f ∘ v) = f ∘ (S *ᵥ v) := by
  funext i; simp [mulVec, dotProduct, map_sum]

theorem matrix_linear_exists_lem_440 (S : CoreArithmeticNs1920 N K) (D : ℕ)
    (hS : ∀ (ρ : AlgebraicClosure K) (v : IsPolynomialRingsEqPred490 N (AlgebraicClosure K)), v ≠ 0 →
      S.map (algebraMap K (AlgebraicClosure K)) *ᵥ v = ρ • v → ∃ t : ℕ, t ≤ D ∧ ρ = t) :
    ∃ q : ℕ, S.trace = q ∧ q ≤ N * D ∧ ((∃ v : IsPolynomialRingsEqPred490 N K, v ≠ 0 ∧ S *ᵥ v = (4 : K) • v) → 4 ≤ q) := by
  classical
  haveI : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  set f := algebraMap K (AlgebraicClosure K)
  set S' := S.map f
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ ρ : AlgebraicClosure K, S'.charpoly.IsRoot ρ → ∃ v, v ≠ 0 ∧ S' *ᵥ v = ρ • v := by
    intro ρ hρ
    rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hρ
    obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hρ
    refine ⟨v, abs_sum_le_lem_246, ?_⟩
    rw [sub_mulVec, sub_eq_zero] at core_arithmetic_eq_lem_15176
    rw [← core_arithmetic_eq_lem_15176]
    ext i
    simp [Matrix.scalar_apply, mulVec_diagonal]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ ρ ∈ S'.charpoly.roots, ∃ t : ℕ, t ≤ D ∧ ρ = t := by
    intro ρ hρ
    obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12 ρ ((Polynomial.mem_roots (Matrix.charpoly_monic S').ne_zero).1 hρ)
    exact hS ρ v abs_sum_le_lem_246 core_arithmetic_eq_lem_15176
  obtain ⟨q, hq, h_le_hyp_12776, hq4⟩ := card_le_lem_1164 D _ witt_subspace_prop_of_mvpoly_poly_lem_138
  have hcard : Multiset.card S'.charpoly.roots = N := by
    rw [Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _), Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have matrix_linear_mem_lem_1702 : f S.trace = q := by
    rw [← hq, ← Matrix.trace_eq_sum_roots_charpoly]
    simp [S', Matrix.trace, map_sum]
  refine ⟨q, f.injective (by rw [matrix_linear_mem_lem_1702, map_natCast]), by rw [← hcard]; exact h_le_hyp_12776, ?_⟩
  rintro ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩
  apply hq4
  have hv' : S' *ᵥ (f ∘ v) = (4 : AlgebraicClosure K) • (f ∘ v) := by
    rw [matrix_linear_eq_lem_9522, core_arithmetic_eq_lem_15176]
    funext i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_ofNat]
  have coeff_ne_zero_of_val_lem : f ∘ v ≠ 0 := by
    intro h
    apply abs_sum_le_lem_246
    funext i
    have := congrFun h i
    simpa using this
  rw [Polynomial.mem_roots (Matrix.charpoly_monic S').ne_zero, Polynomial.IsRoot, Matrix.eval_charpoly]
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨f ∘ v, coeff_ne_zero_of_val_lem, ?_⟩
  rw [sub_mulVec, hv', sub_eq_zero]
  ext i
  simp [Matrix.scalar_apply, mulVec_diagonal]

theorem matrix_linear_eq_lem_7800 {F : Type} [Field F] (f : K →+* F) {A B C : CoreArithmeticNs1920 N K} (c : K) (h : A * B - B * A = c • C) :
    A.map f * B.map f - B.map f * A.map f = f c • C.map f := by
  ext i j
  have := congrArg (fun M => f (M i j)) h
  simpa [Matrix.mul_apply, map_sum, Matrix.sub_apply, Matrix.smul_apply] using this

theorem matrix_linear_eq_lem_13556 {F : Type} [Field F] (f : K →+* F) {A B C : CoreArithmeticNs1920 N K} (h : A * B - B * A = C) :
    A.map f * B.map f - B.map f * A.map f = C.map f := by
  ext i j
  have := congrArg (fun M => f (M i j)) h
  simpa [Matrix.mul_apply, map_sum, Matrix.sub_apply] using this

theorem matrix_linear_exists_lem_140 {H E F : CoreArithmeticNs1920 N K} (hef : E * F - F * E = H) (h_le_hyp_12652 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) :
    ∃ q : ℕ, (H * H).trace = q ∧ q ≤ N ^ 3 ∧ ((∃ v : IsPolynomialRingsEqPred490 N K, v ≠ 0 ∧ H *ᵥ v = (2 : K) • v) → 4 ≤ q) := by
  classical
  haveI : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  set f := algebraMap K (AlgebraicClosure K)
  have t1 := matrix_linear_eq_lem_13556 f hef
  have t2 := matrix_linear_eq_lem_7800 f 2 h_le_hyp_12652
  have matrix_linear_le_lem_2088 := matrix_linear_eq_lem_7800 f (-2) hhf
  rw [map_ofNat] at t2
  rw [map_neg, map_ofNat] at matrix_linear_le_lem_2088
  obtain ⟨q, hq, h_le_hyp_12776, hq4⟩ := matrix_linear_exists_lem_440 (H * H) (N ^ 2) fun ρ v abs_sum_le_lem_246 core_arithmetic_eq_lem_15176 => by
    obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq ρ (n := 2) (by norm_num)
    rw [Matrix.map_mul, ← mulVec_mulVec] at core_arithmetic_eq_lem_15176
    set CoreArithmeticNs2000 := H.map f
    have key : ∃ μ : AlgebraicClosure K, (μ = σ ∨ μ = -σ) ∧ ∃ w, w ≠ 0 ∧ CoreArithmeticNs2000 *ᵥ w = μ • w := by
      by_cases hw : CoreArithmeticNs2000 *ᵥ v + σ • v = 0
      · refine ⟨-σ, Or.inr rfl, v, abs_sum_le_lem_246, ?_⟩
        rw [neg_smul, eq_neg_iff_add_eq_zero]; exact hw
      · refine ⟨σ, Or.inl rfl, _, hw, ?_⟩
        rw [mulVec_add, mulVec_smul, core_arithmetic_eq_lem_15176, ← hσ, smul_add, smul_smul, pow_two, add_comm]
    obtain ⟨μ, hμ, w, hw0, hw⟩ := key
    obtain ⟨k, hk, schemes_curves_mem_lem_272⟩ := abs_le_lem_2086 t1 t2 matrix_linear_le_lem_2088 hw0 μ hw
    refine ⟨k.natAbs ^ 2, ?_, ?_⟩
    · have h0 : (k.natAbs : ℤ) + 1 ≤ N := by rw [Int.natCast_natAbs]; exact schemes_curves_mem_lem_272
      have : k.natAbs + 1 ≤ N := by exact_mod_cast h0
      calc k.natAbs ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = N ^ 2 := rfl
    · rw [← hσ]
      have : σ ^ 2 = μ ^ 2 := by rcases hμ with h | h <;> rw [h]; ring
      rw [this, hk]
      have h1 : ((k.natAbs : ℕ) : AlgebraicClosure K) = ((|k| : ℤ) : AlgebraicClosure K) := by
        rw [← Int.cast_natCast, Int.natCast_natAbs]
      rw [Nat.cast_pow, h1, ← Int.cast_pow, ← Int.cast_pow, sq_abs]
  refine ⟨q, hq, by calc q ≤ N * N ^ 2 := h_le_hyp_12776
      _ = N ^ 3 := by ring, ?_⟩
  rintro ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩
  exact hq4 ⟨v, abs_sum_le_lem_246, by rw [← mulVec_mulVec, core_arithmetic_eq_lem_15176, mulVec_smul, core_arithmetic_eq_lem_15176, smul_smul]; norm_num⟩

end h_step_hyp_21430

section h_step_hyp_62896
variable {n n' : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct n'} {K : Type} [Field K] [CharZero K]

def matrixDef_510 (L' : MatrixMatrixSumStruct n') (ψ : Matrix (Fin n') (Fin n) K) (a b : IsPolynomialRingsEqPred490 n K) : K :=
  (ψ *ᵥ a) ⬝ᵥ matrix_linear_mem_lem_2370 L' K *ᵥ (ψ *ᵥ b)
def matrixDef_542 (L : MatrixMatrixSumStruct n) (e : CoreArithmeticNs1920 n K) (a b : IsPolynomialRingsEqPred490 n K) : K := (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace
def matrixMatrixDef_200 (L : MatrixMatrixSumStruct n) (L' : MatrixMatrixSumStruct n') (e : CoreArithmeticNs1920 n K) (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (a b : IsPolynomialRingsEqPred490 n K) : K :=
  (q : K) * matrixDef_510 L' ψ a b - (q' : K) * matrixDef_542 L e a b

def matrixDef_886 (L : MatrixMatrixSumStruct n) (L' : MatrixMatrixSumStruct n') (e : CoreArithmeticNs1920 n K) (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (b : IsPolynomialRingsEqPred490 n K) :
    IsPolynomialRingsEqPred490 n K →ₗ[K] K where
  toFun a := matrixMatrixDef_200 L L' e ψ q q' a b
  map_add' x y := by
    simp only [matrixMatrixDef_200, matrixDef_510, matrixDef_542, mulVec_add, add_dotProduct, PureShimura.L.matrix_linear_eq_lem_7480, add_mul, Matrix.trace_add]
    ring
  map_smul' c x := by
    simp only [matrixMatrixDef_200, matrixDef_510, matrixDef_542, mulVec_smul, smul_dotProduct, PureShimura.L.matrix_linear_eq_zero_lem_1314, smul_mul_assoc, Matrix.trace_smul,
      smul_eq_mul, RingHom.id_apply]
    ring

theorem matrix_linear_eq_of_matrix_lem_1230 (e : CoreArithmeticNs1920 n K) (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (a b : IsPolynomialRingsEqPred490 n K) :
    matrixDef_886 L L' e ψ q q' b a = matrixMatrixDef_200 L L' e ψ q q' a b := rfl

theorem matrix_linear_eq_of_matrix_lem_1328 {e : CoreArithmeticNs1920 n K} {ψ : Matrix (Fin n') (Fin n) K} (he : e * e = e)
    (h_step_hyp_57348 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hpa : ∀ a, ψ * ad L K (e *ᵥ a) = ad L' K (ψ *ᵥ a) * ψ) (q q' : ℕ) (x y b : IsPolynomialRingsEqPred490 n K) :
    matrixMatrixDef_200 L L' e ψ q q' (ad L K (e *ᵥ x) *ᵥ y) b = -matrixMatrixDef_200 L L' e ψ q q' y (ad L K (e *ᵥ x) *ᵥ b) := by
  have h1 : ∀ z, ψ *ᵥ (ad L K (e *ᵥ x) *ᵥ z) = ad L' K (ψ *ᵥ x) *ᵥ (ψ *ᵥ z) := fun z => by
    rw [mulVec_mulVec, hpa, ← mulVec_mulVec]
  have hex : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
  have hX := h_step_hyp_57348 _ hex
  have h2 : ∀ z, e *ᵥ (ad L K (e *ᵥ x) *ᵥ z) = ad L K (e *ᵥ x) *ᵥ (e *ᵥ z) := fun z => (matrix_linear_eq_zero_lem_1622 hX z).symm
  have core_arithmetic_le_lem_4728 : matrixDef_510 L' ψ (ad L K (e *ᵥ x) *ᵥ y) b = -matrixDef_510 L' ψ y (ad L K (e *ᵥ x) *ᵥ b) := by
    simp only [matrixDef_510]
    rw [h1, h1, PureShimura.L.matrix_eq_lem_1636]
  have core_arithmetic_le_lem_2850 : matrixDef_542 L e (ad L K (e *ᵥ x) *ᵥ y) b = -matrixDef_542 L e y (ad L K (e *ᵥ x) *ᵥ b) := by
    simp only [matrixDef_542]
    rw [h2, h2, PureShimura.L.matrix_linear_eq_lem_4996, PureShimura.L.matrix_linear_eq_lem_4996]
    set X := ad L K (e *ᵥ x)
    set Y := ad L K (e *ᵥ y)
    set Z := ad L K (e *ᵥ b)
    have key : (Y * (Z * (X * e))).trace = (X * (Y * (Z * e))).trace := by
      rw [hX, ← mul_assoc Z e X, ← mul_assoc Y (Z * e) X, Matrix.trace_mul_comm]
    simp only [sub_mul, mul_sub, Matrix.trace_sub, mul_assoc]
    rw [key]; ring
  simp only [matrixMatrixDef_200]
  rw [core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850]; ring

theorem matrix_linear_eq_of_matrix_lem_792 {e : CoreArithmeticNs1920 n K} (ψ : Matrix (Fin n') (Fin n) K) (he : e * e = e)
    (h_step_hyp_57348 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) (q q' : ℕ) (a b : IsPolynomialRingsEqPred490 n K) :
    matrixMatrixDef_200 L L' e ψ q q' a b = matrixMatrixDef_200 L L' e ψ q q' b a := by
  have hA := h_step_hyp_57348 _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])
  have s2 : matrixDef_542 L e a b = matrixDef_542 L e b a := by
    simp only [matrixDef_542]
    rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc, ← hA, ← mul_assoc]
  have s1 : matrixDef_510 L' ψ a b = matrixDef_510 L' ψ b a := PureShimura.L.matrix_linear_eq_lem_2948 _ _
  simp only [matrixMatrixDef_200]; rw [s1, s2]

theorem matrix_linear_eq_of_matrix_lem_584 {e : CoreArithmeticNs1920 n K} {ψ : Matrix (Fin n') (Fin n) K} (he : e * e = e) (hpe : ψ * e = ψ) (q q' : ℕ)
    (a b : IsPolynomialRingsEqPred490 n K) : matrixMatrixDef_200 L L' e ψ q q' (e *ᵥ a) b = matrixMatrixDef_200 L L' e ψ q q' a b := by
  have h1 : ψ *ᵥ (e *ᵥ a) = ψ *ᵥ a := by rw [mulVec_mulVec, hpe]
  have h2 : e *ᵥ (e *ᵥ a) = e *ᵥ a := by rw [mulVec_mulVec, he]
  simp only [matrixMatrixDef_200, matrixDef_510, matrixDef_542]
  rw [h1, h2]

theorem matrix_linear_eq_zero_of_matrix_lem_32 {e : CoreArithmeticNs1920 n K} (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (a : IsPolynomialRingsEqPred490 n K) :
    matrixMatrixDef_200 L L' e ψ q q' a 0 = 0 := by
  simp [matrixMatrixDef_200, matrixDef_510, matrixDef_542, PureShimura.L.sum_eq_zero_lem_176]

theorem matrix_linear_eq_lem_10802 {N : ℕ} (S : CoreArithmeticNs1920 N K) (x w : IsPolynomialRingsEqPred490 N K) (a : K) (h1 : S *ᵥ x = a • w) (h2 : S *ᵥ w = a • w) :
    (S * S * S - (5 : K) • (S * S) + (4 : K) • S) *ᵥ x = (a * (a * a) - 5 * (a * a) + 4 * a) • w := by
  have e1 : S *ᵥ (S *ᵥ x) = (a * a) • w := by rw [h1, mulVec_smul, h2, smul_smul]
  have e2 : S *ᵥ (S *ᵥ (S *ᵥ x)) = (a * (a * a)) • w := by rw [e1, mulVec_smul, h2, smul_smul, mul_assoc]
  simp only [add_mulVec, sub_mulVec, matrix_linear_eq_lem_508, ← mulVec_mulVec]
  rw [e2, e1, h1]
  simp only [smul_smul, add_smul, sub_smul]

theorem matrix_linear_le_lem_2038 {N : ℕ} (S : CoreArithmeticNs1920 N K) (hP : S * S * S - (5 : K) • (S * S) + (4 : K) • S = 0) :
    ∀ (ρ : AlgebraicClosure K) (v : IsPolynomialRingsEqPred490 N (AlgebraicClosure K)), v ≠ 0 →
      S.map (algebraMap K (AlgebraicClosure K)) *ᵥ v = ρ • v → ∃ t : ℕ, t ≤ 4 ∧ ρ = t := by
  intro ρ v abs_sum_le_lem_246 core_arithmetic_eq_lem_15176
  set f := algebraMap K (AlgebraicClosure K)
  set S' := S.map f
  have hP' : S' * S' * S' - (5 : AlgebraicClosure K) • (S' * S') + (4 : AlgebraicClosure K) • S' = 0 := by
    ext i j
    have := congrArg (fun M => f (M i j)) hP
    simpa [S', Matrix.mul_apply, map_sum, Finset.sum_mul, Finset.mul_sum, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, map_ofNat] using this
  have := matrix_linear_eq_lem_10802 S' v v ρ core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_15176
  rw [hP', zero_mulVec] at this
  have hr := (smul_eq_zero.1 this.symm).resolve_right abs_sum_le_lem_246
  have h3 : ρ * ((ρ - 1) * (ρ - 4)) = 0 := by linear_combination hr
  rcases mul_eq_zero.1 h3 with h | h
  · exact ⟨0, by norm_num, by simp [h]⟩
  rcases mul_eq_zero.1 h with h | h
  · exact ⟨1, by norm_num, by simp [sub_eq_zero.1 h]⟩
  · exact ⟨4, le_refl _, by simp [sub_eq_zero.1 h]⟩

end h_step_hyp_62896

section h_step_hyp_47770
variable {n n' : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct n'} {K : Type} [Field K] [CharZero K] {T : Submodule K (IsPolynomialRingsEqPred490 n K)}
  (R : MatrixLinearNs932 L T)

theorem matrix_linear_le_lem_676 {e : CoreArithmeticNs1920 n K} (he : e * e = e) (h_step_hyp_57348 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (polynomial_rings_eq_lem_5442 : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.matrix_linear_eq_lem_8260 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) (j : Fin R.m) : -2 ≤ R.A i j ∧ R.A i j ≤ 2 := by
  by_cases h1 : j = i
  · subst h1; rw [matrix_linear_eq_zero_lem_606]; norm_num
  by_cases h2 : j = R.matrix_linear_eq_lem_8260 i
  · subst h2; rw [matrix_linear_eq_lem_12064]; norm_num
  have := abs_le_lem_2416 R he h_step_hyp_57348 hT polynomial_rings_eq_lem_5442 hi j h1 h2
  rw [abs_le] at this
  constructor <;> omega

theorem matrix_linear_exists_lem_1210 {e : CoreArithmeticNs1920 n K} (he : e * e = e) (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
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
    refine Submodule.add_mem _ (matrix_linear_mem_lem_950 R hT (R.dec y).1) (Submodule.sum_mem _ fun j _ => ?_)
    obtain ⟨c, hc⟩ := matrix_linear_eq_lem_3856 R j y
    rw [hc, mulVec_smul, (matrix_linear_eq_zero_lem_432 R he hT j).resolve_left (h j), smul_zero]
    exact Submodule.zero_mem _
  refine matrix_eq_lem_2236 fun y => ?_
  rw [← mulVec_mulVec, zero_mulVec]
  exact (R.norm_le_of_matrix_abs_lem_2 _ (hy a)).1 _ (hy y)

theorem matrix_linear_prop_lem_766 {e : CoreArithmeticNs1920 n K} (he : e * e = e) (h_step_hyp_57348 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (polynomial_rings_eq_lem_5442 : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.matrix_linear_eq_lem_8260 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    let S := ad L K (R.c i) * ad L K (R.c i) * e
    S * S * S - (5 : K) • (S * S) + (4 : K) • S = 0 := by
  intro S
  have hS : ∀ x, S *ᵥ x = ad L K (R.c i) *ᵥ (ad L K (R.c i) *ᵥ (e *ᵥ x)) := fun x => by
    simp only [S, ← mulVec_mulVec]
  have h_sum_hyp_216 : ∀ x, S *ᵥ (e *ᵥ x) = S *ᵥ x := fun x => by
    rw [hS, hS]
    have h2 : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
    rw [h2]
  refine matrix_eq_lem_2236 fun y => ?_
  rw [zero_mulVec]
  have hy : y = (y - ∑ j, R.π j *ᵥ y) + ∑ j, R.π j *ᵥ y := by abel
  rw [hy, mulVec_add, mulVec_sum]
  have ht : S *ᵥ (y - ∑ j, R.π j *ᵥ y) = (0 : K) • (y - ∑ j, R.π j *ᵥ y) := by
    rw [hS, (R.norm_le_of_matrix_abs_lem_2 _ (matrix_linear_mem_lem_2666 R i)).1 _ (matrix_linear_mem_lem_950 R hT (R.dec y).1), mulVec_zero, zero_smul]
  rw [matrix_linear_eq_lem_10802 S _ _ 0 ht ht]
  simp only [mul_zero, sub_zero, add_zero, zero_smul, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨c, hc⟩ := matrix_linear_eq_lem_3856 R j y
  rw [hc, mulVec_smul]
  have h_eq_hyp_7932 : ad L K (R.c i) *ᵥ (ad L K (R.c i) *ᵥ R.z j) = ((R.A i j : K) * R.A i j) • R.z j := by
    rw [((R.norm_le_of_matrix_abs_lem_2 _ (matrix_linear_mem_lem_2666 R i)).2 j).1, mulVec_smul, ((R.norm_le_of_matrix_abs_lem_2 _ (matrix_linear_mem_lem_2666 R i)).2 j).1, smul_smul, matrix_linear_ne_zero_lem_64]
  have h1 : S *ᵥ R.z j = ((R.A i j : K) * R.A i j) • (e *ᵥ R.z j) := by
    rw [hS]
    rcases matrix_linear_eq_zero_lem_432 R he hT j with hj | hj
    · rw [hj, h_eq_hyp_7932]
    · rw [hj, mulVec_zero, mulVec_zero, smul_zero]
  have h2 : S *ᵥ (e *ᵥ R.z j) = ((R.A i j : K) * R.A i j) • (e *ᵥ R.z j) := by rw [h_sum_hyp_216, h1]
  rw [matrix_linear_eq_lem_10802 S _ _ _ h1 h2]
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_le_lem_676 R he h_step_hyp_57348 hT polynomial_rings_eq_lem_5442 hi j
  have hA : (R.A i j * R.A i j) * ((R.A i j * R.A i j) * (R.A i j * R.A i j)) - 5 * ((R.A i j * R.A i j) * (R.A i j * R.A i j)) +
      4 * (R.A i j * R.A i j) = 0 := by
    interval_cases (R.A i j) <;> norm_num
  have hA' : ((R.A i j : K) * R.A i j) * (((R.A i j : K) * R.A i j) * ((R.A i j : K) * R.A i j)) -
      5 * (((R.A i j : K) * R.A i j) * ((R.A i j : K) * R.A i j)) + 4 * ((R.A i j : K) * R.A i j) = 0 := by
    exact_mod_cast congrArg (Int.cast : ℤ → K) hA
  rw [hA', zero_smul, smul_zero]

theorem matrix_linear_le_of_matrix_lem_92 {e : CoreArithmeticNs1920 n K} {e' : CoreArithmeticNs1920 n' K} {ψ : Matrix (Fin n') (Fin n) K} (hp : PolynomialRingsNs8 L L' e e' ψ) (polynomial_rings_eq_lem_5442 : R.PolynomialRingsNs1906 e) :
    ∃ q q' : ℕ, 0 < q ∧ q ≤ 4 * n ∧ 0 < q' ∧ q' ≤ n' ^ 3 ∧ ∀ a b, (q : K) * (ψ *ᵥ a) ⬝ᵥ matrix_linear_mem_lem_2370 L' K *ᵥ ψ *ᵥ b =
      q' * (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace := by
  have hinj := matrix_linear_eq_zero_of_matrix_lem_20 hp
  obtain ⟨⟨he, -, h_step_hyp_57348, hnab, h_step_hyp_52034⟩, -, hpe, -, hpa⟩ := hp
  obtain ⟨hT, h_eq_hyp_3444, -⟩ := polynomial_rings_eq_lem_5442
  obtain ⟨i, hi⟩ := matrix_linear_exists_lem_1210 R he hT hnab
  have hng := matrix_linear_eq_lem_5934 R he h_step_hyp_57348 hT hi
  have artin_galois_eq_lem_7246 := matrix_linear_eq_lem_13142 R he h_step_hyp_57348 hT hi
  have hψ : ∀ a, e *ᵥ a = a → ∀ y, ψ *ᵥ (ad L K a *ᵥ y) = ad L' K (ψ *ᵥ a) *ᵥ (ψ *ᵥ y) := by
    intro a ha y
    have := hpa a
    rw [ha] at this
    rw [mulVec_mulVec, this, ← mulVec_mulVec]
  have norm_le_lem_26 : ad L K (R.c i) *ᵥ R.z i = (2 : K) • R.z i := by rw [((R.norm_le_of_matrix_abs_lem_2 _ (matrix_linear_mem_lem_2666 R i)).2 i).1, matrix_linear_exists_lem_694]
  obtain ⟨q, hq, hqb, hq4⟩ := matrix_linear_exists_lem_440 (ad L K (R.c i) * ad L K (R.c i) * e) 4
    (matrix_linear_le_lem_2038 _ (matrix_linear_prop_lem_766 R he h_step_hyp_57348 hT h_eq_hyp_3444 hi))
  have h_log_height_le_hyp_10 : 4 ≤ q := hq4 ⟨R.z i, matrix_linear_ne_zero_lem_416 R i, by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hi, norm_le_lem_26, mulVec_smul, norm_le_lem_26, smul_smul]; norm_num⟩
  have hpc : ψ *ᵥ R.c i = ad L' K (ψ *ᵥ R.z i) *ᵥ (ψ *ᵥ R.z (R.matrix_linear_eq_lem_8260 i)) := hψ _ hi _
  have u1 : ad L' K (ψ *ᵥ R.z i) * ad L' K (ψ *ᵥ R.z (R.matrix_linear_eq_lem_8260 i)) - ad L' K (ψ *ᵥ R.z (R.matrix_linear_eq_lem_8260 i)) * ad L' K (ψ *ᵥ R.z i) =
      ad L' K (ψ *ᵥ R.c i) := by rw [hpc, PureShimura.L.matrix_linear_eq_lem_4996]
  have core_arithmetic_eq_lem_20322 : ad L' K (ψ *ᵥ R.c i) * ad L' K (ψ *ᵥ R.z i) - ad L' K (ψ *ᵥ R.z i) * ad L' K (ψ *ᵥ R.c i) =
      (2 : K) • ad L' K (ψ *ᵥ R.z i) := by
    rw [← PureShimura.L.matrix_linear_eq_lem_4996, ← hψ _ artin_galois_eq_lem_7246, norm_le_lem_26, mulVec_smul, PureShimura.L.matrix_linear_eq_zero_lem_1314]
  have wittMvpolyPolyDef_84 : ad L' K (ψ *ᵥ R.c i) * ad L' K (ψ *ᵥ R.z (R.matrix_linear_eq_lem_8260 i)) - ad L' K (ψ *ᵥ R.z (R.matrix_linear_eq_lem_8260 i)) * ad L' K (ψ *ᵥ R.c i) =
      (-2 : K) • ad L' K (ψ *ᵥ R.z (R.matrix_linear_eq_lem_8260 i)) := by
    rw [← PureShimura.L.matrix_linear_eq_lem_4996, ← hψ _ artin_galois_eq_lem_7246, ((R.norm_le_of_matrix_abs_lem_2 _ (matrix_linear_mem_lem_2666 R i)).2 (R.matrix_linear_eq_lem_8260 i)).1, ((R.norm_le_of_matrix_abs_lem_2 _ (matrix_linear_mem_lem_2666 R i)).2 i).2, matrix_linear_exists_lem_694,
      mulVec_smul, PureShimura.L.matrix_linear_eq_zero_lem_1314]
  obtain ⟨q', hq', h_step_hyp_59358, h_step_hyp_238⟩ := matrix_linear_exists_lem_140 u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84
  have h_le_hyp_742 : 4 ≤ q' := h_step_hyp_238 ⟨ψ *ᵥ R.z i, fun h => matrix_linear_ne_zero_lem_416 R i (hinj _ hi h), by
    rw [← hψ _ artin_galois_eq_lem_7246, norm_le_lem_26, mulVec_smul]⟩
  refine ⟨q, q', by omega, by omega, by omega, h_step_hyp_59358, ?_⟩
  have hcc : matrixMatrixDef_200 L L' e ψ q q' (R.c i) (R.c i) = 0 := by
    simp only [matrixMatrixDef_200, matrixDef_510, matrixDef_542]
    rw [PureShimura.L.matrix_linear_eq_lem_12614, hq', artin_galois_eq_lem_7246, hq]; ring
  have has_deriv_eq_lem_26 := matrix_linear_eq_of_matrix_lem_1328 (L' := L') he h_step_hyp_57348 hpa q q'
  have h_eq_hyp_4132 := matrix_linear_eq_of_matrix_lem_792 (L' := L') ψ he h_step_hyp_57348 q q'
  have deriv_sum_eq_of_mvpoly_poly_lem_92 : ∀ (c : K) a b, matrixMatrixDef_200 L L' e ψ q q' (c • a) b = c * matrixMatrixDef_200 L L' e ψ q q' a b := fun c a b => by
    rw [← matrix_linear_eq_of_matrix_lem_1230, map_smul, matrix_linear_eq_of_matrix_lem_1230, smul_eq_mul]
  have h_step_hyp_33972 : ∀ (c : K) a b, matrixMatrixDef_200 L L' e ψ q q' a (c • b) = c * matrixMatrixDef_200 L L' e ψ q q' a b := fun c a b => by
    rw [h_eq_hyp_4132, deriv_sum_eq_of_mvpoly_poly_lem_92, h_eq_hyp_4132]
  have mvpoly_poly_tot_deg_le_lem_236 : ∀ b, matrixMatrixDef_200 L L' e ψ q q' 0 b = 0 := fun b => by rw [← matrix_linear_eq_of_matrix_lem_1230, map_zero]
  have val_fld_5152 : ∀ a b, matrixMatrixDef_200 L L' e ψ q q' a (e *ᵥ b) = matrixMatrixDef_200 L L' e ψ q q' a b := fun a b => by
    rw [h_eq_hyp_4132, matrix_linear_eq_of_matrix_lem_584 he hpe, h_eq_hyp_4132]
  have hzs : ∀ s ∈ T, matrixMatrixDef_200 L L' e ψ q q' (R.z i) s = 0 := by
    intro s hs
    have h := has_deriv_eq_lem_26 (R.c i) (R.z i) s
    rw [artin_galois_eq_lem_7246, norm_le_lem_26, (R.norm_le_of_matrix_abs_lem_2 _ (matrix_linear_mem_lem_2666 R i)).1 s hs, matrix_linear_eq_zero_of_matrix_lem_32, neg_zero, deriv_sum_eq_of_mvpoly_poly_lem_92] at h
    exact (mul_eq_zero.1 h).resolve_left two_ne_zero
  have h_mem_hyp_3560 : matrixMatrixDef_200 L L' e ψ q q' (R.z i) (R.z (R.matrix_linear_eq_lem_8260 i)) = 0 := by
    have h := has_deriv_eq_lem_26 (R.z i) (R.z (R.matrix_linear_eq_lem_8260 i)) (R.c i)
    have e0 : ad L K (R.z i) *ᵥ R.z (R.matrix_linear_eq_lem_8260 i) = R.c i := rfl
    have e1 : ad L K (R.z i) *ᵥ R.c i = (-2 : K) • R.z i := by
      rw [PureShimura.L.matrix_eq_lem_1910, norm_le_lem_26, neg_smul]
    rw [hi, e0, hcc, e1, h_eq_hyp_4132, deriv_sum_eq_of_mvpoly_poly_lem_92] at h
    have h2 : (2 : K) * matrixMatrixDef_200 L L' e ψ q q' (R.z i) (R.z (R.matrix_linear_eq_lem_8260 i)) = 0 := by linear_combination -h
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have h_step_hyp_364 : ∀ j, e *ᵥ R.z j = R.z j → j ≠ R.matrix_linear_eq_lem_8260 i → matrixMatrixDef_200 L L' e ψ q q' (R.z i) (R.z j) = 0 := by
    intro j hj hj2
    have : ∃ s ∈ T, R.α i s + R.α j s ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hj2 (R.inj j (R.matrix_linear_eq_lem_8260 i) fun s hs => by rw [((R.norm_le_of_matrix_abs_lem_2 s hs).2 i).2]; linear_combination hc s hs)
    obtain ⟨s, hs, coeff_ne_zero_of_val_lem⟩ := this
    have hs' := matrix_linear_mem_lem_950 R hT hs
    have h := has_deriv_eq_lem_26 s (R.z i) (R.z j)
    rw [((R.norm_le_of_matrix_abs_lem_2 _ hs').2 i).1, ((R.norm_le_of_matrix_abs_lem_2 _ hs').2 j).1, matrix_linear_eq_lem_7402 R h_step_hyp_57348 hT hi hs, matrix_linear_eq_lem_7402 R h_step_hyp_57348 hT hj hs, deriv_sum_eq_of_mvpoly_poly_lem_92, h_step_hyp_33972] at h
    have h2 : (R.α i s + R.α j s) * matrixMatrixDef_200 L L' e ψ q q' (R.z i) (R.z j) = 0 := by linear_combination h
    exact (mul_eq_zero.1 h2).resolve_left coeff_ne_zero_of_val_lem
  have h_step_hyp_61968 : ∀ b, matrixMatrixDef_200 L L' e ψ q q' (R.z i) b = 0 := by
    intro b
    rw [← val_fld_5152, h_eq_hyp_4132]
    have hd : e *ᵥ b = e *ᵥ (b - ∑ j, R.π j *ᵥ b) + ∑ j, e *ᵥ (R.π j *ᵥ b) := by
      rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
    rw [hd, ← matrix_linear_eq_of_matrix_lem_1230, map_add, map_sum, matrix_linear_eq_of_matrix_lem_1230, h_eq_hyp_4132, hzs _ (matrix_linear_mem_lem_950 R hT (R.dec b).1), zero_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [matrix_linear_eq_of_matrix_lem_1230]
    obtain ⟨c, hc⟩ := matrix_linear_eq_lem_3856 R j b
    rw [hc, mulVec_smul, deriv_sum_eq_of_mvpoly_poly_lem_92]
    rcases matrix_linear_eq_zero_lem_432 R he hT j with hj | hj
    · rw [hj, h_eq_hyp_4132]
      by_cases hj2 : j = R.matrix_linear_eq_lem_8260 i
      · subst hj2; rw [h_mem_hyp_3560, mul_zero]
      · rw [h_step_hyp_364 j hj hj2, mul_zero]
    · rw [hj, mvpoly_poly_tot_deg_le_lem_236, mul_zero]
  let V : Submodule K (IsPolynomialRingsEqPred490 n K) := LinearMap.range e.mulVecLin ⊓ ⨅ b, LinearMap.ker (matrixDef_886 L L' e ψ q q' b)
  have h_step_hyp_61642 : ∀ y, y ∈ V ↔ e *ᵥ y = y ∧ ∀ b, matrixMatrixDef_200 L L' e ψ q q' y b = 0 := by
    intro y
    simp only [V, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.mem_range,
      Matrix.mulVecLin_apply, matrix_linear_eq_of_matrix_lem_1230]
    constructor
    · rintro ⟨⟨y', hy'⟩, h⟩
      exact ⟨by rw [← hy', mulVec_mulVec, he], h⟩
    · rintro ⟨h1, h⟩
      exact ⟨⟨y, h1⟩, h⟩
  have h_step_hyp_33630 : V ≤ LinearMap.range e.mulVecLin := inf_le_left
  have h_mem_hyp_2980 : ∀ a, ∀ y ∈ V, ad L K (e *ᵥ a) *ᵥ y ∈ V := by
    intro a y hy
    obtain ⟨h_step_hyp_43492, hD⟩ := (h_step_hyp_61642 y).1 hy
    have h_dvd_hyp_70 : e *ᵥ (e *ᵥ a) = e *ᵥ a := by rw [mulVec_mulVec, he]
    refine (h_step_hyp_61642 _).2 ⟨by rw [← matrix_linear_eq_zero_lem_1622 (h_step_hyp_57348 _ h_dvd_hyp_70) y, h_step_hyp_43492], fun b => ?_⟩
    rw [has_deriv_eq_lem_26, hD, neg_zero]
  have h_mem_hyp_3740 : R.z i ∈ V := (h_step_hyp_61642 _).2 ⟨hi, h_step_hyp_61968⟩
  rcases h_step_hyp_52034 V h_step_hyp_33630 h_mem_hyp_2980 with h0 | h1
  · exfalso
    rw [h0] at h_mem_hyp_3740
    exact matrix_linear_ne_zero_lem_416 R i ((Submodule.mem_bot K).1 h_mem_hyp_3740)
  · intro a b
    have : e *ᵥ a ∈ V := by rw [h1]; exact ⟨a, rfl⟩
    have h2 := ((h_step_hyp_61642 _).1 this).2 b
    rw [matrix_linear_eq_of_matrix_lem_584 he hpe] at h2
    exact sub_eq_zero.1 h2

theorem matrix_linear_eq_lem_6190 : IsContExistsPred12 := by
  intro n n' L L' K _ _ T R e e' ψ _ _ hp polynomial_rings_eq_lem_5442
  have hp' := hp
  have hsl' := polynomial_rings_eq_lem_5442
  obtain ⟨hT, h_eq_hyp_3444, -⟩ := hsl'
  obtain ⟨⟨he, -, h_step_hyp_57348, -, -⟩, -, -, -, -⟩ := hp'
  exact ⟨matrix_linear_eq_zero_of_matrix_lem_20 hp, matrix_linear_le_of_matrix_lem_92 R hp polynomial_rings_eq_lem_5442, fun s hs => matrix_linear_mem_lem_950 R hT hs, fun i => ⟨matrix_linear_eq_zero_lem_432 R he hT i,
    matrix_linear_eq_zero_lem_18 R he h_step_hyp_57348 hT h_eq_hyp_3444 i, fun hi => ⟨matrix_linear_eq_lem_5934 R he h_step_hyp_57348 hT hi, matrix_linear_prop_lem_1426 R he h_step_hyp_57348 hT h_eq_hyp_3444 hi,
      fun j h1 h2 => abs_le_lem_2416 R he h_step_hyp_57348 hT h_eq_hyp_3444 hi j h1 h2⟩⟩⟩

end h_step_hyp_47770

end PureShimura.CoreArithmeticNs2568
