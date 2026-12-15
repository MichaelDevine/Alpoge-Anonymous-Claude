import Proofs.CoreArithmetic.CoreArithmeticNs2478MatrixLinearNe

noncomputable section
namespace Arithmetic2.EffectiveForm.CoreArithmeticNs2478
open CoreArithmeticNs3662 ArtinGaloisNs1674
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (L : LinearRecurrenceNs64)
include L

theorem sum_le_of_supp_lem_4 (X : Frame k K) (s : Finset (Place k K)) (hs1 : X.K.support ⊆ s)
    (det_eq_lem_132 : ∀ P : Place k K, P.nat_deg_exists_lem X.x ≠ 0 → P ∈ s) :
    ∑ P ∈ s, max 0 (X.K P) ≤ 2 * (genus k K : ℤ) - 2 + 2 * mvpolyPolyDef_1002 k X.x := by
  have IsPolyCoeffNatDegLePred6 : X.K.deg_ne_lem = 2 * (genus k K : ℤ) - 2 := L.val_fld_2456 k K X
  rw [convex_measure_eq_lem_3452 X.K s hs1] at IsPolyCoeffNatDegLePred6
  have h1 : ∑ P ∈ s, max 0 (X.K P) = ∑ P ∈ s, X.K P + ∑ P ∈ s, max 0 (-X.K P) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P _ => by simp only [max_def]; split_ifs <;> omega
  have h2 : ∑ P ∈ s, max 0 (-X.K P) ≤ 2 * mvpolyPolyDef_1002 k X.x := by
    rw [sum_mem_lem_1102 L (polynomial_rings_ne_zero_lem_8 X) s det_eq_lem_132, Finset.mul_sum]
    exact Finset.sum_le_sum fun P _ => (core_arithmetic_le_lem_5372 L X P).1
  linarith

theorem ncard_abs_ne_zero_lem_2 (X : Frame k K) :
    {P | X.K P ≠ 0}.ncard ≤ 2 * genus k K + 4 * mvpolyPolyDef_1002 k X.x := by
  let s := X.K.support ∪ (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k X.x).support
  have hs1 : X.K.support ⊆ s := Finset.subset_union_left
  have det_eq_lem_132 : ∀ P : Place k K, P.nat_deg_exists_lem X.x ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (log_prime_iff_lem L (polynomial_rings_ne_zero_lem_8 X) h)
  have e1 : {P | X.K P ≠ 0} = ↑X.K.support := by ext P; simp
  rw [e1, Set.ncard_coe_finset]
  have hc : (X.K.support.card : ℤ) ≤ ∑ P ∈ s, (max 0 (X.K P) + max 0 (-P.nat_deg_exists_lem X.x)) := by
    calc (X.K.support.card : ℤ) = ∑ P ∈ X.K.support, (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ X.K.support, (max 0 (X.K P) + max 0 (-P.nat_deg_exists_lem X.x)) :=
          Finset.sum_le_sum fun P hP => by
            have hK : X.K P ≠ 0 := Finsupp.mem_support_iff.mp hP
            have h2 := (core_arithmetic_le_lem_5372 L X P).2
            by_cases h : X.K P < 0
            · have := h2 h; simp only [max_def]; split_ifs <;> omega
            · simp only [max_def]; split_ifs <;> omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs1 fun P _ _ => by
          simp only [max_def]; split_ifs <;> omega
  rw [Finset.sum_add_distrib, ← sum_mem_lem_1102 L (polynomial_rings_ne_zero_lem_8 X) s det_eq_lem_132] at hc
  have := sum_le_of_supp_lem_4 L X s hs1 det_eq_lem_132
  have hp : (0 : ℤ) ≤ mvpolyPolyDef_1002 k X.x := by positivity
  zify; linarith

theorem core_arithmetic_le_lem_6398 (X : Frame k K) (w : ℕ) :
    ∀ φ ∈ X.R w 0, mvpolyPolyDef_1002 k φ ≤ w * (2 * genus k K + 2 * mvpolyPolyDef_1002 k X.x) := by
  intro φ hφ
  by_cases h0 : φ = 0
  · rw [h0, core_arithmetic_ne_zero_lem_50]; exact Nat.zero_le _
  have hφ' : φ ∈ matrixDef_200 k ((w : ℤ) • X.K + 0) := hφ
  have hm : ∀ P : Place k K, P.suppSumProdDef (-((w : ℤ) * X.K P)) φ := by
    intro P
    have := (L.val_fld_2362 k K _ φ).mp hφ' P
    simpa using this
  let s := X.K.support ∪ (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k X.x).support ∪ (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k φ).support
  have hs1 : X.K.support ⊆ s := fun P h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have det_eq_lem_132 : ∀ P : Place k K, P.nat_deg_exists_lem X.x ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (log_prime_iff_lem L (polynomial_rings_ne_zero_lem_8 X) h))
  have h_le_hyp_13608 : ∀ P : Place k K, P.nat_deg_exists_lem φ ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (log_prime_iff_lem L h0 h)
  have hw : (0 : ℤ) ≤ w := by positivity
  have hK := sum_le_of_supp_lem_4 L X s hs1 det_eq_lem_132
  zify
  rw [sum_mem_lem_1102 L h0 s h_le_hyp_13608]
  calc ∑ P ∈ s, max 0 (-P.nat_deg_exists_lem φ) ≤ ∑ P ∈ s, (w : ℤ) * max 0 (X.K P) :=
        Finset.sum_le_sum fun P _ => by
          rcases hm P with h | h
          · exact absurd h h0
          rcases le_total 0 (X.K P) with hk | hk
          · rw [max_eq_right hk]; exact max_le (mul_nonneg hw hk) (by linarith)
          · rw [max_eq_left hk, mul_zero]
            exact max_le le_rfl (by nlinarith [mul_nonneg hw (neg_nonneg.mpr hk)])
    _ = (w : ℤ) * ∑ P ∈ s, max 0 (X.K P) := by rw [Finset.mul_sum]
    _ ≤ (w : ℤ) * (2 * (genus k K : ℤ) + 2 * mvpolyPolyDef_1002 k X.x) :=
        mul_le_mul_of_nonneg_left (by linarith) hw

theorem core_arithmetic_le_lem_1338 (X : Frame k K) (f : K) :
    mvpolyPolyDef_1002 k (X.D f) ≤ 2 * mvpolyPolyDef_1002 k f + 2 * genus k K + 2 * mvpolyPolyDef_1002 k X.x := by
  by_cases hf : f = 0
  · rw [hf, map_zero, core_arithmetic_ne_zero_lem_50]; exact Nat.zero_le _
  by_cases hD : X.D f = 0
  · rw [hD, core_arithmetic_ne_zero_lem_50]; exact Nat.zero_le _
  let s := X.K.support ∪ (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k X.x).support ∪ (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k f).support ∪
    (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k (X.D f)).support
  have hs1 : X.K.support ⊆ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have det_eq_lem_132 : ∀ P : Place k K, P.nat_deg_exists_lem X.x ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (log_prime_iff_lem L (polynomial_rings_ne_zero_lem_8 X) h)))
  have h_le_hyp_13608 : ∀ P : Place k K, P.nat_deg_exists_lem f ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (log_prime_iff_lem L hf h))
  have h_le_hyp_1842 : ∀ P : Place k K, P.nat_deg_exists_lem (X.D f) ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (log_prime_iff_lem L hD h)
  zify
  rw [sum_mem_lem_1102 L hD s h_le_hyp_1842]
  have h1 : ∑ P ∈ s, max 0 (-P.nat_deg_exists_lem (X.D f)) ≤
      ∑ P ∈ s, (max 0 (X.K P) + 2 * max 0 (-P.nat_deg_exists_lem f)) :=
    Finset.sum_le_sum fun P _ => norm_exists_lem_128 L X P hf hD
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_mem_lem_1102 L hf s h_le_hyp_13608] at h1
  have := sum_le_of_supp_lem_4 L X s hs1 det_eq_lem_132
  linarith

end Arithmetic2.EffectiveForm.CoreArithmeticNs2478
