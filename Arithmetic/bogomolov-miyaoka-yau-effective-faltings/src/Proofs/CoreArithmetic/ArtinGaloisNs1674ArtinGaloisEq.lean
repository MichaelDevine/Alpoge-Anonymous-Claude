import Proofs.MatrixLinear.EffectiveFormCoreArithmeticNs3454

noncomputable section
namespace Arithmetic2.EffectiveForm.ArtinGaloisNs1674
open CoreArithmeticNs3662
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem artin_galois_eq_zero_lem_4 (P : Place k K) : P.nat_deg_exists_lem (0 : K) = 0 := by
  have h0 : (0 : K) ∈ P.R := P.R.zero_mem
  have hS : ¬ BddAbove {n : ℕ | ∃ h : (0 : K) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} := by
    rintro ⟨b, hb⟩
    have hm : b + 1 ∈ {n : ℕ | ∃ h : (0 : K) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} := ⟨h0, Ideal.zero_mem _⟩
    have := hb hm
    omega
  unfold Place.nat_deg_exists_lem Place.IsIdealAbsExistsPred6
  rw [if_pos h0, Nat.sSup_of_not_bddAbove hS]
  simp

theorem supp_eq_zero_lem_4 : CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k (0 : K) = 0 := by
  have h : (Function.support fun P : Place k K => P.nat_deg_exists_lem (0 : K)) = ∅ := by
    ext P; simp [artin_galois_eq_zero_lem_4]
  unfold CoreArithmeticNs3662.core_arithmetic_eq_lem_300 SchemesCurvesNs8.wittCoeffWittDef
  rw [dif_pos (by rw [h]; exact Set.finite_empty)]
  ext P
  simp [artin_galois_eq_zero_lem_4]

theorem tensor_liouville_eq_lem_956 (D : SchemesCurvesNs8 k K) (s : Finset (Place k K)) (hs : D.support ⊆ s) :
    D.artinGaloisDef_748 = ∑ P ∈ s, max 0 (-D P) :=
  Finsupp.sum_of_support_subset D hs (fun _ n => max 0 (-n)) (fun _ _ => by simp)

theorem convex_measure_eq_lem_3452 (D : SchemesCurvesNs8 k K) (s : Finset (Place k K)) (hs : D.support ⊆ s) :
    D.deg_ne_lem = ∑ P ∈ s, D P :=
  Finsupp.sum_of_support_subset D hs (fun _ n => n) (fun _ _ => rfl)

theorem supp_le_lem_42 (D : SchemesCurvesNs8 k K) : 0 ≤ D.artinGaloisDef_748 := by
  rw [tensor_liouville_eq_lem_956 D D.support subset_rfl]
  exact Finset.sum_nonneg fun _ _ => le_max_left _ _

theorem core_arithmetic_eq_zero_lem_334 (f : K) : (mvpolyPolyDef_1002 k f : ℤ) = (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k f).artinGaloisDef_748 :=
  Int.toNat_of_nonneg (supp_le_lem_42 _)

theorem core_arithmetic_ne_zero_lem_50 : mvpolyPolyDef_1002 k (0 : K) = 0 := by
  unfold mvpolyPolyDef_1002
  rw [supp_eq_zero_lem_4]
  simp [SchemesCurvesNs8.artinGaloisDef_748]

variable [MatrixLinearNs232 k K] (L : LinearRecurrenceNs64)
include L

theorem supp_eq_lem {f : K} (hf : f ≠ 0) (P : Place k K) : CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k f P = P.nat_deg_exists_lem f := by
  have h : (Function.support fun P : Place k K => P.nat_deg_exists_lem f).Finite := L.val_fld_6160 k K f hf
  unfold CoreArithmeticNs3662.core_arithmetic_eq_lem_300 SchemesCurvesNs8.wittCoeffWittDef
  rw [dif_pos h]
  rfl

theorem log_prime_iff_lem {f : K} (hf : f ≠ 0) {P : Place k K} (h : P.nat_deg_exists_lem f ≠ 0) :
    P ∈ (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k f).support := by
  rw [Finsupp.mem_support_iff, supp_eq_lem L hf]; exact h

theorem sum_mem_lem_1102 {f : K} (hf : f ≠ 0) (s : Finset (Place k K))
    (hs : ∀ P : Place k K, P.nat_deg_exists_lem f ≠ 0 → P ∈ s) :
    (mvpolyPolyDef_1002 k f : ℤ) = ∑ P ∈ s, max 0 (-P.nat_deg_exists_lem f) := by
  rw [core_arithmetic_eq_zero_lem_334, tensor_liouville_eq_lem_956 _ s]
  · exact Finset.sum_congr rfl fun P _ => by rw [supp_eq_lem L hf]
  · intro P hP
    rw [Finsupp.mem_support_iff, supp_eq_lem L hf] at hP
    exact hs P hP

theorem sum_mem_lem_1028 {f : K} (hf : f ≠ 0) (s : Finset (Place k K))
    (hs : ∀ P : Place k K, P.nat_deg_exists_lem f ≠ 0 → P ∈ s) :
    ∑ P ∈ s, max 0 (P.nat_deg_exists_lem f) = ∑ P ∈ s, max 0 (-P.nat_deg_exists_lem f) := by
  have h0 : (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k f).deg_ne_lem = 0 := L.val_fld_6542 k K f hf
  rw [convex_measure_eq_lem_3452 _ s (fun P hP => hs P (by rwa [Finsupp.mem_support_iff, supp_eq_lem L hf] at hP))] at h0
  have h1 : ∑ P ∈ s, CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k f P = ∑ P ∈ s, (max 0 (P.nat_deg_exists_lem f) - max 0 (-P.nat_deg_exists_lem f)) :=
    Finset.sum_congr rfl fun P _ => by
      rw [supp_eq_lem L hf]; simp only [max_def]; split_ifs <;> omega
  rw [h1, Finset.sum_sub_distrib] at h0
  linarith

theorem artin_galois_eq_lem_9850 {f : K} (hf : f ≠ 0) (P : Place k K) : P.nat_deg_exists_lem f⁻¹ = -P.nat_deg_exists_lem f := by
  have h := L.val_eq_lem_308 k K P f f⁻¹ hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf] at h
  have h1 : P.nat_deg_exists_lem (1 : K) = 0 := by
    have := L.val_fld_270 k K P 1 one_ne_zero
    rwa [map_one] at this
  omega

end Arithmetic2.EffectiveForm.ArtinGaloisNs1674
