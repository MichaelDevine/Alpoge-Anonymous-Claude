import Proofs.CoreArithmetic.ArtinGaloisNs1674ArtinGaloisEq

noncomputable section
namespace Arithmetic2.EffectiveForm.ArtinGaloisNs1674
open CoreArithmeticNs3662
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (L : LinearRecurrenceNs64)
include L

theorem artin_galois_ne_zero_lem_704 (c : k) : mvpolyPolyDef_1002 k (algebraMap k K c) = 0 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, core_arithmetic_ne_zero_lem_50]
  · have hf : algebraMap k K c ≠ 0 := (map_ne_zero _).mpr hc
    have h := sum_mem_lem_1102 L hf ∅ (fun P hP => absurd (L.val_fld_270 k K P c hc) hP)
    rw [Finset.sum_empty] at h
    exact_mod_cast h

theorem artin_galois_eq_zero_lem_986 (f g : K) : mvpolyPolyDef_1002 k (f + g) ≤ mvpolyPolyDef_1002 k f + mvpolyPolyDef_1002 k g := by
  by_cases hf : f = 0
  · simp [hf, core_arithmetic_ne_zero_lem_50]
  by_cases hg : g = 0
  · simp [hg, core_arithmetic_ne_zero_lem_50]
  by_cases hfg : f + g = 0
  · rw [hfg, core_arithmetic_ne_zero_lem_50]; exact Nat.zero_le _
  let s := (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k f).support ∪ (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k g).support ∪
    (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k (f + g)).support
  have hs1 : ∀ P : Place k K, P.nat_deg_exists_lem f ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (log_prime_iff_lem L hf h))
  have det_eq_lem_132 : ∀ P : Place k K, P.nat_deg_exists_lem g ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (log_prime_iff_lem L hg h))
  have h_le_hyp_13608 : ∀ P : Place k K, P.nat_deg_exists_lem (f + g) ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (log_prime_iff_lem L hfg h)
  zify
  rw [sum_mem_lem_1102 L hfg s h_le_hyp_13608, sum_mem_lem_1102 L hf s hs1, sum_mem_lem_1102 L hg s det_eq_lem_132, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun P _ => ?_
  have h := L.artinGaloisDef_482 k K P (min (P.nat_deg_exists_lem f) (P.nat_deg_exists_lem g)) f g (Or.inr (min_le_left _ _))
    (Or.inr (min_le_right _ _))
  rcases h with h | h
  · exact absurd h hfg
  simp only [max_def, min_def] at h ⊢; split_ifs at h ⊢ <;> omega

theorem artin_galois_ne_zero_lem_638 (f g : K) : mvpolyPolyDef_1002 k (f * g) ≤ mvpolyPolyDef_1002 k f + mvpolyPolyDef_1002 k g := by
  by_cases hf : f = 0
  · simp [hf, core_arithmetic_ne_zero_lem_50]
  by_cases hg : g = 0
  · simp [hg, core_arithmetic_ne_zero_lem_50]
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  let s := (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k f).support ∪ (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k g).support ∪
    (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k (f * g)).support
  have hs1 : ∀ P : Place k K, P.nat_deg_exists_lem f ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (log_prime_iff_lem L hf h))
  have det_eq_lem_132 : ∀ P : Place k K, P.nat_deg_exists_lem g ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (log_prime_iff_lem L hg h))
  have h_le_hyp_13608 : ∀ P : Place k K, P.nat_deg_exists_lem (f * g) ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (log_prime_iff_lem L hfg h)
  zify
  rw [sum_mem_lem_1102 L hfg s h_le_hyp_13608, sum_mem_lem_1102 L hf s hs1, sum_mem_lem_1102 L hg s det_eq_lem_132, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun P _ => ?_
  rw [L.val_eq_lem_308 k K P f g hf hg]
  simp only [max_def]; split_ifs <;> omega

theorem artin_galois_eq_zero_lem_162 (f : K) : mvpolyPolyDef_1002 k f⁻¹ = mvpolyPolyDef_1002 k f := by
  by_cases hf : f = 0
  · rw [hf, inv_zero]
  let s := (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k f).support
  have hs : ∀ P : Place k K, P.nat_deg_exists_lem f ≠ 0 → P ∈ s := fun P h => log_prime_iff_lem L hf h
  have hs' : ∀ P : Place k K, P.nat_deg_exists_lem f⁻¹ ≠ 0 → P ∈ s := fun P h =>
    hs P (by rw [artin_galois_eq_lem_9850 L hf] at h; omega)
  zify
  rw [sum_mem_lem_1102 L (inv_ne_zero hf) s hs', sum_mem_lem_1102 L hf s hs, ← sum_mem_lem_1028 L hf s hs]
  exact Finset.sum_congr rfl fun P _ => by rw [artin_galois_eq_lem_9850 L hf, neg_neg]

theorem finrank_lt_lem_24 (f : K) (hc : ∀ c, f ≠ algebraMap k K c) :
    mvpolyPolyDef_1002 k f = Module.finrank (IntermediateField.adjoin k {f}) K ∧ 0 < mvpolyPolyDef_1002 k f := by
  obtain ⟨hfin, h⟩ := L.artinGaloisDef_748 k K f hc
  have he : mvpolyPolyDef_1002 k f = Module.finrank (IntermediateField.adjoin k {f}) K := by
    unfold mvpolyPolyDef_1002; rw [h]; simp
  refine ⟨he, ?_⟩
  rw [he]
  exact Module.finrank_pos

theorem ncard_abs_le_lem_26 (f : K) (hf : f ≠ 0) : {P : Place k K | P.suppSumProdDef 1 f}.Finite ∧
    {P : Place k K | P.suppSumProdDef 1 f}.ncard ≤ mvpolyPolyDef_1002 k f ∧ {P : Place k K | ¬P.suppSumProdDef 0 f}.Finite ∧
    {P : Place k K | ¬P.suppSumProdDef 0 f}.ncard ≤ mvpolyPolyDef_1002 k f := by
  let s := (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k f).support
  have hs : ∀ P : Place k K, P.nat_deg_exists_lem f ≠ 0 → P ∈ s := fun P h => log_prime_iff_lem L hf h
  have e1 : {P : Place k K | P.suppSumProdDef 1 f} = ↑(s.filter fun P => 1 ≤ P.nat_deg_exists_lem f) := by
    ext P
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Place.suppSumProdDef]
    constructor
    · rintro (h | h)
      · exact absurd h hf
      exact ⟨hs P (by omega), h⟩
    · rintro ⟨_, h⟩; exact Or.inr h
  have e2 : {P : Place k K | ¬P.suppSumProdDef 0 f} = ↑(s.filter fun P => P.nat_deg_exists_lem f < 0) := by
    ext P
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Place.suppSumProdDef, not_or, not_le]
    constructor
    · rintro ⟨_, h⟩; exact ⟨hs P (by omega), h⟩
    · rintro ⟨_, h⟩; exact ⟨hf, h⟩
  have c1 : (((s.filter fun P => 1 ≤ P.nat_deg_exists_lem f).card : ℕ) : ℤ) ≤ mvpolyPolyDef_1002 k f := by
    rw [sum_mem_lem_1102 L hf s hs, ← sum_mem_lem_1028 L hf s hs]
    calc (((s.filter fun P => 1 ≤ P.nat_deg_exists_lem f).card : ℕ) : ℤ)
        = ∑ P ∈ s.filter (fun P => 1 ≤ P.nat_deg_exists_lem f), (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ s.filter (fun P => 1 ≤ P.nat_deg_exists_lem f), max 0 (P.nat_deg_exists_lem f) :=
          Finset.sum_le_sum fun P hP => le_max_of_le_right (Finset.mem_filter.mp hP).2
      _ ≤ ∑ P ∈ s, max 0 (P.nat_deg_exists_lem f) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => le_max_left _ _
  have c2 : (((s.filter fun P => P.nat_deg_exists_lem f < 0).card : ℕ) : ℤ) ≤ mvpolyPolyDef_1002 k f := by
    rw [sum_mem_lem_1102 L hf s hs]
    calc (((s.filter fun P => P.nat_deg_exists_lem f < 0).card : ℕ) : ℤ)
        = ∑ P ∈ s.filter (fun P => P.nat_deg_exists_lem f < 0), (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ s.filter (fun P => P.nat_deg_exists_lem f < 0), max 0 (-P.nat_deg_exists_lem f) :=
          Finset.sum_le_sum fun P hP => le_max_of_le_right (by
            have := (Finset.mem_filter.mp hP).2; omega)
      _ ≤ ∑ P ∈ s, max 0 (-P.nat_deg_exists_lem f) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => le_max_left _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; exact Finset.finite_toSet _
  · rw [e1, Set.ncard_coe_finset]; exact_mod_cast c1
  · rw [e2]; exact Finset.finite_toSet _
  · rw [e2, Set.ncard_coe_finset]; exact_mod_cast c2

theorem artin_galois_eq_zero_lem_256 (f : K) (P : Place k K) : (P.nat_deg_exists_lem f).natAbs ≤ mvpolyPolyDef_1002 k f := by
  by_cases hf : f = 0
  · rw [hf, artin_galois_eq_zero_lem_4]; simp
  let s := (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k f).support
  have hs : ∀ P : Place k K, P.nat_deg_exists_lem f ≠ 0 → P ∈ s := fun P h => log_prime_iff_lem L hf h
  by_cases h0 : P.nat_deg_exists_lem f = 0
  · rw [h0]; simp
  have hP := hs P h0
  have a1 : max 0 (P.nat_deg_exists_lem f) ≤ (mvpolyPolyDef_1002 k f : ℤ) := by
    rw [sum_mem_lem_1102 L hf s hs, ← sum_mem_lem_1028 L hf s hs]
    exact Finset.single_le_sum (f := fun P : Place k K => max 0 (P.nat_deg_exists_lem f))
      (fun _ _ => le_max_left _ _) hP
  have a2 : max 0 (-P.nat_deg_exists_lem f) ≤ (mvpolyPolyDef_1002 k f : ℤ) := by
    rw [sum_mem_lem_1102 L hf s hs]
    exact Finset.single_le_sum (f := fun P : Place k K => max 0 (-P.nat_deg_exists_lem f))
      (fun _ _ => le_max_left _ _) hP
  have a3 := le_max_right 0 (P.nat_deg_exists_lem f)
  have polynomial_rings_le_lem_1128 := le_max_right 0 (-P.nat_deg_exists_lem f)
  omega

theorem artin_galois_le_lem_2176 (f : K) (e : ℕ) :
    mvpolyPolyDef_1002 k f ≤ e ↔ ∃ E : SchemesCurvesNs8 k K, 0 ≤ E ∧ E.deg_ne_lem ≤ e ∧ f ∈ matrixDef_200 k E := by
  by_cases hf : f = 0
  · subst hf
    refine ⟨fun _ => ⟨0, le_rfl, ?_, Submodule.zero_mem _⟩, fun _ => by
      rw [core_arithmetic_ne_zero_lem_50]; exact Nat.zero_le _⟩
    simp [SchemesCurvesNs8.deg_ne_lem]
  constructor
  · intro h
    refine ⟨(CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k f).mapRange (fun n => max 0 (-n)) (by simp), ?_, ?_, ?_⟩
    · rw [Finsupp.le_def]; intro P; simp
    · have : SchemesCurvesNs8.deg_ne_lem ((CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k f).mapRange (fun n => max 0 (-n)) (by simp)) =
          (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k f).artinGaloisDef_748 := by
        unfold SchemesCurvesNs8.deg_ne_lem SchemesCurvesNs8.artinGaloisDef_748
        rw [Finsupp.sum_mapRange_index (fun _ => rfl)]
      rw [this, ← core_arithmetic_eq_zero_lem_334]; exact_mod_cast h
    · rw [L.val_fld_2362 k K]; intro P
      right
      rw [Finsupp.mapRange_apply, supp_eq_lem L hf]
      simp only [max_def]; split_ifs <;> omega
  · rintro ⟨E, hE, hd, hm⟩
    rw [L.val_fld_2362 k K] at hm
    have h_exp_le_hyp_114 : ∀ P, 0 ≤ E P := fun P => by simpa using Finsupp.le_def.mp hE P
    let s := (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k f).support ∪ E.support
    have hs : ∀ P : Place k K, P.nat_deg_exists_lem f ≠ 0 → P ∈ s := fun P h =>
      Finset.mem_union_left _ (log_prime_iff_lem L hf h)
    have h1 : (mvpolyPolyDef_1002 k f : ℤ) ≤ E.deg_ne_lem := by
      rw [sum_mem_lem_1102 L hf s hs, convex_measure_eq_lem_3452 E s Finset.subset_union_right]
      refine Finset.sum_le_sum fun P _ => ?_
      rcases hm P with h | h
      · exact absurd h hf
      have := h_exp_le_hyp_114 P
      simp only [max_def]; split_ifs <;> omega
    exact_mod_cast h1.trans hd

end Arithmetic2.EffectiveForm.ArtinGaloisNs1674
