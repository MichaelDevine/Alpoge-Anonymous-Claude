import Proofs.ArtinGalois.LinearRecurrenceNs8MatrixPred2

noncomputable section

namespace Arithmetic2.Parshin.LinearRecurrenceNs8.CoreArithmeticNs2518

open Filter
open scoped Pointwise

variable {K : Type} (τ : ConvexMeasureNs42 K)

theorem core_arithmetic_le_lem_4382 (S : Finset K) : 0 ≤ τ.abs_eq_lem_14 S := by
  unfold ConvexMeasureNs42.abs_eq_lem_14
  exact Real.iSup_nonneg fun _ => τ.v.nonneg _

theorem core_arithmetic_le_lem_44 {S : Finset K} {a : K} (ha : a ∈ S) : τ.v (τ.φ a) ≤ τ.abs_eq_lem_14 S := by
  unfold ConvexMeasureNs42.abs_eq_lem_14
  exact le_ciSup (f := fun b : S => τ.v (τ.φ b)) (Set.finite_range _).bddAbove ⟨a, ha⟩

theorem matrix_card_le_lem_2 {S : Finset K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ a ∈ S, τ.v (τ.φ a) ≤ c) : τ.abs_eq_lem_14 S ≤ c := by
  unfold ConvexMeasureNs42.abs_eq_lem_14
  exact Real.iSup_le (fun a => h a a.2) hc

theorem core_arithmetic_exists_lem_16 : τ.abs_eq_lem_14 ∅ = 0 :=
  le_antisymm (matrix_card_le_lem_2 τ le_rfl fun a ha => absurd ha (Finset.notMem_empty a)) (core_arithmetic_le_lem_4382 τ _)

theorem lin_indep_matrix_det_exists_lem {S : Finset K} (hS : S.Nonempty) : ∃ a ∈ S, τ.abs_eq_lem_14 S = τ.v (τ.φ a) := by
  have : Nonempty S := hS.coe_sort
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun b : S => τ.v (τ.φ b))
  exact ⟨a, a.2, ha.symm⟩

theorem abs_eq_lem_30 [DecidableEq K] (S T : Finset K) : τ.abs_eq_lem_14 (S ∪ T) = max (τ.abs_eq_lem_14 S) (τ.abs_eq_lem_14 T) := by
  apply le_antisymm
  · refine matrix_card_le_lem_2 τ ((core_arithmetic_le_lem_4382 τ S).trans (le_max_left _ _)) fun a ha => ?_
    rcases Finset.mem_union.mp ha with h | h
    · exact (core_arithmetic_le_lem_44 τ h).trans (le_max_left _ _)
    · exact (core_arithmetic_le_lem_44 τ h).trans (le_max_right _ _)
  · exact max_le (matrix_card_le_lem_2 τ (core_arithmetic_le_lem_4382 τ _) fun a ha => core_arithmetic_le_lem_44 τ (Finset.mem_union_left T ha))
      (matrix_card_le_lem_2 τ (core_arithmetic_le_lem_4382 τ _) fun a ha => core_arithmetic_le_lem_44 τ (Finset.mem_union_right S ha))

theorem core_arithmetic_mem_lem_18 (a : K) : τ.abs_eq_lem_14 {a} = τ.v (τ.φ a) :=
  le_antisymm (matrix_card_le_lem_2 τ (τ.v.nonneg _) fun b hb => by rw [Finset.mem_singleton.mp hb])
    (core_arithmetic_le_lem_44 τ (Finset.mem_singleton_self a))

theorem norm_eq_lem [Field K] [DecidableEq K] {S T : Finset K}
    (hm : ∀ a ∈ S, ∀ b ∈ T, τ.φ (a * b) = τ.φ a * τ.φ b) : τ.abs_eq_lem_14 (S * T) = τ.abs_eq_lem_14 S * τ.abs_eq_lem_14 T := by
  apply le_antisymm
  · refine matrix_card_le_lem_2 τ (mul_nonneg (core_arithmetic_le_lem_4382 τ S) (core_arithmetic_le_lem_4382 τ T)) fun c hc => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hc
    rw [hm a ha b hb, map_mul]
    exact mul_le_mul (core_arithmetic_le_lem_44 τ ha) (core_arithmetic_le_lem_44 τ hb) (τ.v.nonneg _) (core_arithmetic_le_lem_4382 τ S)
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [core_arithmetic_exists_lem_16, zero_mul]
      exact core_arithmetic_le_lem_4382 τ _
    rcases T.eq_empty_or_nonempty with rfl | hT
    · rw [core_arithmetic_exists_lem_16, mul_zero]
      exact core_arithmetic_le_lem_4382 τ _
    obtain ⟨a, ha, matrix_linear_eq_lem_13958⟩ := lin_indep_matrix_det_exists_lem τ hS
    obtain ⟨b, hb, artin_galois_le_lem_2990⟩ := lin_indep_matrix_det_exists_lem τ hT
    rw [matrix_linear_eq_lem_13958, artin_galois_le_lem_2990, ← map_mul, ← hm a ha b hb]
    exact core_arithmetic_le_lem_44 τ (Finset.mul_mem_mul ha hb)

theorem core_arithmetic_iff_lem_14 [Field K] {S : Finset K} (h0 : τ.φ 0 = 0) (coeff_ne_zero_of_val_lem : ∀ a ∈ S, a ≠ 0 → τ.φ a ≠ 0) :
    0 < τ.abs_eq_lem_14 S ↔ ∃ a ∈ S, a ≠ 0 := by
  constructor
  · intro hpos
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [core_arithmetic_exists_lem_16] at hpos
      exact absurd hpos (lt_irrefl 0)
    obtain ⟨a, ha, matrix_linear_eq_lem_13958⟩ := lin_indep_matrix_det_exists_lem τ hS
    refine ⟨a, ha, fun h => ?_⟩
    rw [matrix_linear_eq_lem_13958, h, h0, map_zero] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨a, ha, ha0⟩
    exact (τ.v.pos (coeff_ne_zero_of_val_lem a ha ha0)).trans_le (core_arithmetic_le_lem_44 τ ha)

theorem matrix_linear_prop_lem_644 [Field K] (S T : Finset K) :
    ∀ᶠ τ in gen K, ∀ a ∈ S, ∀ b ∈ T, τ.φ (a * b) = τ.φ a * τ.φ b := by
  rw [eventually_all_finset]
  intro a _
  rw [eventually_all_finset]
  intro b _
  exact core_arithmetic_eq_lem_4046.mul a b

theorem core_arithmetic_eventually_lem_38 [Field K] (S : Finset K) : ∀ᶠ τ in gen K, ∀ a ∈ S, a ≠ 0 → τ.φ a ≠ 0 := by
  rw [eventually_all_finset]
  intro a _
  by_cases ha : a = 0
  · exact .of_forall fun _ h => absurd ha h
  · exact (core_arithmetic_eq_lem_4046.matrix_linear_ne_zero_lem_18 ha).mono fun _ h _ => h

end Arithmetic2.Parshin.LinearRecurrenceNs8.CoreArithmeticNs2518

namespace Arithmetic2.Parshin.LinearRecurrenceNs8

open Filter
open scoped Classical Pointwise

theorem core_arithmetic_eq_lem_7718 : IsArtinGaloisEqPred1152 := by
  intro K _ S T
  refine ⟨fun τ => ⟨CoreArithmeticNs2518.core_arithmetic_le_lem_4382 τ S, CoreArithmeticNs2518.abs_eq_lem_30 τ S T,
    fun a ha => CoreArithmeticNs2518.core_arithmetic_le_lem_44 τ ha, CoreArithmeticNs2518.core_arithmetic_mem_lem_18 τ, CoreArithmeticNs2518.lin_indep_matrix_det_exists_lem τ⟩, ?_⟩
  filter_upwards [CoreArithmeticNs2518.matrix_linear_prop_lem_644 S T, core_arithmetic_eq_lem_4046.mvpoly_poly_eq_lem_20, CoreArithmeticNs2518.core_arithmetic_eventually_lem_38 S] with τ hm h0 coeff_ne_zero_of_val_lem
  exact ⟨CoreArithmeticNs2518.norm_eq_lem τ hm, CoreArithmeticNs2518.core_arithmetic_iff_lem_14 τ h0 coeff_ne_zero_of_val_lem⟩

end Arithmetic2.Parshin.LinearRecurrenceNs8
