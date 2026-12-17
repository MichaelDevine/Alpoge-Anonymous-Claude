import Proofs.IntermediateField.IntermediateFieldValuationPoly30

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_170.EventuallyFilterNs4

open Filter
open scoped Pointwise

variable {K : Type} (τ : AuxNs147 K)

theorem le_of_finset_lem_94 (S : Finset K) : 0 ≤ τ.aux_decl_213 S := by
  unfold AuxNs147.aux_decl_213
  exact Real.iSup_nonneg fun _ => τ.v.nonneg _

theorem aux_le_lem_39 {S : Finset K} {a : K} (ha : a ∈ S) : τ.v (τ.φ a) ≤ τ.aux_decl_213 S := by
  unfold AuxNs147.aux_decl_213
  exact le_ciSup (f := fun b : S => τ.v (τ.φ b)) (Set.finite_range _).bddAbove ⟨a, ha⟩

theorem aux_lem_171 {S : Finset K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ a ∈ S, τ.v (τ.φ a) ≤ c) : τ.aux_decl_213 S ≤ c := by
  unfold AuxNs147.aux_decl_213
  exact Real.iSup_le (fun a => h a a.2) hc

theorem aux_eq_zero_lem_10 : τ.aux_decl_213 ∅ = 0 :=
  le_antisymm (aux_lem_171 τ le_rfl fun a ha => absurd ha (Finset.notMem_empty a)) (le_of_finset_lem_94 τ _)

theorem aux_lem_426 {S : Finset K} (hS : S.Nonempty) : ∃ a ∈ S, τ.aux_decl_213 S = τ.v (τ.φ a) := by
  have : Nonempty S := hS.coe_sort
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun b : S => τ.v (τ.φ b))
  exact ⟨a, a.2, ha.symm⟩

theorem eq_of_finset_lem_7 [DecidableEq K] (S T : Finset K) : τ.aux_decl_213 (S ∪ T) = max (τ.aux_decl_213 S) (τ.aux_decl_213 T) := by
  apply le_antisymm
  · refine aux_lem_171 τ ((le_of_finset_lem_94 τ S).trans (le_max_left _ _)) fun a ha => ?_
    rcases Finset.mem_union.mp ha with h | h
    · exact (aux_le_lem_39 τ h).trans (le_max_left _ _)
    · exact (aux_le_lem_39 τ h).trans (le_max_right _ _)
  · exact max_le (aux_lem_171 τ (le_of_finset_lem_94 τ _) fun a ha => aux_le_lem_39 τ (Finset.mem_union_left T ha))
      (aux_lem_171 τ (le_of_finset_lem_94 τ _) fun a ha => aux_le_lem_39 τ (Finset.mem_union_right S ha))

theorem aux_eq_lem_166 (a : K) : τ.aux_decl_213 {a} = τ.v (τ.φ a) :=
  le_antisymm (aux_lem_171 τ (τ.v.nonneg _) fun b hb => by rw [Finset.mem_singleton.mp hb])
    (aux_le_lem_39 τ (Finset.mem_singleton_self a))

theorem aux_lem_37 [Field K] [DecidableEq K] {S T : Finset K}
    (hm : ∀ a ∈ S, ∀ b ∈ T, τ.φ (a * b) = τ.φ a * τ.φ b) : τ.aux_decl_213 (S * T) = τ.aux_decl_213 S * τ.aux_decl_213 T := by
  apply le_antisymm
  · refine aux_lem_171 τ (mul_nonneg (le_of_finset_lem_94 τ S) (le_of_finset_lem_94 τ T)) fun c hc => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hc
    rw [hm a ha b hb, map_mul]
    exact mul_le_mul (aux_le_lem_39 τ ha) (aux_le_lem_39 τ hb) (τ.v.nonneg _) (le_of_finset_lem_94 τ S)
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [aux_eq_zero_lem_10, zero_mul]
      exact le_of_finset_lem_94 τ _
    rcases T.eq_empty_or_nonempty with rfl | hT
    · rw [aux_eq_zero_lem_10, mul_zero]
      exact le_of_finset_lem_94 τ _
    obtain ⟨a, ha, aux_sym_10896⟩ := aux_lem_426 τ hS
    obtain ⟨b, hb, aux_sym_8738⟩ := aux_lem_426 τ hT
    rw [aux_sym_10896, aux_sym_8738, ← map_mul, ← hm a ha b hb]
    exact aux_le_lem_39 τ (Finset.mul_mem_mul ha hb)

theorem aux_iff_lem_30 [Field K] {S : Finset K} (h0 : τ.φ 0 = 0) (aux_sym_8036 : ∀ a ∈ S, a ≠ 0 → τ.φ a ≠ 0) :
    0 < τ.aux_decl_213 S ↔ ∃ a ∈ S, a ≠ 0 := by
  constructor
  · intro hpos
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [aux_eq_zero_lem_10] at hpos
      exact absurd hpos (lt_irrefl 0)
    obtain ⟨a, ha, aux_sym_10896⟩ := aux_lem_426 τ hS
    refine ⟨a, ha, fun h => ?_⟩
    rw [aux_sym_10896, h, h0, map_zero] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨a, ha, ha0⟩
    exact (τ.v.pos (aux_sym_8036 a ha ha0)).trans_le (aux_le_lem_39 τ ha)

theorem aux_sym_3137 [Field K] (S T : Finset K) :
    ∀ᶠ τ in gen K, ∀ a ∈ S, ∀ b ∈ T, τ.φ (a * b) = τ.φ a * τ.φ b := by
  rw [eventually_all_finset]
  intro a _
  rw [eventually_all_finset]
  intro b _
  exact aux_lem_5260.mul a b

theorem aux_ne_zero_lem_276 [Field K] (S : Finset K) : ∀ᶠ τ in gen K, ∀ a ∈ S, a ≠ 0 → τ.φ a ≠ 0 := by
  rw [eventually_all_finset]
  intro a _
  by_cases ha : a = 0
  · exact .of_forall fun _ h => absurd ha h
  · exact (aux_lem_5260.aux_sym_356 ha).mono fun _ h _ => h

end aux_sym_5167.AuxNs6225.aux_sym_170.EventuallyFilterNs4

namespace aux_sym_5167.AuxNs6225.aux_sym_170

open Filter
open scoped Classical Pointwise

theorem aux_lem_9934 : auxDef_7568 := by
  intro K _ S T
  refine ⟨fun τ => ⟨EventuallyFilterNs4.le_of_finset_lem_94 τ S, EventuallyFilterNs4.eq_of_finset_lem_7 τ S T,
    fun a ha => EventuallyFilterNs4.aux_le_lem_39 τ ha, EventuallyFilterNs4.aux_eq_lem_166 τ, EventuallyFilterNs4.aux_lem_426 τ⟩, ?_⟩
  filter_upwards [EventuallyFilterNs4.aux_sym_3137 S T, aux_lem_5260.aux_sym_256, EventuallyFilterNs4.aux_ne_zero_lem_276 S] with τ hm h0 aux_sym_8036
  exact ⟨EventuallyFilterNs4.aux_lem_37 τ hm, EventuallyFilterNs4.aux_iff_lem_30 τ h0 aux_sym_8036⟩

end aux_sym_5167.AuxNs6225.aux_sym_170
