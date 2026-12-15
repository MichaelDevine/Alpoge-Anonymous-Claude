import Proofs.CoreArithmetic.ArtinGaloisNs1674ArtinGaloisEq

noncomputable section
namespace Arithmetic2.EffectiveForm.ArtinGaloisNs1674
open CoreArithmeticNs3662
open scoped Classical

theorem card_eq_lem_428 {α : Type} (l : List α) (P : α) :
    ((Finset.univ : Finset (Fin l.length)).filter (fun i => P = l.get i)).card = l.count P := by
  have h1 : (Finset.univ.val.map l.get : Multiset α) = (l : Multiset α) := by
    rw [Fin.univ_val_map, List.ofFn_get]
  rw [← Multiset.coe_count, ← h1, Multiset.count_map]
  rfl

theorem card_eq_lem_438 {α : Type} (l : List α) (e : ℕ) (hl : l.length = e) (P : α) :
    ((Finset.univ : Finset (Fin e)).filter
      (fun i => P = l.get (Fin.cast hl.symm i))).card = l.count P := by
  subst hl
  exact card_eq_lem_428 l P

theorem log_sum_le_of_card_lem_4 {α : Type} {e : ℕ} (Q : Fin e → α) (s : Finset α) :
    ∑ P ∈ s, (Finset.univ.filter fun i => Q i = P).card ≤ e := by
  have h := Finset.card_eq_sum_card_fiberwise (f := Q)
    (s := Finset.univ.filter fun i => Q i ∈ s) (t := s)
    (by intro x hx; exact (Finset.mem_filter.mp hx).2)
  calc ∑ P ∈ s, (Finset.univ.filter fun i => Q i = P).card
      = ∑ P ∈ s, ((Finset.univ.filter fun i => Q i ∈ s).filter fun i => Q i = P).card :=
        Finset.sum_congr rfl fun P hP => by
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; exact ⟨h ▸ hP, h⟩
          · exact fun h => h.2
    _ = (Finset.univ.filter fun i => Q i ∈ s).card := h.symm
    _ ≤ e := (Finset.card_filter_le _ _).trans (by simp)

variable {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (L : LinearRecurrenceNs64)
include L

theorem card_mem_lem_46 (f : K) (e : ℕ) : mvpolyPolyDef_1002 k f ≤ e ↔ ∃ Q : Fin e → Place k K, ∀ P,
    ∃ A : Finset (Fin e), (∀ i ∈ A, Q i = P) ∧ P.suppSumProdDef (-A.card) f := by
  constructor
  · intro h
    haveI : Infinite (Place k K) := L.val_fld_5518 k K
    obtain ⟨P0⟩ : Nonempty (Place k K) := inferInstance
    by_cases hf : f = 0
    · exact ⟨fun _ => P0, fun P => ⟨∅, by simp, Or.inl hf⟩⟩
    let s := (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k f).support
    have hs : ∀ P : Place k K, P.nat_deg_exists_lem f ≠ 0 → P ∈ s := fun P h => log_prime_iff_lem L hf h
    let M : Multiset (Place k K) := ∑ P ∈ s, Multiset.replicate (-P.nat_deg_exists_lem f).toNat P
    have hcard : Multiset.card M ≤ e := by
      have h1 : (Multiset.card M : ℤ) = mvpolyPolyDef_1002 k f := by
        rw [sum_mem_lem_1102 L hf s hs]
        simp only [M, Multiset.card_sum, Multiset.card_replicate]
        push_cast
        exact Finset.sum_congr rfl fun P _ => by simp only [max_def]; split_ifs <;> omega
      omega
    have h_card_hyp_132 : ∀ P, (-P.nat_deg_exists_lem f).toNat ≤ Multiset.count P M := by
      intro P
      by_cases hP : P ∈ s
      · have hle : Multiset.replicate (-P.nat_deg_exists_lem f).toNat P ≤ M :=
          Finset.single_le_sum (f := fun P : Place k K => Multiset.replicate (-P.nat_deg_exists_lem f).toNat P)
            (fun _ _ => Multiset.zero_le _) hP
        have := Multiset.count_le_of_le P hle
        rwa [Multiset.count_replicate_self] at this
      · have : P.nat_deg_exists_lem f = 0 := by
          by_contra h0; exact hP (hs P h0)
        rw [this]; simp
    let l := M.toList ++ List.replicate (e - Multiset.card M) P0
    have hl : l.length = e := by
      simp only [l, List.length_append, Multiset.length_toList, List.length_replicate]; omega
    refine ⟨fun i => l.get (Fin.cast hl.symm i), fun P =>
      ⟨Finset.univ.filter (fun i => P = l.get (Fin.cast hl.symm i)),
        fun i hi => (Finset.mem_filter.mp hi).2.symm, ?_⟩⟩
    right
    rw [card_eq_lem_438 l e hl P]
    have h2 : Multiset.count P M ≤ l.count P := by
      have : Multiset.count P M ≤ Multiset.count P (l : Multiset (Place k K)) := by
        apply Multiset.count_le_of_le
        simp only [l, ← Multiset.coe_add, Multiset.coe_toList]
        exact Multiset.le_add_right _ _
      rwa [Multiset.coe_count] at this
    have := h_card_hyp_132 P
    omega
  · rintro ⟨Q, hQ⟩
    by_cases hf : f = 0
    · rw [hf, core_arithmetic_ne_zero_lem_50]; exact Nat.zero_le _
    let s := (CoreArithmeticNs3662.core_arithmetic_eq_lem_300 k f).support
    have hs : ∀ P : Place k K, P.nat_deg_exists_lem f ≠ 0 → P ∈ s := fun P h => log_prime_iff_lem L hf h
    choose A hA1 hA2 using hQ
    have h1 : (mvpolyPolyDef_1002 k f : ℤ) ≤ ∑ P ∈ s, ((Finset.univ.filter fun i => Q i = P).card : ℤ) := by
      rw [sum_mem_lem_1102 L hf s hs]
      refine Finset.sum_le_sum fun P _ => ?_
      have hc : (A P).card ≤ (Finset.univ.filter fun i => Q i = P).card :=
        Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA1 P i hi⟩
      rcases hA2 P with h | h
      · exact absurd h hf
      simp only [max_def]; split_ifs <;> omega
    have h3 : (∑ P ∈ s, ((Finset.univ.filter fun i => Q i = P).card : ℤ)) ≤ e := by
      exact_mod_cast log_sum_le_of_card_lem_4 Q s
    zify; linarith

end Arithmetic2.EffectiveForm.ArtinGaloisNs1674
