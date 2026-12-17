import Proofs.Ideal.IdealLocalRingFinsetEqZero

noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs3716
open AuxNs6291
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (L : AuxNs2638)
include L

theorem alg_hom_eq_zero_lem_27 (c : k) : aux_sym_7568 k (algebraMap k K c) = 0 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, aux_eq_zero_lem_78]
  · have hf : algebraMap k K c ≠ 0 := (map_ne_zero _).mpr hc
    have h := sum_eq_of_finset_lem_92 L hf ∅ (fun P hP => absurd (L.fld_124 k K P c hc) hP)
    rw [Finset.sum_empty] at h
    exact_mod_cast h

theorem aux_le_lem_10477 (f g : K) : aux_sym_7568 k (f + g) ≤ aux_sym_7568 k f + aux_sym_7568 k g := by
  by_cases hf : f = 0
  · simp [hf, aux_eq_zero_lem_78]
  by_cases hg : g = 0
  · simp [hg, aux_eq_zero_lem_78]
  by_cases hfg : f + g = 0
  · rw [hfg, aux_eq_zero_lem_78]; exact Nat.zero_le _
  let s := (AuxNs6291.aux_decl_448 k f).support ∪ (AuxNs6291.aux_decl_448 k g).support ∪
    (AuxNs6291.aux_decl_448 k (f + g)).support
  have hs1 : ∀ P : aux_sym_9762 k K, P.aux_sym_61 f ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (aux_lem_449 L hf h))
  have aux_sym_4074 : ∀ P : aux_sym_9762 k K, P.aux_sym_61 g ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (aux_lem_449 L hg h))
  have h_step_49251 : ∀ P : aux_sym_9762 k K, P.aux_sym_61 (f + g) ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (aux_lem_449 L hfg h)
  zify
  rw [sum_eq_of_finset_lem_92 L hfg s h_step_49251, sum_eq_of_finset_lem_92 L hf s hs1, sum_eq_of_finset_lem_92 L hg s aux_sym_4074, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun P _ => ?_
  have h := L.aux_sym_3120 k K P (min (P.aux_sym_61 f) (P.aux_sym_61 g)) f g (Or.inr (min_le_left _ _))
    (Or.inr (min_le_right _ _))
  rcases h with h | h
  · exact absurd h hfg
  simp only [max_def, min_def] at h ⊢; split_ifs at h ⊢ <;> omega

theorem aux_lem_24731 (f g : K) : aux_sym_7568 k (f * g) ≤ aux_sym_7568 k f + aux_sym_7568 k g := by
  by_cases hf : f = 0
  · simp [hf, aux_eq_zero_lem_78]
  by_cases hg : g = 0
  · simp [hg, aux_eq_zero_lem_78]
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  let s := (AuxNs6291.aux_decl_448 k f).support ∪ (AuxNs6291.aux_decl_448 k g).support ∪
    (AuxNs6291.aux_decl_448 k (f * g)).support
  have hs1 : ∀ P : aux_sym_9762 k K, P.aux_sym_61 f ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (aux_lem_449 L hf h))
  have aux_sym_4074 : ∀ P : aux_sym_9762 k K, P.aux_sym_61 g ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (aux_lem_449 L hg h))
  have h_step_49251 : ∀ P : aux_sym_9762 k K, P.aux_sym_61 (f * g) ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (aux_lem_449 L hfg h)
  zify
  rw [sum_eq_of_finset_lem_92 L hfg s h_step_49251, sum_eq_of_finset_lem_92 L hf s hs1, sum_eq_of_finset_lem_92 L hg s aux_sym_4074, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun P _ => ?_
  rw [L.aux_sym_7194 k K P f g hf hg]
  simp only [max_def]; split_ifs <;> omega

theorem aux_eq_lem_3220 (f : K) : aux_sym_7568 k f⁻¹ = aux_sym_7568 k f := by
  by_cases hf : f = 0
  · rw [hf, inv_zero]
  let s := (AuxNs6291.aux_decl_448 k f).support
  have hs : ∀ P : aux_sym_9762 k K, P.aux_sym_61 f ≠ 0 → P ∈ s := fun P h => aux_lem_449 L hf h
  have hs' : ∀ P : aux_sym_9762 k K, P.aux_sym_61 f⁻¹ ≠ 0 → P ∈ s := fun P h =>
    hs P (by rw [aux_eq_lem_15486 L hf] at h; omega)
  zify
  rw [sum_eq_of_finset_lem_92 L (inv_ne_zero hf) s hs', sum_eq_of_finset_lem_92 L hf s hs, ← sum_eq_of_finset_lem_85 L hf s hs]
  exact Finset.sum_congr rfl fun P _ => by rw [aux_eq_lem_15486 L hf, neg_neg]

theorem intermediate_field_finrank_lt_of_alg_hom_lem (f : K) (hc : ∀ c, f ≠ algebraMap k K c) :
    aux_sym_7568 k f = Module.finrank (IntermediateField.adjoin k {f}) K ∧ 0 < aux_sym_7568 k f := by
  obtain ⟨hfin, h⟩ := L.aux_sym_5160 k K f hc
  have he : aux_sym_7568 k f = Module.finrank (IntermediateField.adjoin k {f}) K := by
    unfold aux_sym_7568; rw [h]; simp
  refine ⟨he, ?_⟩
  rw [he]
  exact Module.finrank_pos

theorem aux_le_lem_4076 (f : K) (hf : f ≠ 0) : {P : aux_sym_9762 k K | P.aux_decl_218 1 f}.Finite ∧
    {P : aux_sym_9762 k K | P.aux_decl_218 1 f}.ncard ≤ aux_sym_7568 k f ∧ {P : aux_sym_9762 k K | ¬P.aux_decl_218 0 f}.Finite ∧
    {P : aux_sym_9762 k K | ¬P.aux_decl_218 0 f}.ncard ≤ aux_sym_7568 k f := by
  let s := (AuxNs6291.aux_decl_448 k f).support
  have hs : ∀ P : aux_sym_9762 k K, P.aux_sym_61 f ≠ 0 → P ∈ s := fun P h => aux_lem_449 L hf h
  have e1 : {P : aux_sym_9762 k K | P.aux_decl_218 1 f} = ↑(s.filter fun P => 1 ≤ P.aux_sym_61 f) := by
    ext P
    simp only [Set.mem_setOf_eq, Finset.coe_filter, aux_sym_9762.aux_decl_218]
    constructor
    · rintro (h | h)
      · exact absurd h hf
      exact ⟨hs P (by omega), h⟩
    · rintro ⟨_, h⟩; exact Or.inr h
  have e2 : {P : aux_sym_9762 k K | ¬P.aux_decl_218 0 f} = ↑(s.filter fun P => P.aux_sym_61 f < 0) := by
    ext P
    simp only [Set.mem_setOf_eq, Finset.coe_filter, aux_sym_9762.aux_decl_218, not_or, not_le]
    constructor
    · rintro ⟨_, h⟩; exact ⟨hs P (by omega), h⟩
    · rintro ⟨_, h⟩; exact ⟨hf, h⟩
  have c1 : (((s.filter fun P => 1 ≤ P.aux_sym_61 f).card : ℕ) : ℤ) ≤ aux_sym_7568 k f := by
    rw [sum_eq_of_finset_lem_92 L hf s hs, ← sum_eq_of_finset_lem_85 L hf s hs]
    calc (((s.filter fun P => 1 ≤ P.aux_sym_61 f).card : ℕ) : ℤ)
        = ∑ P ∈ s.filter (fun P => 1 ≤ P.aux_sym_61 f), (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ s.filter (fun P => 1 ≤ P.aux_sym_61 f), max 0 (P.aux_sym_61 f) :=
          Finset.sum_le_sum fun P hP => le_max_of_le_right (Finset.mem_filter.mp hP).2
      _ ≤ ∑ P ∈ s, max 0 (P.aux_sym_61 f) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => le_max_left _ _
  have c2 : (((s.filter fun P => P.aux_sym_61 f < 0).card : ℕ) : ℤ) ≤ aux_sym_7568 k f := by
    rw [sum_eq_of_finset_lem_92 L hf s hs]
    calc (((s.filter fun P => P.aux_sym_61 f < 0).card : ℕ) : ℤ)
        = ∑ P ∈ s.filter (fun P => P.aux_sym_61 f < 0), (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ s.filter (fun P => P.aux_sym_61 f < 0), max 0 (-P.aux_sym_61 f) :=
          Finset.sum_le_sum fun P hP => le_max_of_le_right (by
            have := (Finset.mem_filter.mp hP).2; omega)
      _ ≤ ∑ P ∈ s, max 0 (-P.aux_sym_61 f) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => le_max_left _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; exact Finset.finite_toSet _
  · rw [e1, Set.ncard_coe_finset]; exact_mod_cast c1
  · rw [e2]; exact Finset.finite_toSet _
  · rw [e2, Set.ncard_coe_finset]; exact_mod_cast c2

theorem aux_le_lem_3011 (f : K) (P : aux_sym_9762 k K) : (P.aux_sym_61 f).natAbs ≤ aux_sym_7568 k f := by
  by_cases hf : f = 0
  · rw [hf, aux_sym_210]; simp
  let s := (AuxNs6291.aux_decl_448 k f).support
  have hs : ∀ P : aux_sym_9762 k K, P.aux_sym_61 f ≠ 0 → P ∈ s := fun P h => aux_lem_449 L hf h
  by_cases h0 : P.aux_sym_61 f = 0
  · rw [h0]; simp
  have hP := hs P h0
  have a1 : max 0 (P.aux_sym_61 f) ≤ (aux_sym_7568 k f : ℤ) := by
    rw [sum_eq_of_finset_lem_92 L hf s hs, ← sum_eq_of_finset_lem_85 L hf s hs]
    exact Finset.single_le_sum (f := fun P : aux_sym_9762 k K => max 0 (P.aux_sym_61 f))
      (fun _ _ => le_max_left _ _) hP
  have a2 : max 0 (-P.aux_sym_61 f) ≤ (aux_sym_7568 k f : ℤ) := by
    rw [sum_eq_of_finset_lem_92 L hf s hs]
    exact Finset.single_le_sum (f := fun P : aux_sym_9762 k K => max 0 (-P.aux_sym_61 f))
      (fun _ _ => le_max_left _ _) hP
  have a3 := le_max_right 0 (P.aux_sym_61 f)
  have aux_sym_6438 := le_max_right 0 (-P.aux_sym_61 f)
  omega

theorem aux_iff_lem_1273 (f : K) (e : ℕ) :
    aux_sym_7568 k f ≤ e ↔ ∃ E : AuxNs84 k K, 0 ≤ E ∧ E.aux_sym_377 ≤ e ∧ f ∈ aux_sym_2217 k E := by
  by_cases hf : f = 0
  · subst hf
    refine ⟨fun _ => ⟨0, le_rfl, ?_, Submodule.zero_mem _⟩, fun _ => by
      rw [aux_eq_zero_lem_78]; exact Nat.zero_le _⟩
    simp [AuxNs84.aux_sym_377]
  constructor
  · intro h
    refine ⟨(AuxNs6291.aux_decl_448 k f).mapRange (fun n => max 0 (-n)) (by simp), ?_, ?_, ?_⟩
    · rw [Finsupp.le_def]; intro P; simp
    · have : AuxNs84.aux_sym_377 ((AuxNs6291.aux_decl_448 k f).mapRange (fun n => max 0 (-n)) (by simp)) =
          (AuxNs6291.aux_decl_448 k f).aux_sym_5160 := by
        unfold AuxNs84.aux_sym_377 AuxNs84.aux_sym_5160
        rw [Finsupp.sum_mapRange_index (fun _ => rfl)]
      rw [this, ← aux_eq_lem_5003]; exact_mod_cast h
    · rw [L.aux_sym_3971 k K]; intro P
      right
      rw [Finsupp.mapRange_apply, aux_sym_171 L hf]
      simp only [max_def]; split_ifs <;> omega
  · rintro ⟨E, hE, hd, hm⟩
    rw [L.aux_sym_3971 k K] at hm
    have h_step_42058 : ∀ P, 0 ≤ E P := fun P => by simpa using Finsupp.le_def.mp hE P
    let s := (AuxNs6291.aux_decl_448 k f).support ∪ E.support
    have hs : ∀ P : aux_sym_9762 k K, P.aux_sym_61 f ≠ 0 → P ∈ s := fun P h =>
      Finset.mem_union_left _ (aux_lem_449 L hf h)
    have h1 : (aux_sym_7568 k f : ℤ) ≤ E.aux_sym_377 := by
      rw [sum_eq_of_finset_lem_92 L hf s hs, aux_lem_15331 E s Finset.subset_union_right]
      refine Finset.sum_le_sum fun P _ => ?_
      rcases hm P with h | h
      · exact absurd h hf
      have := h_step_42058 P
      simp only [max_def]; split_ifs <;> omega
    exact_mod_cast h1.trans hd

end aux_sym_5167.aux_sym_7037.AuxNs3716
