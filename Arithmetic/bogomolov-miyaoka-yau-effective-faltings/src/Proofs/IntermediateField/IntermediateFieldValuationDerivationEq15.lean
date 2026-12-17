import Proofs.Valuation.ValuationDerivationAlgHomEqZero

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs2530
open aux_sym_6463.V IntermediateField Module

variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [aux_sym_6047 k F]

omit [IsAlgClosed k] [CharZero k] [aux_sym_6047 k F] in
theorem aux_eq_lem_10286 (D : aux_sym_4569 k F) (P : aux_sym_360 k F) : D⁺ P = max (D P) 0 := by
  show (D ⊔ 0) P = _
  rw [Finsupp.sup_apply]
  rfl

omit [IsAlgClosed k] [CharZero k] [aux_sym_6047 k F] in
theorem aux_eq_lem_89 (D : aux_sym_4569 k F) (P : aux_sym_360 k F) : D⁻ P = max (-D P) 0 := by
  show ((-D) ⊔ 0) P = _
  rw [Finsupp.sup_apply]
  rfl

omit [IsAlgClosed k] [CharZero k] [aux_sym_6047 k F] in
theorem alg_hom_eq_lem_144 {x : F} {P : aux_sym_360 k F} (h : 1 < P.1 x) (a : k) : P.aux_sym_61 (x - algebraMap k F a) = P.aux_sym_61 x := by
  have c : P.1 (-algebraMap k F a) < P.1 x := by rw [Valuation.map_neg]; exact (alg_hom_le_lem_19 P a).trans_lt h
  simp only [aux_sym_360.aux_sym_61, sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ c]

omit [CharZero k] in
theorem alg_hom_eq_zero_lem_12 {x : F} {P : aux_sym_360 k F} (h : P.1 x ≤ 1) {a : k} (ha : P.ev x ≠ a) :
    P.aux_sym_61 (x - algebraMap k F a) = 0 := by
  have e : x - algebraMap k F a = (x - algebraMap k F (P.ev x)) + algebraMap k F (P.ev x - a) := by
    rw [map_sub]; ring
  have one : P.1 (algebraMap k F (P.ev x - a)) = 1 := P.2.2 _ (sub_ne_zero.2 ha)
  have lt : P.1 (x - algebraMap k F (P.ev x)) < P.1 (algebraMap k F (P.ev x - a)) := by rw [one]; exact P.aux_lem_12156 h
  rw [aux_sym_360.aux_sym_61, e, Valuation.map_add_eq_of_lt_right _ lt, one]
  simp

omit [CharZero k] in
theorem aux_lt_lem_298 {x : F} (tr : Transcendental k x) {P : aux_sym_360 k F} (h : P.1 x ≤ 1) : 0 < aux_sym_8995 x P := by
  have aux_sym_3129 : x - algebraMap k F (P.ev x) ≠ 0 := fun e =>
    tr (by rw [sub_eq_zero] at e; rw [e]; exact isAlgebraic_algebraMap _)
  exact (P.aux_lem_281 aux_sym_3129).2 (P.aux_lem_12156 h)

omit [CharZero k] in
theorem alg_hom_sum_eq_of_finset_lem_6 {x : F} (tr : Transcendental k x) (T : Finset k) (P : aux_sym_360 k F) (hP : 1 < P.1 x ∨ P.ev x ∈ T) :
    aux_sym_8995 x P = ∑ a ∈ T, (aux_sym_3308 k (x - algebraMap k F a))⁺ P - (aux_sym_3308 k x)⁻ P := by
  simp only [aux_eq_lem_10286, aux_eq_lem_89, aux_eq_lem_1001]
  rcases le_or_gt (P.1 x) 1 with h | h
  · have hT : P.ev x ∈ T := hP.resolve_left (not_lt.2 h)
    rw [Finset.sum_eq_single (P.ev x) (fun b _ hb => by rw [alg_hom_eq_zero_lem_12 h (Ne.symm hb)]; simp)
      (fun h' => absurd hT h')]
    have h1 : 0 ≤ P.aux_sym_61 x := (P.aux_lem_29087 x).2 h
    have h2 := aux_lt_lem_298 tr h
    rw [aux_sym_8995] at h2 ⊢
    rw [max_eq_left h2.le, max_eq_right (by omega)]
    ring
  · have h1 : P.aux_sym_61 x < 0 := lt_of_not_ge fun c => (not_le.2 h) ((P.aux_lem_29087 x).1 c)
    rw [Finset.sum_eq_zero (fun b _ => by rw [alg_hom_eq_lem_144 h]; exact max_eq_right h1.le), aux_sym_8995, P.aux_eq_zero_lem_1553 h,
      map_zero, sub_zero, max_eq_left (by omega)]
    ring

omit [CharZero k] in
theorem alg_hom_subset_of_finset_lem {x : F} (T : Finset k) (A : Finset (aux_sym_360 k F)) (hA : ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T)
    {a : k} (ha : a ∈ T) : (aux_sym_3308 k (x - algebraMap k F a))⁺.support ⊆ A := fun P hP => by
  by_contra c
  rw [hA, not_or, not_lt] at c
  rw [Finsupp.mem_support_iff, aux_eq_lem_10286, aux_eq_lem_1001, alg_hom_eq_zero_lem_12 c.1 (fun e => c.2 (e ▸ ha))] at hP
  simp at hP

omit [CharZero k] in
theorem subset_of_finset_lem_14 {x : F} (T : Finset k) (A : Finset (aux_sym_360 k F)) (hA : ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T) :
    (aux_sym_3308 k x)⁻.support ⊆ A := fun P hP => by
  by_contra c
  rw [hA, not_or, not_lt] at c
  rw [Finsupp.mem_support_iff, aux_eq_lem_89, aux_eq_lem_1001, max_eq_right (by linarith [(P.aux_lem_29087 x).2 c.1])] at hP
  exact hP rfl

omit [IsAlgClosed k] [CharZero k] [aux_sym_6047 k F] in
theorem aux_lem_12311 {D : aux_sym_4569 k F} {A : Finset (aux_sym_360 k F)} (h : D.support ⊆ A) : D.degree = ∑ P ∈ A, D P :=
  (Finsupp.degree_apply D).trans (Finset.sum_subset h fun _ _ hP => Finsupp.notMem_support_iff.1 hP)

omit [IsAlgClosed k] [CharZero k] [aux_sym_6047 k F] in
theorem aux_eq_lem_5658 (x : F) (a : k) : k⟮x - algebraMap k F a⟯ = k⟮x⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact sub_mem (mem_adjoin_simple_self k x) (IntermediateField.algebraMap_mem _ a)
  · rw [adjoin_simple_le_iff]
    have := add_mem (mem_adjoin_simple_self k (x - algebraMap k F a))
      (IntermediateField.algebraMap_mem k⟮x - algebraMap k F a⟯ a)
    rwa [sub_add_cancel] at this

theorem finrank_card_eq_of_derivation_lem {x : F} (tr : Transcendental k x) {d : Derivation k F F} (hd : d ≠ 0) (hx : d x = 1) {C : aux_sym_4569 k F}
    (hC : AuxNs5102 d C) (T : Finset k) (A : Finset (aux_sym_360 k F)) (hA : ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T) :
    ∑ P ∈ A, C P = finrank k⟮x⟯ F * ((T.card : ℤ) - 1) - A.card := by
  have aux_sym_1141 : ∀ a : k, Transcendental k (x - algebraMap k F a) := fun a c =>
    tr (by simpa using c.add (isAlgebraic_algebraMap (R := k) (A := F) a))
  have e1 : ∑ P ∈ A, C P = ∑ P ∈ A, (aux_sym_8995 x P - 1) := Finset.sum_congr rfl fun P _ => eq_of_derivation_lem_622 hd hx tr hC P
  have e2 : ∑ P ∈ A, aux_sym_8995 x P = ∑ P ∈ A, (∑ a ∈ T, (aux_sym_3308 k (x - algebraMap k F a))⁺ P - (aux_sym_3308 k x)⁻ P) :=
    Finset.sum_congr rfl fun P hP => alg_hom_sum_eq_of_finset_lem_6 tr T P ((hA P).1 hP)
  have aux_sym_7858 : ∀ a ∈ T, ∑ P ∈ A, (aux_sym_3308 k (x - algebraMap k F a))⁺ P = finrank k⟮x⟯ F := fun a ha => by
    rw [← aux_lem_12311 (alg_hom_subset_of_finset_lem T A hA ha), finrank_eq_lem_89 (aux_sym_1141 a), aux_eq_lem_5658]
  have aux_sym_755 : ∑ P ∈ A, (aux_sym_3308 k x)⁻ P = finrank k⟮x⟯ F := by rw [← aux_lem_12311 (subset_of_finset_lem_14 T A hA), finrank_eq_lem_58 tr]
  rw [e1, Finset.sum_sub_distrib, e2, Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_congr rfl aux_sym_7858, aux_sym_755]
  simp
  ring

end aux_sym_5167.AuxNs99.AuxNs2530
