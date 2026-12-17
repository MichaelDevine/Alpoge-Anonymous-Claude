import Proofs.Polynomial.PolyComputableListIff

namespace aux_sym_9224.AuxNs810

open aux_sym_7783 Polynomial
open AuxNs3469

theorem aux_eq_lem_4344 {b : ℕ} {q : ℚ} (h : (q : aux_sym_4014) ∈ AuxNs1833 b) :
    ∃ n ∈ aux_sym_7730.aux_sym_4728 b, ∃ d ∈ aux_sym_7730.aux_sym_4728 b, (q : aux_sym_4014) = (n : aux_sym_4014) / d := by
  obtain ⟨g, h0, -, h2, h3⟩ := h
  by_cases hq : q = 0
  · exact ⟨0, aux_sym_7730.aux_iff_lem_639.2 (by simp), 0, aux_sym_7730.aux_iff_lem_639.2 (by simp), by simp [hq]⟩
  have h4 : aeval q g = 0 := by
    apply (algebraMap ℚ aux_sym_4014).injective
    rw [← aeval_algebraMap_apply, map_zero]
    exact h3
  obtain ⟨f, hf, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g h0 0
  generalize rootMultiplicity 0 g = k at hf
  simp only [map_zero, sub_zero, X_dvd_iff] at hf hn
  have h5 : aeval q f = 0 := by simpa [hf, hq] using h4
  have e1 : f.coeff 0 = g.coeff k := by simpa [hf] using (coeff_X_pow_mul f k 0).symm
  refine ⟨IsFractionRing.num ℤ q, aux_sym_7730.aux_iff_lem_639.2 ?_, IsFractionRing.den ℤ q, aux_sym_7730.aux_iff_lem_639.2 ?_, ?_⟩
  · exact (Int.natAbs_le_of_dvd_ne_zero (num_dvd_of_is_root h5) hn).trans (e1 ▸ h2 k)
  · exact (Int.natAbs_le_of_dvd_ne_zero (den_dvd_of_is_root h4)
      (leadingCoeff_ne_zero.2 h0)).trans (h2 _)
  · have := congrArg (Rat.cast : ℚ → aux_sym_4014) (IsFractionRing.mk'_num_den' ℤ q)
    simpa using this.symm

theorem aux_iff_lem_1402 (z : aux_sym_4014) : (∃ q : ℚ, (q : aux_sym_4014) = z) ↔ ∀ g : RingAut aux_sym_4014, g z = z := by
  have : IsAlgClosure ℚ aux_sym_4014 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ aux_sym_4014 := IsAlgClosure.isGalois ℚ aux_sym_4014
  refine ⟨?_, fun h => (InfiniteGalois.mem_range_algebraMap_iff_fixed z).2
    fun g => h g.toRingEquiv⟩
  rintro ⟨q, rfl⟩ g
  simp

def AuxNs99 (S : List aux_sym_4014) : Prop :=
  ∀ i ∈ List.range S.length.succ, ∃ q : ℚ, (q : aux_sym_4014) = (S.map fun w => (i : aux_sym_4014) - w).prod

theorem prod_eq_of_list_lem_6 (g : RingAut aux_sym_4014) (S : List aux_sym_4014) (i : ℕ) :
    g (S.map fun w => (i : aux_sym_4014) - w).prod = ((S.map g).map fun w => (i : aux_sym_4014) - w).prod := by
  simp [map_list_prod, Function.comp_def]

theorem AuxNs99.aux_sym_208 {S : List aux_sym_4014} (h : AuxNs99 S) (g : RingAut aux_sym_4014) {z : aux_sym_4014} (hz : z ∈ S) :
    g z ∈ S := by
  have d : ∀ L : List aux_sym_4014, (C 1 * (L.map fun w => X - C w).prod).natDegree ≤ L.length := fun L => by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_list_prod_le _).trans ?_)
    simp [Function.comp_def]
  have : C 1 * (S.map fun w => X - C w).prod = C 1 * ((S.map g).map fun w => X - C w).prod := by
    refine eq_of_degree_sub_lt_of_eval_index_eq (Finset.range (S.length + 1))
      (v := fun i : ℕ => (i : aux_sym_4014)) Nat.cast_injective.injOn ?_ fun i hi => ?_
    · refine lt_of_le_of_lt degree_le_natDegree ?_
      have := natDegree_sub_le (C 1 * (S.map fun w => X - C w).prod)
        (C 1 * ((S.map g).map fun w => X - C w).prod)
      have := d S
      have := d (S.map g)
      rw [List.length_map] at this
      rw [Finset.card_range, Nat.cast_lt]
      omega
    · rw [eval_prod_eq_of_list_lem, eval_prod_eq_of_list_lem, ← prod_eq_of_list_lem_6,
        (aux_iff_lem_1402 _).1 (h i (by simpa using hi))]
  have e := congrArg (eval (g z)) this
  rw [eval_prod_eq_of_list_lem, eval_prod_eq_of_list_lem, one_mul, one_mul,
    List.prod_eq_zero (l := (S.map g).map fun w => g z - w)
      (List.mem_map.2 ⟨g z, List.mem_map_of_mem hz, sub_self _⟩), List.prod_eq_zero_iff] at e
  obtain ⟨w, hw, e⟩ := List.mem_map.1 e
  rwa [sub_eq_zero.1 e]

theorem of_list_lem_57 {S : List aux_sym_4014} (hn : S.Nodup) (h : ∀ (g : RingAut aux_sym_4014), ∀ z ∈ S, g z ∈ S) :
    AuxNs99 S := fun i _ => (aux_iff_lem_1402 _).2 fun g => by
  rw [prod_eq_of_list_lem_6]
  refine (List.Perm.map _ ((List.perm_ext_iff_of_nodup (hn.map g.injective) hn).2
    fun z => ⟨fun hz => ?_, fun hz => ?_⟩)).prod_eq
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    exact h g w hw
  · exact List.mem_map.2 ⟨g.symm z, h g.symm z hz, g.apply_symm_apply z⟩

theorem iff_of_list_lem_11 {L : List aux_sym_4014} (h : ∀ (g : RingAut aux_sym_4014), ∀ z ∈ L, g z ∈ L) {x : aux_sym_4014} (hx : x ∈ L)
    (y : aux_sym_4014) : (∀ S ∈ L.sublists', AuxNs99 S → x ∈ S → y ∈ S) ↔ ∃ g : RingAut aux_sym_4014, g x = y := by
  classical
  constructor
  · intro H
    have m : ∀ z, z ∈ L.dedup.filter (fun z => decide (∃ g : RingAut aux_sym_4014, g x = z)) ↔
        ∃ g : RingAut aux_sym_4014, g x = z := fun z => by
      simp only [List.mem_filter, List.mem_dedup, decide_eq_true_eq]
      exact and_iff_right_of_imp fun ⟨g, hg⟩ => hg ▸ h g x hx
    refine (m y).1 (H _ (List.mem_sublists'.2 (List.filter_sublist.trans L.dedup_sublist))
      (of_list_lem_57 (L.nodup_dedup.filter _) fun g z hz => ?_) ((m x).2 ⟨1, rfl⟩))
    obtain ⟨g', rfl⟩ := (m z).1 hz
    exact (m _).2 ⟨g * g', rfl⟩
  · rintro ⟨g, rfl⟩ S - hS hx
    exact hS.aux_sym_208 g hx

theorem aux_lem_7174 (g : RingAut aux_sym_4014) (f : List aux_sym_4014) (N : ℕ) : ev (f.map g) N = g (ev f N) := by
  simp only [ev, finset_list_eq_lem_6, map_sum, List.length_map, map_mul, map_pow, map_natCast]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Finset.mem_range.1 hi]

theorem aux_lem_1681 (T : List (List aux_sym_4014)) (aux_sym_7479 : List aux_sym_4014) :
    ∃ N : ℕ, ∀ t ∈ T, t.length = aux_sym_7479.length → ev t N = ev aux_sym_7479 N → t = aux_sym_7479 := by
  have : ∀ t : List aux_sym_4014, {N : ℕ | t.length = aux_sym_7479.length ∧ ev t N = ev aux_sym_7479 N ∧ t ≠ aux_sym_7479}.Finite := by
    intro t
    by_cases h : aux_sym_5331 t - aux_sym_5331 aux_sym_7479 = 0
    · refine Set.finite_empty.subset fun N ⟨h1, _, h3⟩ => h3 ?_
      refine List.ext_getElem h1 fun i a b => ?_
      rw [← List.getD_eq_getElem _ 0 a, ← List.getD_eq_getElem _ 0 b, ← coeff_lem_57, ← coeff_lem_57,
        sub_eq_zero.1 h]
    · refine ((finite_setOfPred_isRoot h).preimage
        (f := fun N : ℕ => (N : aux_sym_4014)) Nat.cast_injective.injOn).subset fun N ⟨_, h2, _⟩ => ?_
      simp [eval_eq_lem_125, h2]
  obtain ⟨N, hN⟩ := ((List.finite_toSet T).biUnion fun t _ => this t).exists_notMem
  refine ⟨N, fun t ht h1 h2 => by_contra fun h3 => hN (Set.mem_biUnion ht ⟨h1, h2, h3⟩)⟩

variable [Primcodable aux_sym_4014] [ComputableClass] {A : Type} [Primcodable A]

theorem eq_of_computable_lem_7 {z : A → aux_sym_4014} (hz : Computable z) : ComputablePred fun a => ∃ q : ℚ, (q : aux_sym_4014) = z a := by
  obtain ⟨S, h1, h2⟩ := computable_list_iff_lem_7
  refine aux_lem_18339 (p := fun z : aux_sym_4014 => ∃ q : ℚ, (q : aux_sym_4014) = z) (ComputablePred.of_eq
    (p := fun z : aux_sym_4014 => ∃ n ∈ aux_sym_7730.aux_sym_4728 (S [z]).2, ∃ d ∈ aux_sym_7730.aux_sym_4728 (S [z]).2, z = (n : aux_sym_4014) / d)
    (by h_step_26065) fun z => ⟨?_, ?_⟩) hz
  · rintro ⟨n, -, d, -, rfl⟩
    exact ⟨n / d, by simp⟩
  · rintro ⟨q, rfl⟩
    exact aux_eq_lem_4344 (((h2 _).2 _).1 ((h2 _).1 _ (by simp)))

theorem of_computable_list_lem_4 {S : A → List aux_sym_4014} (hS : Computable S) : ComputablePred fun a => AuxNs99 (S a) := by
  refine mem_of_computable_list_lem ?_ (aux_lem_230 (aux_decl_289 (aux_decl_250 hS)))
  refine eq_of_computable_lem_7 ?_
  fun_prop

theorem eq_of_computable_lem_5 {x y : A → aux_sym_4014} (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => ∃ g : RingAut aux_sym_4014, g (x a) = y a := by
  obtain ⟨S, h1, h2⟩ := computable_list_iff_lem_7
  refine ComputablePred.of_eq
    (p := fun a => ∀ T ∈ (S [x a]).1.sublists', AuxNs99 T → x a ∈ T → y a ∈ T) ?_ fun a =>
    iff_of_list_lem_11 (fun g z hz => ((h2 _).2 _).2 (aux_mem_lem_1816 g (((h2 _).2 _).1 hz)))
      ((h2 _).1 _ (by simp)) _
  refine mem_of_computable_list_lem ?_ (by fun_prop)
  refine aux_lem_13042 (of_computable_list_lem_4 ?_) ?_
  all_goals h_step_26065

theorem aux_lem_26308 : listDef_9 := by
  obtain ⟨S, h1, h2⟩ := computable_list_iff_lem_7
  obtain ⟨N, aux_sym_5336, aux_sym_5555⟩ := aux_lem_6996 (r := fun (x : List aux_sym_4014 × List aux_sym_4014) (N : ℕ) =>
    ∀ t ∈ aux_sym_6779 (S x.1).1 x.1.length, t.length = x.2.length → ev t N = ev x.2 N → t = x.2)
    (by h_step_26065) fun x => aux_lem_1681 _ _
  refine ComputablePred.of_eq (p := fun x : List aux_sym_4014 × List aux_sym_4014 => x.1.length = x.2.length ∧
    ∃ g : RingAut aux_sym_4014, g (ev x.1 (N x)) = ev x.2 (N x))
    (aux_lem_30575 (by h_step_26065) (eq_of_computable_lem_5 (by fun_prop) (by fun_prop))) fun x => ⟨?_, ?_⟩
  · rintro ⟨h, g, hg⟩
    refine ⟨g, aux_sym_5555 x _ (iff_of_list_lem_9.2 ⟨by simp, fun a ha => ?_⟩) (by simpa using h)
      ((aux_lem_7174 _ _ _).trans hg)⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
    exact ((h2 _).2 _).2 (aux_mem_lem_1816 g (((h2 _).2 _).1 ((h2 _).1 z hz)))
  · rintro ⟨g, hg⟩
    exact ⟨by simp [← hg], g, by rw [← aux_lem_7174, hg]⟩

end aux_sym_9224.AuxNs810

namespace aux_sym_9224

theorem aux_lem_26308 [Primcodable aux_sym_4014] [aux_sym_7783.ComputableClass] : listDef_9 :=
  AuxNs810.aux_lem_26308

end aux_sym_9224
