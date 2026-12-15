import Proofs.LinearRecurrence.LinearRecurrenceNs24ComputableIff14

namespace LinearRecurrenceNs142.LinearRecurrenceNs24

open LinearRecurrenceNatNs8 Polynomial
open ArtinGaloisNs1542

theorem artin_galois_exists_lem_252 {b : ℕ} {q : ℚ} (h : (q : AlgebraicNumbers) ∈ CoreArithmeticNs1004 b) :
    ∃ n ∈ CoreArithmeticInjNs2.computable_eq_lem_550 b, ∃ d ∈ CoreArithmeticInjNs2.computable_eq_lem_550 b, (q : AlgebraicNumbers) = (n : AlgebraicNumbers) / d := by
  obtain ⟨g, h0, -, h2, h3⟩ := h
  by_cases hq : q = 0
  · exact ⟨0, CoreArithmeticInjNs2.core_arithmetic_iff_lem_354.2 (by simp), 0, CoreArithmeticInjNs2.core_arithmetic_iff_lem_354.2 (by simp), by simp [hq]⟩
  have h4 : aeval q g = 0 := by
    apply (algebraMap ℚ AlgebraicNumbers).injective
    rw [← aeval_algebraMap_apply, map_zero]
    exact h3
  obtain ⟨f, hf, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g h0 0
  generalize rootMultiplicity 0 g = k at hf
  simp only [map_zero, sub_zero, X_dvd_iff] at hf hn
  have h5 : aeval q f = 0 := by simpa [hf, hq] using h4
  have e1 : f.coeff 0 = g.coeff k := by simpa [hf] using (coeff_X_pow_mul f k 0).symm
  refine ⟨IsFractionRing.num ℤ q, CoreArithmeticInjNs2.core_arithmetic_iff_lem_354.2 ?_, IsFractionRing.den ℤ q, CoreArithmeticInjNs2.core_arithmetic_iff_lem_354.2 ?_, ?_⟩
  · exact (Int.natAbs_le_of_dvd_ne_zero (num_dvd_of_is_root h5) hn).trans (e1 ▸ h2 k)
  · exact (Int.natAbs_le_of_dvd_ne_zero (den_dvd_of_is_root h4)
      (leadingCoeff_ne_zero.2 h0)).trans (h2 _)
  · have := congrArg (Rat.cast : ℚ → AlgebraicNumbers) (IsFractionRing.mk'_num_den' ℤ q)
    simpa using this.symm

theorem artin_galois_eq_lem_6868 (z : AlgebraicNumbers) : (∃ q : ℚ, (q : AlgebraicNumbers) = z) ↔ ∀ g : RingAut AlgebraicNumbers, g z = z := by
  have : IsAlgClosure ℚ AlgebraicNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgebraicNumbers := IsAlgClosure.isGalois ℚ AlgebraicNumbers
  refine ⟨?_, fun h => (InfiniteGalois.mem_range_algebraMap_iff_fixed z).2
    fun g => h g.toRingEquiv⟩
  rintro ⟨q, rfl⟩ g
  simp

def CoreArithmeticNs50 (S : List AlgebraicNumbers) : Prop :=
  ∀ i ∈ List.range S.length.succ, ∃ q : ℚ, (q : AlgebraicNumbers) = (S.map fun w => (i : AlgebraicNumbers) - w).prod

theorem artin_galois_eq_lem_3356 (g : RingAut AlgebraicNumbers) (S : List AlgebraicNumbers) (i : ℕ) :
    g (S.map fun w => (i : AlgebraicNumbers) - w).prod = ((S.map g).map fun w => (i : AlgebraicNumbers) - w).prod := by
  simp [map_list_prod, Function.comp_def]

theorem CoreArithmeticNs50.convex_measure_mem_lem_12 {S : List AlgebraicNumbers} (h : CoreArithmeticNs50 S) (g : RingAut AlgebraicNumbers) {z : AlgebraicNumbers} (hz : z ∈ S) :
    g z ∈ S := by
  have d : ∀ L : List AlgebraicNumbers, (C 1 * (L.map fun w => X - C w).prod).natDegree ≤ L.length := fun L => by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_list_prod_le _).trans ?_)
    simp [Function.comp_def]
  have : C 1 * (S.map fun w => X - C w).prod = C 1 * ((S.map g).map fun w => X - C w).prod := by
    refine eq_of_degree_sub_lt_of_eval_index_eq (Finset.range (S.length + 1))
      (v := fun i : ℕ => (i : AlgebraicNumbers)) Nat.cast_injective.injOn ?_ fun i hi => ?_
    · refine lt_of_le_of_lt degree_le_natDegree ?_
      have := natDegree_sub_le (C 1 * (S.map fun w => X - C w).prod)
        (C 1 * ((S.map g).map fun w => X - C w).prod)
      have := d S
      have := d (S.map g)
      rw [List.length_map] at this
      rw [Finset.card_range, Nat.cast_lt]
      omega
    · rw [artin_galois_eq_lem_22, artin_galois_eq_lem_22, ← artin_galois_eq_lem_3356,
        (artin_galois_eq_lem_6868 _).1 (h i (by simpa using hi))]
  have e := congrArg (eval (g z)) this
  rw [artin_galois_eq_lem_22, artin_galois_eq_lem_22, one_mul, one_mul,
    List.prod_eq_zero (l := (S.map g).map fun w => g z - w)
      (List.mem_map.2 ⟨g z, List.mem_map_of_mem hz, sub_self _⟩), List.prod_eq_zero_iff] at e
  obtain ⟨w, hw, e⟩ := List.mem_map.1 e
  rwa [sub_eq_zero.1 e]

theorem artin_galois_prop_lem_2782 {S : List AlgebraicNumbers} (hn : S.Nodup) (h : ∀ (g : RingAut AlgebraicNumbers), ∀ z ∈ S, g z ∈ S) :
    CoreArithmeticNs50 S := fun i _ => (artin_galois_eq_lem_6868 _).2 fun g => by
  rw [artin_galois_eq_lem_3356]
  refine (List.Perm.map _ ((List.perm_ext_iff_of_nodup (hn.map g.injective) hn).2
    fun z => ⟨fun hz => ?_, fun hz => ?_⟩)).prod_eq
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    exact h g w hw
  · exact List.mem_map.2 ⟨g.symm z, h g.symm z hz, g.apply_symm_apply z⟩

theorem deg_lt_of_finrank_lem {L : List AlgebraicNumbers} (h : ∀ (g : RingAut AlgebraicNumbers), ∀ z ∈ L, g z ∈ L) {x : AlgebraicNumbers} (hx : x ∈ L)
    (y : AlgebraicNumbers) : (∀ S ∈ L.sublists', CoreArithmeticNs50 S → x ∈ S → y ∈ S) ↔ ∃ g : RingAut AlgebraicNumbers, g x = y := by
  classical
  constructor
  · intro H
    have m : ∀ z, z ∈ L.dedup.filter (fun z => decide (∃ g : RingAut AlgebraicNumbers, g x = z)) ↔
        ∃ g : RingAut AlgebraicNumbers, g x = z := fun z => by
      simp only [List.mem_filter, List.mem_dedup, decide_eq_true_eq]
      exact and_iff_right_of_imp fun ⟨g, hg⟩ => hg ▸ h g x hx
    refine (m y).1 (H _ (List.mem_sublists'.2 (List.filter_sublist.trans L.dedup_sublist))
      (artin_galois_prop_lem_2782 (L.nodup_dedup.filter _) fun g z hz => ?_) ((m x).2 ⟨1, rfl⟩))
    obtain ⟨g', rfl⟩ := (m z).1 hz
    exact (m _).2 ⟨g * g', rfl⟩
  · rintro ⟨g, rfl⟩ S - hS hx
    exact hS.convex_measure_mem_lem_12 g hx

theorem witt_subspace_eq_lem_746 (g : RingAut AlgebraicNumbers) (f : List AlgebraicNumbers) (N : ℕ) : ev (f.map g) N = g (ev f N) := by
  simp only [ev, sum_mem_lem_1318, map_sum, List.length_map, map_mul, map_pow, map_natCast]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Finset.mem_range.1 hi]

theorem card_dvd_lem (T : List (List AlgebraicNumbers)) (artinGaloisDef_1116 : List AlgebraicNumbers) :
    ∃ N : ℕ, ∀ t ∈ T, t.length = artinGaloisDef_1116.length → ev t N = ev artinGaloisDef_1116 N → t = artinGaloisDef_1116 := by
  have : ∀ t : List AlgebraicNumbers, {N : ℕ | t.length = artinGaloisDef_1116.length ∧ ev t N = ev artinGaloisDef_1116 N ∧ t ≠ artinGaloisDef_1116}.Finite := by
    intro t
    by_cases h : matrix_linear_eq_of_mvpoly_poly_lem_274 t - matrix_linear_eq_of_mvpoly_poly_lem_274 artinGaloisDef_1116 = 0
    · refine Set.finite_empty.subset fun N ⟨h1, _, h3⟩ => h3 ?_
      refine List.ext_getElem h1 fun i a b => ?_
      rw [← List.getD_eq_getElem _ 0 a, ← List.getD_eq_getElem _ 0 b, ← coeff_nat_deg_le_lem_106, ← coeff_nat_deg_le_lem_106,
        sub_eq_zero.1 h]
    · refine ((finite_setOfPred_isRoot h).preimage
        (f := fun N : ℕ => (N : AlgebraicNumbers)) Nat.cast_injective.injOn).subset fun N ⟨_, h2, _⟩ => ?_
      simp [artin_galois_eq_lem_9922, h2]
  obtain ⟨N, hN⟩ := ((List.finite_toSet T).biUnion fun t _ => this t).exists_notMem
  refine ⟨N, fun t ht h1 h2 => by_contra fun h3 => hN (Set.mem_biUnion ht ⟨h1, h2, h3⟩)⟩

variable [Primcodable AlgebraicNumbers] [ComputableTypeclass] {A : Type} [Primcodable A]

theorem artin_galois_eq_of_computable_lem_4 {z : A → AlgebraicNumbers} (hz : Computable z) : ComputablePred fun a => ∃ q : ℚ, (q : AlgebraicNumbers) = z a := by
  obtain ⟨S, h1, h2⟩ := computable_iff_lem_20
  refine computable_eq_lem_722 (p := fun z : AlgebraicNumbers => ∃ q : ℚ, (q : AlgebraicNumbers) = z) (ComputablePred.of_eq
    (p := fun z : AlgebraicNumbers => ∃ n ∈ CoreArithmeticInjNs2.computable_eq_lem_550 (S [z]).2, ∃ d ∈ CoreArithmeticInjNs2.computable_eq_lem_550 (S [z]).2, z = (n : AlgebraicNumbers) / d)
    (by tac_step_14) fun z => ⟨?_, ?_⟩) hz
  · rintro ⟨n, -, d, -, rfl⟩
    exact ⟨n / d, by simp⟩
  · rintro ⟨q, rfl⟩
    exact artin_galois_exists_lem_252 (((h2 _).2 _).1 ((h2 _).1 _ (by simp)))

theorem computable_exists_lem_30 {S : A → List AlgebraicNumbers} (hS : Computable S) : ComputablePred fun a => CoreArithmeticNs50 (S a) := by
  refine computable_mem_lem_4 ?_ (computable_eq_lem_14 (computable_eq_lem_30 (computable_eq_lem_26 hS)))
  refine artin_galois_eq_of_computable_lem_4 ?_
  fun_prop

theorem artin_galois_eq_of_computable_lem {x y : A → AlgebraicNumbers} (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => ∃ g : RingAut AlgebraicNumbers, g (x a) = y a := by
  obtain ⟨S, h1, h2⟩ := computable_iff_lem_20
  refine ComputablePred.of_eq
    (p := fun a => ∀ T ∈ (S [x a]).1.sublists', CoreArithmeticNs50 T → x a ∈ T → y a ∈ T) ?_ fun a =>
    deg_lt_of_finrank_lem (fun g z hz => ((h2 _).2 _).2 (artin_galois_mem_lem_904 g (((h2 _).2 _).1 hz)))
      ((h2 _).1 _ (by simp)) _
  refine computable_mem_lem_4 ?_ (by fun_prop)
  refine computable_iff_lem_10 (computable_exists_lem_30 ?_) ?_
  all_goals tac_step_14

theorem artin_galois_eq_lem_8308 : IsComputableExistsPred4 := by
  obtain ⟨S, h1, h2⟩ := computable_iff_lem_20
  obtain ⟨N, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := core_arithmetic_exists_lem_312 (r := fun (x : List AlgebraicNumbers × List AlgebraicNumbers) (N : ℕ) =>
    ∀ t ∈ IsLinearRecurrenceIffPred (S x.1).1 x.1.length, t.length = x.2.length → ev t N = ev x.2 N → t = x.2)
    (by tac_step_14) fun x => card_dvd_lem _ _
  refine ComputablePred.of_eq (p := fun x : List AlgebraicNumbers × List AlgebraicNumbers => x.1.length = x.2.length ∧
    ∃ g : RingAut AlgebraicNumbers, g (ev x.1 (N x)) = ev x.2 (N x))
    (computable_eq_lem_1214 (by tac_step_14) (artin_galois_eq_of_computable_lem (by fun_prop) (by fun_prop))) fun x => ⟨?_, ?_⟩
  · rintro ⟨h, g, hg⟩
    refine ⟨g, linear_recurrence_eq_lem_500 x _ (linear_recurrence_iff_lem_106.2 ⟨by simp, fun a ha => ?_⟩) (by simpa using h)
      ((witt_subspace_eq_lem_746 _ _ _).trans hg)⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
    exact ((h2 _).2 _).2 (artin_galois_mem_lem_904 g (((h2 _).2 _).1 ((h2 _).1 z hz)))
  · rintro ⟨g, hg⟩
    exact ⟨by simp [← hg], g, by rw [← witt_subspace_eq_lem_746, hg]⟩

end LinearRecurrenceNs142.LinearRecurrenceNs24

namespace LinearRecurrenceNs142

theorem artin_galois_eq_lem_8308 [Primcodable AlgebraicNumbers] [LinearRecurrenceNatNs8.ComputableTypeclass] : IsComputableExistsPred4 :=
  LinearRecurrenceNs24.artin_galois_eq_lem_8308

end LinearRecurrenceNs142
