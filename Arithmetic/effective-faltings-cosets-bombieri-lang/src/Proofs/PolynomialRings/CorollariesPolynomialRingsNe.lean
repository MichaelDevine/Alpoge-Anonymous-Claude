module
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart6

@[expose] public section

noncomputable section

namespace Corollaries

open MvPolynomial WittSubspaceNs82

namespace CombinatoricsGraphPointsNs

variable {F : Type} [Field F] {d : ℕ} (f : CombinatoricsGraphPointsNs F d) (β : F)

def IsPolynomialRingsNeZeroPred32 (i : ℕ) (a : AlgebraicClosure F) : Prop :=
  aeval ![a, 1] (f.mvpolyPolyDef_956 β i) = 0 ∧ ∀ s < i, aeval ![a, 1] (f.mvpolyPolyDef_956 β s) ≠ 0

def IsDerivNeZeroPred (i : ℕ) (a : AlgebraicClosure F) : Prop :=
  f.IsPolynomialRingsNeZeroPred32 β i a ∧ aeval ![a, 1] (pderiv 0 (f.mvpolyPolyDef_956 β i)) ≠ 0

theorem polynomial_rings_eq_lem_1246 {i j : ℕ} {a : AlgebraicClosure F} (hi : f.IsPolynomialRingsNeZeroPred32 β i a)
    (hj : f.IsPolynomialRingsNeZeroPred32 β j a) : i = j := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hj.2 i h hi.1
  · exact hi.2 j h hj.1

theorem polynomial_rings_exists_lem_42 {E : Set (AlgebraicClosure F)} (hE : E.Finite) :
    ∃ L, ∀ i ≥ L, ∀ a ∈ E, ¬ f.IsPolynomialRingsNeZeroPred32 β i a := by
  have hfin : {i | ∃ a ∈ E, f.IsPolynomialRingsNeZeroPred32 β i a}.Finite := by
    refine (hE.biUnion fun a _ => Set.Subsingleton.finite (s := {i | f.IsPolynomialRingsNeZeroPred32 β i a})
      fun i hi j hj => f.polynomial_rings_eq_lem_1246 β hi hj).subset ?_
    rintro i ⟨a, ha, h⟩
    exact Set.mem_biUnion ha h
  obtain ⟨L, hL⟩ := hfin.bddAbove
  exact ⟨L + 1, fun i hi a ha h => by have := hL ⟨a, ha, h⟩; omega⟩


theorem polynomial_rings_eq_lem_4712 (k : ℕ) (x : Fin 2 → F) :
    algebraMap F (AlgebraicClosure F) ∘ (f.apply^[k] x) = f.abelianHeightsDef_250^[k] (algebraMap F _ ∘ x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    funext e
    simp only [Function.comp_apply, apply, abelianHeightsDef_250]
    rw [MvPolynomial.aeval_algebraMap_apply]
    rfl

theorem polynomial_rings_eq_lem_790 (s k : ℕ) (x : Fin 2 → AlgebraicClosure F) :
    aeval (f.abelianHeightsDef_250^[k] x) (f.mvpolyPolyDef_956 β s) = aeval x (f.mvpolyPolyDef_956 β (s + k)) := by
  rw [polynomial_rings_eq_lem_3530, aeval_bind₁, polynomial_rings_eq_lem_5664]

theorem polynomial_rings_exists_lem_636 : ∃ L, ∀ i ≥ L, ∀ k, (f.apply^[k] ![β, 1]) 1 ≠ 0 →
    ¬ f.IsPolynomialRingsNeZeroPred32 β i (algebraMap F _ (mvpoly_poly_finrank_eq_zero_lem (f.apply^[k] ![β, 1]))) := by
  set b : Fin 2 → AlgebraicClosure F := ![algebraMap F _ β, 1] with hb
  have key : ∀ i k, (f.apply^[k] ![β, 1]) 1 ≠ 0 →
      f.IsPolynomialRingsNeZeroPred32 β i (algebraMap F _ (mvpoly_poly_finrank_eq_zero_lem (f.apply^[k] ![β, 1]))) →
      aeval b (f.mvpolyPolyDef_956 β (i + k)) = 0 ∧ ∀ s < i, aeval b (f.mvpolyPolyDef_956 β (s + k)) ≠ 0 := by
    intro i k hk h
    have hz : f.abelianHeightsDef_250^[k] b = algebraMap F _ ∘ (f.apply^[k] ![β, 1]) := by
      rw [polynomial_rings_eq_lem_4712]
      congr 1
      funext e
      fin_cases e <;> simp [hb]
    have matrix_linear_eq_lem_13028 : (f.abelianHeightsDef_250^[k] b) 1 ≠ 0 := by simpa [hz] using hk
    have h_step_hyp_31130 : f.abelianHeightsDef_250^[k] b = (f.abelianHeightsDef_250^[k] b) 1 •
        ![algebraMap F _ (mvpoly_poly_finrank_eq_zero_lem (f.apply^[k] ![β, 1])), 1] := by
      rw [hz]
      funext e
      fin_cases e
      · simp only [Function.comp_apply, mvpoly_poly_finrank_eq_zero_lem, map_div₀, Pi.smul_apply, smul_eq_mul]
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        field_simp [by simpa using hk]
      · simp
    have mvpoly_poly_supp_mem_lem_114 : ∀ s, aeval b (f.mvpolyPolyDef_956 β (s + k)) = (f.abelianHeightsDef_250^[k] b) 1 ^ d ^ s *
        aeval ![algebraMap F _ (mvpoly_poly_finrank_eq_zero_lem (f.apply^[k] ![β, 1])), 1] (f.mvpolyPolyDef_956 β s) := by
      intro s
      rw [← polynomial_rings_eq_lem_790, ← polynomial_rings_eq_of_mvpoly_poly_lem_662
        (f.polynomial_rings_prop_lem_1546 β s), ← h_step_hyp_31130]
    exact ⟨by rw [mvpoly_poly_supp_mem_lem_114, h.1, mul_zero], fun s hs => by
      rw [mvpoly_poly_supp_mem_lem_114]
      exact mul_ne_zero (pow_ne_zero _ matrix_linear_eq_lem_13028) (h.2 s hs)⟩
  by_cases hper : ∃ m, 1 ≤ m ∧ aeval b (f.mvpolyPolyDef_956 β m) = 0
  · obtain ⟨m, hm1, hm⟩ := hper
    have hy : f.abelianHeightsDef_250^[m] b = (f.abelianHeightsDef_250^[m] b) 1 • b := by
      have hT := hm
      rw [show m = 0 + m by simp, ← polynomial_rings_eq_lem_790] at hT
      simp only [mvpolyPolyDef_956, mvpolyPolyMvpolyDef_16, map_sub, map_mul, aeval_X, aeval_C] at hT
      funext e
      fin_cases e
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, hb,
          Matrix.cons_val_zero]
        linear_combination hT
      · simp [hb]
    have hmul : ∀ q, aeval b (f.mvpolyPolyDef_956 β (q * m)) = 0 := by
      intro q
      induction q with
      | zero => simp [hb, mvpolyPolyDef_956, mvpolyPolyMvpolyDef_16]
      | succ q ih =>
        rw [Nat.succ_mul, ← polynomial_rings_eq_lem_790, hy,
          polynomial_rings_eq_of_mvpoly_poly_lem_662 (f.polynomial_rings_prop_lem_1546 β _), ih, mul_zero]
    refine ⟨m + 1, fun i hi k hk h => ?_⟩
    obtain ⟨-, artin_galois_exists_of_submodule_matrix_lem⟩ := key i k hk h
    have h1 : k < k / m * m + m := Nat.lt_div_mul_add (by omega)
    have h2 : k / m * m ≤ k := Nat.div_mul_le_self k m
    refine artin_galois_exists_of_submodule_matrix_lem ((k / m + 1) * m - k) (by rw [Nat.succ_mul]; omega) ?_
    rw [show (k / m + 1) * m - k + k = (k / m + 1) * m by rw [Nat.succ_mul]; omega]
    exact hmul _
  · push Not at hper
    exact ⟨1, fun i hi k hk h => hper (i + k) (by omega) (key i k hk h).1⟩

theorem poly_coprime_le_of_card_lem {i D : ℕ} {s : Finset (AlgebraicClosure F)}
    (hs : ∀ a ∈ s, f.IsDerivNeZeroPred β i a) (hD : D ≤ s.card) (coeff_ne_zero_of_val_lem : s.Nonempty)
    (h_mem_hyp_1448 : ∀ k, (f.apply^[k] ![β, 1]) 1 ≠ 0 →
      ¬ f.IsPolynomialRingsNeZeroPred32 β i (algebraMap F _ (mvpoly_poly_finrank_eq_zero_lem (f.apply^[k] ![β, 1])))) :
    ∃ g h : Polynomial F, D ≤ g.natDegree ∧ f.IsCoprimeSeparablePolyNeZeroPred β i g ∧
      polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β i) = g * h ∧ IsCoprime g h := by
  classical
  set P := polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β i) with h_step_hyp_50862
  set Q := Polynomial.derivative P * ∏ s ∈ Finset.range i, polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β s) with h_step_hyp_55996
  have hQ : ∀ a : AlgebraicClosure F, Polynomial.aeval a Q ≠ 0 ↔
      Polynomial.aeval a (Polynomial.derivative P) ≠ 0 ∧
        ∀ s < i, Polynomial.aeval a (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β s)) ≠ 0 := fun a => by
    simp [h_step_hyp_55996, Finset.prod_ne_zero_iff]
  obtain ⟨a₀, ha₀⟩ := coeff_ne_zero_of_val_lem
  have hP0 : P ≠ 0 := fun h => (hs a₀ ha₀).2 (by
    rw [← abelian_heights_eq_lem_876, ← poly_deriv_eq_of_mvpoly_lem_2, ← h_step_hyp_50862, h]; simp)
  set g := ((UniqueFactorizationMonoid.normalizedFactors P).filter fun q => IsCoprime q Q).prod
    with h_step_hyp_50890
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ a : AlgebraicClosure F, Polynomial.aeval a g = 0 ↔
      Polynomial.aeval a P = 0 ∧ Polynomial.aeval a Q ≠ 0 := fun a => by
    rw [h_step_hyp_50890, map_multiset_prod, Multiset.prod_eq_zero_iff]
    constructor
    · rintro hmem
      obtain ⟨q, hq, hqa⟩ := Multiset.mem_map.1 hmem
      obtain ⟨hq, hcop⟩ := Multiset.mem_filter.1 hq
      refine ⟨Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero
        (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq) hqa, ?_⟩
      exact ((Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F (AlgebraicClosure F) q
        Q).1 hcop a).resolve_left (not_not.mpr hqa)
    · rintro ⟨hPa, hQa⟩
      have mvpoly_poly_tot_deg_le_lem_206 : Polynomial.aeval a (UniqueFactorizationMonoid.normalizedFactors P).prod = 0 :=
        Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero
          (UniqueFactorizationMonoid.prod_normalizedFactors hP0).symm.dvd hPa
      rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at mvpoly_poly_tot_deg_le_lem_206
      obtain ⟨q, hq, hqa⟩ := Multiset.mem_map.1 mvpoly_poly_tot_deg_le_lem_206
      have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
      have hcop : IsCoprime q Q := (Irreducible.coprime_iff_not_dvd hirr).2 fun hdvd =>
        hQa (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hqa)
      exact Multiset.mem_map.2 ⟨q, Multiset.mem_filter.2 ⟨hq, hcop⟩, hqa⟩
  have hmonic : g.Monic := by
    rw [h_step_hyp_50890, ← Multiset.map_id' (Multiset.filter _ _)]
    refine Polynomial.monic_multiset_prod_of_monic _ _ fun q hq => ?_
    have hq := (Multiset.mem_filter.1 hq).1
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor q hq]
    exact Polynomial.monic_normalize
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).ne_zero
  obtain ⟨h, hgh⟩ : g ∣ P := (Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)).trans
    (UniqueFactorizationMonoid.prod_normalizedFactors hP0).dvd
  have hderiv : ∀ a : AlgebraicClosure F, Polynomial.aeval a g = 0 →
      Polynomial.aeval a (Polynomial.derivative g) * Polynomial.aeval a h ≠ 0 := fun a ha => by
    have := ((hQ a).1 ((witt_subspace_prop_of_mvpoly_poly_lem_138 a).1 ha).2).1
    rwa [hgh, Polynomial.derivative_mul, map_add, map_mul, map_mul, ha, zero_mul,
      add_zero] at this
  have hcop : ∀ p : Polynomial F, (∀ a : AlgebraicClosure F, Polynomial.aeval a g = 0 →
      Polynomial.aeval a p ≠ 0) → IsCoprime g p := fun p hp =>
    (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F (AlgebraicClosure F) g p).2 fun a =>
      (em (Polynomial.aeval a g = 0)).elim (fun ha => Or.inr (hp a ha)) Or.inl
  refine ⟨g, h, ?_, ⟨hmonic, ?_, ⟨h, hgh⟩, fun t ht => ?_, fun k hk hc => ?_⟩, hgh, ?_⟩
  · refine hD.trans ((Finset.card_le_card
      (t := (g.map (algebraMap F (AlgebraicClosure F))).roots.toFinset) fun a ha => ?_).trans
      ((Multiset.toFinset_card_le _).trans ?_))
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots', Polynomial.IsRoot.def,
        Polynomial.eval_map_algebraMap]
      refine ⟨Polynomial.map_ne_zero hmonic.ne_zero, (witt_subspace_prop_of_mvpoly_poly_lem_138 a).2 ⟨?_, (hQ a).2 ⟨?_, ?_⟩⟩⟩
      · rw [h_step_hyp_50862, abelian_heights_eq_lem_876]
        exact (hs a ha).1.1
      · rw [h_step_hyp_50862, poly_deriv_eq_of_mvpoly_lem_2, abelian_heights_eq_lem_876]
        exact (hs a ha).2
      · intro t ht
        rw [abelian_heights_eq_lem_876]
        exact (hs a ha).1.2 t ht
    · exact (Polynomial.card_roots' _).trans (Polynomial.natDegree_map _).le
  · exact hcop _ fun a ha => left_ne_zero_of_mul (hderiv a ha)
  · exact hcop _ fun a ha => ((hQ a).1 ((witt_subspace_prop_of_mvpoly_poly_lem_138 a).1 ha).2).2 t ht
  · apply h_mem_hyp_1448 k hk
    have hz : Polynomial.aeval (algebraMap F (AlgebraicClosure F)
        (mvpoly_poly_finrank_eq_zero_lem (f.apply^[k] ![β, 1]))) g = 0 := by
      rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, hc, map_zero]
    obtain ⟨hPa, hQa⟩ := (witt_subspace_prop_of_mvpoly_poly_lem_138 _).1 hz
    refine ⟨by rwa [h_step_hyp_50862, abelian_heights_eq_lem_876] at hPa, fun t ht => ?_⟩
    rw [← abelian_heights_eq_lem_876]
    exact ((hQ _).1 hQa).2 t ht
  · exact hcop _ fun a ha => right_ne_zero_of_mul (hderiv a ha)

end CombinatoricsGraphPointsNs

end Corollaries
