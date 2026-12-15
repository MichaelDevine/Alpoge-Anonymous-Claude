import Proofs.CombinatoricsGraph.ArtinGaloisNs2428MatrixDetExists
import Proofs.ArtinGalois.ArtinGaloisNs2428IffIdealPrime

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042.ArtinGaloisNs2428
open MvPolynomial IntermediateField MatrixLinearSysNs
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {O V : ValuationSubring Ω} {E : IntermediateField k Ω} {m : ℕ}

abbrev card_abs_prod_le_lem (E : IntermediateField k Ω) (O : ValuationSubring Ω) (w : ι → Ω) : Subalgebra k Ω :=
  Algebra.adjoin k (((E : Set Ω) ∩ O) ∪ Set.range w)

theorem val_iff_lem_476 {a : Ω} : V.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ V :=
  V.mem_nonunits_iff.symm.trans V.mem_nonunits_iff_or
theorem tensor_liouville_eq_zero_lem_2 {a : Ω} (h : a ∈ V) (h' : ¬ V.valuation a < 1) : V.valuation a = 1 :=
  le_antisymm ((V.valuation_le_one_iff a).2 h) (not_lt.1 h')
theorem val_lt_lem_310 {a b : Ω} (h : V.valuation a < 1) (h' : b ∈ V) : V.valuation (a * b) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff b).2 h')).trans_lt h
theorem mvpoly_poly_ideal_mem_lem_24 {t : ι → Ω} (hO : Over k O) (ht : ∀ i, t i ∈ O) (P : MvPolynomial ι k) : aeval t P ∈ O :=
  matrix_linear_mem_lem_26 hO ht (polynomial_rings_mem_of_mvpoly_poly_lem_116 t P)
theorem val_eq_of_mvpoly_poly_lem {x : ι → Ω} {D : Ideal (MvPolynomial ι k)} (h : IsMvpolyPolyPropPred34 O x D) {g} (hg : g ∉ D) :
    O.valuation (aeval x g) = 1 := tensor_liouville_eq_zero_lem_2 (mvpoly_poly_ideal_mem_lem_24 h.1 h.2.1 g) fun e => hg ((h.2.2 g).2 e)
theorem val_lt_of_mvpoly_poly_lem_6 {x : ι → Ω} (hx : ∀ i, x i ∈ O) {P : MvPolynomial ι Ω} (h : ∀ α, O.valuation (P.coeff α) < 1) :
    O.valuation (eval x P) < 1 := by
  rw [eval_eq]
  exact O.valuation.map_sum_lt one_ne_zero fun α _ => val_lt_lem_310 (h α) (prod_mem fun i _ => pow_mem (hx i) _)
theorem mvpoly_poly_coeff_lt_lem_18 {w : ι → Ω} : IsMvpolyPolyCoeffLtPred6 V E w ↔ ∀ Q : MvPolynomial ι Ω, MatrixLinearNs730 Q E → MatrixLinearNs730 Q V →
    V.valuation (eval w Q) < 1 → ∀ α, V.valuation (Q.coeff α) < 1 := by
  constructor
  · intro h Q h1 h2 h3 α
    obtain ⟨Q, rfl⟩ := mvpoly_poly_eq_lem_914.1 h1
    rw [coeff_map]
    exact h Q (fun α => by have := h2 α; rwa [coeff_map] at this) (by rwa [matrix_linear_iff_of_mvpoly_poly_lem_4] at h3) α
  · intro h Q h1 h2 α
    have := h _ (mvpoly_poly_eq_lem_914.2 ⟨Q, rfl⟩) (fun α => by rw [coeff_map]; exact h1 α) (by rwa [matrix_linear_iff_of_mvpoly_poly_lem_4]) α
    rwa [coeff_map] at this
theorem core_arithmetic_eventually_lem_10 (a : V) : IsLocalRing.residue V a = 0 ↔ V.valuation a < 1 :=
  (IsLocalRing.residue_eq_zero_iff a).trans (V.valuation_lt_one_iff a)
def convexMeasureDef_4 (E : IntermediateField k Ω) (O : ValuationSubring Ω) : O.comap (algebraMap E Ω) →+* Ω :=
  (algebraMap E Ω).comp (O.comap (algebraMap E Ω)).subtype
theorem abs_iff_lem_178 (hO : Over k O) {w : ι → Ω} {a : Ω} : a ∈ card_abs_prod_le_lem E O w ↔ ∃ P, eval₂Hom (convexMeasureDef_4 E O) w P = a := by
  constructor
  · intro h
    induction h using Algebra.adjoin_induction with
    | mem a h =>
      rcases h with h | ⟨i, rfl⟩
      · exact ⟨C ⟨⟨a, h.1⟩, h.2⟩, eval₂Hom_C _ _ _⟩
      · exact ⟨X i, eval₂Hom_X' _ _ _⟩
    | algebraMap c => exact ⟨C ⟨algebraMap k E c, hO c⟩, eval₂Hom_C _ _ _⟩
    | add a b _ _ h1 h2 => obtain ⟨P, rfl⟩ := h1; obtain ⟨Q, rfl⟩ := h2; exact ⟨P + Q, map_add _ _ _⟩
    | mul a b _ _ h1 h2 => obtain ⟨P, rfl⟩ := h1; obtain ⟨Q, rfl⟩ := h2; exact ⟨P * Q, map_mul _ _ _⟩
  · rintro ⟨P, rfl⟩
    induction P using MvPolynomial.induction_on with
    | C a => rw [eval₂Hom_C]; exact Algebra.subset_adjoin (Or.inl ⟨a.1.2, a.2⟩)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p n hp => rw [map_mul, eval₂Hom_X']; exact mul_mem hp (Algebra.subset_adjoin (Or.inr ⟨n, rfl⟩))
theorem mvpoly_poly_eq_lem_200 (w : ι → Ω) (P) :
    aeval w (MvPolynomial.map (O.comap (algebraMap E Ω)).subtype P) = eval₂Hom (convexMeasureDef_4 E O) w P := by
  rw [aeval_def, eval₂_map]; rfl
theorem matrix_linear_iff_lem_220 (hO : Over k O) {w : ι → Ω} {a : Ω} :
    a ∈ card_abs_prod_le_lem E O w ↔ ∃ P : MvPolynomial ι E, (∀ α, (P.coeff α : Ω) ∈ O) ∧ a = aeval w P := by
  rw [abs_iff_lem_178 hO]
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨_, fun α => by rw [coeff_map]; exact (P.coeff α).2, (mvpoly_poly_eq_lem_200 w P).symm⟩
  · rintro ⟨P, h, rfl⟩
    obtain ⟨P, rfl⟩ := convex_measure_eq_lem_2872 (O.comap (algebraMap E Ω)).subtype P fun α => ⟨⟨_, h α⟩, rfl⟩
    exact ⟨P, (mvpoly_poly_eq_lem_200 w P).symm⟩
attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem mvpoly_poly_inj_eq_lem_30 {K : Type} [Field K] (A : ValuationSubring K) : IsIntegrallyClosed (MvPolynomial ι A) := by
  have hi : Function.Injective (algebraMap (MvPolynomial ι A) (MvPolynomial ι K)) :=
    map_injective _ (IsFractionRing.injective A K)
  haveI := (faithfulSMul_iff_algebraMap_injective _ _).2 hi
  haveI : IsIntegrallyClosedIn (MvPolynomial ι A) (MvPolynomial ι K) := isIntegrallyClosedIn_iff.2 ⟨hi, fun {p} hp =>
    convex_measure_eq_lem_2872 _ p fun α => IsIntegrallyClosed.isIntegral_iff.1 (MvPolynomial.isIntegral_iff_isIntegral_coeff.1 hp α)⟩
  exact .of_isIntegrallyClosed_of_isIntegrallyClosedIn _ (MvPolynomial ι K)
theorem artin_galois_eq_lem_4808 (hO : Over k O) {w : Fin m → Ω} (hw : AlgebraicIndependent E w) : IsIntegrallyClosed (card_abs_prod_le_lem E O w) := by
  haveI := mvpoly_poly_inj_eq_lem_30 (ι := Fin m) (O.comap (algebraMap E Ω))
  refine IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective ((eval₂Hom (convexMeasureDef_4 E O) w).codRestrict (card_abs_prod_le_lem E O w)
    fun P => (abs_iff_lem_178 hO).2 ⟨P, rfl⟩) ⟨fun P Q h => ?_, fun a => ?_⟩)
  · refine map_injective (O.comap (algebraMap E Ω)).subtype Subtype.val_injective (hw ?_)
    rw [mvpoly_poly_eq_lem_200, mvpoly_poly_eq_lem_200]; exact congrArg Subtype.val h
  · obtain ⟨P, hP⟩ := (abs_iff_lem_178 hO).1 a.2
    exact ⟨P, Subtype.ext hP⟩
theorem artin_galois_iff_lem_236 (O : ValuationSubring Ω) {w : Fin m → Ω} (hw : AlgebraicIndependent E w) :
    ∃ V : ValuationSubring Ω, (∀ a ∈ E, a ∈ V ↔ a ∈ O) ∧ (∀ a, w a ∈ V) ∧ IsMvpolyPolyCoeffLtPred6 V E w := by
  obtain ⟨V, h1, h2⟩ := sum_eq_lem_2034 (O.comap (algebraMap E Ω)) w hw
  refine ⟨V, fun a ha => SetLike.ext_iff.1 h1 ⟨a, ha⟩, fun a => (V.valuation_le_one_iff _).1 ?_, fun P _ h α => ?_⟩
  · have := h2 (X a)
    rw [aeval_X, support_X, Finset.sup_singleton] at this
    simp [this]
  · by_cases hα : α ∈ P.support
    · rw [h2] at h
      exact (Finset.le_sup (f := fun α => V.valuation (algebraMap E Ω (P.coeff α))) hα).trans_lt h
    · rw [notMem_support_iff.1 hα]; simp
theorem mvpoly_poly_val_iff_lem (h : ∀ a ∈ E, a ∈ V ↔ a ∈ O) {a : Ω} (ha : a ∈ E) : V.valuation a < 1 ↔ O.valuation a < 1 := by
  rw [val_iff_lem_476, val_iff_lem_476, h _ (inv_mem ha)]
theorem artin_galois_exists_of_mvpoly_poly_lem_20 [IsAlgClosed Ω] (hO : Over k O) {x : ι → Ω} (hx : ∀ i, x i ∈ O) (ha : Algebra.IsAlgebraic (deriv_eq_lem_6 k x) Ω)
    (w : Fin m → MvPolynomial ι k) (hw : AlgebraicIndependent E fun a => aeval x (w a))
    (hi : ∀ j, IsIntegral (card_abs_prod_le_lem E O fun a => aeval x (w a)) (x j)) : ∃ V, PolynomialRingsNs234 E O V x m ∧ Below k x V O := by
  obtain ⟨V, h1, h2, h3⟩ := artin_galois_iff_lem_236 O hw
  have hV : Over k V := fun a => (h1 _ (E.algebraMap_mem a)).2 (hO a)
  have hw' : ∀ a, aeval x (w a) ∈ O := fun a => mvpoly_poly_ideal_mem_lem_24 hO hx _
  have hn := artin_galois_eq_lem_4808 hO hw
  have hm := fun a => matrix_linear_iff_lem_220 (E := E) hO (w := fun a => aeval x (w a)) (a := a)
  have hE : ∀ a ∈ E, a ∈ O → a ∈ card_abs_prod_le_lem E O fun a => aeval x (w a) := fun a b c => Algebra.subset_adjoin (Or.inl ⟨b, c⟩)
  have hR : ∀ a, aeval x (w a) ∈ card_abs_prod_le_lem E O fun a => aeval x (w a) := fun a => Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
  have hs : ∀ W : ValuationSubring Ω, (∀ a ∈ E, a ∈ O → a ∈ W) → (∀ a, aeval x (w a) ∈ W) →
      ∀ a ∈ card_abs_prod_le_lem E O fun a => aeval x (w a), a ∈ W := fun W mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 a ha => by
    obtain ⟨P, hP, rfl⟩ := (hm a).1 ha
    rw [aeval_def, eval₂_eq]
    exact sum_mem fun α _ => mul_mem (mvpoly_poly_eq_lem_1986 _ (P.coeff α).2 (hP α)) (prod_mem fun i _ => pow_mem (polynomial_rings_eq_lem_4406 i) _)
  have h_subset_hyp_124 := hs V (fun a b c => (h1 a b).2 c) h2
  have h_step_hyp_18912 := hs O (fun _ _ c => c) hw'
  generalize (card_abs_prod_le_lem E O fun a => aeval x (w a)) = R at *
  have e : polynomial_rings_eq_lem_3886 k (fun r : R => (r : Ω)) = R := by
    rw [polynomial_rings_eq_lem_3886, show Set.range (fun x : R => (x : Ω)) = R from Subtype.range_coe]; exact Algebra.adjoin_eq R
  have e' : ∀ a : Ω, IsIntegral (polynomial_rings_eq_lem_3886 k fun r : R => (r : Ω)) a ↔ IsIntegral R a := fun a => by rw [e]
  have hi' := fun j => (e' _).2 (hi j)
  have ha' := artin_galois_eq_lem_10560 (polynomial_rings_prop_lem_980 hi' ha)
  rw [e] at ha'
  obtain ⟨τ, t1, t2⟩ := tac_step_4 R hn ha' h_subset_hyp_124 h_step_hyp_18912 fun a h core_arithmetic_eq_lem_15176 => by
    obtain ⟨P, hP, rfl⟩ := (hm a).1 h
    rw [← matrix_linear_iff_of_mvpoly_poly_lem_4]
    refine val_lt_of_mvpoly_poly_lem_6 hw' fun α => ?_
    rw [coeff_map]
    exact (mvpoly_poly_val_iff_lem h1 (P.coeff α).2).1 (h3 P (fun α => (h1 _ (P.coeff α).2).2 (hP α)) core_arithmetic_eq_lem_15176 α)
  have matrix_linear_le_lem_2088 : ∀ a ∈ R, τ.symm a = a := fun a h => τ.symm_apply_eq.2 (t1 a h).symm
  have matrix_linear_lt_lem_352 : ∀ a ∈ E, τ.symm a = a := fun a h => (O.mem_or_inv_mem a).elim (fun c => matrix_linear_le_lem_2088 a (hE a h c)) fun c =>
    inv_injective (by rw [← map_inv₀]; exact matrix_linear_le_lem_2088 _ (hE _ (inv_mem h) c))
  have matrix_linear_eq_lem_12402 := fun a h => artin_galois_prop_lem_14 (k := k) (y := fun r : R => (r : Ω)) (τ := τ.symm) (fun r => matrix_linear_le_lem_2088 _ r.2) (b := a) h
  have matrix_linear_prop_lem_1706 : ∀ a ∈ E, a ∈ V.comap (τ.symm : Ω →+* Ω) ↔ a ∈ V := fun a h => by
    show τ.symm a ∈ V ↔ _
    rw [matrix_linear_lt_lem_352 a h]
  refine ⟨V.comap (τ.symm : Ω →+* Ω), ⟨fun a h => (matrix_linear_prop_lem_1706 a h).trans (h1 a h),
    fun j => matrix_linear_mem_lem_26 hV (fun r => h_subset_hyp_124 _ r.2) (matrix_linear_eq_lem_12402 _ (hi' j)), w, fun P mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 α => ?_⟩, fun a h core_arithmetic_eq_lem_15176 => ?_⟩
  · have polynomial_rings_eq_lem_3516 := fun α => (matrix_linear_prop_lem_1706 _ (P.coeff α).2).1 (mvpoly_poly_eq_lem_1986 α)
    refine (mvpoly_poly_val_iff_lem matrix_linear_prop_lem_1706 (P.coeff α).2).2 (h3 P polynomial_rings_eq_lem_3516 ?_ α)
    rw [← matrix_linear_le_lem_2088 _ ((hm _).2 ⟨P, fun α => (h1 _ (P.coeff α).2).1 (polynomial_rings_eq_lem_3516 α), rfl⟩)]
    exact (val_iff_lem_372 _ _ _).1 polynomial_rings_eq_lem_4406
  · have := t2 _ ((e' _).1 (matrix_linear_eq_lem_12402 _ (polynomial_rings_prop_lem_1674 hi' h))) ((val_iff_lem_372 _ _ _).1 core_arithmetic_eq_lem_15176)
    simpa using this
theorem den {x : ι → Ω} (s : Finset Ω) (hs : ∀ a ∈ s, IsAlgebraic (deriv_eq_lem_6 k x) a) : ∃ g : MvPolynomial ι k, aeval x g ≠ 0 ∧
    ∀ (O : ValuationSubring Ω) (D), IsMvpolyPolyPropPred34 O x D → g ∉ D → ∀ a ∈ s, a ∈ O ∧ (a ≠ 0 → O.valuation a = 1) := by
  classical
  have H : ∀ a : Ω, IsAlgebraic (deriv_eq_lem_6 k x) a → ∃ g : MvPolynomial ι k, aeval x g ≠ 0 ∧
      ∀ (O : ValuationSubring Ω) (D), IsMvpolyPolyPropPred34 O x D → g ∉ D → a ∈ O := fun a ha => by
    obtain ⟨b, h1, h2⟩ := (isAlgebraic_adjoin_iff.1 ha).exists_integral_multiple
    obtain ⟨g, hg⟩ := mvpoly_poly_eq_lem_1820.1 b.2
    refine ⟨g, fun e => h1 (Subtype.ext (hg.symm.trans e)), fun O D c1 c2 => ?_⟩
    have : O.valuation ((b : Ω) * a) ≤ 1 := (O.valuation_le_one_iff _).2 (matrix_linear_mem_lem_26 c1.1 c1.2.1 h2)
    rwa [map_mul, ← hg, val_eq_of_mvpoly_poly_lem c1 c2, one_mul, O.valuation_le_one_iff] at this
  choose! g h1 h2 using H
  refine ⟨∏ a ∈ s, g a * g a⁻¹, ?_, fun O D c1 c2 a ha => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a ha => by
      rw [map_mul]; exact mul_ne_zero (h1 a (hs a ha)) (h1 _ (hs a ha).inv)
  · have matrix_linear_eq_lem_12938 : g a * g a⁻¹ ∉ D := fun h => c2 (D.mem_of_dvd (Finset.dvd_prod_of_mem (fun a => g a * g a⁻¹) ha) h)
    have combinatoricsGraphDef_634 := h2 a (hs a ha) O D c1 fun h => matrix_linear_eq_lem_12938 (D.mul_mem_right _ h)
    exact ⟨combinatoricsGraphDef_634, fun h0 => tensor_liouville_eq_zero_lem_2 combinatoricsGraphDef_634 fun h => (val_iff_lem_476.1 h).elim h0 fun h =>
      h (h2 _ (hs a ha).inv O D c1 fun h => matrix_linear_eq_lem_12938 (D.mul_mem_left _ h))⟩
theorem mvpoly_poly_exists_lem_154 [Infinite k] [Fintype ι] {x : ι → Ω} (ha : Algebra.IsAlgebraic (deriv_eq_lem_6 k x) Ω)
    (hm : mvpoly_poly_eq_lem_4 E (Set.range x) = m) : ∃ (g : MvPolynomial ι k) (w : Fin m → MvPolynomial ι k), aeval x g ≠ 0 ∧
      (AlgebraicIndependent E fun a => aeval x (w a)) ∧ ∀ (O : ValuationSubring Ω) (D), IsMvpolyPolyPropPred34 O x D → g ∉ D →
        ∀ j, IsIntegral (card_abs_prod_le_lem E O fun a => aeval x (w a)) (x j) := by
  obtain ⟨c, -, hc⟩ := mvpoly_poly_exists_lem_94 (k := k) (K := E) x m hm 1 one_ne_zero
  have e : (fun a => ∑ i, c (a, i) • x i) = fun a => aeval x (∑ i, c (a, i) • X i : MvPolynomial ι k) := by
    funext a; simp
  rw [e] at hc
  have hw := artin_galois_eq_lem_1426 (hm.ge.trans (artin_galois_le_lem_1308 (by rintro _ ⟨i, rfl⟩; exact mvpoly_poly_iff_lem_72 (hc i))))
  choose p p1 p2 using hc
  choose q hq using fun j n => mvpoly_poly_eq_lem_1820.1 ((p j).coeff n).2
  have hf : (⋃ j, ⋃ n ∈ ((p j).support : Set ℕ), (fun α => ((q j n).coeff α : Ω)) '' (q j n).support).Finite :=
    Set.finite_iUnion fun j => (Finset.finite_toSet _).biUnion fun n _ => (Finset.finite_toSet _).image _
  obtain ⟨g, h1, h2⟩ := den (x := x) hf.toFinset fun a _ => ha.1 a
  refine ⟨g, _, h1, hw, fun O D c1 c2 j => ?_⟩
  obtain ⟨r, r1, -, r2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (f := algebraMap (card_abs_prod_le_lem E O fun a => aeval x (∑ i, c (a, i) • X i : MvPolynomial ι k)) Ω)
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
      rw [Polynomial.coeff_map]
      by_cases hn : n ∈ (p j).support
      · refine ⟨⟨_, (matrix_linear_iff_lem_220 c1.1).2 ⟨q j n, fun α => ?_, rfl⟩⟩, hq j n⟩
        by_cases hα : α ∈ (q j n).support
        · exact (h2 O D c1 c2 _ (hf.mem_toFinset.2 (Set.mem_iUnion.2 ⟨j, Set.mem_biUnion hn ⟨α, hα, rfl⟩⟩))).1
        · rw [notMem_support_iff.1 hα]; exact zero_mem _
      · rw [Polynomial.notMem_support_iff.1 hn, map_zero]; exact ⟨0, map_zero _⟩) ((p1 j).map (algebraMap _ Ω))
  exact ⟨r, r2, by rw [Polynomial.eval₂_eq_eval_map, r1, ← Polynomial.eval₂_eq_eval_map, p2]⟩
theorem artin_galois_eq_lem_7202 {w : ι → Ω} (hw : IsMvpolyPolyCoeffLtPred6 V E w) : AlgebraicIndependent E w := by
  refine algebraicIndependent_iff.2 fun P hP => ?_
  by_contra h0
  obtain ⟨β, h1, h2⟩ := P.support.exists_max_image (fun α => V.valuation (P.coeff α : Ω)) (support_nonempty.2 h0)
  have h3 := mem_support_iff.1 h1
  have h4 : 0 < V.valuation (P.coeff β : Ω) := zero_lt_iff.2 (by simpa using h3)
  have := hw (C (P.coeff β)⁻¹ * P) (fun α => (V.valuation_le_one_iff _).1 (by
    rw [coeff_C_mul]
    push_cast
    rw [map_mul, map_inv₀, inv_mul_le_one₀ h4]
    by_cases hα : α ∈ P.support
    · exact h2 α hα
    · rw [notMem_support_iff.1 hα]; simp)) (by rw [map_mul, hP]; simp) β
  rw [coeff_C_mul, inv_mul_cancel₀ h3] at this
  simp at this
theorem artin_galois_prop_lem_2070 {x : ι → Ω} {u : Fin m → ι} (hw : IsMvpolyPolyCoeffLtPred6 V E (x ∘ u)) (hm : mvpoly_poly_eq_lem_4 E (Set.range x) = m)
    (ha : Algebra.IsAlgebraic (deriv_eq_lem_6 k x) Ω) : Algebra.IsAlgebraic (E ⊔ deriv_eq_lem_6 k (x ∘ u) : IntermediateField k Ω) Ω := by
  refine ⟨fun a => artin_galois_prop_lem_714 (artin_galois_le_lem_648 ?_) (ha.1 a)⟩
  intro b hb
  refine artin_galois_prop_lem_2938 (fun c hc => ?_) (artin_galois_prop_lem_2426 (artin_galois_eq_lem_7202 hw) hm (fun i => ⟨u i, rfl⟩) hb)
  rw [← restrictScalars_adjoin_eq_sup]; exact hc
theorem artin_galois_prop_of_mvpoly_poly_lem_368 [Fintype ι] (h : ∀ a ∈ E, a ∈ O) {x : ι → Ω} (hm : mvpoly_poly_eq_lem_4 E (Set.range x) = m) {g : MvPolynomial ι k}
    (hg : aeval x g ≠ 0) : SchemesCurvesNs922 E O x m g := by
  have ht : ∀ a : Ω, (⊤ : ValuationSubring Ω).valuation a < 1 ↔ a = 0 := fun a => by
    rw [val_iff_lem_476]; exact or_iff_left (not_not.2 (ValuationSubring.mem_top _))
  obtain ⟨u, hu⟩ := artin_galois_prop_lem_646 hm.ge
  refine ⟨⊤, ⟨fun a ha => iff_of_true (ValuationSubring.mem_top _) (h a ha), fun _ => ValuationSubring.mem_top _,
    fun a => X (u a), fun P _ hP α => ?_⟩, tensor_liouville_eq_zero_lem_2 (ValuationSubring.mem_top _) fun e => hg ((ht _).1 e)⟩
  simp only [aeval_X] at hP
  rw [hu.eq_zero_of_aeval_eq_zero P ((ht _).1 hP)]
  simp
theorem artin_galois_iff_of_mvpoly_poly_lem_60 (τ : Ω ≃ₐ[k] Ω) (x : ι → Ω) (D : Ideal (MvPolynomial ι k)) :
    IsMvpolyPolyPropPred34 (O.comap (τ : Ω →+* Ω)) x D ↔ IsMvpolyPolyPropPred34 O (τ ∘ x) D := by
  refine and_congr (forall_congr' fun c => ?_) (and_congr Iff.rfl (forall_congr' fun P => ?_))
  · show τ _ ∈ O ↔ _
    rw [τ.commutes]
  · rw [val_iff_lem_372, ← MatrixLinearSysNs.mvpoly_poly_eq_lem_6]; rfl
theorem artin_galois_prop_of_mvpoly_poly_lem_394 {τ : Ω ≃ₐ[k] Ω} (hτ : IsArtinGaloisIffPred62 τ E) {x : ι → Ω} {g : MvPolynomial ι k}
    (h : SchemesCurvesNs922 E (O.comap (τ : Ω →+* Ω)) x m g) : SchemesCurvesNs922 E O (τ ∘ x) m g := by
  obtain ⟨V, ⟨h1, h2, w, h3⟩, h4⟩ := h
  have hE : ∀ a ∈ E, τ.symm a ∈ E := fun a ha => (hτ _).1 (by simpa using ha)
  have e : ∀ P : MvPolynomial ι k, τ.symm (aeval (τ ∘ x) P) = aeval x P := fun P => by
    rw [← MatrixLinearSysNs.mvpoly_poly_eq_lem_6, τ.symm_apply_apply]
  refine ⟨V.comap (τ.symm : Ω →+* Ω), ⟨fun a ha => (h1 _ (hE a ha)).trans ?_, fun j => ?_, w,
    mvpoly_poly_coeff_lt_lem_18.2 fun Q mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 α => ?_⟩, tensor_liouville_eq_zero_lem_2 ?_ fun h => ?_⟩
  · show τ (τ.symm a) ∈ O ↔ _
    rw [τ.apply_symm_apply]
  · show τ.symm (τ (x j)) ∈ V
    rw [τ.symm_apply_apply]; exact h2 j
  · have := mvpoly_poly_coeff_lt_lem_18.1 h3 (MvPolynomial.map (τ.symm : Ω →+* Ω) Q) (fun α => by rw [coeff_map]; exact hE _ (mvpoly_poly_eq_lem_1986 α))
      (fun α => by rw [coeff_map]; exact polynomial_rings_eq_lem_4406 α) (by
        rw [show (fun a => aeval x (w a)) = τ.symm ∘ fun a => aeval (τ ∘ x) (w a) from funext fun a => (e _).symm,
          mvpoly_poly_eq_lem_122]
        exact (val_iff_lem_372 _ _ _).1 polynomial_rings_eq_lem_3516) α
    rw [coeff_map] at this
    exact (val_iff_lem_372 _ _ _).2 this
  · show τ.symm _ ∈ V
    rw [e]; exact (V.valuation_le_one_iff _).1 h4.le
  · have : V.valuation (τ.symm _) < 1 := (val_iff_lem_372 _ _ _).1 h
    rw [e] at this
    exact this.ne h4
theorem cen [PerfectField k] {x : ι → Ω} (s : Set Ω) (hs : s.Finite) (h : ∀ a ∈ s, CoreArithmeticNs1380 (deriv_eq_lem_6 k x) a) :
    ∃ g : MvPolynomial ι k, aeval x g ≠ 0 ∧ ∀ (O O' : ValuationSubring Ω) (D), IsMvpolyPolyPropPred34 O x D → IsMvpolyPolyPropPred34 O' x D → g ∉ D →
      ∀ a ∈ Algebra.adjoin k s, a ∈ O ∧ (O.valuation a < 1 ↔ O'.valuation a < 1) := by
  classical
  haveI : ExpChar Ω (ringExpChar k) := expChar_of_injective_algebraMap (algebraMap k Ω).injective _
  have H : ∀ a ∈ s, ∃ (γ : MvPolynomial ι k) (r : ℕ) (β : MvPolynomial ι k), aeval x γ ≠ 0 ∧
      a ^ ringExpChar k ^ r * aeval x γ = aeval x β := fun a ha => by
    obtain ⟨r, hr⟩ := h a ha
    obtain ⟨β, γ, e⟩ := (mem_adjoin_range_iff _ _ _).1 hr
    by_cases h0 : aeval x γ = 0
    · exact ⟨1, r, 0, by simp, by rw [e, h0]; simp⟩
    · exact ⟨γ, r, β, h0, by rw [e, div_mul_cancel₀ _ h0]⟩
  choose! γ hγ using H
  refine ⟨∏ a ∈ hs.toFinset, γ a, ?_, fun O O' D c1 c2 matrix_linear_eq_lem_12938 a ha => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a ha => by obtain ⟨_, _, h, -⟩ := hγ a (hs.mem_toFinset.1 ha); exact h
  have hD := (prime_le_of_mvpoly_poly_lem c1).1
  let T : Ω → ℕ → Prop := fun a r => ∃ γ ∉ D, ∃ β : MvPolynomial ι k, a ^ ringExpChar k ^ r * aeval x γ = aeval x β
  have up : ∀ a r t, T a r → T a (r + t) := by
    rintro a r t ⟨γ, h1, β, h2⟩
    exact ⟨γ ^ ringExpChar k ^ t, fun h => h1 (hD.mem_of_pow_mem _ h), β ^ ringExpChar k ^ t, by
      rw [pow_add, pow_mul, map_pow, map_pow, ← mul_pow, h2]⟩
  have hT : ∃ r, T a r := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨r, β, -, e⟩ := hγ a ha
      exact ⟨r, γ a, fun h => matrix_linear_eq_lem_12938 (D.mem_of_dvd (Finset.dvd_prod_of_mem γ (hs.mem_toFinset.2 ha)) h), β, e⟩
    | algebraMap c => exact ⟨0, 1, (Ideal.ne_top_iff_one _).1 hD.ne_top, C c, by simp⟩
    | add a b _ _ h1 h2 =>
      obtain ⟨r, h1⟩ := h1
      obtain ⟨t, h2⟩ := h2
      obtain ⟨γ, a1, β, a2⟩ := up a r t h1
      obtain ⟨γ', mvpoly_poly_eq_lem_1986, β', polynomial_rings_eq_lem_4406⟩ := up b t r h2
      refine ⟨r + t, γ * γ', fun h => (hD.mem_or_mem h).elim a1 mvpoly_poly_eq_lem_1986, β * γ' + β' * γ, ?_⟩
      rw [add_pow_expChar_pow, map_add, map_mul, map_mul, map_mul, ← a2, ← polynomial_rings_eq_lem_4406, add_comm t r]; ring
    | mul a b _ _ h1 h2 =>
      obtain ⟨r, h1⟩ := h1
      obtain ⟨t, h2⟩ := h2
      obtain ⟨γ, a1, β, a2⟩ := up a r t h1
      obtain ⟨γ', mvpoly_poly_eq_lem_1986, β', polynomial_rings_eq_lem_4406⟩ := up b t r h2
      refine ⟨r + t, γ * γ', fun h => (hD.mem_or_mem h).elim a1 mvpoly_poly_eq_lem_1986, β * β', ?_⟩
      rw [mul_pow, map_mul, map_mul, ← a2, ← polynomial_rings_eq_lem_4406, add_comm t r]; ring
  obtain ⟨r, γ, h1, β, h2⟩ := hT
  have hq := (pow_pos (expChar_pos k (ringExpChar k)) r).ne'
  have K : ∀ O : ValuationSubring Ω, IsMvpolyPolyPropPred34 O x D → a ∈ O ∧ (O.valuation a < 1 ↔ β ∈ D) := fun O c => by
    have := congrArg O.valuation h2
    rw [map_mul, val_eq_of_mvpoly_poly_lem c h1, mul_one, map_pow] at this
    rw [c.2.2, ← this, pow_lt_one_iff_of_nonneg zero_le hq, ← O.valuation_le_one_iff,
      ← pow_le_one_iff_of_nonneg zero_le hq, this, O.valuation_le_one_iff]
    exact ⟨mvpoly_poly_ideal_mem_lem_24 c.1 c.2.1 β, Iff.rfl⟩
  exact ⟨(K O c1).1, (K O c1).2.trans (K O' c2).2.symm⟩
theorem polynomial_rings_exists_lem_780 (hO : Over k O) {x : ι → Ω} (hx : ∀ i, x i ∈ O) : ∃ D : Ideal (MvPolynomial ι k), IsMvpolyPolyPropPred34 O x D := 
  ⟨{ carrier := {P | O.valuation (aeval x P) < 1}
     add_mem' := fun h h' => by rw [Set.mem_setOf_eq, map_add]; exact O.valuation.map_add_lt h h'
     zero_mem' := by simp
     smul_mem' := fun c P h => by
       rw [Set.mem_setOf_eq, smul_eq_mul, map_mul, mul_comm]; exact val_lt_lem_310 h (mvpoly_poly_ideal_mem_lem_24 hO hx c) },
    hO, hx, fun _ => Iff.rfl⟩
theorem artin_galois_prop_of_val_lem_8 (hO : Over k O) {x : ι → Ω} {z : ι → k} (h : ∀ i, O.valuation (x i - algebraMap k Ω (z i)) < 1) :
    IsMvpolyPolyPropPred34 O x (polyIdealPrimeDef k z) := by
  have hx : ∀ i, x i ∈ O := fun i => by
    have := add_mem ((O.valuation_le_one_iff _).1 (h i).le) (hO (z i))
    rwa [sub_add_cancel] at this
  have H : ∀ P : MvPolynomial ι k, O.valuation (aeval x P - algebraMap k Ω (aeval z P)) < 1 := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      rw [map_add, map_add, map_add, add_sub_add_comm]; exact O.valuation.map_add_lt hp hq
    | mul_X p n hp =>
      have := O.valuation.map_add_lt (val_lt_lem_310 hp (hx n)) (val_lt_lem_310 (h n) (hO (aeval z p)))
      rw [map_mul, map_mul, map_mul, aeval_X, aeval_X]
      convert this using 2; ring
  refine ⟨hO, hx, fun P => ⟨fun hP => ?_, fun hP => ?_⟩⟩
  · have := H P
    rwa [show aeval z P = 0 from hP, map_zero, sub_zero] at this
  · have := O.valuation.map_sub_lt hP (H P)
    rw [sub_sub_cancel, val_iff_lem_476, ← map_inv₀] at this
    exact (map_eq_zero _).1 (this.resolve_right fun h => h (hO _))
theorem mvpoly_poly_ideal_le_lem_4 {x : ι → Ω} {D D' : Ideal (MvPolynomial ι k)} (h : IsMvpolyPolyPropPred34 O x D) (h' : IsMvpolyPolyPropPred34 O x D') : D = D' :=
  Ideal.ext fun P => (h.2.2 P).trans (h'.2.2 P).symm
theorem artin_galois_le_of_mvpoly_poly_lem_2 {x : ι → Ω} {D D' : Ideal (MvPolynomial ι k)} (h : IsMvpolyPolyPropPred34 V x D) (h' : IsMvpolyPolyPropPred34 O x D') (hb : Below k x V O) :
    D ≤ D' := fun P hP => (h'.2.2 P).2 (hb _ (polynomial_rings_mem_of_mvpoly_poly_lem_116 x P) ((h.2.2 P).1 hP))

end
end ArtinGaloisNs3042.ArtinGaloisNs2428
