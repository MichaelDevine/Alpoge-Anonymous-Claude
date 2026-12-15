import Mathlib

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.CoreArithmeticNs1610
open Set

section base
variable {R K : Type} [CommRing R] [Field K] [Algebra R K] (O : ValuationSubring K)
theorem convex_measure_mem_lem_12 (o : ∀ r, algebraMap R K r ∈ O) {x : K} (h : IsIntegral R x) : x ∈ O := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O) (h.map_of_comp_eq ((algebraMap R K).codRestrict O o) (RingHom.id K) rfl)
  exact y.2
theorem all [IsDomain R] (u : ∀ r ≠ 0, O.valuation (algebraMap R K r) = 1) {x : K} (h : IsAlgebraic R x) : x ∈ O := by
  obtain ⟨b, matrix_linear_eq_lem_4104, hb⟩ := h.exists_integral_multiple
  have := (O.valuation_le_one_iff _).2 (convex_measure_mem_lem_12 O (fun r => by
    by_cases z : r = 0
    · rw [z, map_zero]
      exact O.zero_mem
    · exact (O.valuation_le_one_iff _).1 (u r z).le) hb)
  rwa [Algebra.smul_def, map_mul, u b matrix_linear_eq_lem_4104, one_mul, O.valuation_le_one_iff] at this
theorem mvpoly_poly_eq_lem {x : K} (z : x ≠ 0) (h : x ∈ O) (h' : x⁻¹ ∈ O) : O.valuation x = 1 :=
  (O.valuation_eq_one_iff ⟨x, h⟩).1 (.of_mul_eq_one ⟨_, h'⟩ (Subtype.ext (mul_inv_cancel₀ z)))

theorem artin_galois_exists_lem_16 [IsDomain R] [UniqueFactorizationMonoid R] [FaithfulSMul R K] [Algebra.IsAlgebraic R K] {a : K} (sum_le_lem_288 : ¬ IsIntegral R a) :
    ∃ (π : R) (O : ValuationSubring K), Prime π ∧ a ∉ O ∧ (∀ r, algebraMap R K r ∈ O) ∧ O.valuation (algebraMap R K π) < 1 ∧ ∀ r, ¬ π ∣ r → O.valuation (algebraMap R K r) = 1 := by
  let F := FractionRing R
  let _ : Algebra F K := FractionRing.liftAlgebra R K
  have inj := IsFractionRing.injective R F
  have ia : IsIntegral F a := ((Algebra.IsAlgebraic.isAlgebraic (R := R) a).extendScalars inj).isIntegral
  obtain ⟨m, hm⟩ : ∃ m, (minpoly F a).coeff m ∉ range (algebraMap R F) := not_forall.1 fun h => sum_le_lem_288 (by
    obtain ⟨q, e, -, mvpolyPolyDef_182⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts _).2 h) (minpoly.monic ia)
    exact ⟨q, mvpolyPolyDef_182, by rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap F, e, minpoly.aeval]⟩)
  obtain ⟨c, hc⟩ : ∃ c, c = (minpoly F a).coeff m := ⟨_, rfl⟩
  rw [← hc] at hm
  have d0 := nonZeroDivisors.ne_zero (IsFractionRing.den R c).2
  obtain ⟨π, ir, val_iff_lem_160⟩ := WfDvdMonoid.exists_irreducible_factor (fun u => hm (IsFractionRing.isInteger_of_isUnit_den u)) d0
  have pp : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.1 ir
  have key : ∀ g, ¬ π ∣ g → ¬ IsIntegral R (g • a) := fun g n i => by
    have matrixLinearDef_936 : algebraMap R F g ≠ 0 := (map_ne_zero_iff _ inj).2 fun z => n (z ▸ dvd_zero π)
    have e := congrArg (·.coeff m) (minpoly.isIntegrallyClosed_eq_field_fractions' F i)
    rw [← algebraMap_smul F g a, IsIntegrallyClosed.minpoly_smul matrixLinearDef_936 ia] at e
    simp only [Polynomial.coeff_scaleRoots, Polynomial.coeff_map, ← hc] at e
    rw [← IsFractionRing.mk'_num_den' R c, div_mul_eq_mul_div, div_eq_iff ((map_ne_zero_iff _ inj).2 d0), ← map_pow, ← map_mul, ← map_mul] at e
    rcases pp.dvd_or_dvd ((val_iff_lem_160.mul_left _).trans (inj e).symm.dvd) with h | h
    · exact pp.not_isUnit (IsFractionRing.num_den_reduced R c h val_iff_lem_160)
    · exact n (pp.dvd_of_dvd_pow h)
  have tensorLiouvilleDef_126 : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime pp.ne_zero).2 pp
  let V := Localization.subalgebra.ofField F (Ideal.span {π}).primeCompl (Ideal.primeCompl_le_nonZeroDivisors _)
  have h_ne_hyp_412 : a ∉ (integralClosure V K).toSubring := fun i => by
    obtain ⟨g, hg⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (Ideal.span {π}).primeCompl a (show IsIntegral V a from i)
    exact key g (fun d => g.2 (Ideal.mem_span_singleton.2 d)) hg
  have matrix_linear_eq_of_matrix_lem_1332 : IsIntegrallyClosedIn (integralClosure V K) K := IsIntegrallyClosedIn.of_isIntegralClosure V
  have _ : IsIntegrallyClosedIn (integralClosure V K).toSubring K := matrix_linear_eq_of_matrix_lem_1332
  obtain ⟨O, le, coreArithmeticDef_1982⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn h_ne_hyp_412
  have h_step_hyp_8154 : ∀ x : V, algebraMap V K x ∈ O := fun x => le (show IsIntegral V _ from isIntegral_algebraMap)
  have IsAbsSumExistsPred4 : ∀ r, algebraMap R K r ∈ O := fun r => by
    rw [IsScalarTower.algebraMap_apply R V K]
    exact h_step_hyp_8154 _
  have un : ∀ r, ¬ π ∣ r → O.valuation (algebraMap R K r) = 1 := fun r n => by
    rw [IsScalarTower.algebraMap_apply R V K]
    exact (O.valuation_eq_one_iff ⟨_, h_step_hyp_8154 _⟩).1 ((IsLocalization.map_units V (⟨r, fun d => n (Ideal.mem_span_singleton.1 d)⟩ : (Ideal.span {π}).primeCompl)).map
      ((algebraMap V K).codRestrict O h_step_hyp_8154))
  refine ⟨π, O, pp, coreArithmeticDef_1982, IsAbsSumExistsPred4, lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (IsAbsSumExistsPred4 π)) fun e => coreArithmeticDef_1982 (all (R := R) O (fun r z => ?_) (Algebra.IsAlgebraic.isAlgebraic a)), un⟩
  obtain ⟨n, r', nd, rfl⟩ := WfDvdMonoid.max_power_factor z ir
  rw [map_mul, map_mul, map_pow, map_pow, e, un r' nd, one_pow, one_mul]
end base

open MvPolynomial
variable {k K α ι σ : Type} [Field k] [Field K] [Algebra k K]
theorem convex_measure_eq_lem_6174 (w : α → K) (hw : AlgebraicIndependent k w) (x : ι → K) (h : ∀ j, IsAlgebraic (Algebra.adjoin k (range x)) (w j)) : ∃ f : α → ι, AlgebraicIndependent k (x ∘ f) := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid k K).exists_isBasis (range x) (subset_univ _)
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 hB
  have le := (AlgebraicIndependent.matroid_indep_iff.2 hw.to_subtype_range).cardinalMk_le_isBasis (X := range x ∪ range w) (AlgebraicIndependent.matroid_isBasis_iff.2 ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406.trans subset_union_left, by
    rintro _ (m | ⟨j, rfl⟩)
    · exact polynomial_rings_eq_lem_3516 _ m
    · exact (AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis hB).2 (h j)⟩) subset_union_right
  rw [Cardinal.mk_range_eq _ hw.injective] at le
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 le
  choose f hf using fun j => polynomial_rings_eq_lem_4406 (e j).2
  exact ⟨f, (show x ∘ f = _ from funext hf) ▸ AlgebraicIndependent.comp mvpoly_poly_eq_lem_1986 e e.injective⟩
theorem mvpoly_poly_exists_of_ideal_prime_lem (B : Subalgebra k K) (c : ι → K) (h : ∀ o, IsAlgebraic B (c o)) (P : MvPolynomial ι k) : IsAlgebraic B (aeval c P) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact (aeval_C c a).symm ▸ isAlgebraic_algebraMap (algebraMap k B a)
  | add p q hp hq => exact map_add (aeval c) p q ▸ hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (h i)
theorem swap (O : ValuationSubring K) (matrix_linear_eventually_lem_124 : ∀ c, algebraMap k K c ∈ O) (ξ : ι → K) (hξ : ∀ l, ξ l ∈ O) {Δ : K} (hΔ : Δ ∈ Algebra.adjoin k (range ξ)) (d0 : Δ ≠ 0) (d1 : Δ⁻¹ ∈ O)
    (w : α → K) (hw : ∀ j, w j ∈ Algebra.adjoin k (range fun o : Option ι => o.elim Δ⁻¹ ξ)) (ind : ∀ P ≠ (0 : MvPolynomial α k), O.valuation (aeval w P) = 1) :
    ∃ f : α → ι, ∀ P ≠ (0 : MvPolynomial α k), O.valuation (aeval (ξ ∘ f) P) = 1 := by
  let _ : Algebra k O := ((algebraMap k K).codRestrict O matrix_linear_eventually_lem_124).toAlgebra
  have _ : IsScalarTower k O K := .of_algebraMap_eq fun _ => rfl
  let κ := IsLocalRing.ResidueField O
  have res : ∀ u : α → O, AlgebraicIndependent k (algebraMap O κ ∘ u) ↔ ∀ P ≠ (0 : MvPolynomial α k), O.valuation (aeval (algebraMap O K ∘ u) P) = 1 := fun u => by
    rw [algebraicIndependent_iff]
    refine forall_congr' fun P => not_imp_not.symm.trans (imp_congr_right fun _ => ?_)
    rw [aeval_algebraMap_apply, aeval_algebraMap_apply]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).trans (O.valuation_eq_one_iff _)
  obtain ⟨x, rfl⟩ : ∃ x : ι → O, algebraMap O K ∘ x = ξ := ⟨fun l => ⟨ξ l, hξ l⟩, rfl⟩
  simp only [Algebra.adjoin_range_eq_range_aeval] at hΔ hw
  obtain ⟨Q, hQ⟩ := hΔ
  choose P hP using hw
  obtain ⟨c, c0, c1, hc⟩ : ∃ c : Option ι → O, aeval x Q * c none = 1 ∧ (∀ l, c (some l) = x l) ∧ algebraMap O K ∘ c = fun o : Option ι => o.elim Δ⁻¹ (algebraMap O K ∘ x) :=
    ⟨fun o => o.elim ⟨_, d1⟩ x, Subtype.ext ((congrArg (· * Δ⁻¹) ((aeval_algebraMap_apply K x Q).symm.trans hQ)).trans (mul_inv_cancel₀ d0)), fun _ => rfl,
      funext fun o => by cases o <;> rfl⟩
  obtain rfl : algebraMap O K ∘ (fun j => aeval c (P j)) = w := funext fun j => (aeval_algebraMap_apply K c (P j)).symm.trans (hc ▸ hP j)
  have g : ∀ l, IsAlgebraic (Algebra.adjoin k (range (algebraMap O κ ∘ x))) ((algebraMap O κ ∘ x) l) := fun l =>
    isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨l, rfl⟩⟩ : Algebra.adjoin k (range (algebraMap O κ ∘ x)))
  obtain ⟨f, hf⟩ := convex_measure_eq_lem_6174 _ ((res _).2 ind) (algebraMap O κ ∘ x) fun j => by
    rw [Function.comp_apply, ← aeval_algebraMap_apply]
    refine mvpoly_poly_exists_of_ideal_prime_lem _ _ ?_ _
    rintro (_ | l)
    · rw [Function.comp_apply, eq_inv_of_mul_eq_one_right (((map_mul (algebraMap O κ) _ _).symm.trans (congrArg _ c0)).trans (map_one _)), ← aeval_algebraMap_apply]
      exact (mvpoly_poly_exists_of_ideal_prime_lem _ _ g Q).inv
    · rw [Function.comp_apply, c1]
      exact g l
  exact ⟨f, (res (x ∘ f)).1 hf⟩
theorem polynomial_rings_prop_lem_142 {R : Type} [CommRing R] [IsDomain R] [Algebra R K] {S : Set K} (top : IntermediateField.adjoin k S = ⊤) (h : ∀ x ∈ Algebra.adjoin k S, IsIntegral R x) :
    Algebra.IsAlgebraic R K := ⟨fun x => by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 (top.ge (IntermediateField.mem_top (x := x)))
  exact div_eq_mul_inv r s ▸ (h r hr).isAlgebraic.mul (h s hs).isAlgebraic.inv⟩
theorem core_arithmetic_eq_lem_22208 [Finite ι] {z : σ → K} (tb : IsTranscendenceBasis k z) (ξ : ι → K) (top : IntermediateField.adjoin k (range ξ) = ⊤) : ∃ φ : MvPolynomial σ k →ₐ[k] K,
    Function.Injective φ ∧ (∀ r, φ r ∈ Algebra.adjoin k (range ξ)) ∧ ∀ x ∈ Algebra.adjoin k (range ξ), φ.toRingHom.IsIntegralElem x := by
  have _ : Algebra.FiniteType k (Algebra.adjoin k (range ξ)) := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, finite_range ξ, rfl⟩)
  obtain ⟨s, g, inj, int⟩ := exists_integral_inj_algHom_of_fg k (Algebra.adjoin k (range ξ))
  obtain ⟨e⟩ : Nonempty (σ ≃ Fin s) := by
    let _ : Algebra (MvPolynomial (Fin s) k) K := ((Subalgebra.val _).comp g).toRingHom.toAlgebra
    have _ : IsScalarTower k (MvPolynomial (Fin s) k) K := .of_algHom ((Subalgebra.val _).comp g)
    have _ : FaithfulSMul (MvPolynomial (Fin s) k) K := (faithfulSMul_iff_algebraMap_injective _ _).2 (Subtype.val_injective.comp inj)
    have _ : Algebra.IsAlgebraic (MvPolynomial (Fin s) k) K := polynomial_rings_prop_lem_142 top fun x m => (int ⟨x, m⟩).map (Subalgebra.val _).toRingHom
    rw [← Cardinal.eq, tb.cardinalMk_eq_trdeg, ← trdeg_add_eq k (MvPolynomial (Fin s) k), trdeg_eq_zero (R := MvPolynomial (Fin s) k), add_zero, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id]
  exact ⟨(Subalgebra.val _).comp (g.comp (rename e)), Subtype.val_injective.comp (inj.comp (rename_injective e e.injective)), fun r => (g _).2, fun x m =>
    (RingHom.IsIntegral.trans (rename (R := k) e).toRingHom g.toRingHom (RingHom.isIntegral_of_surjective _ (renameEquiv k e).surjective) int ⟨x, m⟩).map (Subalgebra.val _).toRingHom⟩
theorem ArtinGaloisStruct12 [Finite σ] [DecidableEq σ] {z : σ → K} (tb : IsTranscendenceBasis k z) (O : ValuationSubring K) (i : σ) (w : {j // j ≠ i} → K) {t : K} (t0 : t ≠ 0) (t1 : O.valuation t < 1)
    (ind : ∀ P ≠ (0 : MvPolynomial {j // j ≠ i} k), O.valuation (aeval w P) = 1) : ∃ u : σ → K, (IsTranscendenceBasis k u ∧ O.valuation (u i) < 1 ∧
      ∀ P : MvPolynomial σ k, P ≠ 0 → i ∉ P.vars → O.valuation (aeval u P) = 1) ∧ ∀ j (h : j ≠ i), u j = w ⟨j, h⟩ := by
  have hw : AlgebraicIndependent k w := algebraicIndependent_iff.2 fun P z => by_contra fun n => by simpa [z] using ind P n
  have tr : Transcendental (Algebra.adjoin k (range w)) t := fun a => by
    have := (O.valuation_le_one_iff _).2 (all O (fun r z => by
      obtain ⟨P, e⟩ := (Algebra.adjoin_range_eq_range_aeval k w).le r.2
      exact (congrArg _ e.symm).trans (ind P fun p => z (Subtype.ext (e.symm.trans (p ▸ map_zero _))))) a.inv)
    rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 t0)] at this
    exact this.not_gt t1
  have e : ∀ j (h : j ≠ i), ((fun o : Option {j // j ≠ i} => o.elim t w) ∘ (Equiv.optionSubtypeNe i).symm) j = w ⟨j, h⟩ := fun j h => by
    rw [Function.comp_apply, Equiv.optionSubtypeNe_symm_of_ne h]
    rfl
  refine ⟨_, ⟨(((hw.option_iff_transcendental t).2 tr).comp _ (Equiv.optionSubtypeNe i).symm.injective).isTranscendenceBasis_of_trdeg_le_of_finite tb.cardinalMk_eq_trdeg.ge, ?_, fun P n m => ?_⟩, e⟩
  · rwa [Function.comp_apply, Equiv.optionSubtypeNe_symm_self]
  · obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range P (Subtype.val : {j // j ≠ i} → σ) Subtype.val_injective fun j q => ⟨⟨j, fun z => m (z ▸ q)⟩, rfl⟩
    rw [aeval_rename, show _ ∘ Subtype.val = w from funext fun j => e j.1 j.2]
    exact ind Q fun z => n (z ▸ map_zero _)

theorem ideal_exists_of_prime_lem [Finite σ] [DecidableEq σ] [Finite ι] {z : σ → K} (tb : IsTranscendenceBasis k z) (ξ : ι → K) (top : IntermediateField.adjoin k (range ξ) = ⊤) {Δ a : K}
    (hΔ : Δ ∈ Algebra.adjoin k (range ξ)) (O : ValuationSubring K) (matrix_linear_eventually_lem_124 : ∀ c, algebraMap k K c ∈ O) (hξ : ∀ l, ξ l ∈ O) (v : O.valuation Δ = 1) (sum_le_lem_288 : a ∉ O) :
    ∃ (O : ValuationSubring K) (u : σ → K) (i : σ), (IsTranscendenceBasis k u ∧ O.valuation (u i) < 1 ∧ ∀ P : MvPolynomial σ k, P ≠ 0 → i ∉ P.vars → O.valuation (aeval u P) = 1) ∧
      (∀ j ≠ i, u j ∈ range ξ) ∧ (∀ l, ξ l ∈ O) ∧ O.valuation Δ = 1 ∧ a ∉ O := by
  have d0 : Δ ≠ 0 := fun z => by simp [z] at v
  have sub : range ξ ⊆ range fun o : Option ι => o.elim Δ⁻¹ ξ := range_subset_iff.2 fun l => ⟨some l, rfl⟩
  have top' := eq_top_iff.2 (top.ge.trans (IntermediateField.adjoin.mono k _ _ sub))
  obtain ⟨φ, inj, hφ, int⟩ := core_arithmetic_eq_lem_22208 tb _ top'
  let _ : Algebra (MvPolynomial σ k) K := φ.toRingHom.toAlgebra
  have _ : FaithfulSMul (MvPolynomial σ k) K := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  have _ : Algebra.IsAlgebraic (MvPolynomial σ k) K := polynomial_rings_prop_lem_142 top' int
  have le : Algebra.adjoin k (range fun o : Option ι => o.elim Δ⁻¹ ξ) ≤ { O.toSubring.toSubsemiring with algebraMap_mem' := matrix_linear_eventually_lem_124 } := Algebra.adjoin_le (by
    rintro _ ⟨_ | l, rfl⟩
    · exact (O.valuation_le_one_iff _).1 ((map_inv₀ _ _).trans (by rw [v, inv_one])).le
    · exact hξ l)
  obtain ⟨π, U, pp, core_arithmetic_ne_zero_lem_572, MatrixLinearNs646, lt, un⟩ := artin_galois_exists_lem_16 (R := MvPolynomial σ k) fun i => sum_le_lem_288 (convex_measure_mem_lem_12 O (fun r => le (hφ r)) i)
  have OptimalSubvarieties : ∀ x ∈ Algebra.adjoin k (range fun o : Option ι => o.elim Δ⁻¹ ξ), x ∈ U := fun x m => convex_measure_mem_lem_12 U MatrixLinearNs646 (int x m)
  have xU : ∀ l, ξ l ∈ U := fun l => OptimalSubvarieties _ (Algebra.subset_adjoin ⟨some l, rfl⟩)
  have matrix_linear_eq_lem_1834 : Δ⁻¹ ∈ U := OptimalSubvarieties _ (Algebra.subset_adjoin ⟨none, rfl⟩)
  obtain ⟨i, hi⟩ : π.vars.Nonempty := Finset.nonempty_iff_ne_empty.2 fun z => by
    have e := vars_eq_empty_iff_eq_C.1 z
    refine pp.not_isUnit ?_
    rw [e]
    exact (Ne.isUnit fun c => pp.ne_zero (e.trans ((congrArg C c).trans C_0))).map C
  obtain ⟨f, hf⟩ := swap U (fun c => OptimalSubvarieties _ (Subalgebra.algebraMap_mem _ c)) ξ xU hΔ d0 matrix_linear_eq_lem_1834 (fun j : {j // j ≠ i} => φ (X j.1)) (fun j => hφ _) fun P n => by
    have n' : rename (Subtype.val : {j // j ≠ i} → σ) P ≠ 0 := (map_ne_zero_iff _ (rename_injective _ Subtype.val_injective)).2 n
    refine (congrArg _ ((aeval_rename Subtype.val (φ ∘ X) P).symm.trans (DFunLike.congr_fun (aeval_unique φ).symm _))).trans (un _ fun ⟨q, e⟩ => ?_)
    have m : i ∈ (rename (Subtype.val : {j // j ≠ i} → σ) P).vars := by
      rw [e] at n' ⊢
      rw [vars_def, Multiset.mem_toFinset] at hi ⊢
      rw [degrees_mul_eq pp.ne_zero (right_ne_zero_of_mul n')]
      exact Multiset.mem_add.2 (.inl hi)
    obtain ⟨j, -, q⟩ := mem_vars_rename _ _ m
    exact j.2 q
  obtain ⟨u, hu, e⟩ := ArtinGaloisStruct12 tb U i _ ((map_ne_zero_iff _ inj).2 pp.ne_zero) lt hf
  exact ⟨U, u, i, hu, fun j h => ⟨_, (e j h).symm⟩, xU, mvpoly_poly_eq_lem U d0 (OptimalSubvarieties _ (Algebra.adjoin_mono sub hΔ)) matrix_linear_eq_lem_1834, core_arithmetic_ne_zero_lem_572⟩
end UniformPoints2.CoreArithmeticNs1610
