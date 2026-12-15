import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.PolynomialRings.CoreArithmeticNs1610BaseConvexMeasureMem

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.PolynomialRingsNs530.W
open Set MvPolynomial UniformPoints2.CoreArithmeticNs1610

variable {k K ι σ : Type} [Field k] [Field K] [Algebra k K]

theorem polynomial_rings_prop_lem_782 {R : Type} [CommRing R] [IsDomain R] [Algebra R K] {S : Set K}
    (hK : Algebra.IsAlgebraic (IntermediateField.adjoin k S) K)
    (hR : ∀ r, algebraMap R K r ∈ Algebra.adjoin k S) (h : ∀ x ∈ Algebra.adjoin k S, IsIntegral R x) :
    Algebra.IsAlgebraic R K := by
  let B := Algebra.adjoin k S
  let _ : Algebra R B := ((algebraMap R K).codRestrict B hR).toAlgebra
  have _ : IsScalarTower R B K := .of_algebraMap_eq fun _ => rfl
  have _ : Algebra.IsIntegral R B :=
    ⟨fun x => (isIntegral_algHom_iff (IsScalarTower.toAlgHom R B K) Subtype.val_injective).1 (h x.1 x.2)⟩
  have _ : Algebra.IsAlgebraic B K := IntermediateField.isAlgebraic_adjoin_iff_top.1 hK
  exact Algebra.IsIntegral.trans_isAlgebraic R B K

theorem mvpoly_poly_inj_mem_lem [Finite ι] {z : σ → K} (tb : IsTranscendenceBasis k z) (ξ : ι → K)
    (hK : Algebra.IsAlgebraic (IntermediateField.adjoin k (range ξ)) K) : ∃ φ : MvPolynomial σ k →ₐ[k] K,
    Function.Injective φ ∧ (∀ r, φ r ∈ Algebra.adjoin k (range ξ)) ∧ ∀ x ∈ Algebra.adjoin k (range ξ), φ.toRingHom.IsIntegralElem x := by
  have _ : Algebra.FiniteType k (Algebra.adjoin k (range ξ)) := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, finite_range ξ, rfl⟩)
  obtain ⟨s, g, inj, int⟩ := exists_integral_inj_algHom_of_fg k (Algebra.adjoin k (range ξ))
  obtain ⟨e⟩ : Nonempty (σ ≃ Fin s) := by
    let _ : Algebra (MvPolynomial (Fin s) k) K := ((Subalgebra.val _).comp g).toRingHom.toAlgebra
    have _ : IsScalarTower k (MvPolynomial (Fin s) k) K := .of_algHom ((Subalgebra.val _).comp g)
    have _ : FaithfulSMul (MvPolynomial (Fin s) k) K := (faithfulSMul_iff_algebraMap_injective _ _).2 (Subtype.val_injective.comp inj)
    have _ : Algebra.IsAlgebraic (MvPolynomial (Fin s) k) K := polynomial_rings_prop_lem_782 hK (fun r => (g r).2) fun x m => (int ⟨x, m⟩).map (Subalgebra.val _).toRingHom
    rw [← Cardinal.eq, tb.cardinalMk_eq_trdeg, ← trdeg_add_eq k (MvPolynomial (Fin s) k), trdeg_eq_zero (R := MvPolynomial (Fin s) k), add_zero, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id]
  exact ⟨(Subalgebra.val _).comp (g.comp (rename e)), Subtype.val_injective.comp (inj.comp (rename_injective e e.injective)), fun r => (g _).2, fun x m =>
    (RingHom.IsIntegral.trans (rename (R := k) e).toRingHom g.toRingHom (RingHom.isIntegral_of_surjective _ (renameEquiv k e).surjective) int ⟨x, m⟩).map (Subalgebra.val _).toRingHom⟩

theorem mvpoly_poly_val_exists_lem_4 [Finite σ] [DecidableEq σ] [Finite ι] {z : σ → K} (tb : IsTranscendenceBasis k z) (ξ : ι → K)
    (hK : Algebra.IsAlgebraic (IntermediateField.adjoin k (range ξ)) K) {a : K}
    (O : ValuationSubring K) (matrix_linear_eventually_lem_124 : ∀ c, algebraMap k K c ∈ O) (hξ : ∀ l, ξ l ∈ O) (sum_le_lem_288 : a ∉ O) :
    ∃ (O : ValuationSubring K) (u : σ → K) (i : σ), (IsTranscendenceBasis k u ∧ O.valuation (u i) < 1 ∧ ∀ P : MvPolynomial σ k, P ≠ 0 → i ∉ P.vars → O.valuation (aeval u P) = 1) ∧
      (∀ j ≠ i, u j ∈ range ξ) ∧ (∀ l, ξ l ∈ O) ∧ a ∉ O := by
  have sub : range ξ ⊆ range fun o : Option ι => o.elim (1 : K)⁻¹ ξ := range_subset_iff.2 fun l => ⟨some l, rfl⟩
  obtain ⟨φ, inj, hφ, int⟩ := mvpoly_poly_inj_mem_lem tb ξ hK
  let _ : Algebra (MvPolynomial σ k) K := φ.toRingHom.toAlgebra
  have _ : FaithfulSMul (MvPolynomial σ k) K := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  have _ : Algebra.IsAlgebraic (MvPolynomial σ k) K := polynomial_rings_prop_lem_782 hK hφ int
  have le : Algebra.adjoin k (range ξ) ≤ { O.toSubring.toSubsemiring with algebraMap_mem' := matrix_linear_eventually_lem_124 } := Algebra.adjoin_le (by
    rintro _ ⟨l, rfl⟩
    exact hξ l)
  obtain ⟨π, U, pp, core_arithmetic_ne_zero_lem_572, MatrixLinearNs646, lt, un⟩ := artin_galois_exists_lem_16 (R := MvPolynomial σ k) fun i => sum_le_lem_288 (convex_measure_mem_lem_12 O (fun r => le (hφ r)) i)
  have OptimalSubvarieties : ∀ x ∈ Algebra.adjoin k (range ξ), x ∈ U := fun x m => convex_measure_mem_lem_12 U MatrixLinearNs646 (int x m)
  have xU : ∀ l, ξ l ∈ U := fun l => OptimalSubvarieties _ (Algebra.subset_adjoin ⟨l, rfl⟩)
  have matrix_linear_eq_lem_1834 : (1 : K)⁻¹ ∈ U := by
    rw [inv_one]
    exact U.one_mem
  obtain ⟨i, hi⟩ : π.vars.Nonempty := Finset.nonempty_iff_ne_empty.2 fun z => by
    have e := vars_eq_empty_iff_eq_C.1 z
    refine pp.not_isUnit ?_
    rw [e]
    exact (Ne.isUnit fun c => pp.ne_zero (e.trans ((congrArg C c).trans C_0))).map C
  obtain ⟨f, hf⟩ := swap (Δ := 1) U (fun c => OptimalSubvarieties _ (Subalgebra.algebraMap_mem _ c)) ξ xU (Subalgebra.one_mem _) one_ne_zero matrix_linear_eq_lem_1834
      (fun j : {j // j ≠ i} => φ (X j.1)) (fun j => Algebra.adjoin_mono sub (hφ _)) fun P n => by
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
  exact ⟨U, u, i, hu, fun j h => ⟨_, (e j h).symm⟩, xU, core_arithmetic_ne_zero_lem_572⟩

theorem polynomial_rings_eq_lem_2624 : UniformPoints2.W.IsPolynomialRingsMemPred22 := by
  intro k K _ _ _ _ _ σ _ _ z D f A hA a ha O matrix_linear_eventually_lem_124 h_step_hyp_18290
  by_contra sum_le_lem_288
  have submoduleDef_132 : range (fun b : A => (b : K)) = (A : Set K) := by
    ext x
    simp
  obtain ⟨U, u, i, hu, hj, xU, core_arithmetic_ne_zero_lem_572⟩ := mvpoly_poly_val_exists_lem_4 f.tb (fun b : A => (b : K)) (by rw [submoduleDef_132]; exact hA) O matrix_linear_eventually_lem_124 (fun b => h_step_hyp_18290 b.1 b.2) sum_le_lem_288
  exact core_arithmetic_ne_zero_lem_572 (ha U ⟨fun b hb => xU ⟨b, hb⟩, u, i, hu, fun j h => by
    obtain ⟨b, e⟩ := hj j h
    rw [← e]
    exact b.2⟩)

end UniformPoints2.PolynomialRingsNs530.W
