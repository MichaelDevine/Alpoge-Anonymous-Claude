import Proofs.ArtinGalois.ArtinGaloisNs2750ArtinGaloisLe
import Proofs.MatrixLinear.STop
import Proofs.MatrixLinear.SIff8
import Proofs.PolynomialRings.SOpt
import Proofs.ArtinGalois.MatrixLinearNs2212Mono
import Proofs.PolynomialRings.UniformPoints2MvpolyPolyEq
import Proofs.CoreArithmetic.WSchemesCurvesNs264
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.PolynomialRingsNs1304.Y
open MvPolynomial IntermediateField Set GT UniformBounds UniformBounds.ArtinGaloisNs2750
open ArtinGaloisNs3042 (polyIdealPrimeDef)
open Fintype (card)

section
variable {k Ω F K L R E ι ν α : Type} [Field k] [Field Ω] [Field F] [Field K] [Field L] [Field R] [Field E]

theorem mvpoly_poly_supp_le_lem_98 [Algebra k L] [Algebra k E] (j : L →ₐ[k] E) (x : ι → L) (Q : MvPolynomial ι k) : aeval (j ∘ x) Q = j (aeval x Q) := by
  rw [comp_aeval_apply]
  rfl
theorem polynomial_rings_eq_lem_3360 [Algebra k L] [Algebra k E] (j : L →ₐ[k] E) (x : ι → L) : polyIdealPrimeDef k (j ∘ x) = polyIdealPrimeDef k x :=
  Ideal.ext fun Q => by rw [polyIdealPrimeDef, polyIdealPrimeDef, RingHom.mem_ker, RingHom.mem_ker, mvpoly_poly_supp_le_lem_98, _root_.map_eq_zero]
theorem ev [Algebra k Ω] [Algebra Ω E] [Algebra k E] [IsScalarTower k Ω E] (e : ι → Ω) (x : ν → E) (Q : MvPolynomial (ι ⊕ ν) k) :
    aeval x (aeval (Sum.elim (C ∘ e) X) Q : MvPolynomial ν Ω) = aeval (Sum.elim (algebraMap Ω E ∘ e) x) Q :=
  DFunLike.congr_fun (MvPolynomial.algHom_ext (f := ((aeval x : MvPolynomial ν Ω →ₐ[Ω] E).restrictScalars k).comp
    (aeval (Sum.elim (C ∘ e) X))) (g := aeval (Sum.elim (algebraMap Ω E ∘ e) x)) fun i => by cases i <;> simp) Q
theorem ideal_exists_of_mvpoly_poly_lem_12 [Finite ν] [Algebra Ω K] [IsAlgClosed K] [Algebra Ω E] {T : Set (MvPolynomial ν Ω)} {P : MvPolynomial ν Ω}
    (h : ∀ x : ν → K, (∀ A ∈ T, aeval x A = 0) → aeval x P = 0) {y : ν → E} (hy : ∀ A ∈ T, aeval y A = 0) : aeval y P = 0 := by
  have m : P ∈ (Ideal.span T).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    exact fun x hx => h x fun A a => hx A (Ideal.subset_span a)
  exact (RingHom.ker_isPrime (aeval y : _ →ₐ[Ω] E)).radical_le_iff.2 (Ideal.span_le.2 hy) m
theorem mvpoly_poly_exists_lem_126 [Algebra k L] {x : ι → L} {a : L} (h : a ∈ adjoin k (range x)) :
    ∃ p q : MvPolynomial ι k, aeval x q ≠ 0 ∧ aeval x p = aeval x q * a := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_range_iff k x a).1 h
  by_cases z : aeval x q = 0
  · exact ⟨0, 1, by simp, by simp [z]⟩
  · exact ⟨p, q, z, (mul_div_cancel₀ _ z).symm⟩
theorem polynomial_rings_prop_of_mvpoly_poly_lem_538 [Algebra k L] {x : ι → L} {P : MvPolynomial (Option ι) k} {a a' : L} (h : aeval (fun o : Option ι => o.elim a x) P = 0)
    (h' : aeval (fun o : Option ι => o.elim a' x) P ≠ 0) : IsAlgebraic (adjoin k (range x)) a := by
  let ψ : MvPolynomial ι k →+* adjoin k (range x) := (aeval x).toRingHom.codRestrict _ fun p =>
    algebra_adjoin_le_adjoin _ _ ((Algebra.adjoin_range_eq_range_aeval k x).ge ⟨p, rfl⟩)
  have e : ∀ b : L, Polynomial.aeval b ((optionEquivLeft k ι P).map ψ) = aeval (fun o : Option ι => o.elim b x) P := fun b =>
    (Polynomial.eval₂_map _ _ _).trans (PolynomialRingsNs558.S.opt x b P).symm
  exact ⟨_, fun z => h' (by rw [← e, z, map_zero]), (e a).trans h⟩
theorem matrix_linear_eq_of_mvpoly_poly_lem [Algebra k L] [Fintype ι] {x : ι → L} (top : adjoin k (range x) = ⊤) :
    ∃ q ≤ card ι, ∃ s : Fin q → ι, IsTranscendenceBasis k (x ∘ s) := by
  have := CoreArithmeticNs3646.polynomial_rings_mem_lem_68 (Algebra.adjoin k (range x)) top fun a m =>
    isAlgebraic_algebraMap (⟨a, Algebra.subset_adjoin m⟩ : Algebra.adjoin k (range x))
  obtain ⟨t, s, ht⟩ := exists_isTranscendenceBasis_subset (R := k) (range x)
  choose f e using fun a : t => s a.2
  have i : f.Injective := fun a b h => Subtype.ext ((e a).symm.trans ((congrArg x h).trans (e b)))
  have := Finite.of_injective f i
  refine ⟨Nat.card t, (Nat.card_le_card_of_injective f i).trans_eq Nat.card_eq_fintype_card, f ∘ (Finite.equivFin t).symm, ?_⟩
  rw [← Function.comp_assoc, show x ∘ f = Subtype.val from funext e]
  exact (isTranscendenceBasis_equiv _).2 ht
theorem polynomial_rings_eq_lem_5500 [Algebra k L] [Finite ι] {x : ι → L} (top : adjoin k (range x) = ⊤) : ArtinGaloisNs k L :=
  ⟨(finite_range x).toFinset, by rwa [Finite.coe_toFinset]⟩
theorem card_le_of_mvpoly_poly_lem_20 [Algebra k L] [Countable k] (f : ArtinGaloisNs k L) : Countable L := by
  obtain ⟨S, h⟩ := f
  have := cardinalMk_adjoin_le k (S : Set L)
  rw [h, topEquiv.toEquiv.cardinal_eq] at this
  exact Cardinal.mk_le_aleph0_iff.1 (this.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
theorem card_supp_le_of_mvpoly_poly_lem_18 [Fintype ν] {P : MvPolynomial ν k} {c : ℕ} (l : P.totalDegree ≤ c) : P.support.card ≤ (c + 1) ^ card ν := by
  classical
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (c + 1)) (fun α : ν →₀ ℕ => (α : ν → ℕ))
    (fun α m => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le
      (((monomial_le_degreeOf i m).trans (degreeOf_le_totalDegree P i)).trans l)))) DFunLike.coe_injective.injOn).trans_eq ?_
  simp

theorem deriv_val_exists_of_mvpoly_poly_lem [Algebra k L] [CharZero k] [Fintype ι] {c : ι → L} {g : ℕ} (h : ∀ l, IsIntegral k (c l) ∧ (minpoly k (c l)).natDegree ≤ g) :
    ∃ n : ι → ℕ, (∀ l, n l ≤ g ^ card ι) ∧ ∀ l, c l ∈ adjoin k {∑ l, (n l : L) * c l} := by
  classical
  obtain ⟨A, _, _, _, φ, -⟩ : ∃ (A : Type) (_ : Field A) (_ : Algebra k A) (_ : IsAlgClosed A) (_ : L →ₐ[k] A), True :=
    ⟨AlgebraicClosure L, inferInstance, inferInstance, inferInstance, IsScalarTower.toAlgHom _ _ _, trivial⟩
  have := submoduleDef_248 k A
  obtain ⟨S, hS⟩ : ∃ S, S = (Fintype.piFinset fun l => ((minpoly k (c l)).aroots A).toFinset).erase (φ ∘ c) := ⟨_, rfl⟩
  have cS : S.card ≤ g ^ card ι := by
    rw [hS]
    refine Finset.card_erase_le.trans ((Fintype.card_piFinset _).trans_le (Finset.prod_le_pow_card _ _ _ fun l _ => ?_))
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (h l).2))
  obtain ⟨n, b, e⟩ : ∃ n : ι → ℕ, (∀ l, n l ≤ g ^ card ι) ∧ ∀ ρ ∈ S, ∑ l, (φ (c l) - ρ l) * n l ≠ 0 := by
    by_contra! z
    have := MvPolynomial.eq_zero_of_eval_zero_at_prod_finset (∏ ρ ∈ S, ∑ l, C (φ (c l) - ρ l) * X l)
      (fun _ => (Finset.range (g ^ card ι + 1)).image (Nat.cast : ℕ → A)) (fun i => by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
        refine Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ i).trans ((totalDegree_finsetProd _ _).trans
          ((Finset.sum_le_card_nsmul _ _ 1 fun ρ _ => ?_).trans (by simpa using cS))))
        exact (IsHomogeneous.sum _ _ _ fun l _ => (isHomogeneous_X A l).C_mul _).totalDegree_le) fun x hx => by
        choose n a b using fun i => Finset.mem_image.1 (hx i)
        obtain ⟨ρ, m, e⟩ := z n fun l => Nat.le_of_lt_succ (Finset.mem_range.1 (a l))
        rw [map_prod]
        exact Finset.prod_eq_zero m (by simpa only [map_sum, map_mul, eval_C, eval_X, b] using e)
    obtain ⟨ρ, m, e⟩ := Finset.prod_eq_zero_iff.1 this
    rw [hS] at m
    refine Finset.ne_of_mem_erase m (_root_.funext fun i => (sub_eq_zero.1 ?_).symm)
    simpa [Pi.single_apply] using congrArg (eval (Pi.single i 1)) e
  have := finiteDimensional_adjoin (K := k) (S := range c) (forall_mem_range.2 fun l => (h l).1)
  let d : ι → adjoin k (range c) := fun l => ⟨c l, subset_adjoin _ _ ⟨l, rfl⟩⟩
  have top := (Field.primitive_element_iff_algHom_eq_of_eval k A (fun _ => IsAlgClosed.splits _) (∑ l, (n l : adjoin k (range c)) * d l)
    (φ.comp (adjoin k (range c)).val)).2 fun ψ q => by
    have r : ψ ∘ d = φ ∘ c := by_contra fun z => e (ψ ∘ d) (hS ▸ Finset.mem_erase.2 ⟨z, Fintype.mem_piFinset.2 fun l =>
      Multiset.mem_toFinset.2 (Polynomial.mem_aroots.2 ⟨minpoly.ne_zero (h l).1, by
        rw [Function.comp_apply, Polynomial.aeval_algHom_apply, show minpoly k (c l) = minpoly k (d l) from
          (IntermediateField.minpoly_eq (d l)).symm, minpoly.aeval, map_zero]⟩)⟩) (by
      simp only [map_sum, map_mul, map_natCast] at q
      simp only [mul_sub, Finset.sum_sub_distrib, mul_comm _ (n _ : A)]
      exact sub_eq_zero.2 q)
    refine adjoin_algHom_ext k ?_
    rintro _ ⟨l, rfl⟩
    exact (congrFun r l).symm
  refine ⟨n, b, fun l => artin_galois_le_lem_1782 ((adjoin k (range c)).val : _ →+* L) (adjoin k {∑ l, (n l : L) * c l}).toSubfield
    (fun a => IntermediateField.algebraMap_mem _ a) ?_ (top.ge (mem_top (x := d l)))⟩
  rintro _ rfl
  simp only [map_sum, map_mul, map_natCast]
  exact mem_adjoin_simple_self k _

theorem coeff_prod_eq_lem {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module k M] [Module k N] [Module k P] (f : M →ₗ[k] N)
    (g : M →ₗ[k] P) (h : LinearMap.ker f ≤ LinearMap.ker g) : ∃ u : N →ₗ[k] P, ∀ a, u (f a) = g a := by
  obtain ⟨u, e⟩ := ((LinearMap.ker f).liftQ g h ∘ₗ f.quotKerEquivRange.symm.toLinearMap).exists_extend
  exact ⟨u, fun a => (DFunLike.congr_fun e ⟨f a, a, rfl⟩).trans
    (congrArg ((LinearMap.ker f).liftQ g h) (f.quotKerEquivRange_symm_apply_image a ⟨a, rfl⟩))⟩
theorem sum_iff_lem_44 [Algebra Ω R] [Algebra Ω E] [Algebra Ω K] [Fintype α] [DecidableEq α] [Fintype ν] (j : α → R →ₐ[Ω] E)
    (li : ∀ (κ : Type) (ψ : κ → R), LinearIndependent Ω ψ → LinearIndependent Ω fun J : α → κ => ∏ i, j i (ψ (J i))) (ρ : ν → R)
    {x : α × ν → K} (h : ∀ i, polyIdealPrimeDef Ω ρ ≤ polyIdealPrimeDef Ω fun l => x (i, l)) : polyIdealPrimeDef Ω (fun p : α × ν => j p.1 (ρ p.2)) ≤ polyIdealPrimeDef Ω x := by
  choose u hu using fun i => coeff_prod_eq_lem (aeval (R := Ω) ρ).toLinearMap (aeval (R := Ω) fun l => x (i, l)).toLinearMap fun P m => h i m
  let b := Module.Basis.ofVectorSpace Ω R
  obtain ⟨Λ, hΛ⟩ := coeff_prod_eq_lem (Finsupp.linearCombination Ω fun J : α → _ => ∏ i, j i (b (J i)))
    (Finsupp.linearCombination Ω fun J : α → _ => ∏ i, u i (b (J i))) ((LinearMap.ker_eq_bot.2 (li _ b b.linearIndependent)).trans_le bot_le)
  have key : ∀ r : α → R, Λ (∏ i, j i (r i)) = ∏ i, u i (r i) := fun r => DFunLike.congr_fun (Module.Basis.ext_multilinear (fun _ => b)
    (f := Λ.compMultilinearMap ((MultilinearMap.mkPiAlgebra Ω α E).compLinearMap fun i => (j i).toLinearMap))
    (g := (MultilinearMap.mkPiAlgebra Ω α K).compLinearMap u) fun J => by simpa using hΛ (Finsupp.single J 1)) r
  have all : ∀ P : MvPolynomial (α × ν) Ω, Λ (aeval (fun p : α × ν => j p.1 (ρ p.2)) P) = aeval x P := fun P => by
    induction P using MvPolynomial.induction_on' with
    | monomial m a =>
      have := key fun i => (aeval (R := Ω) ρ).toLinearMap (∏ l, X l ^ m (i, l))
      simp only [hu] at this
      simp only [AlgHom.toLinearMap_apply, map_prod, map_pow, aeval_X] at this
      rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type,
        Fintype.prod_prod_type, ← Algebra.smul_def, map_smul, this, Algebra.smul_def]
    | add p q a b => simp only [map_add, a, b]
  exact fun P m => (all P).symm.trans ((congrArg Λ m).trans (map_zero Λ))

theorem fin (pow : ArtinGaloisStruct596) (sub : IsMatrixLinearEqPred912) [CharZero k] [Algebra k Ω] [Algebra Ω R] [Algebra Ω K] [Algebra k K] [IsScalarTower k Ω K] [Countable Ω]
    (emb : ∀ (E : Type) [Field E] [Algebra Ω E] [Countable E], Nonempty (E →ₐ[Ω] K)) [Fintype ν] {e : ι → Ω} (core_arithmetic_eq_lem_17194 : adjoin k (range e) = ⊤)
    {ρ : ν → R} (top : adjoin Ω (range ρ) = ⊤) (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 Ω R) (D : IntermediateField Ω R) {d n : ℕ} {u : Fin d → D} (d0 : 0 < d)
    (tb : IsTranscendenceBasis Ω u) (n0 : 0 < n) (h : ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
      (j : Fin n → D →ₐ[Ω] L), MatrixLinearDefsNs2 j → ∃ W : IntermediateField k L, GeneralType k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L) :
    ∃ ξ : Fin n × ν → K, (∀ i, polyIdealPrimeDef Ω ρ ≤ polyIdealPrimeDef Ω fun l => ξ (i, l)) ∧ (∀ x : Fin n × ν → K, (∀ i, polyIdealPrimeDef Ω ρ ≤ polyIdealPrimeDef Ω fun l => x (i, l)) →
      polyIdealPrimeDef k (Sum.elim (algebraMap Ω K ∘ e) ξ) ≤ polyIdealPrimeDef k (Sum.elim (algebraMap Ω K ∘ e) x)) ∧
      ∃ W ≤ adjoin k (range (Sum.elim (algebraMap Ω K ∘ e) ξ)), W ≠ ⊥ ∧ GeneralType k W := by
  have := submoduleDef_248 k Ω
  obtain ⟨L, _, _, j, tensorPower⟩ := pow.1 Ω R (polynomial_rings_eq_lem_5500 top) (Fin n)
  obtain ⟨fL, -, -, h_step_hyp_60490, li, -⟩ := pow.2 Ω R (polynomial_rings_eq_lem_5500 top) polynomial_rings_eq_lem_2166 L (Fin n) j tensorPower
  have := card_le_of_mvpoly_poly_lem_20 fL
  obtain ⟨φ⟩ := emb L
  obtain ⟨σ, y, hy⟩ := exists_isTranscendenceBasis' D R
  have polynomial_rings_eq_lem_3548 : AlgebraicIndependent Ω fun p : Fin n × Fin d => ((φ.comp (j p.1)).comp D.val) (u p.2) :=
    ((h_step_hyp_60490 _ _ (artin_galois_prop_lem_1352 tb hy)).1.comp (Prod.map id Sum.inl) (Function.injective_id.prodMap Sum.inl_injective)).map' φ.toRingHom.injective
  obtain ⟨M, _, _, v, j', matrixLinearDef_270, core_arithmetic_eq_lem_15176⟩ := polynomial_rings_prop_of_mvpoly_poly_lem (fun i => (φ.comp (j i)).comp D.val) tb polynomial_rings_eq_lem_3548
  let _ : Algebra k M := ((algebraMap Ω M).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω M := .of_algebraMap_eq fun _ => rfl
  obtain ⟨W, g, al⟩ := h M j' matrixLinearDef_270
  refine ⟨φ ∘ fun p => j p.1 (ρ p.2), fun i => (polynomial_rings_eq_lem_3360 (φ.comp (j i)) ρ).ge, fun x hx Q m => (ev e x Q).symm.trans
    (((polynomial_rings_eq_lem_3360 φ _).trans_le (sum_iff_lem_44 j li ρ hx)) ((ev e _ Q).trans m)), adjoin k (range ((v.restrictScalars k).comp W.val)),
    adjoin_le_iff.2 (range_subset_iff.2 fun a => ?_), fun z => ?_, finrank_det_le_of_submodule_matrix_lem sub _ g⟩
  · generalize IsConvexMeasureExistsPred82 : adjoin k (range (Sum.elim (algebraMap Ω K ∘ e) (φ ∘ fun p : Fin n × ν => j p.1 (ρ p.2)))) = Z
    have c : ∀ c, algebraMap Ω K c ∈ Z.toSubfield := fun c => artin_galois_le_lem_1782 (algebraMap Ω K) Z.toSubfield
      (fun c => IsScalarTower.algebraMap_apply k Ω K c ▸ Z.algebraMap_mem c)
      (forall_mem_range.2 fun i => IsConvexMeasureExistsPred82.le (subset_adjoin _ _ ⟨.inl i, rfl⟩)) (core_arithmetic_eq_lem_17194.ge mem_top)
    refine artin_galois_le_lem_1782 (v : M →+* K) Z.toSubfield (fun a => (v.commutes a).symm ▸ c a) (fun a m => ?_) ((artin_galois_eq_lem_6948 matrixLinearDef_270).ge mem_top)
    obtain ⟨i, r, rfl⟩ := mem_iUnion.1 m
    have := artin_galois_le_lem_1782 (φ.comp (j i) : R →+* K) Z.toSubfield (fun a => ((φ.comp (j i)).commutes a).symm ▸ c a)
      (forall_mem_range.2 fun l => IsConvexMeasureExistsPred82.le (subset_adjoin _ _ ⟨.inr (i, l), rfl⟩)) (top.ge (mem_top (x := (r : R))))
    exact (congrArg (· ∈ Z.toSubfield) (core_arithmetic_eq_lem_15176 i r)).mpr this
  · have := artin_galois_eq_lem_2708 (K' := Ω) (v : M →+* K) (fun c : adjoin Ω (W : Set M) => artin_galois_prop_lem_1692 (v : M →+* K)
      (fun a => (v.commutes a).symm ▸ isAlgebraic_algebraMap a) (fun a m => by
        obtain ⟨c, e⟩ := mem_bot.1 (z.le (subset_adjoin _ _ ⟨⟨a, m⟩, rfl⟩))
        exact (congrArg _ e).mp ((isAlgebraic_algebraMap c).tower_top Ω)) c.2) (al.isAlgebraic (j' ⟨0, n0⟩ (u ⟨0, d0⟩)))
    exact polynomial_rings_eq_lem_3548.transcendental (⟨0, n0⟩, ⟨0, d0⟩) ((congrArg _ (core_arithmetic_eq_lem_15176 _ _)).mp this)

variable [Algebra Ω F] [Algebra F L] [Algebra Ω L] [IsScalarTower Ω F L] {ξ : ν → L}
variable (k Ω F ξ) in
theorem artin_galois_exists_lem_806 [Algebra k Ω] : ∃ (R M : Type) (_ : Field R) (_ : Field M) (_ : Algebra Ω R) (_ : Algebra k R) (_ : IsScalarTower k Ω R) (_ : Algebra F M)
    (_ : Algebra Ω M) (_ : Algebra k M) (_ : IsScalarTower Ω F M) (_ : IsScalarTower k Ω M) (ρ : ν → R) (j : R →ₐ[Ω] M) (v : M →ₐ[F] L),
      adjoin Ω (range ρ) = ⊤ ∧ adjoin F (range (j ∘ ρ)) = ⊤ ∧ ∀ l, v (j (ρ l)) = ξ l := by
  let _ : Algebra k (adjoin Ω (range ξ)) := ((algebraMap Ω _).comp (algebraMap k Ω)).toAlgebra
  let _ : Algebra k (adjoin F (range ξ)) := ((algebraMap Ω _).comp (algebraMap k Ω)).toAlgebra
  have le : adjoin Ω (range ξ) ≤ (adjoin F (range ξ)).restrictScalars Ω := adjoin_le_iff.2 (subset_adjoin F _)
  refine ⟨adjoin Ω (range ξ), adjoin F (range ξ), inferInstance, inferInstance, inferInstance, inferInstance, .of_algebraMap_eq fun _ => rfl,
    inferInstance, inferInstance, inferInstance, inferInstance, .of_algebraMap_eq fun _ => rfl, fun l => ⟨ξ l, subset_adjoin _ _ ⟨l, rfl⟩⟩,
    ⟨((adjoin Ω (range ξ)).val : _ →+* L).codRestrict _ fun a => le a.2, fun _ => rfl⟩, (adjoin F (range ξ)).val, matrix_linear_prop_lem_2282 _ _ ?_, matrix_linear_prop_lem_2282 _ _ ?_,
    fun _ => rfl⟩ <;> exact adjoin.mono _ _ _ (range_subset_iff.2 fun l => ⟨_, ⟨l, rfl⟩, rfl⟩)
variable [Finite ν] [IsAlgClosed F]
theorem toF {P : MvPolynomial ν F} (h : ∀ x : ν → F, polyIdealPrimeDef Ω ξ ≤ polyIdealPrimeDef Ω x → aeval x P = 0) : aeval ξ P = 0 :=
  ideal_exists_of_mvpoly_poly_lem_12 (K := F) (T := map (algebraMap Ω F) '' polyIdealPrimeDef Ω ξ) (fun x hx => h x fun A a => (aeval_map_algebraMap F x A).symm.trans (hx _ ⟨A, a, rfl⟩))
    (forall_mem_image.2 fun A a => (aeval_map_algebraMap F ξ A).trans a)
variable [Algebra F K] [Algebra Ω K] [Algebra K L] [IsScalarTower Ω F K] [IsScalarTower F K L]
  (hK : ∀ P : MvPolynomial ν K, aeval ξ P = 0 → ∀ x : ν → K, polyIdealPrimeDef Ω ξ ≤ polyIdealPrimeDef Ω x → aeval x P = 0)
include hK
theorem sum_eq_zero_of_mvpoly_poly_lem_12 (m : α → MvPolynomial ν F) (s : Finset α) (c : α → K) (h : ∑ a ∈ s, c a • aeval ξ (m a) = 0) (φ : K →ₗ[F] F) :
    ∑ a ∈ s, φ (c a) • aeval ξ (m a) = 0 := by
  have := toF (Ω := Ω) (ξ := ξ) (P := ∑ a ∈ s, φ (c a) • m a) fun x hx => by
    have := congrArg φ (hK (∑ a ∈ s, c a • map (algebraMap F K) (m a)) (by simpa only [map_sum, map_smul, aeval_map_algebraMap] using h)
      (algebraMap F K ∘ x) (hx.trans (polynomial_rings_eq_lem_3360 (IsScalarTower.toAlgHom Ω F K) x).ge))
    simp only [map_sum, map_smul, aeval_map_algebraMap, aeval_algebraMap_apply, smul_eq_mul, mul_comm (c _), ← Algebra.smul_def, map_zero] at this
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using this
  simpa only [map_sum, map_smul] using this
theorem IsSumLtPred {ψ : α → L} (m : ∀ a, ψ a ∈ adjoin F (range ξ)) (li : LinearIndependent F ψ) : LinearIndependent K ψ := by
  classical
  choose p q q0 e using fun a => mvpoly_poly_exists_lem_126 (m a)
  refine linearIndependent_iff'.2 fun s c z a ha => (Module.forall_dual_apply_eq_zero_iff F _).1 fun φ =>
    linearIndependent_iff'.1 li s (fun a => φ (c a)) ?_ a ha
  have d : ∀ a ∈ s, aeval ξ (p a * ∏ b ∈ s.erase a, q b) = (∏ b ∈ s, aeval ξ (q b)) * ψ a := fun a ha => by
    rw [map_mul, map_prod, e, ← Finset.mul_prod_erase s _ ha, mul_right_comm]
  have := sum_eq_zero_of_mvpoly_poly_lem_12 hK (fun a => p a * ∏ b ∈ s.erase a, q b) s c (by
    rw [Finset.sum_congr rfl fun a ha => (congrArg (c a • ·) (d a ha)).trans (mul_smul_comm _ _ _).symm, ← Finset.mul_sum, z, mul_zero]) φ
  rw [Finset.sum_congr rfl fun a ha => (congrArg (φ (c a) • ·) (d a ha)).trans (mul_smul_comm _ _ _).symm, ← Finset.mul_sum] at this
  exact (mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun b _ => q0 b)
theorem artin_galois_prop_lem_2776 (down : MatrixLinearNs2428) [CharZero F] [Algebra F E] (J : E →ₐ[F] L) (f : ArtinGaloisNs F E) (m : ∀ a, J a ∈ adjoin F (range ξ))
    (g : GeneralType K (adjoin K (range J))) : GeneralType F E := by
  let j : E →ₐ[F] adjoin K (range J) := ⟨(J : E →+* L).codRestrict _ fun a => subset_adjoin K _ ⟨a, rfl⟩, fun c => Subtype.ext (J.commutes c)⟩
  have top : adjoin K (range j) = ⊤ := matrix_linear_prop_lem_2282 _ _ (adjoin.mono _ _ _ (range_subset_iff.2 fun a => ⟨j a, ⟨a, rfl⟩, rfl⟩))
  obtain ⟨σ, z, hz⟩ := exists_isTranscendenceBasis' F E
  have a : AlgebraicIndependent K (J ∘ z) := ArtinGaloisNs2328.S.matrix_linear_iff_lem_766.1 (ArtinGaloisNs2328.S.mvpoly_poly_eq_of_lin_indep_lem_2.2 (IsSumLtPred hK
    (fun _ => mul_mem (prod_mem fun i _ => pow_mem (m (z i)) _) (one_mem _)) (ArtinGaloisNs2328.S.mvpoly_poly_eq_of_lin_indep_lem_2.1 (ArtinGaloisNs2328.S.matrix_linear_iff_lem_766.2 (hz.1.map' J.toRingHom.injective)))))
  have b : AlgebraicIndependent K (j ∘ z) := AlgebraicIndependent.of_comp (adjoin K (range J)).val a
  exact down F K _ E j f ⟨top, (b.isTranscendenceBasis_iff_isAlgebraic.2 (CoreArithmeticNs3646.mvpoly_poly_exists_of_ideal_prime_lem j hz top)).cardinalMk_eq_trdeg.symm.trans
    hz.cardinalMk_eq_trdeg⟩ g
variable (F) in
theorem polynomial_rings_eq_lem_2166 [CharZero Ω] [Algebra.IsAlgebraic Ω F] {a : L} (m : a ∈ adjoin Ω (range ξ)) (al : IsAlgebraic Ω a) : ∃ c, algebraMap Ω L c = a := by
  have : IsAlgClosure Ω F := ⟨‹_›, ‹_›⟩
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one F a (IsAlgClosed.degree_eq_one_of_irreducible F
    (minpoly.irreducible (al.tower_top F).isIntegral))
  obtain ⟨p, q, q0, e⟩ := mvpoly_poly_exists_lem_126 m
  have all : ∀ x : ν → F, polyIdealPrimeDef Ω ξ ≤ polyIdealPrimeDef Ω x → aeval x p = aeval x q * c := fun x hx => (algebraMap F K).injective (by
    have := hK (map (algebraMap F K) (map (algebraMap Ω F) p - map (algebraMap Ω F) q * C c))
      (by rw [aeval_map_algebraMap, map_sub, map_mul, aeval_map_algebraMap, aeval_map_algebraMap, aeval_C, e, sub_self])
      (algebraMap F K ∘ x) (hx.trans (polynomial_rings_eq_lem_3360 (IsScalarTower.toAlgHom Ω F K) x).ge)
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, map_sub, map_mul, aeval_map_algebraMap, aeval_map_algebraMap, aeval_C, map_sub,
      sub_eq_zero] at this
    exact this)
  obtain ⟨x, hx, n⟩ : ∃ x : ν → F, polyIdealPrimeDef Ω ξ ≤ polyIdealPrimeDef Ω x ∧ aeval x q ≠ 0 := by
    by_contra! z
    exact q0 ((aeval_map_algebraMap F ξ q).symm.trans (toF fun x hx => (aeval_map_algebraMap F x q).trans (z x hx)))
  obtain ⟨b, rfl⟩ := mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := Ω) c).2 fun σ => by
    have := all _ (hx.trans (polynomial_rings_eq_lem_3360 (σ : F →ₐ[Ω] F) x).ge)
    rw [mvpoly_poly_supp_le_lem_98, mvpoly_poly_supp_le_lem_98, all x hx, map_mul] at this
    exact mul_left_cancel₀ ((_root_.map_ne_zero _).2 n) this)
  exact ⟨b, IsScalarTower.algebraMap_apply Ω F L b⟩
end

section
open DynamicalSetting (ArtinGaloisStruct462)
open MatrixLinearNs2212 (PolynomialRingsNs8 CoreArithmeticNs930 U ArtinGaloisNs164 CoreArithmeticNs3798 core_arithmetic_le_lem_1462 core_arithmetic_le_lem_4544 core_arithmetic_le_lem_1444)
open ArtinGaloisNs2964 (MatrixLinearNs466)
variable {Ω F K L R ι ν τ γ : Type} [Field Ω] [Field F] [Field K] [Field L] [Field R] [Fintype ι] [Fintype ν] [Fintype τ] [Fintype γ] {g G : ℕ}
theorem core_arithmetic_le_lem_602 (j : R →+* L) {z : τ → R} {a : R} : MatrixLinearNs466 (j ∘ z) g (j a) ↔ MatrixLinearNs466 z g a := and_congr_right fun _ => exists_congr fun H => by
  rw [show (fun o : Option τ => o.elim (j a) (j ∘ z)) = fun o => j.toIntAlgHom (o.elim a z) from _root_.funext fun o => by cases o <;> rfl,
    ← comp_aeval_apply, _root_.map_eq_zero]
theorem ExpStruct28 (h_step_hyp_45510 : MatrixLinearNs2212.IsMvpolyPolyIdealExistsPred58) [Algebra ArtinGaloisStruct462 Ω] [Algebra Ω R] [Algebra ArtinGaloisStruct462 R] [IsScalarTower ArtinGaloisStruct462 Ω R] {e : ι → Ω} (top : adjoin ArtinGaloisStruct462 (range e) = ⊤)
    (h : ArtinGaloisNs164 g (polyIdealPrimeDef ArtinGaloisStruct462 e)) (o : 1 ≤ g) (c : card (ι ⊕ ν) ≤ g) {ρ : ν → R} {T : Set (MvPolynomial (ι ⊕ ν) ArtinGaloisStruct462)} (hT : ∀ A ∈ T, PolynomialRingsNs8 g A)
    (gen : ∀ (E : Type) [Field E] [Algebra Ω E] (x : ν → E), polyIdealPrimeDef Ω ρ ≤ polyIdealPrimeDef Ω x ↔ ∀ A ∈ T, aeval x (aeval (Sum.elim (C ∘ e) X) A : MvPolynomial ν Ω) = 0) :
    CoreArithmeticNs930 (U 25 g) (Sum.elim (algebraMap Ω R ∘ e) ρ) := by
  have r : ∀ P : MvPolynomial ι ArtinGaloisStruct462, aeval (Sum.elim (algebraMap Ω R ∘ e) ρ) (rename Sum.inl P) = 0 ↔ aeval e P = 0 := fun P => by
    rw [aeval_rename, Sum.elim_comp_inl, aeval_algebraMap_apply, _root_.map_eq_zero]
  refine ⟨c.trans (core_arithmetic_le_lem_1462 _ _), (h_step_hyp_45510 R (ι ⊕ ν) Empty g (by simpa using c)).2.1 (Ideal.span (T ∪ rename Sum.inl '' {P ∈ polyIdealPrimeDef ArtinGaloisStruct462 e | PolynomialRingsNs8 g P}))
    (.convexMeasureDef_16 rfl fun P m => m.elim (hT P) fun ⟨Q, q, e⟩ => e ▸ q.2.core_arithmetic_eq_lem_22754 o Sum.inl_injective) _ ⟨⟨RingHom.ker_isPrime _, Ideal.span_le.2 fun P m =>
      m.elim (fun m => (ev e ρ P).symm.trans ((gen R ρ).1 le_rfl P m)) fun ⟨Q, q, e⟩ => e ▸ (r Q).2 q.1⟩, fun p ⟨pp, tensorLiouvilleDef_126⟩ le Q m => ?_⟩⟩
  obtain ⟨E, _, _, x, hx⟩ : ∃ (E : Type) (_ : Field E) (_ : Algebra ArtinGaloisStruct462 E) (x : ι ⊕ ν → E), ∀ Q, aeval x Q = 0 ↔ Q ∈ p :=
    ⟨FractionRing (_ ⧸ p), inferInstance, inferInstance, algebraMap (_ ⧸ p) _ ∘ fun i => Ideal.Quotient.mkₐ ArtinGaloisStruct462 p (X i), fun Q => by
      rw [aeval_algebraMap_apply, ← comp_aeval_apply, aeval_X_left_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      exact Ideal.Quotient.eq_zero_iff_mem⟩
  obtain ⟨φ, hφ⟩ := ArtinGaloisNs1172.S.artin_galois_eq_lem_6632 e top (x ∘ Sum.inl) fun P => by
    rw [← aeval_rename, hx]
    exact ⟨fun a => (r P).1 (le a), fun a => h.le (J := p.comap (rename Sum.inl)) (fun Q q s => tensorLiouvilleDef_126 (Ideal.subset_span (.inr ⟨Q, ⟨q, s⟩, rfl⟩))) a⟩
  let _ : Algebra Ω E := φ.toRingHom.toAlgebra
  have : IsScalarTower ArtinGaloisStruct462 Ω E := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have s : Sum.elim (algebraMap Ω E ∘ e) (x ∘ Sum.inr) = x := _root_.funext fun i => by
    cases i
    exacts [hφ _, rfl]
  rw [← hx, ← s, ← ev]
  exact (gen E _).2 (fun A a => by rw [ev, s, hx]; exact tensorLiouvilleDef_126 (Ideal.subset_span (.inl a))) ((ev e ρ Q).trans m)
variable (matrix_linear_eq_of_mvpoly_poly_lem_274 : MatrixLinearNs2212.IsMvpolyPolyDerivIffPred2) [Algebra ArtinGaloisStruct462 L] {z : τ → L}
include matrix_linear_eq_of_mvpoly_poly_lem_274
theorem mvpoly_poly_exists_lem_50 {a : L} (h : MatrixLinearNs466 z g a) (c : card τ + 1 ≤ g) :
    ∃ P ≠ (0 : MvPolynomial (Option τ) ArtinGaloisStruct462), PolynomialRingsNs8 (g + 2) P ∧ aeval (fun o : Option τ => o.elim a z) P = 0 := by
  obtain ⟨-, H, a, b, e⟩ := h
  exact ⟨_, (map_ne_zero_iff _ (map_injective _ (algebraMap ℤ ArtinGaloisStruct462).injective_int)).2 a,
    (matrix_linear_eq_of_mvpoly_poly_lem_274 L (Option τ) Empty g (by simpa using c)).2.2.1 H b, (aeval_map_algebraMap ArtinGaloisStruct462 _ H).trans e⟩
theorem core_arithmetic_le_lem_1618 (matrixMatrixDef_114 : MatrixLinearNs2212.MatrixLinearNs502) {η : ι → L} {c c' : L} {P : MvPolynomial (Option ι) ArtinGaloisStruct462} (n : card τ + card ι + 1 ≤ g) (h : ∀ i, MatrixLinearNs466 z g (η i)) (p : PolynomialRingsNs8 g P)
    (e : aeval (fun o : Option ι => o.elim c η) P = 0) (e' : aeval (fun o : Option ι => o.elim c' η) P ≠ 0) : MatrixLinearNs466 z (U 10 (g + 2)) c := by
  refine ⟨le_trans (by omega) (core_arithmetic_le_lem_1462 _ _), core_arithmetic_le_lem_4544 1 9 (g + 2) ▸ (matrix_linear_eq_of_mvpoly_poly_lem_274 L (Option τ) Empty _ (le_trans (by simp; omega) (core_arithmetic_le_lem_1462 _ _))).2.2.2.2.2.1 _
    (by_contra fun no => ?_)⟩
  obtain ⟨E, _, _, _, y, polynomial_rings_eq_lem_3548⟩ : ∃ (E : Type) (_ : Field E) (_ : Algebra ArtinGaloisStruct462 E) (_ : IsAlgClosed E) (y : Option τ → E), AlgebraicIndependent ArtinGaloisStruct462 y :=
    ⟨AlgebraicClosure (FractionRing (MvPolynomial (Option τ) ArtinGaloisStruct462)), inferInstance, inferInstance, inferInstance, _,
      ((MvPolynomial.algebraicIndependent_X (Option τ) ArtinGaloisStruct462).map' (f := IsScalarTower.toAlgHom ArtinGaloisStruct462 _ (FractionRing (MvPolynomial (Option τ) ArtinGaloisStruct462)))
        (IsFractionRing.injective _ _)).map' (f := IsScalarTower.toAlgHom ArtinGaloisStruct462 _ _) (RingHom.injective (algebraMap (FractionRing (MvPolynomial (Option τ) ArtinGaloisStruct462)) _))⟩
  obtain ⟨w, matrix_linear_le_lem_2338⟩ := (matrixMatrixDef_114 E (Option τ) (Option ι) (g + 2) (by simp; omega) ‹_›).1 L (fun o => o.elim c z) y (fun o => o.elim c' η) fun Q q =>
    ⟨fun a => by rw [show Q = 0 from by_contra fun b => no ⟨Q, b, q, a⟩, map_zero], fun a => by rw [algebraicIndependent_iff.1 polynomial_rings_eq_lem_3548 Q a, map_zero]⟩
  have mv : ∀ {σ : Type} (f : Option σ → Option τ ⊕ Option ι) (_ : f.Injective) {Q : MvPolynomial (Option σ) ArtinGaloisStruct462} (_ : PolynomialRingsNs8 (g + 2) Q),
      aeval (fun o : Option σ => o.elim (Sum.elim (fun o => o.elim c z) (fun o => o.elim c' η) (f none))
        (Sum.elim (fun o => o.elim c z) (fun o => o.elim c' η) ∘ f ∘ some)) Q = 0 ↔
      aeval (fun o : Option σ => o.elim (Sum.elim y w (f none)) (Sum.elim y w ∘ f ∘ some)) Q = 0 := fun f i Q q => by
    have := matrix_linear_le_lem_2338 _ (q.core_arithmetic_eq_lem_22754 (by omega) i)
    rw [aeval_rename, aeval_rename] at this
    convert this using 4 <;> exact _root_.funext fun o => by cases o <;> rfl
  have a1 : IsAlgebraic (adjoin ArtinGaloisStruct462 (range (w ∘ some))) (y none) := polynomial_rings_prop_of_mvpoly_poly_lem_538
    ((mv (fun o => o.elim (.inl none) (.inr ∘ some)) (by rintro (_ | _) (_ | _) h <;> simp_all) (p.mono (by omega))).1 e)
    (mt (mv .inr Sum.inr_injective (p.mono (by omega))).2 e')
  have a2 : ∀ i, IsAlgebraic (adjoin ArtinGaloisStruct462 (range (y ∘ some))) (w (some i)) := fun i => by
    obtain ⟨Q, q0, q, b⟩ := mvpoly_poly_exists_lem_50 matrix_linear_eq_of_mvpoly_poly_lem_274 (h i) (by omega)
    exact (ArtinGaloisNs2328.S.matrix_linear_le_lem_12 (x := fun o => o.elim (w (some i)) (y ∘ some)) (polynomial_rings_eq_lem_3548.comp _ (Option.some_injective _)) q0
      ((mv (fun o => o.elim (.inr (some i)) (.inl ∘ some)) (by rintro (_ | _) (_ | _) h <;> simp_all) q).1 b)).1.isAlgebraic
  have a3 : IsAlgebraic (adjoin ArtinGaloisStruct462 (range (y ∘ some))) (y none) := artin_galois_eq_lem_2708 (RingHom.id E) (fun c : adjoin ArtinGaloisStruct462 (range (w ∘ some)) =>
    artin_galois_prop_lem_1692 (F := ArtinGaloisStruct462) (S := range (w ∘ some)) (RingHom.id E) (fun a => (isAlgebraic_algebraMap a).tower_top _) (forall_mem_range.2 a2) c.2) a1
  rw [range_comp] at a3
  exact polynomial_rings_eq_lem_3548.transcendental_adjoin (s := range some) (i := none) (by simp) (isAlgebraic_adjoin_iff.1 a3)
variable (polynomial_rings_eq_lem_3548 : AlgebraicIndependent ArtinGaloisStruct462 z)
include polynomial_rings_eq_lem_3548
theorem sum_prop_of_mvpoly_poly_lem_2 {w : ι → L} (h : ∀ l, MatrixLinearNs466 z G (w l)) (f : γ → MvPolynomial ι ArtinGaloisStruct462) (p : ∀ l, PolynomialRingsNs8 G (f l)) (n : card ι + card γ + card τ + 2 ≤ G) :
    MatrixLinearNs466 z (U 2 G) (∑ l, aeval w (f l)) := by
  have l := core_arithmetic_le_lem_1462 1 G
  rw [← map_sum, ← core_arithmetic_le_lem_4544 1 1]
  exact (((matrix_linear_eq_of_mvpoly_poly_lem_274 L ι τ _ (by omega)).2.2.2.2.2.2 z polynomial_rings_eq_lem_3548).2 w fun l => (h l).mono (core_arithmetic_le_lem_1462 1 G)).1 _
    (MatrixLinearNs2212.artin_galois_le_lem_3234 ((matrix_linear_eq_of_mvpoly_poly_lem_274 L ι γ G (by omega)).2.1 f p).1 (by omega))
theorem sum_mem_lem_538 {w : ι → L} (h : ∀ l, MatrixLinearNs466 z g (w l)) (c : card τ + 1 ≤ g) (n : (g + 2) ^ card ι + 2 * card ι + g + 1 ≤ G) :
    ∃ n : ι → ℕ, MatrixLinearNs466 z (U 2 G) (∑ l, (n l : L) * w l) ∧ ∀ l, w l ∈ adjoin ArtinGaloisStruct462 (insert (∑ l, (n l : L) * w l) (range z)) := by
  have := submoduleDef_248 ArtinGaloisStruct462 (adjoin ArtinGaloisStruct462 (range z))
  obtain ⟨m, b, e⟩ := deriv_val_exists_of_mvpoly_poly_lem (k := adjoin ArtinGaloisStruct462 (range z)) (c := w) (g := g + 2) fun l => by
    obtain ⟨Q, q0, q, b⟩ := mvpoly_poly_exists_lem_50 matrix_linear_eq_of_mvpoly_poly_lem_274 (h l) c
    exact (ArtinGaloisNs2328.S.matrix_linear_le_lem_12 (x := fun o => o.elim (w l) z) polynomial_rings_eq_lem_3548 q0 b).imp_right fun a => a.trans ((degreeOf_le_totalDegree _ _).trans q.1)
  refine ⟨m, ?_, fun l => artin_galois_le_lem_1782 (RingHom.id L) (adjoin ArtinGaloisStruct462 (insert (∑ l, (m l : L) * w l) (range z))).toSubfield
    (fun a => adjoin.mono _ _ _ (subset_insert _ _) a.2) (fun a q => subset_adjoin _ _ (.inl q)) (e l)⟩
  have := sum_prop_of_mvpoly_poly_lem_2 matrix_linear_eq_of_mvpoly_poly_lem_274 polynomial_rings_eq_lem_3548 (G := G) (fun l => (h l).mono (by omega)) (fun l => monomial (Finsupp.single l 1) ((m l : ℤ) : ArtinGaloisStruct462))
    (fun l => MatrixLinearNs2212.mvpoly_poly_le_of_deg_lem (by omega) (MatrixLinearNs2212.artin_galois_le_lem_1626 (by have := b l; omega)) (by simp; omega)) (by omega)
  simpa [aeval_monomial] using this
theorem polynomial_rings_prop_of_mvpoly_poly_lem_930 [Algebra F L] {ξ : ν → L} (a : MvPolynomial ν F) (h : ∀ l, MatrixLinearNs466 z G (ξ l)) (h' : ∀ m ∈ a.support, MatrixLinearNs466 z G (algebraMap F L (a.coeff m)))
    (n : 2 * a.support.card + card ν + card τ + a.totalDegree + 2 ≤ G) : MatrixLinearNs466 z (U 2 G) (aeval ξ a) := by
  classical
  have := sum_prop_of_mvpoly_poly_lem_2 matrix_linear_eq_of_mvpoly_poly_lem_274 polynomial_rings_eq_lem_3548 (w := Sum.elim (fun m : a.support => algebraMap F L (a.coeff m)) ξ) (Sum.forall.2 ⟨fun m => h' _ m.2, h⟩)
    (fun m : a.support => X (.inl m) * rename .inr (monomial m.1 1)) (fun m => ⟨(totalDegree_mul _ _).trans ((add_le_add (totalDegree_X _).le
      ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans (le_totalDegree m.2)))).trans (by omega)), fun _ => by
        rw [rename_monomial, X, monomial_mul_monomial, coeff_monomial, mul_one]
        split_ifs
        exacts [MatrixLinearNs2212.deg_le_lem_48 (by omega), MatrixLinearNs2212.artin_galois_eq_zero_lem_864 (by omega)]⟩) (by simp; omega)
  simp only [map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, Sum.elim_inl, aeval_monomial, map_one, one_mul] at this
  rwa [a.as_sum, map_sum, ← Finset.sum_coe_sort, Finset.sum_congr rfl fun _ _ => aeval_monomial _ _ _]
theorem polynomial_rings_eq_lem_6798 {a b : L} (h : MatrixLinearNs466 z G a) (h' : MatrixLinearNs466 z G b) (matrix_linear_eq_lem_4104 : b ≠ 0) (n : card τ + 2 ≤ G) : MatrixLinearNs466 z (U 1 G) (a / b) :=
  (((matrix_linear_eq_of_mvpoly_poly_lem_274 L (Fin 2) τ G (by simp; omega)).2.2.2.2.2.2 z polynomial_rings_eq_lem_3548).2 ![a, b] (Fin.forall_fin_two.2 ⟨h, h'⟩)).1 _
    ⟨X 0, X 1, MatrixLinearNs2212.mvpoly_poly_eq_lem_2430 (by omega) _, MatrixLinearNs2212.mvpoly_poly_eq_lem_2430 (by omega) _, by simpa using matrix_linear_eq_lem_4104, by simpa using mul_div_cancel₀ a matrix_linear_eq_lem_4104⟩
end

section
open DynamicalSetting (ArtinGaloisStruct462)
open MatrixLinearNs2212 (PolynomialRingsNs8 CoreArithmeticNs930 U core_arithmetic_le_lem_1462 core_arithmetic_le_lem_4544 core_arithmetic_le_lem_1444)
open ArtinGaloisNs2964 (MatrixLinearNs466)
theorem polynomial_rings_iff_of_mvpoly_poly_lem_42 {k K L ι : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] (φ : K →ₐ[k] L) (a : K) (x : ι → K) (P : MvPolynomial (Option ι) k) :
    aeval (fun o : Option ι => o.elim (φ a) (φ ∘ x)) P = 0 ↔ aeval (fun o : Option ι => o.elim a x) P = 0 := by
  rw [← _root_.map_eq_zero φ, ← mvpoly_poly_supp_le_lem_98, show φ ∘ (fun o : Option ι => o.elim a x) = fun o => o.elim (φ a) (φ ∘ x) from
    _root_.funext fun o => by cases o <;> rfl]
theorem pre (matrix_linear_eq_of_mvpoly_poly_lem_274 : MatrixLinearNs2212.IsMvpolyPolyDerivIffPred2) (matrixMatrixDef_114 : MatrixLinearNs2212.MatrixLinearNs502) (h_step_hyp_45510 : MatrixLinearNs2212.IsMvpolyPolyIdealExistsPred58) (ids : MatrixLinearNs2212.IsArtinGaloisMemPred30) (down : MatrixLinearNs2428) {Ω K L ι : Type} (F : Type) [Field Ω] [Field F] [Field K] [Field L]
    [Fintype ι] [Algebra ArtinGaloisStruct462 Ω] [Algebra Ω F] [Algebra F K] [Algebra Ω K] [Algebra ArtinGaloisStruct462 K] [Algebra K L] [IsScalarTower ArtinGaloisStruct462 Ω K] [IsScalarTower Ω F K]
    [IsAlgClosed K] [IsAlgClosed F] [Algebra.IsAlgebraic Ω F] {N s c B g G : ℕ} {e : ι → Ω} (core_arithmetic_eq_lem_17194 : adjoin ArtinGaloisStruct462 (range e) = ⊤)
    (matrix_linear_le_lem_2338 : CoreArithmeticNs930 s (algebraMap Ω K ∘ e)) (n : card ι + N ≤ s) {T : Set (MvPolynomial (ι ⊕ Fin N) ArtinGaloisStruct462)} (hT : ∀ A ∈ T, PolynomialRingsNs8 s A) {ξ : Fin N → L}
    (hξ : ∀ P : MvPolynomial (Fin N) K, aeval ξ P = 0 ↔ ∀ x : Fin N → K, (∀ A ∈ T, aeval (Sum.elim (algebraMap Ω K ∘ e) x) A = 0) → eval x P = 0)
    {a : Option (Fin (N + 1)) → MvPolynomial (Fin N) K} (ha : ∀ o, (a o).totalDegree ≤ c ∧ ∀ m, ∃ P : MvPolynomial (Option ι) ArtinGaloisStruct462, PolynomialRingsNs8 c P ∧
      aeval (fun i : Option ι => i.elim ((a o).coeff m) (algebraMap Ω K ∘ e)) P = 0 ∧ ∃ a' : K, aeval (fun i : Option ι => i.elim a' (algebraMap Ω K ∘ e)) P ≠ 0)
    (a0 : aeval ξ (a none) ≠ 0) (gt : GeneralType K (adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none))))
    (nb : adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none)) ≠ ⊥) (hB : (s + 2) * (c + 1) ^ s + s ≤ B)
    (hg : U 10 (U 65 (2 * s + 2) + c + 2) ≤ g) (hG : (g + 2) ^ B + 2 * B + g + 1 ≤ G) :
    ∃ (R M : Type) (_ : Field R) (_ : Field M) (_ : Algebra Ω R) (_ : Algebra ArtinGaloisStruct462 R) (_ : IsScalarTower ArtinGaloisStruct462 Ω R) (_ : Algebra F M)
      (_ : Algebra Ω M) (_ : Algebra ArtinGaloisStruct462 M) (_ : IsScalarTower Ω F M) (_ : IsScalarTower ArtinGaloisStruct462 Ω M) (ρ : Fin N → R) (j : R →ₐ[Ω] M) (q d : ℕ)
      (t : Fin q → Ω) (y : Fin d → R) (z : Fin q ⊕ Fin d → R) (θ : R) (ω : F) (w : Fin (N + 1) ⊕ ι → M) (e' : Fin (N + 1) ⊕ ι → Ω),
      z = Sum.elim (algebraMap Ω R ∘ t) y ∧ adjoin Ω (range ρ) = ⊤ ∧
      (∀ x : Fin N → K, polyIdealPrimeDef Ω ρ ≤ polyIdealPrimeDef Ω x ↔ ∀ A ∈ T, aeval (Sum.elim (algebraMap Ω K ∘ e) x) A = 0) ∧ CoreArithmeticNs184 Ω R ∧ WittSubspaceNs64 F j ∧
      IsTranscendenceBasis ArtinGaloisStruct462 t ∧ adjoin ArtinGaloisStruct462 (range e') = ⊤ ∧ card (Fin q ⊕ Fin d) ≤ U 3 G + 2 ∧ card (Fin (N + 1) ⊕ ι) ≤ U 3 G + 2 ∧
      IsTranscendenceBasis ArtinGaloisStruct462 z ∧ Module.finrank (adjoin ArtinGaloisStruct462 (range z)) R ≤ U 3 G + 2 ∧ adjoin ArtinGaloisStruct462 (insert θ (range z)) = ⊤ ∧
      (∃ P ≠ (0 : MvPolynomial (Option (Fin q ⊕ Fin d)) ArtinGaloisStruct462), P.totalDegree ≤ U 3 G + 2 ∧ aeval (fun o : Option _ => o.elim θ z) P = 0) ∧
      (∀ i, w i ∈ adjoin Ω (insert (algebraMap F M ω) (range j))) ∧ (∀ a ∈ insert (algebraMap F M ω) (range w ∪ range (algebraMap Ω M ∘ e')),
        ∃ P ≠ (0 : MvPolynomial (Option (Fin q ⊕ Fin d)) ArtinGaloisStruct462), P.totalDegree ≤ U 3 G + 2 ∧ aeval (fun o : Option _ => o.elim a (j ∘ z)) P = 0) ∧
      GeneralType F (adjoin F (range w)) ∧ adjoin F (range w) ≠ ⊥ := by
  let _ : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
  let _ : Algebra Ω L := ((algebraMap K L).comp (algebraMap Ω K)).toAlgebra
  let _ : Algebra ArtinGaloisStruct462 L := ((algebraMap K L).comp (algebraMap ArtinGaloisStruct462 K)).toAlgebra
  have : IsScalarTower F K L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Ω K L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ArtinGaloisStruct462 K L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Ω F L := .of_algebraMap_eq fun c => congrArg (algebraMap K L) (IsScalarTower.algebraMap_apply Ω F K c)
  have := submoduleDef_248 ArtinGaloisStruct462 Ω
  have := submoduleDef_248 Ω F
  replace hξ : ∀ P : MvPolynomial (Fin N) K, aeval ξ P = 0 ↔ ∀ x : Fin N → K,
    (∀ A ∈ T, aeval (Sum.elim (algebraMap Ω K ∘ e) x) A = 0) → aeval x P = 0 := hξ
  have gen : ∀ (E : Type) [Field E] [Algebra Ω E] (x : Fin N → E), polyIdealPrimeDef Ω ξ ≤ polyIdealPrimeDef Ω x ↔
      ∀ A ∈ T, aeval x (aeval (Sum.elim (C ∘ e) X) A : MvPolynomial (Fin N) Ω) = 0 := fun E _ _ x =>
    ⟨fun h A m => h ((aeval_map_algebraMap K ξ _).symm.trans ((hξ _).2 fun x hx => (aeval_map_algebraMap K x _).trans ((ev e x A).trans (hx A m)))),
      fun h P m => ideal_exists_of_mvpoly_poly_lem_12 (K := K) (T := aeval (Sum.elim (C ∘ e) X) '' T) (fun x hx => (aeval_map_algebraMap K x P).symm.trans ((hξ _).1
        ((aeval_map_algebraMap K ξ P).trans m) x fun A a => (ev e x A).symm.trans (hx _ ⟨A, a, rfl⟩))) (forall_mem_image.2 h)⟩
  have hK : ∀ P : MvPolynomial (Fin N) K, aeval ξ P = 0 → ∀ x : Fin N → K, polyIdealPrimeDef Ω ξ ≤ polyIdealPrimeDef Ω x → aeval x P = 0 := fun P m x hx =>
    (hξ P).1 m x fun A a => (ev e x A).symm.trans ((gen K x).1 hx A a)
  have linear_recurrence_eq_lem_96 : ∀ c : Ω, IsAlgebraic F (algebraMap Ω K c) := fun c => IsScalarTower.algebraMap_apply Ω F K c ▸ isAlgebraic_algebraMap _
  have lift : ∀ o, ∃ b, map (algebraMap F K) b = a o := fun o => mem_range_map_iff_coeffs_subset.2 fun u hu => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hu
    obtain ⟨P, -, p, a', p'⟩ := (ha o).2 m
    have : IsAlgebraic F ((a o).coeff m) := artin_galois_eq_lem_2708 (RingHom.id K) (fun c : adjoin ArtinGaloisStruct462 (range (algebraMap Ω K ∘ e)) =>
      artin_galois_prop_lem_1692 (F := ArtinGaloisStruct462) (S := range (algebraMap Ω K ∘ e)) (RingHom.id K) (fun c => IsScalarTower.algebraMap_apply ArtinGaloisStruct462 Ω K c ▸ linear_recurrence_eq_lem_96 _)
        (forall_mem_range.2 fun i => linear_recurrence_eq_lem_96 (e i)) c.2) (polynomial_rings_prop_of_mvpoly_poly_lem_538 p p')
    exact minpoly.mem_range_of_degree_eq_one F _ (IsAlgClosed.degree_eq_one_of_irreducible F (minpoly.irreducible this.isIntegral))
  choose b hb using lift
  obtain rfl : (fun o => map (algebraMap F K) (b o)) = a := _root_.funext hb
  have cont_sum_eq_lem_2 : ∀ o, (b o).totalDegree ≤ c := fun o => by
    rw [totalDegree, ← support_map_of_injective _ (algebraMap F K).injective]
    exact (ha o).1
  obtain ⟨R, M, _, _, _, _, _, _, _, _, _, _, ρ, j, v, top, core_arithmetic_eq_lem_10966, core_arithmetic_eq_lem_15176⟩ := artin_galois_exists_lem_806 ArtinGaloisStruct462 Ω F ξ
  obtain rfl : v ∘ j ∘ ρ = ξ := _root_.funext core_arithmetic_eq_lem_15176
  simp only [aeval_map_algebraMap, mvpoly_poly_supp_le_lem_98, ← map_div₀] at a0 gt nb
  have h_step_hyp_9316 : polyIdealPrimeDef Ω (v ∘ j ∘ ρ) = polyIdealPrimeDef Ω ρ := polynomial_rings_eq_lem_3360 ((v.restrictScalars Ω).comp j) ρ
  have cm : ∀ c, v (j (algebraMap Ω R c)) = algebraMap Ω L c := ((v.restrictScalars Ω).comp j).commutes
  rw [h_step_hyp_9316] at gen
  obtain ⟨q, hq, s₁, t1⟩ := matrix_linear_eq_of_mvpoly_poly_lem core_arithmetic_eq_lem_17194
  obtain ⟨d, hd, s₂, t2⟩ := matrix_linear_eq_of_mvpoly_poly_lem top
  rw [Fintype.card_fin] at hd
  have tb := artin_galois_prop_lem_1352 t1 t2
  obtain ⟨z, hz⟩ : ∃ z, z = Sum.elim (algebraMap Ω R ∘ e ∘ s₁) (ρ ∘ s₂) := ⟨_, rfl⟩
  rw [← hz] at tb
  have c1 : card (Fin q ⊕ Fin d) ≤ s := by simp; omega
  have c2 : card (ι ⊕ Fin N) ≤ s := by simpa using n
  have l1 := core_arithmetic_le_lem_1462 25 (2 * s + 2)
  have sqrtNormIntegralDef := core_arithmetic_le_lem_1462 65 (2 * s + 2)
  have core_arithmetic_le_lem_1308 := (core_arithmetic_le_lem_1462 _ _).trans hg
  have core_arithmetic_le_lem_2090 := core_arithmetic_le_lem_1462 2 G
  have core_arithmetic_le_lem_6338 : U 2 G ≤ U 3 G := core_arithmetic_le_lem_1444
  have S1 : ∀ l, MatrixLinearNs466 z (U 65 (2 * s + 2)) (Sum.elim (algebraMap Ω R ∘ e) ρ l) := fun l => core_arithmetic_le_lem_4544 40 25 _ ▸ (ids R _ _ _ (by omega) _ z tb.1).2.2
    (ExpStruct28 h_step_hyp_45510 core_arithmetic_eq_lem_17194 (polynomial_rings_eq_lem_3360 (IsScalarTower.toAlgHom ArtinGaloisStruct462 Ω K) e ▸ matrix_linear_le_lem_2338.2.mono (show s ≤ 2 * s + 2 by omega) :) (by omega) (by omega) (fun A m => (hT A m).mono (by omega)) gen)
    (hz ▸ range_subset_iff.2 (Sum.forall.2 ⟨fun i => ⟨.inl _, rfl⟩, fun i => ⟨.inr _, rfl⟩⟩)) l
    (mem_algebraicClosure_iff.2 (tb.isAlgebraic_field.isAlgebraic _))
  have polynomial_rings_eq_lem_3548 : AlgebraicIndependent ArtinGaloisStruct462 (j ∘ z) := tb.1.map' (f := j.restrictScalars ArtinGaloisStruct462) j.toRingHom.injective
  have CoreArithmeticNs2740 : ∀ l, MatrixLinearNs466 (j ∘ z) (U 65 (2 * s + 2)) (j (Sum.elim (algebraMap Ω R ∘ e) ρ l)) := fun l => (core_arithmetic_le_lem_602 (j : R →+* M)).2 (S1 l)
  have MatrixLinearNs2454 : ∀ o m, MatrixLinearNs466 (j ∘ z) g (algebraMap F M ((b o).coeff m)) := fun o m => by
    obtain ⟨P, p, u, a', u'⟩ := (ha o).2 m
    have := core_arithmetic_le_lem_1618 matrix_linear_eq_of_mvpoly_poly_lem_274 matrixMatrixDef_114 (z := v ∘ j ∘ z) (g := U 65 (2 * s + 2) + c) (by omega)
      (fun i => (congrArg _ (cm (e i))).mp (((core_arithmetic_le_lem_602 (v : M →+* L)).2 (CoreArithmeticNs2740 (.inl i))).mono (by omega))) (p.mono (by omega))
      ((polynomial_rings_iff_of_mvpoly_poly_lem_42 (IsScalarTower.toAlgHom ArtinGaloisStruct462 K L) _ _ P).2 u) (mt (polynomial_rings_iff_of_mvpoly_poly_lem_42 (IsScalarTower.toAlgHom ArtinGaloisStruct462 K L) _ _ P).1 u')
    rw [coeff_map] at this
    exact (core_arithmetic_le_lem_602 (v : M →+* L)).1 ((congrArg _ (v.commutes _)).mpr (this.mono hg))
  have matrix_linear_eq_lem_12938 : ∀ o, (b o).support.card ≤ (c + 1) ^ s := fun o => (card_supp_le_of_mvpoly_poly_lem_18 (cont_sum_eq_lem_2 o)).trans (Nat.pow_le_pow_right c.succ_pos (by simp; omega))
  have combinatoricsGraphDef_634 : card (Σ o, (b o).support) ≤ (s + 2) * (c + 1) ^ s := Fintype.card_sigma.trans_le
    ((Finset.sum_le_card_nsmul _ _ _ fun o _ => (Fintype.card_coe _).trans_le (matrix_linear_eq_lem_12938 o)).trans (Nat.mul_le_mul_right _ (by simp; omega)))
  have combinatoricsGraphDef_290 : (c + 1) ^ s ≤ (s + 2) * (c + 1) ^ s := Nat.le_mul_of_pos_left _ (by omega)
  have tensorPower : ∀ x ≤ B, (g + 2) ^ x + 2 * x + g + 1 ≤ G := fun x h => by
    have := Nat.pow_le_pow_right (show 0 < g + 2 by omega) h
    omega
  obtain ⟨n₁, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := sum_mem_lem_538 matrix_linear_eq_of_mvpoly_poly_lem_274 polynomial_rings_eq_lem_3548 (w := fun p : Σ o, (b o).support => algebraMap F M ((b p.1).coeff p.2)) (fun p => MatrixLinearNs2454 _ _) (by omega)
    (tensorPower _ (by omega))
  obtain ⟨ω, hω⟩ : ∃ ω, algebraMap F M ω = ∑ p : Σ o, (b o).support, (n₁ p : M) * algebraMap F M ((b p.1).coeff p.2) :=
    ⟨∑ p : Σ o, (b o).support, (n₁ p : F) * (b p.1).coeff p.2, by simp only [map_sum, map_mul, map_natCast]⟩
  rw [← hω] at matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078
  obtain ⟨n₂, p1, p2⟩ := sum_mem_lem_538 matrix_linear_eq_of_mvpoly_poly_lem_274 tb.1 (fun l => (S1 l).mono (show _ ≤ g by omega)) (by omega) (tensorPower _ (by omega))
  generalize ∑ l, (n₂ l : R) * Sum.elim (algebraMap Ω R ∘ e) ρ l = θ at p1 p2
  have h_step_hyp_15552 : adjoin ArtinGaloisStruct462 (insert θ (range z)) = ⊤ := top_unique fun a _ => artin_galois_le_lem_1782 (RingHom.id R) (adjoin ArtinGaloisStruct462 (insert θ (range z))).toSubfield
    (fun c => artin_galois_le_lem_1782 (algebraMap Ω R) (adjoin ArtinGaloisStruct462 (insert θ (range z))).toSubfield
      (fun c => IsScalarTower.algebraMap_apply ArtinGaloisStruct462 Ω R c ▸ (adjoin ArtinGaloisStruct462 (insert θ (range z))).algebraMap_mem c)
      (forall_mem_range.2 fun i => p2 (.inl i)) (core_arithmetic_eq_lem_17194.ge mem_top)) (forall_mem_range.2 fun i => p2 (.inr i)) (top.ge mem_top)
  obtain ⟨P, P0, polynomial_rings_eq_lem_3520, coreArithmeticDef_660⟩ := mvpoly_poly_exists_lem_50 matrix_linear_eq_of_mvpoly_poly_lem_274 (p1.mono core_arithmetic_le_lem_6338) (by omega)
  have PolynomialRingsNs136 : ∀ o, MatrixLinearNs466 (j ∘ z) (U 2 G) (aeval (j ∘ ρ) (b o)) := fun o => polynomial_rings_prop_of_mvpoly_poly_lem_930 matrix_linear_eq_of_mvpoly_poly_lem_274 polynomial_rings_eq_lem_3548 _ (fun l => (CoreArithmeticNs2740 (.inr l)).mono (by omega))
    (fun m _ => (MatrixLinearNs2454 o m).mono (by omega)) (by have := matrix_linear_eq_lem_12938 o; have := cont_sum_eq_lem_2 o; rw [Fintype.card_fin]; omega)
  have val_fld_1812 : ∀ o, aeval (j ∘ ρ) (b o) ∈ adjoin Ω (insert (algebraMap F M ω) (range j)) := fun o => by
    rw [aeval_def, eval₂_eq]
    exact sum_mem fun m hm => mul_mem ((adjoin_le_iff.2 ((insert_subset_insert (range_comp_subset_range z j)).trans (subset_adjoin Ω _)) :
      _ ≤ (adjoin Ω _).restrictScalars ArtinGaloisStruct462) (polynomial_rings_le_lem_1078 ⟨o, m, hm⟩)) (prod_mem fun i _ => pow_mem (subset_adjoin _ _ (.inr ⟨_, rfl⟩)) _)
  obtain ⟨w, hw⟩ : ∃ w : Fin (N + 1) → M, ∀ i, aeval (j ∘ ρ) (b (some i)) / aeval (j ∘ ρ) (b none) = w i := ⟨_, fun _ => rfl⟩
  simp only [hw] at nb
  rw [show (fun i => aeval (v ∘ j ∘ ρ) (map (algebraMap F K) (b (some i))) / aeval (v ∘ j ∘ ρ) (map (algebraMap F K) (b none))) = fun i => v (w i) from
    _root_.funext fun i => by simp only [aeval_map_algebraMap, mvpoly_poly_supp_le_lem_98, ← map_div₀, hw]] at gt
  have core_arithmetic_iff_lem_702 : range (Sum.elim w fun _ : ι => w 0) = range w :=
    subset_antisymm (range_subset_iff.2 (Sum.forall.2 ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩)) (range_subset_iff.2 fun i => ⟨.inl i, rfl⟩)
  have eq : ∀ a, MatrixLinearNs466 (j ∘ z) (U 3 G) a → ∃ P ≠ (0 : MvPolynomial (Option (Fin q ⊕ Fin d)) ArtinGaloisStruct462), P.totalDegree ≤ U 3 G + 2 ∧
      aeval (fun o : Option _ => o.elim a (j ∘ z)) P = 0 := fun a h => (mvpoly_poly_exists_lem_50 matrix_linear_eq_of_mvpoly_poly_lem_274 h (by omega)).imp fun _ p => ⟨p.1, p.2.1.1, p.2.2⟩
  refine ⟨R, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ρ, j, q, d, _, _, z, θ, ω, Sum.elim w fun _ => w 0, Sum.elim 0 e, hz, top,
    fun x => (gen K x).trans (forall₂_congr fun A _ => by rw [ev]), fun a al => ?_,
    artin_galois_eq_lem_7252 j (top_unique (core_arithmetic_eq_lem_10966.ge.trans (adjoin.mono _ _ _ (range_comp_subset_range ρ j)))), t1,
    top_unique (core_arithmetic_eq_lem_17194.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨.inr i, rfl⟩))), by omega, by simp; omega, tb, ?_, h_step_hyp_15552,
    ⟨P, P0, polynomial_rings_eq_lem_3520.1, coreArithmeticDef_660⟩, Sum.forall.2 ⟨fun i => (hw i ▸ div_mem (val_fld_1812 _) (val_fld_1812 _) : w i ∈ _), fun _ => (hw 0 ▸ div_mem (val_fld_1812 _) (val_fld_1812 _) : w 0 ∈ _)⟩,
    ?_, ?_, fun h => nb (eq_bot_iff.2 (adjoin_le_iff.2 (range_subset_iff.2 fun i => ?_)))⟩
  · obtain ⟨c, h⟩ := polynomial_rings_eq_lem_2166 F hK (artin_galois_le_lem_1782 ((v.restrictScalars Ω).comp j : R →+* L) (adjoin Ω (range (v ∘ j ∘ ρ))).toSubfield
      (fun c => (congrArg (· ∈ _) (cm c)).mpr (IntermediateField.algebraMap_mem _ c)) (forall_mem_range.2 fun l => subset_adjoin Ω _ ⟨l, rfl⟩)
      (top.ge (mem_top (x := a)))) (al.algHom ((v.restrictScalars Ω).comp j))
    exact mem_bot.2 ⟨c, j.toRingHom.injective (v.toRingHom.injective ((cm c).trans h))⟩
  · obtain ⟨i, h⟩ : IsIntegral (adjoin ArtinGaloisStruct462 (range z)) θ ∧ (minpoly (adjoin ArtinGaloisStruct462 (range z)) θ).natDegree ≤ _ :=
      ArtinGaloisNs2328.S.matrix_linear_le_lem_12 (x := fun o => o.elim θ z) tb.1 P0 coreArithmeticDef_660
    have t : adjoin (adjoin ArtinGaloisStruct462 (range z)) {θ} = ⊤ := top_unique ((adjoin_eq_top_of_adjoin_eq_top ArtinGaloisStruct462 h_step_hyp_15552).ge.trans (adjoin_le_iff.2
      (insert_subset (subset_adjoin _ _ rfl) (range_subset_iff.2 fun i =>
        IntermediateField.algebraMap_mem _ (⟨z i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : adjoin ArtinGaloisStruct462 (range z))))))
    rw [← finrank_top', ← t, adjoin.finrank i]
    exact h.trans ((degreeOf_le_totalDegree _ _).trans polynomial_rings_eq_lem_3520.1)
  · rw [core_arithmetic_iff_lem_702]
    rintro _ (rfl | ⟨i, rfl⟩ | ⟨i | i, rfl⟩)
    · exact eq _ (matrix_linear_le_lem_2040.mono core_arithmetic_le_lem_6338)
    · exact eq _ (hw i ▸ core_arithmetic_le_lem_4544 1 2 G ▸ polynomial_rings_eq_lem_6798 matrix_linear_eq_of_mvpoly_poly_lem_274 polynomial_rings_eq_lem_3548 (PolynomialRingsNs136 _) (PolynomialRingsNs136 _) ((_root_.map_ne_zero v).1 a0) (by omega))
    · exact ⟨X none, X_ne_zero _, (totalDegree_X _).trans_le (by omega), by simp⟩
    · exact eq _ ((congrArg _ (j.commutes (e i))).mp ((CoreArithmeticNs2740 (.inl i)).mono (by omega)))
  · rw [core_arithmetic_iff_lem_702]
    refine artin_galois_prop_lem_2776 hK down (v.comp (adjoin F (range w)).val) (fg_top_iff.2 (essFiniteType_iff.2 (fg_adjoin_of_finite (finite_range _))))
      (fun a => artin_galois_le_lem_1782 (v : M →+* L) (adjoin F (range (v ∘ j ∘ ρ))).toSubfield (fun c => (congrArg (· ∈ _) (v.commutes c)).mpr
        (IntermediateField.algebraMap_mem _ c)) (forall_mem_range.2 fun l => subset_adjoin F _ ⟨l, rfl⟩) (core_arithmetic_eq_lem_10966.ge mem_top)) ?_
    rwa [show adjoin K (range (v.comp (adjoin F (range w)).val)) = adjoin K (range fun i => v (w i)) from le_antisymm
      (adjoin_le_iff.2 (range_subset_iff.2 fun a => artin_galois_le_lem_1782 (v : M →+* L) (adjoin K (range fun i => v (w i))).toSubfield
        (fun c => (congrArg (· ∈ _) (v.commutes c)).mpr (IntermediateField.algebraMap_mem _ (algebraMap F K c)))
        (forall_mem_range.2 fun l => subset_adjoin K _ ⟨l, rfl⟩) a.2))
      (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨⟨w i, subset_adjoin _ _ ⟨i, rfl⟩⟩, rfl⟩))]
  · obtain ⟨c, h⟩ := mem_bot.1 (h.le (subset_adjoin _ _ ⟨.inl i, rfl⟩))
    exact mem_bot.2 ⟨algebraMap F K c, (v.commutes c).symm.trans (congrArg v h)⟩
end

section
open UniformPoints2.W
open MatrixLinearNs2212 (U)
theorem ArtinGaloisStruct12 {K ι : Type} [Field K] [Algebra DynamicalSetting.ArtinGaloisStruct462 K] [IsAlgClosed K] [Finite ι] (η : ι → K) : ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F)
    (_ : Algebra DynamicalSetting.ArtinGaloisStruct462 Ω) (_ : Algebra Ω F) (_ : Algebra F K) (_ : Algebra Ω K) (_ : IsScalarTower DynamicalSetting.ArtinGaloisStruct462 Ω K) (_ : IsScalarTower Ω F K)
    (_ : IsAlgClosed F) (_ : Algebra.IsAlgebraic Ω F) (_ : Countable Ω) (e : ι → Ω), adjoin DynamicalSetting.ArtinGaloisStruct462 (range e) = ⊤ ∧ η = algebraMap Ω K ∘ e := by
  have : Countable DynamicalSetting.ArtinGaloisStruct462 := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ DynamicalSetting.ArtinGaloisStruct462).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have t : adjoin DynamicalSetting.ArtinGaloisStruct462 (range fun i => (⟨η i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : adjoin DynamicalSetting.ArtinGaloisStruct462 (range η))) = ⊤ :=
    matrix_linear_prop_lem_2282 _ _ (adjoin.mono _ _ _ (range_subset_iff.2 fun l => ⟨_, ⟨l, rfl⟩, rfl⟩))
  exact ⟨adjoin DynamicalSetting.ArtinGaloisStruct462 (range η), algebraicClosure (adjoin DynamicalSetting.ArtinGaloisStruct462 (range η)) K, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, IsAlgClosure.isAlgClosed (adjoin DynamicalSetting.ArtinGaloisStruct462 (range η)), inferInstance,
    card_le_of_mvpoly_poly_lem_20 (polynomial_rings_eq_lem_5500 t), _, t, rfl⟩
theorem mvpoly_poly_ne_zero_lem_320 {K L ν α : Type} [Field K] [Field L] [Algebra K L] (ξ : ν → L) (a : α → MvPolynomial ν K) (b : MvPolynomial ν K) :
    adjoin K (range fun i => aeval ξ (a i) / aeval ξ b) ≤ adjoin K (range ξ) :=
  adjoin_le_iff.2 (range_subset_iff.2 fun _ => (mem_adjoin_range_iff K ξ _).2 ⟨_, _, rfl⟩)
theorem polynomial_rings_prop_of_mvpoly_poly_lem_78 (wp : IsMvpolyPolyEqPred26) {k Ω R : Type} [Field k] [Field Ω] [Field R] [CharZero k] [IsAlgClosed k] [Algebra k Ω] [Algebra Ω R] [Algebra k R]
    [IsScalarTower k Ω R] (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 Ω R) {s q d : ℕ} {t : Fin q → Ω} (tt : IsTranscendenceBasis k t) {D : IntermediateField Ω R} {u : Fin d → D}
    {θ : D} {P : MvPolynomial (Option (Fin q ⊕ Fin d)) k} (g : GeneralType Ω D) (core_arithmetic_eq_lem_19620 : IsTranscendenceBasis Ω u)
    (hx : (adjoin k (range fun o : Option (Fin q ⊕ Fin d) => o.elim (θ : R) (Sum.elim (algebraMap Ω R ∘ t) fun i => u i)) : Set R) = D) (P0 : P ≠ 0)
    (e : aeval (fun o : Option (Fin q ⊕ Fin d) => o.elim (θ : R) (Sum.elim (algebraMap Ω R ∘ t) fun i => u i)) P = 0) (l : q + d + P.totalDegree ≤ s)
    (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] (j : Fin (ack 8 (s + 1)) → D →ₐ[Ω] L) (p : MatrixLinearDefsNs2 j) :
    ∃ W : IntermediateField k L, GeneralType k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L := by
  rw [show (fun o : Option (Fin q ⊕ Fin d) => o.elim (θ : R) (Sum.elim (algebraMap Ω R ∘ t) fun i => u i)) = D.val.restrictScalars k ∘
    fun o => o.elim θ (Sum.elim (algebraMap Ω D ∘ t) u) from _root_.funext (by rintro (_ | _ | _) <;> rfl)] at hx e
  rw [range_comp, ← adjoin_map] at hx
  rw [mvpoly_poly_supp_le_lem_98, _root_.map_eq_zero] at e
  refine wp k Ω D s q d t u θ P (fun _ a => (eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k Ω)).le (mem_algebraicClosure_iff.2 a))
    (fun a al => ?_) g tt core_arithmetic_eq_lem_19620 (top_unique fun a _ => ?_) P0 e l _ le_rfl L j p
  · obtain ⟨c, h⟩ := mem_bot.1 (polynomial_rings_eq_lem_2166 _ (al.algHom D.val))
    exact mem_bot.2 ⟨c, Subtype.ext h⟩
  · obtain ⟨b, m, h⟩ := hx.ge a.2
    exact (Subtype.ext h : b = a) ▸ m
theorem core_arithmetic_lt_lem_330 (hu : ∀ i g, U i g ≤ SchemesCurvesNs264 7 ((20 + 1) * i) g) {s c : ℕ} (h : c ≤ SchemesCurvesNs264 7 (100 ^ 4) s) : ∃ B g G, (s + 2) * (c + 1) ^ s + s ≤ B ∧
    U 10 (U 65 (2 * s + 2) + c + 2) ≤ g ∧ (g + 2) ^ B + 2 * B + g + 1 ≤ G ∧ ∀ C ≤ SchemesCurvesNs264 7 (100 ^ 2) (U 3 G + 2), ack 8 (C + 1) ≤ SchemesCurvesNs264 8 (100 ^ 1) s := by
  have u : ∀ (j i : ℕ) {a}, i ≤ 250 → AbelianHeightsNs314 8 (j + 2) s a → AbelianHeightsNs314 8 (j + 4) s (U i a) := fun j i a hi ha => .abs_le_lem_10 (hu i a) ha (.mul .abelian_heights_le_lem_14 (.abelian_heights_le_lem_14 hi))
  have combinatoricsGraphDef_634 : AbelianHeightsNs314 8 4 s c := .abs_le_lem_10 h .coreArithmeticDef_56 (.pow .abelian_heights_le_lem_14 .abelian_heights_le_lem_14)
  obtain ⟨B, hB, b⟩ : ∃ B, (s + 2) * (c + 1) ^ s + s ≤ B ∧ AbelianHeightsNs314 8 8 s B := ⟨_, le_rfl, .add (.mul (.computable_eq_lem_30 .coreArithmeticDef_56) (.pow (.computable_eq_lem_30 combinatoricsGraphDef_634) .coreArithmeticDef_56)) .coreArithmeticDef_56⟩
  obtain ⟨g, hg, b'⟩ : ∃ g, U 10 (U 65 (2 * s + 2) + c + 2) ≤ g ∧ AbelianHeightsNs314 8 9 s g :=
    ⟨_, le_rfl, u 5 10 (by omega) (.computable_eq_lem_30 (.add (u 1 65 (by omega) (.computable_eq_lem_30 (.mul .abelian_heights_le_lem_14 .coreArithmeticDef_56))) combinatoricsGraphDef_634.mono))⟩
  refine ⟨B, g, _, hB, hg, le_rfl, fun C hC => ?_⟩
  have : AbelianHeightsNs314 8 20 s (C + 1) := .computable_eq_lem_30 (.abs_le_lem_10 hC (.computable_eq_lem_30 (u 12 3 (by omega) (.computable_eq_lem_30 (.add (.add (.pow (.computable_eq_lem_30 b') b.mono) (.mul .abelian_heights_le_lem_14 b.mono)) b'.mono))))
    (.pow .abelian_heights_le_lem_14 .abelian_heights_le_lem_14))
  exact AbelianHeightsNs314.mono (j := 20 + 1) ((ack_mono_right 8 this).trans_eq core_arithmetic_eq_lem_15894.symm)
end

end UniformPoints2.PolynomialRingsNs1304.Y
