import Proofs.ArtinGalois.DMatrixLinearEq
import Proofs.ArtinGalois.ArtinGaloisNs1976MatrixLinearLe
import Proofs.ArtinGalois.PolynomialRingsNs1896Iff244
import Proofs.CombinatoricsGraph.DSeparableFinrankPrime
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042.ArtinGaloisNs1976
open MvPolynomial IntermediateField Filter PolynomialRingsNs
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] (S : ArtinGaloisNs1976 k) {Ω : Type} [Field Ω] [Algebra k Ω]

theorem prod_eq_zero_of_coeff_lem : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (y : S.ι → Ω), S.GeneralPosition y ∧ S.polynomialRingsDef_528 y = ⊤ := by
  have := S.prime
  let A := S.R ⧸ S.I
  let Ω := FractionRing A
  let y : S.ι → Ω := fun i => algebraMap A Ω (Ideal.Quotient.mk S.I (X i))
  have hc : (aeval y : S.R →ₐ[k] Ω) =
      (IsScalarTower.toAlgHom k A Ω).comp (Ideal.Quotient.mkₐ k S.I) := by
    ext i; simp [y]; rfl
  refine ⟨Ω, inferInstance, inferInstance, y, ?_, ?_⟩
  · show RingHom.ker (aeval y : S.R →ₐ[k] Ω) = S.I
    rw [hc]
    ext p
    simp only [RingHom.mem_ker, AlgHom.coe_comp, Function.comp_apply,
      IsScalarTower.coe_toAlgHom']
    rw [← (algebraMap A Ω).map_zero, (IsFractionRing.injective A Ω).eq_iff,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  · have hA : ∀ a : A, algebraMap A Ω a ∈ S.polynomialRingsDef_528 y := by
      intro a
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      have : algebraMap A Ω (Ideal.Quotient.mk S.I p) = aeval y p := by
        rw [hc]; rfl
      rw [this]
      apply IntermediateField.algebra_adjoin_le_adjoin
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨p, rfl⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    exact div_mem (hA a) (hA b)
theorem ArtinGaloisNs2186.matrix_linear_exists_lem_20 {S : ArtinGaloisNs1976 k} {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) : S.ArtinGaloisNs2186 (S.matrix_linear_exists_lem_20 y) := by
  intro P hP
  have h1 : bind₁ S.F P ∈ polyIdealPrimeDef k y := h (S.maps P hP)
  simp only [polyIdealPrimeDef, RingHom.mem_ker] at h1 ⊢
  rw [aeval_bind₁] at h1
  exact h1
theorem artin_galois_le_lem_2412 (y : S.ι → Ω) : polyIdealPrimeDef k (S.matrix_linear_exists_lem_20 y) = S.push (polyIdealPrimeDef k y) := by
  ext P
  show aeval (S.matrix_linear_exists_lem_20 y) P = 0 ↔ aeval y (bind₁ S.F P) = 0
  rw [aeval_bind₁]
  rfl
theorem ideal_eq_of_mvpoly_poly_lem_12 (Q : Ideal S.R) (P : MvPolynomial (Fin S.n) k) :
    aeval (fun i : Fin S.n => Ideal.Quotient.mk Q (X (Sum.inl i) : S.R)) P =
      Ideal.Quotient.mk Q (rename Sum.inl P) := by
  have e : (aeval fun i : Fin S.n => Ideal.Quotient.mk Q (X (Sum.inl i) : S.R)) =
      (Ideal.Quotient.mkₐ k Q).comp (rename Sum.inl) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  rw [e]
  simp

theorem ideal_eq_lem_300 (Q : Ideal S.R) (hQ : S.I ≤ Q) :
    Algebra.IsIntegral (Algebra.adjoin k (Set.range fun i : Fin S.n =>
      Ideal.Quotient.mk Q (X (Sum.inl i) : S.R))) (S.R ⧸ Q) := by
  set x : Fin S.n → S.R ⧸ Q := fun i => Ideal.Quotient.mk Q (X (Sum.inl i)) with hx
  set B := Algebra.adjoin k (Set.range x) with hB
  let φ : MvPolynomial (Fin S.n) k →ₐ[k] B := aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hφ : (algebraMap B (S.R ⧸ Q)).comp φ.toRingHom =
      (Ideal.Quotient.mk Q).comp
        (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [φ]
      rfl
    · intro i
      simp [φ, x]
  have hgen : ∀ j : S.ι, IsIntegral B (Ideal.Quotient.mk Q (X j : S.R)) := by
    rintro (i | j)
    · exact isIntegral_algebraMap (R := B) (A := S.R ⧸ Q)
        (x := ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      refine ⟨χ.map φ.toRingHom, hm.map _, ?_⟩
      rw [Polynomial.eval₂_map, hφ]
      have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hQ hχ)
      rw [Polynomial.hom_eval₂] at h0
      exact h0
  refine ⟨fun a => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction r using MvPolynomial.induction_on with
  | C c =>
    exact isIntegral_algebraMap (R := B) (A := S.R ⧸ Q) (x := algebraMap k B c)
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p j hp => rw [map_mul]; exact hp.mul (hgen j)

theorem polynomial_rings_iff_of_ideal_prime_lem_4 (Q : Ideal S.R) [Q.IsPrime] (hQ : S.I ≤ Q) :
    Q = S.I ↔ Algebra.trdeg k (S.R ⧸ Q) = S.n := by
  have := S.prime
  have hint := ideal_eq_lem_300 S Q hQ
  set x : Fin S.n → S.R ⧸ Q := fun i => Ideal.Quotient.mk Q (X (Sum.inl i)) with hx
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) (S.R ⧸ Q) :=
    Algebra.IsIntegral.isAlgebraic
  have : FaithfulSMul k (S.R ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective k _).mpr (algebraMap k _).injective
  have hle : Algebra.trdeg k (S.R ⧸ Q) ≤ S.n :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range x)).trans
      (Cardinal.mk_range_le.trans (by simp))
  constructor
  · intro h_lt_hyp_1592
    have hind : AlgebraicIndependent k x := by
      refine algebraicIndependent_iff.mpr fun P hP => S.indep P ?_
      rw [← h_lt_hyp_1592]
      exact Ideal.Quotient.eq_zero_iff_mem.mp ((ideal_eq_of_mvpoly_poly_lem_12 S Q P).symm.trans hP)
    exact le_antisymm hle (by simpa using hind.cardinalMk_le_trdeg)
  · intro matrix_linear_mem_lem_1702
    have hbasis := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k x
      (by rw [matrix_linear_mem_lem_1702]; simp)
    have hind : AlgebraicIndependent k x := hbasis.1
    set x' : Fin S.n → S.R ⧸ S.I := fun i => Ideal.Quotient.mk S.I (X (Sum.inl i)) with hx'
    have hint' := ideal_eq_lem_300 S S.I le_rfl
    let J : Ideal (S.R ⧸ S.I) := Q.map (Ideal.Quotient.mk S.I)
    have h_eq_hyp_5534 : J.under (Algebra.adjoin k (Set.range x')) = ⊥ := by
      refine eq_bot_iff.mpr fun b hb => ?_
      have hb2 : (b : S.R ⧸ S.I) ∈ (aeval (R := k) x').range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]
        exact b.2
      obtain ⟨P, hP⟩ := hb2
      have hPJ : Ideal.Quotient.mk S.I (rename Sum.inl P) ∈ J := by
        rw [← ideal_eq_of_mvpoly_poly_lem_12 S S.I P]
        exact hP ▸ hb
      have hPQ := (Ideal.mem_quotient_iff_mem hQ).mp hPJ
      have hP0 : P = 0 := (algebraicIndependent_iff.mp hind) P
        ((ideal_eq_of_mvpoly_poly_lem_12 S Q P).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hPQ))
      refine Ideal.mem_bot.mpr (Subtype.ext ?_)
      rw [← hP]
      simp [hP0]
    have matrix_eq_zero_lem_168 : J = ⊥ := Ideal.eq_bot_of_under_eq_bot h_eq_hyp_5534
    refine le_antisymm (fun r hr => ?_) hQ
    have hr' : Ideal.Quotient.mk S.I r ∈ J := Ideal.mem_map_of_mem _ hr
    rw [matrix_eq_zero_lem_168, Ideal.mem_bot] at hr'
    exact Ideal.Quotient.eq_zero_iff_mem.mp hr'

theorem prime_iff_lem_2 {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) : S.GeneralPosition y ↔ mvpoly_poly_eq_lem_4 k (Set.range y) = S.n := by
  have : (polyIdealPrimeDef k y).IsPrime := RingHom.ker_isPrime _
  rw [ArtinGaloisNs3042.D.card_exists_lem_116 y]
  exact polynomial_rings_iff_of_ideal_prime_lem_4 S (polyIdealPrimeDef k y) h
theorem polynomial_rings_mem_of_mvpoly_poly_lem_40 {κ : Type} (O : ValuationSubring Ω) (hO : Over k O) (z : κ → Ω)
    (hz : ∀ i, z i ∈ O) (P : MvPolynomial κ k) : aeval z P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa [MvPolynomial.aeval_C] using hO c
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hz i)

theorem polynomial_rings_mem_of_poly_coeff_lem (O : ValuationSubring Ω) (p : Polynomial Ω) (hp : p.Monic)
    (hc : ∀ n, p.coeff n ∈ O) (x : Ω) (hx : p.eval x = 0) : x ∈ O := by
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap O Ω)
    ((Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  have hint : IsIntegral O x := ⟨q, hqm, by rw [← Polynomial.eval_map, hq, hx]⟩
  have core_arithmetic_eq_lem_15176 : O.valuation.Integers O :=
    { hom_inj := Subtype.val_injective
      map_le_one := fun a => O.valuation_le_one a
      exists_of_le_one := fun r h => ⟨⟨r, O.mem_of_valuation_le_one r h⟩, rfl⟩ }
  exact (O.valuation_le_one_iff x).1 ((Valuation.mem_integer_iff _ _).1 (core_arithmetic_eq_lem_15176.mem_of_integral hint))

theorem polynomial_rings_eq_lem_5718 {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) (i) : IsIntegral (Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20 y))) (y i) := by
  rw [D.artin_galois_mem_lem_652]
  intro O hA
  have hO : Over k O := fun c => hA _ (Subalgebra.algebraMap_mem _ c)
  have hF : ∀ i, O.valuation (S.matrix_linear_exists_lem_20 y i) ≤ 1 := fun i =>
    (O.valuation_le_one_iff _).2 (hA _ (Algebra.subset_adjoin ⟨i, rfl⟩))
  have h_step_hyp_59630 := S.pole Ω y O hO h
  have h1 : valDef_34 O (fun i => aeval y (S.F (.inl i))) ≤ 1 :=
    Finset.sup_le fun i _ => hF (.inl i)
  rw [max_eq_left h1] at h_step_hyp_59630
  have h2 : max 1 (valDef_34 O fun i => y (.inl i)) ≤ 1 :=
    calc _ ≤ max 1 (valDef_34 O fun i => y (.inl i)) ^ S.d :=
          le_self_pow (le_max_left _ _) (by have := S.two_le; omega)
      _ = 1 := h_step_hyp_59630.symm
  have hinl : ∀ i, y (.inl i) ∈ O := fun i => (O.valuation_le_one_iff _).1
    ((Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans h2))
  rcases i with i | j
  · exact hinl i
  · obtain ⟨χ, hχ, hI⟩ := S.integral j
    have h0 := RingHom.mem_ker.1 (h hI)
    refine polynomial_rings_mem_of_poly_coeff_lem O (χ.map (aeval fun i => y (.inl i)).toRingHom) (hχ.map _)
      (fun n => by rw [Polynomial.coeff_map]; exact polynomial_rings_mem_of_mvpoly_poly_lem_40 O hO _ hinl _) _ ?_
    rw [Polynomial.eval_map, ← h0]
    have hc : (aeval y).toRingHom.comp
        (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom =
          (aeval fun i => y (.inl i)).toRingHom :=
      RingHom.ext fun p => by simp [aeval_rename, Function.comp_def]
    have := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
      (aeval y).toRingHom (X (Sum.inr j))
    rw [hc] at this
    simpa using this.symm
theorem polynomial_rings_le_lem_492 (y : S.ι → Ω) : S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y) ≤ S.polynomialRingsDef_528 y := by
  rw [polynomialRingsDef_528, adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  refine algebra_adjoin_le_adjoin k (Set.range y) ?_
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨S.F i, rfl⟩

theorem polynomial_rings_prop_lem_1588 {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) (i : S.ι) :
    IsAlgebraic (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y)) (y i) :=
  (S.polynomial_rings_eq_lem_5718 h i).isAlgebraic.tower_top_of_subalgebra_le
    (B := (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y)).toSubalgebra) (algebra_adjoin_le_adjoin k _)

theorem polynomial_rings_eq_lem_6118 (K L : IntermediateField k Ω) (hKL : K ≤ L)
    (halg : ∀ x ∈ L, IsAlgebraic K x) : Algebra.trdeg k K = Algebra.trdeg k L := by
  have : Algebra.IsAlgebraic K (IntermediateField.extendScalars hKL) :=
    ⟨fun x => IntermediateField.isAlgebraic_iff.mpr (halg x.1 x.2)⟩
  have : FaithfulSMul k K :=
    (faithfulSMul_iff_algebraMap_injective k K).mpr (algebraMap k K).injective
  have : FaithfulSMul K (IntermediateField.extendScalars hKL) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap K _).injective
  have e := trdeg_add_eq k K (A := IntermediateField.extendScalars hKL)
  rw [trdeg_eq_zero (R := K) (A := IntermediateField.extendScalars hKL), add_zero] at e
  exact e

theorem polynomial_rings_eq_lem_1452 {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) :
    mvpoly_poly_eq_lem_4 k (Set.range (S.matrix_linear_exists_lem_20 y)) = mvpoly_poly_eq_lem_4 k (Set.range y) := by
  refine polynomial_rings_eq_lem_6118 _ _ (polynomial_rings_le_lem_492 S y) fun x hx => ?_
  have hc : S.polynomialRingsDef_528 y ≤ (algebraicClosure (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y)) Ω).restrictScalars k := by
    rw [polynomialRingsDef_528, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact mem_algebraicClosure_iff.mpr (polynomial_rings_prop_lem_1588 S h i)
  exact mem_algebraicClosure_iff.mp (hc hx)

theorem polynomial_rings_iff_lem_516 {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) : S.GeneralPosition (S.matrix_linear_exists_lem_20 y) ↔ S.GeneralPosition y := by
  rw [S.prime_iff_lem_2 h.matrix_linear_exists_lem_20, S.prime_iff_lem_2 h, polynomial_rings_eq_lem_1452 S h]
theorem polynomial_rings_eq_lem_470 {T A K : Type} [CommRing T] [CommRing A] [IsDomain A] [Algebra T A]
    [Algebra.IsIntegral T A] [Field K] [IsAlgClosed K] (ζ : T →+* K)
    (det_exists_lem_30 : RingHom.ker (algebraMap T A) ≤ RingHom.ker ζ) :
    ∃ h : A →+* K, h.comp (algebraMap T A) = ζ := by
  classical
  set P := RingHom.ker ζ with h_step_hyp_50862
  have : P.IsPrime := RingHom.ker_isPrime ζ
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal A)
    (by
      intro t ht
      apply det_exists_lem_30
      simpa [Ideal.mem_comap, RingHom.mem_ker] using ht)
  have := hQ
  have : Q.LiesOver P := ⟨hQP.symm⟩
  letI : Algebra (T ⧸ P) K := (RingHom.kerLift ζ).toAlgebra
  have : Module.IsTorsionFree (T ⧸ P) K :=
    (Module.isTorsionFree_iff_algebraMap_injective).2 (RingHom.kerLift_injective ζ)
  have : Module.IsTorsionFree (T ⧸ P) (A ⧸ Q) :=
    (Module.isTorsionFree_iff_algebraMap_injective).2
      ((faithfulSMul_iff_algebraMap_injective _ _).1 inferInstance)
  have : Algebra.IsAlgebraic (T ⧸ P) (A ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let g : (A ⧸ Q) →ₐ[T ⧸ P] K := IsAlgClosed.lift
  refine ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext t
  have h1 : Ideal.Quotient.mk Q (algebraMap T A t) =
      algebraMap (T ⧸ P) (A ⧸ Q) (Ideal.Quotient.mk P t) := rfl
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1, AlgHom.commutes]
  rfl

theorem combinatorics_graph_eq_lem_462 [IsAlgClosed Ω] {z : S.ι → Ω} (h : S.ArtinGaloisNs2186 z) : ∃ y, S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20 y = z := by
  classical
  obtain ⟨h_lt_hyp_268, _, _, sumDef_200, hy0, -⟩ := S.prod_eq_zero_of_coeff_lem
  have h_step_hyp_60556 : S.ArtinGaloisNs2186 sumDef_200 := hy0.ge
  have h_step_hyp_5926 : S.GeneralPosition (S.matrix_linear_exists_lem_20 sumDef_200) := (S.polynomial_rings_iff_lem_516 h_step_hyp_60556).2 hy0
  set B := Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20 sumDef_200)) with hB
  let w : S.ι → B := fun i => ⟨S.matrix_linear_exists_lem_20 sumDef_200 i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let φ : S.R →ₐ[k] B := aeval w
  have hφ : ∀ t, ((φ t : B) : h_lt_hyp_268) = aeval (S.matrix_linear_exists_lem_20 sumDef_200) t := by
    intro t
    have := congrArg (fun f : S.R →ₐ[k] h_lt_hyp_268 => f t) (MvPolynomial.comp_aeval (R := k) w B.val)
    simpa [φ, w, Function.comp_def] using this
  have hsurj : Function.Surjective φ := by
    intro b
    have hb : (b : h_lt_hyp_268) ∈ (aeval (S.matrix_linear_exists_lem_20 sumDef_200) : S.R →ₐ[k] h_lt_hyp_268).range := by
      rw [MvPolynomial.aeval_range]; exact b.2
    obtain ⟨t, ht⟩ := hb
    exact ⟨t, Subtype.ext ((hφ t).trans ht)⟩
  letI : Algebra S.R B := φ.toRingHom.toAlgebra
  letI : Algebra S.R h_lt_hyp_268 := (B.val.comp φ).toRingHom.toAlgebra
  have : IsScalarTower S.R B h_lt_hyp_268 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral S.R B := Algebra.isIntegral_of_surjective hsurj
  have hcoe : ∀ t, algebraMap S.R h_lt_hyp_268 t = aeval (S.matrix_linear_exists_lem_20 sumDef_200) t := hφ
  have hint : ∀ i, sumDef_200 i ∈ integralClosure S.R h_lt_hyp_268 := fun i =>
    isIntegral_trans (R := S.R) (A := B) (sumDef_200 i) (S.polynomial_rings_eq_lem_5718 h_step_hyp_60556 i)
  set A' := integralClosure S.R h_lt_hyp_268
  obtain ⟨hh, h_step_hyp_17194⟩ := polynomial_rings_eq_lem_470 (T := S.R) (A := A') (K := Ω) (aeval z).toRingHom (by
    intro t ht
    rw [RingHom.mem_ker] at ht ⊢
    have h0 : algebraMap S.R h_lt_hyp_268 t = 0 := by
      rw [IsScalarTower.algebraMap_apply S.R A' h_lt_hyp_268, ht, map_zero]
    rw [hcoe] at h0
    have : t ∈ polyIdealPrimeDef k (S.matrix_linear_exists_lem_20 sumDef_200) := RingHom.mem_ker.2 h0
    rw [h_step_hyp_5926] at this
    exact RingHom.mem_ker.1 (h this))
  have hζ : ∀ t, hh (algebraMap S.R A' t) = aeval z t := fun t => RingHom.congr_fun h_step_hyp_17194 t
  let ψ : S.R →+* A' := eval₂Hom ((algebraMap S.R A').comp C) (fun i => ⟨sumDef_200 i, hint i⟩)
  have hψ : ∀ p, ((ψ p : A') : h_lt_hyp_268) = aeval sumDef_200 p := by
    intro p
    have : (A'.val.toRingHom.comp ψ) = (aeval sumDef_200 : S.R →ₐ[k] h_lt_hyp_268).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [ψ, hcoe]
      · intro i
        simp [ψ]
    exact RingHom.congr_fun this p
  have hy : ∀ p, aeval (fun i => hh ⟨sumDef_200 i, hint i⟩) p = hh (ψ p) := by
    intro p
    have : (aeval (fun i => hh ⟨sumDef_200 i, hint i⟩) : S.R →ₐ[k] Ω).toRingHom = hh.comp ψ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [ψ, hζ]
      · intro i
        simp [ψ]
    exact RingHom.congr_fun this p
  refine ⟨fun i => hh ⟨sumDef_200 i, hint i⟩, ?_, ?_⟩
  · intro p hp
    rw [polyIdealPrimeDef, RingHom.mem_ker, hy]
    have : ψ p = 0 := Subtype.ext (by rw [hψ]; exact RingHom.mem_ker.1 (h_step_hyp_60556 hp))
    rw [this, map_zero]
  · funext i
    change aeval _ (S.F i) = z i
    rw [hy]
    have : ψ (S.F i) = algebraMap S.R A' (X i) := Subtype.ext (by
      rw [hψ]
      change _ = algebraMap S.R h_lt_hyp_268 (X i)
      rw [hcoe, aeval_X]
      rfl)
    rw [this, hζ, aeval_X]
theorem polynomial_rings_eq_zero_of_sum_lem_12 (i : S.ι) :
    ∃ (N : ℕ) (q : Fin N → S.R), ∀ (y : S.ι → Ω), S.ArtinGaloisNs2186 y → y i ^ N + ∑ m : Fin N, aeval (S.matrix_linear_exists_lem_20 y) (q m) * y i ^ (m : ℕ) = 0 := by
  obtain ⟨Ω₀, _, _, y₀, hg, -⟩ := S.prod_eq_zero_of_coeff_lem
  have hon : S.ArtinGaloisNs2186 y₀ := hg.ge
  obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := S.polynomial_rings_eq_lem_5718 hon i
  have hc : ∀ m, ∃ q : S.R, aeval (S.matrix_linear_exists_lem_20 y₀) q = (p.coeff m : Ω₀) := by
    intro m
    have h : (p.coeff m : Ω₀) ∈ (aeval (R := k) (S.matrix_linear_exists_lem_20 y₀)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff m).2
    exact h
  choose q hq using hc
  refine ⟨p.natDegree, fun m => q m, fun y hy => ?_⟩
  set Q : S.R := X i ^ p.natDegree + ∑ m : Fin p.natDegree, bind₁ S.F (q m) * X i ^ (m : ℕ)
    with hQ
  have h_step_hyp_13654 : aeval y₀ Q =
      y₀ i ^ p.natDegree + ∑ m : Fin p.natDegree, aeval (S.matrix_linear_exists_lem_20 y₀) (q m) * y₀ i ^ (m : ℕ) := by
    simp only [hQ, map_add, map_pow, map_sum, map_mul, aeval_X, aeval_bind₁]
    rfl
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : aeval y Q =
      y i ^ p.natDegree + ∑ m : Fin p.natDegree, aeval (S.matrix_linear_exists_lem_20 y) (q m) * y i ^ (m : ℕ) := by
    simp only [hQ, map_add, map_pow, map_sum, map_mul, aeval_X, aeval_bind₁]
    rfl
  have h0 : aeval y₀ Q = 0 := by
    rw [h_step_hyp_13654]
    have h1 := hp
    rw [matrix_linear_eq_lem_7668.as_sum] at h1
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Finset.sum_range] at h1
    simpa [hq] using h1
  have hI : Q ∈ S.I := hg ▸ (RingHom.mem_ker.2 h0)
  rw [← matrix_linear_eq_of_mvpoly_poly_lem_12]
  exact RingHom.mem_ker.1 (hy hI)

theorem abs_exists_lem_360 (z : S.ι → Ω) : {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20 y = z}.Finite := by
  have h : ∀ i, ∃ s : Set Ω, s.Finite ∧ ∀ y, S.ArtinGaloisNs2186 y → S.matrix_linear_exists_lem_20 y = z → y i ∈ s := by
    intro i
    obtain ⟨N, q, hq⟩ := S.polynomial_rings_eq_zero_of_sum_lem_12 (Ω := Ω) i
    let P : Polynomial Ω := Polynomial.X ^ N +
      ∑ m : Fin N, Polynomial.C (aeval z (q m)) * Polynomial.X ^ (m : ℕ)
    have hP : P.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
    refine ⟨{x | P.IsRoot x}, Polynomial.finite_setOfPred_isRoot hP.ne_zero,
      fun y hy hz => ?_⟩
    have h2 := hq y hy
    subst hz
    show P.IsRoot (y i)
    rw [Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    exact h2
  choose s hs hmem using h
  refine (Set.Finite.pi (t := s) (fun i => hs i)).subset ?_
  rintro y ⟨hy, hz⟩
  exact Set.mem_univ_pi.2 fun i => hmem i y hy hz

theorem abs_eq_lem_744 (l : ℕ) (z : S.ι → Ω) : {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[l] y = z}.Finite := by
  induction l with
  | zero => exact (Set.finite_singleton z).subset fun y hy => hy.2
  | succ l ih =>
    refine (ih.biUnion fun w _ => S.abs_exists_lem_360 w).subset ?_
    rintro y ⟨hy, hz⟩
    rw [Function.iterate_succ_apply] at hz
    exact Set.mem_biUnion (x := S.matrix_linear_exists_lem_20 y) ⟨hy.matrix_linear_exists_lem_20, hz⟩ ⟨hy, rfl⟩
theorem polynomial_rings_eq_lem_3132 {K : Type} [Field K] [Algebra k K] {E' E : IntermediateField k K}
    (hle : E' ≤ E) (halg : ∀ x ∈ E, IsAlgebraic E' x) :
    Algebra.trdeg k E' = Algebra.trdeg k E := by
  letI : Algebra E' E := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k E' E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E' E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic E' E := ⟨fun x =>
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom E' E K) (algebraMap E K).injective).mp
      (halg x x.2)⟩
  have key := _root_.trdeg_add_eq k E' (A := E)
  rw [_root_.trdeg_eq_zero (R := E') (A := E), add_zero] at key
  exact key

theorem polynomial_rings_prop_lem_468 {K : Type} [Field K] [Algebra k K] {A : Subalgebra k K}
    {E : IntermediateField k K} (hle : A ≤ E.toSubalgebra) {x : K} (hx : IsIntegral A x) :
    IsIntegral E x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion hle).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem polynomial_rings_iff_of_ideal_prime_lem {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) : S.ArtinGaloisNs28 (S.push D) ↔ S.ArtinGaloisNs28 D := by
  have hI : S.I ≤ S.push D := fun P hP => h' (S.maps P hP)
  have hp : (S.push D).IsPrime := by
    have := h
    exact Ideal.comap_isPrime _ _
  suffices e : Algebra.trdeg k (S.R ⧸ S.push D) = Algebra.trdeg k (S.R ⧸ D) by
    unfold ArtinGaloisNs28
    rw [e]
    exact ⟨fun H => ⟨h, h', H.2.2⟩, fun H => ⟨hp, hI, H.2.2⟩⟩
  haveI := h
  let K := FractionRing (S.R ⧸ D)
  let y : S.ι → K := fun i => algebraMap (S.R ⧸ D) K (Ideal.Quotient.mk D (X i))
  have hay : ∀ P : S.R, aeval y P = algebraMap (S.R ⧸ D) K (Ideal.Quotient.mk D P) := by
    intro P
    have hh : (aeval y : S.R →ₐ[k] K) =
        (IsScalarTower.toAlgHom k (S.R ⧸ D) K).comp (Ideal.Quotient.mkₐ k D) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [y]
    rw [hh]
    rfl
  have hy : polyIdealPrimeDef k y = D := by
    ext P
    simp only [polyIdealPrimeDef, RingHom.mem_ker, hay]
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hy' : polyIdealPrimeDef k (S.matrix_linear_exists_lem_20 y) = S.push D := by
    ext P
    simp only [polyIdealPrimeDef, RingHom.mem_ker]
    show aeval (fun i => aeval y (S.F i)) P = 0 ↔ bind₁ S.F P ∈ D
    rw [← MvPolynomial.aeval_bind₁, hay, IsFractionRing.to_map_eq_zero_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  have hon : S.ArtinGaloisNs2186 y := by
    unfold ArtinGaloisNs2186
    rw [hy]
    exact h'
  have t1 := ArtinGaloisNs3042.D.card_exists_lem_116 (k := k) y
  have t2 := ArtinGaloisNs3042.D.card_exists_lem_116 (k := k) (S.matrix_linear_exists_lem_20 y)
  rw [hy] at t1
  rw [hy'] at t2
  rw [← t1, ← t2]
  have hsub : Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20 y)) ≤ (adjoin k (Set.range y)).toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hm : S.matrix_linear_exists_lem_20 y i ∈ Algebra.adjoin k (Set.range y) := by
      rw [← MvPolynomial.aeval_range]
      exact ⟨S.F i, rfl⟩
    exact algebra_adjoin_le_adjoin k _ hm
  have h_step_hyp_7400 : Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20 y)) ≤
      (adjoin k (Set.range (S.matrix_linear_exists_lem_20 y))).toSubalgebra := algebra_adjoin_le_adjoin k _
  apply polynomial_rings_eq_lem_3132 (adjoin_le_iff.mpr fun _ hx => hsub (Algebra.subset_adjoin hx))
  intro x hx
  have hle : adjoin k (Set.range y) ≤
      (algebraicClosure (adjoin k (Set.range (S.matrix_linear_exists_lem_20 y))) K).restrictScalars k := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact mem_algebraicClosure_iff.mpr
      (polynomial_rings_prop_lem_468 h_step_hyp_7400 (S.polynomial_rings_eq_lem_5718 hon i)).isAlgebraic
  exact mem_algebraicClosure_iff.mp (hle hx)
theorem abs_mem_lem_112 {g : S.R} (hg : g ∉ S.I) : {D | S.ArtinGaloisNs28 D ∧ g ∈ D}.Finite := by
  obtain ⟨Ω, _, _, y, hy, htop⟩ := S.prod_eq_zero_of_coeff_lem
  have hfd : ∀ E : IntermediateField k Ω, E = ⊤ → FiniteDimensional E Ω := by
    rintro E rfl
    exact Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_top]; norm_num)
  have htd : ∀ E : IntermediateField k Ω, E = ⊤ →
      Algebra.trdeg k E = Algebra.trdeg k Ω := by
    rintro E rfl
    exact IntermediateField.topEquiv.trdeg_eq
  have _ : FiniteDimensional (adjoin k (Set.range y)) Ω := hfd _ htop
  have matrix_linear_mem_lem_1702 : Algebra.trdeg k Ω = S.n := by
    rw [← htd _ htop]
    exact (S.prime_iff_lem_2 hy.ge).1 hy
  have hg' : aeval y g ≠ 0 := fun h0 => hg (hy ▸ (RingHom.mem_ker).2 h0)
  have hfin := (abs_ne_zero_lem_288 y hg').image
    (fun v : Place k Ω => {P : S.R | (valDef_28 v).valuation (aeval y P) < 1})
  refine Set.Finite.of_finite_image (f := fun D : Ideal S.R => (D : Set S.R)) (hfin.subset ?_)
    SetLike.coe_injective.injOn
  rintro _ ⟨D, ⟨hD, h_mem_hyp_16⟩, rfl⟩
  obtain ⟨O, hO⟩ := ArtinGaloisNs3042.D.matrix_linear_eq_lem_3254 y hD.1 (hy.le.trans hD.2.1)
  obtain ⟨v, h_step_hyp_49218, core_arithmetic_eq_lem_15176⟩ := artin_galois_eq_of_mvpoly_poly_lem_384 y O D hO (hD.2.2.trans matrix_linear_mem_lem_1702.symm)
  refine ⟨v, ⟨core_arithmetic_eq_lem_15176, ?_⟩, ?_⟩
  · have h1 : (valDef_28 v).valuation (aeval y g) < 1 := h_step_hyp_49218 ▸ (hO.2.2 g).1 h_mem_hyp_16
    have h2 : v.val (aeval y g) < 1 :=
      (Valuation.isEquiv_valuation_valuationSubring v.val).lt_one_iff_lt_one.2 h1
    intro h0
    have h3 := v.matrix_linear_eq_lem_226 hg'
    rw [h0] at h3
    rw [h3] at h2
    simp at h2
  · ext P
    show (valDef_28 v).valuation (aeval y P) < 1 ↔ P ∈ D
    rw [h_step_hyp_49218]
    exact (hO.2.2 P).symm
theorem polynomial_rings_eq_lem_3834 {K A B : Type} [Field K] [CommRing A] [CommRing B] [IsDomain B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B] [FaithfulSMul A B]
    [Algebra.IsIntegral A B] : Algebra.trdeg K B = Algebra.trdeg K A := by
  have : Nontrivial A := nontrivial_of_ne (0 : A) 1 (fun h => by
    have := congrArg (algebraMap A B) h
    simp at this)
  have : Algebra.IsAlgebraic A B := Algebra.IsIntegral.isAlgebraic
  rw [← trdeg_add_eq K A (A := B), trdeg_eq_zero (R := A) (A := B), add_zero]

theorem ideal_eq_of_mvpoly_poly_lem_50 {K σ : Type} [Field K] (I : Ideal (MvPolynomial σ K))
    (p : MvPolynomial σ K) :
    Ideal.Quotient.mk I p = aeval (fun i => Ideal.Quotient.mk I (X i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp; rfl
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X]

theorem poly_ne_of_mvpoly_lem {K Q : Type} [Field K] [CommRing Q] [Algebra K Q]
    {n : ℕ} (j : Fin n) (v : Fin n → Q) (p : MvPolynomial (Fin n) K) :
    Polynomial.eval₂ (aeval fun i : {b // b ≠ j} => v i).toRingHom (v j)
      (optionEquivLeft K {b // b ≠ j} (rename (Equiv.optionSubtypeNe j).symm p)) = aeval v p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval₂_mul, hp, rename_X]
    by_cases h : i = j
    · subst h; simp [optionEquivLeft_X_none]
    · simp [Equiv.optionSubtypeNe_symm_of_ne h, optionEquivLeft_X_some]

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_214 {K : Type} [Field K] {n : ℕ} {j : Fin n}
    {f : MvPolynomial (Fin n) K} (hj : f.degreeOf j ≠ 0) (p : MvPolynomial {b // b ≠ j} K)
    (h : f ∣ rename Subtype.val p) : p = 0 := by
  classical
  obtain ⟨c, hc⟩ := h
  by_contra hp
  have h0 : rename Subtype.val p ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (rename_injective _ Subtype.val_injective)]
  have hf : f ≠ 0 := by rintro rfl; rw [zero_mul] at hc; exact h0 hc
  have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact h0 hc
  have h1 : (rename Subtype.val p).degreeOf j = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨i, -, hi⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr coeff_ne_zero_of_val_lem)
    exact i.2 hi
  rw [hc, degreeOf_mul_eq hf hc0] at h1
  omega

theorem ideal_ne_of_mvpoly_poly_lem {K : Type} [Field K] {n : ℕ} {j : Fin n} {f : MvPolynomial (Fin n) K}
    (hj : f.degreeOf j ≠ 0) : AlgebraicIndependent K
      (fun i : {b // b ≠ j} => Ideal.Quotient.mk (Ideal.span {f}) (X i.1)) := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro p hp
  apply polynomial_rings_eq_zero_of_mvpoly_poly_lem_214 hj p
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ideal_eq_of_mvpoly_poly_lem_50,
    aeval_rename]
  exact hp

theorem ideal_ne_of_mvpoly_poly_lem_2 {K : Type} [Field K] {n : ℕ} {j : Fin n} {f : MvPolynomial (Fin n) K}
    (hj : f.degreeOf j ≠ 0) :
    IsAlgebraic (Algebra.adjoin K (Set.range
      (fun i : {b // b ≠ j} => Ideal.Quotient.mk (Ideal.span {f}) (X i.1))))
      (Ideal.Quotient.mk (Ideal.span {f}) (X j)) := by
  classical
  let x : {b // b ≠ j} → MvPolynomial (Fin n) K ⧸ Ideal.span {f} :=
    fun i => Ideal.Quotient.mk (Ideal.span {f}) (X i.1)
  have hind : AlgebraicIndependent K x := ideal_ne_of_mvpoly_poly_lem hj
  let A₀ := Algebra.adjoin K (Set.range x)
  let φ : MvPolynomial {b // b ≠ j} K →ₐ[K] A₀ :=
    aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hcomp : A₀.val.comp φ = aeval x := MvPolynomial.algHom_ext fun i => by simp [φ]
  have key : ∀ p, ((φ p : A₀) : MvPolynomial (Fin n) K ⧸ Ideal.span {f}) = aeval x p :=
    fun p => by rw [← hcomp]; rfl
  have hφ : Function.Injective φ := by
    intro a b hab
    apply hind
    rw [← key, ← key, hab]
  have hf : f ≠ 0 := by rintro rfl; simp at hj
  let G := optionEquivLeft K {b // b ≠ j} (rename (Equiv.optionSubtypeNe j).symm f)
  have hG : G ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (AlgEquiv.injective _),
      map_eq_zero_iff _ (rename_injective _ (Equiv.injective _))]
    exact hf
  refine ⟨G.map φ.toRingHom, (Polynomial.map_ne_zero_iff hφ).mpr hG, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hr : (algebraMap A₀ (MvPolynomial (Fin n) K ⧸ Ideal.span {f})).comp φ.toRingHom =
      (aeval x).toRingHom := RingHom.ext fun p => key p
  rw [hr]
  have h2 := poly_ne_of_mvpoly_lem (K := K) j
    (fun i => Ideal.Quotient.mk (Ideal.span {f}) (X i)) f
  rw [← ideal_eq_of_mvpoly_poly_lem_50, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton_self f)] at h2
  exact h2

theorem mvpoly_poly_ideal_eq_lem_108 {K : Type} [Field K] {n : ℕ} (f : MvPolynomial (Fin n) K)
    (hf : Prime f) :
    Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ Ideal.span {f}) + 1 = n := by
  classical
  have core_arithmetic_eq_zero_lem_46 := hf.ne_zero
  obtain ⟨j, hj⟩ : ∃ j, f.degreeOf j ≠ 0 := by
    by_contra! h
    have core_arithmetic_eq_lem_15176 : f.vars = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
      (mem_vars_iff_degreeOf_ne_zero.mp hi) (h i)
    rw [vars_eq_empty_iff_eq_C] at core_arithmetic_eq_lem_15176
    apply hf.not_isUnit
    rw [core_arithmetic_eq_lem_15176]
    refine IsUnit.map C (IsUnit.mk0 _ ?_)
    intro h0
    rw [h0, C_0] at core_arithmetic_eq_lem_15176
    exact core_arithmetic_eq_zero_lem_46 core_arithmetic_eq_lem_15176
  have : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime core_arithmetic_eq_zero_lem_46).mpr hf
  have hind := ideal_ne_of_mvpoly_poly_lem (K := K) hj
  have hbasis : IsTranscendenceBasis K
      (fun i : {b // b ≠ j} => Ideal.Quotient.mk (Ideal.span {f}) (X i.1)) := by
    rw [hind.isTranscendenceBasis_iff_isAlgebraic]
    constructor
    intro a
    apply IsAlgebraic.adjoin_of_forall_isAlgebraic
      (s := Set.range fun i : Fin n => Ideal.Quotient.mk (Ideal.span {f}) (X i))
    · rintro _ ⟨⟨i, rfl⟩, hnt⟩
      by_cases hij : i = j
      · subst hij; exact ideal_ne_of_mvpoly_poly_lem_2 hj
      · exact absurd ⟨⟨i, hij⟩, rfl⟩ hnt
    · have hmem : a ∈ Algebra.adjoin K
          (Set.range fun i : Fin n => Ideal.Quotient.mk (Ideal.span {f}) (X i)) := by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨p, (ideal_eq_of_mvpoly_poly_lem_50 _ p).symm⟩
      exact isAlgebraic_algebraMap (⟨a, hmem⟩ : Algebra.adjoin K _)
  rw [← hbasis.cardinalMk_eq_trdeg, Cardinal.mk_fintype]
  have hc : Fintype.card {b // b ≠ j} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  rw [hc]
  have := j.pos
  norm_cast
  omega

theorem mvpoly_poly_eq_lem_1024 {K : Type} [Field K] {n : ℕ} (q : Ideal (MvPolynomial (Fin n) K))
    [q.IsPrime] (hq : q.height = 1) : Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ q) + 1 = n := by
  have hp : q.IsPrincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hq
  obtain ⟨f, rfl⟩ := hp.principal
  have polynomial_rings_eq_lem_1442 : Ideal.span {f} ≠ ⊥ := Ideal.ne_bot_of_height_eq_one hq
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by simpa using polynomial_rings_eq_lem_1442
  exact mvpoly_poly_ideal_eq_lem_108 f ((Ideal.span_singleton_prime core_arithmetic_eq_zero_lem_46).mp inferInstance)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_660 {K : Type} [Field K] {n : ℕ} {B : Type} [CommRing B] [IsDomain B]
    [IsNoetherianRing B] [Algebra K B] (φ : MvPolynomial (Fin n) K →ₐ[K] B)
    (hφ : Function.Injective φ) (hi : φ.toRingHom.IsIntegral) (CombinatoricsGraphNs460 : Ideal B) [CombinatoricsGraphNs460.IsPrime]
    (h1 : CombinatoricsGraphNs460.height ≤ 1) (h0 : CombinatoricsGraphNs460 ≠ ⊥) : Algebra.trdeg K (B ⧸ CombinatoricsGraphNs460) + 1 = n := by
  letI := φ.toRingHom.toAlgebra
  haveI : IsScalarTower K (MvPolynomial (Fin n) K) B :=
    IsScalarTower.of_algebraMap_eq (fun c => (φ.commutes c).symm)
  haveI : FaithfulSMul (MvPolynomial (Fin n) K) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hφ
  haveI : Algebra.IsIntegral (MvPolynomial (Fin n) K) B := ⟨hi⟩
  let q := CombinatoricsGraphNs460.under (MvPolynomial (Fin n) K)
  have polynomial_rings_eq_lem_1442 : q ≠ ⊥ := Ideal.under_ne_bot _ h0
  have h_le_hyp_12776 : q.height ≤ CombinatoricsGraphNs460.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown q CombinatoricsGraphNs460]
    exact le_self_add
  have polynomial_rings_eq_lem_774 : q.height = 1 := by
    have h0 : q.height ≠ 0 := by rwa [Ne, Ideal.height_eq_zero_iff_eq_bot]
    have := h_le_hyp_12776.trans h1
    exact le_antisymm this (Order.one_le_iff_ne_zero.mpr h0)
  rw [polynomial_rings_eq_lem_3834 (A := MvPolynomial (Fin n) K ⧸ q)]
  exact mvpoly_poly_eq_lem_1024 q polynomial_rings_eq_lem_774

theorem polynomial_rings_eq_of_ideal_prime_lem_12 (S : ArtinGaloisNs1976 k) {g : S.R} (hg : g ∉ S.I) {D : Ideal S.R}
    (hD : D ∈ (S.I ⊔ Ideal.span {g}).minimalPrimes) : Algebra.trdeg k (S.R ⧸ D) + 1 = S.n := by
  classical
  have hID : S.I ≤ D := le_sup_left.trans hD.1.2
  have h_mem_hyp_16 : g ∈ D := (le_sup_right.trans hD.1.2) (Ideal.subset_span rfl)
  have : S.I.IsPrime := S.prime
  let φ : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ S.I :=
    (Ideal.Quotient.mkₐ k S.I).comp (rename Sum.inl)
  have hX : ∀ i, φ.toRingHom.IsIntegralElem (Ideal.Quotient.mk S.I (X i)) := by
    intro i
    rcases i with i | j
    · have : Ideal.Quotient.mk S.I (X (Sum.inl i)) = φ.toRingHom (X i) := by simp [φ]
      rw [this]; exact RingHom.isIntegralElem_map _
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      refine ⟨χ, hm, ?_⟩
      rw [show φ.toRingHom = (Ideal.Quotient.mk S.I).comp (rename Sum.inl).toRingHom from rfl,
        ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
      exact hχ
  have hi : φ.toRingHom.IsIntegral := by
    intro b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk S.I (C a) = φ.toRingHom (C a) := by
        simp only [φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.comp_apply, rename_C,
          Ideal.Quotient.mkₐ_eq_mk]
      rw [this]; exact RingHom.isIntegralElem_map _
    | add p q hp hq => rw [map_add]; exact RingHom.IsIntegralElem.add _ hp hq
    | mul_X p i hp => rw [map_mul]; exact RingHom.IsIntegralElem.mul _ hp (hX i)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact S.indep a (by simpa [φ, Ideal.Quotient.eq_zero_iff_mem] using ha)
  have : D.IsPrime := hD.1.1
  have det_exists_lem_30 : RingHom.ker (Ideal.Quotient.mk S.I) ≤ D := by rwa [Ideal.mk_ker]
  have : (D.map (Ideal.Quotient.mk S.I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective det_exists_lem_30
  have h_step_hyp_27208 : D.map (Ideal.Quotient.mk S.I) ≠ ⊥ := by
    intro h
    have : Ideal.Quotient.mk S.I g ∈ D.map (Ideal.Quotient.mk S.I) := Ideal.mem_map_of_mem _ h_mem_hyp_16
    rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact hg this
  have mvpoly_poly_coeff_eq_lem_106 : D.map (Ideal.Quotient.mkₐ k S.I) = D.map (Ideal.Quotient.mk S.I) := rfl
  rw [← (DoubleQuot.quotQuotEquivQuotOfLEₐ k hID).trdeg_eq, mvpoly_poly_coeff_eq_lem_106]
  exact polynomial_rings_eq_of_mvpoly_poly_lem_660 φ hinj hi _ (Ideal.map_height_le_one_of_mem_minimalPrimes hD) h_step_hyp_27208

theorem polynomial_rings_exists_of_ideal_prime_lem_8 {P : Ideal S.R} (hP : P.IsPrime) (h : S.I ≤ P) {g : S.R} (hg : g ∉ S.I) (hg' : g ∈ P) :
    ∃ D, S.ArtinGaloisNs28 D ∧ g ∈ D ∧ D ≤ P := by
  obtain ⟨D, hD, h_eq_hyp_7458⟩ := Ideal.exists_minimalPrimes_le
    (show S.I ⊔ Ideal.span {g} ≤ P from sup_le h (by simpa [Ideal.span_le] using hg'))
  exact ⟨D, ⟨hD.1.1, le_sup_left.trans hD.1.2, polynomial_rings_eq_of_ideal_prime_lem_12 S hg hD⟩,
    (le_sup_right.trans hD.1.2) (Ideal.subset_span rfl), h_eq_hyp_7458⟩
theorem polynomial_rings_eq_lem_7158 (b : ℕ) {Λ : Type} [Field Λ] [Algebra k Λ] (y : S.ι → Λ)
    (P : S.R) :
    aeval y (((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) P) = aeval (S.matrix_linear_exists_lem_20^[b] y) P := by
  induction b generalizing y with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', AlgHom.mul_apply, aeval_bind₁, Function.iterate_succ_apply]
    exact ih (S.matrix_linear_exists_lem_20 y)
theorem polynomial_rings_eq_of_ideal_lem_24 (b : ℕ) (D : Ideal S.R) :
    S.push^[b] D = D.comap ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) := by
  induction b generalizing D with
  | zero => ext P; simp
  | succ b ih =>
    ext P
    rw [Function.iterate_succ_apply, ih, Ideal.mem_comap, push, Ideal.mem_comap, Ideal.mem_comap,
      pow_succ', AlgHom.mul_apply]
theorem PolynomialRingsStruct162 (b : ℕ) (hb : 0 < b) : ∃ G : S.ι → S.R, (∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω),
    (fun i => aeval y (G i)) = S.matrix_linear_exists_lem_20^[b] y) ∧ ∀ D, S.push^[b] D = D.comap (bind₁ G) := by
  refine ⟨fun i => ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) (X i), fun Λ _ _ y => ?_,
    fun D => ?_⟩
  · funext i
    rw [S.polynomial_rings_eq_lem_7158 b y (X i), aeval_X]
  · have hG : (bind₁ fun i => ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) (X i)) =
        ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) := by
      ext i
      simp
    rw [hG, polynomial_rings_eq_of_ideal_lem_24]
theorem polynomial_rings_eq_lem_2020 {A B K : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Field K] [IsAlgClosed K] (f : A →+* K)
    (hf : RingHom.ker (algebraMap A B) ≤ RingHom.ker f) :
    ∃ g : B →+* K, g.comp (algebraMap A B) = f := by
  classical
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker f)
    (⊥ : Ideal B) (by
      show Ideal.comap (algebraMap A B) ⊥ ≤ _
      rw [← RingHom.ker_eq_comap_bot]; exact hf)
  have := hQ
  have : Q.LiesOver (RingHom.ker f) := ⟨hQp.symm⟩
  letI : Algebra (A ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have : Module.IsTorsionFree (A ⧸ RingHom.ker f) K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (RingHom.kerLift_injective f)
  have : Module.IsTorsionFree (A ⧸ RingHom.ker f) (B ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective _ _)
  have : Algebra.IsAlgebraic (A ⧸ RingHom.ker f) (B ⧸ Q) := inferInstance
  let φ : (B ⧸ Q) →ₐ[A ⧸ RingHom.ker f] K := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext a
  have h1 := φ.commutes (Ideal.Quotient.mk (RingHom.ker f) a)
  rw [Ideal.Quotient.algebraMap_mk_of_liesOver] at h1
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [h1]
  exact RingHom.kerLift_mk f a

theorem polynomial_rings_eq_lem_1516 (l : ℕ) (x : S.ι → Ω) (i : S.ι) :
    aeval x ((bind₁ S.F)^[l] (X i)) = S.matrix_linear_exists_lem_20^[l] x i := by
  induction l generalizing x with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, aeval_bind₁]
    exact ih (S.matrix_linear_exists_lem_20 x)

theorem polynomial_rings_exists_lem_192 [IsAlgClosed Ω] (l : ℕ) {y : S.ι → Ω} (hy : S.ArtinGaloisNs2186 y) :
    ∃ w, S.ArtinGaloisNs2186 w ∧ S.matrix_linear_exists_lem_20^[l] w = y := by
  induction l with
  | zero => exact ⟨y, hy, rfl⟩
  | succ l ih =>
    obtain ⟨w, hw, rfl⟩ := ih
    obtain ⟨w', hw', rfl⟩ := S.combinatorics_graph_eq_lem_462 hw
    exact ⟨w', hw', by rw [Function.iterate_succ_apply]⟩

theorem polynomial_rings_iff_lem_370 (l : ℕ) {w : S.ι → Ω} (h : S.ArtinGaloisNs2186 w) :
    S.GeneralPosition (S.matrix_linear_exists_lem_20^[l] w) ↔ S.GeneralPosition w := by
  induction l generalizing w with
  | zero => exact Iff.rfl
  | succ l ih => rw [Function.iterate_succ_apply, ih h.matrix_linear_exists_lem_20, S.polynomial_rings_iff_lem_516 h]

theorem polynomial_rings_mem_of_mvpoly_poly_lem_194 {ι : Type} (V : ValuationSubring Ω) (hV : Over k V) (x : ι → Ω)
    (hx : ∀ i, x i ∈ V) (P : MvPolynomial ι k) : aeval x P ∈ V := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hV a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hx i)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_338 {ι K : Type} [Field K] [Algebra k K] (V : ValuationSubring Ω)
    (hV : Over k V) (ρ : V →+* K) (hρ : ∀ c, ρ ⟨_, hV c⟩ = algebraMap k K c) (x : ι → Ω)
    (hx : ∀ i, x i ∈ V) (P : MvPolynomial ι k) (a : Ω) (ha : a ∈ V) (hP : aeval x P = a) :
    ρ ⟨a, ha⟩ = aeval (fun i => ρ ⟨x i, hx i⟩) P := by
  subst hP
  have key : ρ.comp ((aeval x).toRingHom.codRestrict V (polynomial_rings_mem_of_mvpoly_poly_lem_194 V hV x hx)) =
      (aeval fun i => ρ ⟨x i, hx i⟩ : MvPolynomial ι k →ₐ[k] K).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have e : (aeval x).toRingHom.codRestrict V (polynomial_rings_mem_of_mvpoly_poly_lem_194 V hV x hx) (C c) =
          ⟨_, hV c⟩ := Subtype.ext (by simp)
      rw [RingHom.comp_apply, e, hρ]
      simp
    · intro i
      have e : (aeval x).toRingHom.codRestrict V (polynomial_rings_mem_of_mvpoly_poly_lem_194 V hV x hx) (X i) =
          ⟨x i, hx i⟩ := Subtype.ext (by simp)
      rw [RingHom.comp_apply, e]
      simp
  exact RingHom.congr_fun key P

theorem polynomial_rings_mem_lem_258 (l : ℕ) {w : S.ι → Ω} (h : S.ArtinGaloisNs2186 w) (V : ValuationSubring Ω)
    (hV : Over k V) (hw : ∀ i, S.matrix_linear_exists_lem_20^[l] w i ∈ V) (i : S.ι) : w i ∈ V := by
  induction l generalizing w i with
  | zero => exact hw i
  | succ l ih =>
    have h1 : ∀ j, S.matrix_linear_exists_lem_20 w j ∈ V := fun j =>
      ih h.matrix_linear_exists_lem_20 (by simpa only [Function.iterate_succ_apply] using hw) j
    refine (D.artin_galois_mem_lem_652 _ _).1 (S.polynomial_rings_eq_lem_5718 h i) V (fun a ha => ?_)
    refine Algebra.adjoin_induction (fun x hx => ?_) (fun c => hV c)
      (fun x y _ _ hx hy => add_mem hx hy) (fun x y _ _ hx hy => mul_mem hx hy) ha
    obtain ⟨j, rfl⟩ := hx
    exact h1 j

theorem val_iff_lem_236 (A : Subalgebra k Ω) (x : Ω) : IsIntegral A.toSubring x ↔ IsIntegral A x :=
  Iff.rfl

theorem val_exists_lem_166 [IsAlgClosed Ω] (l : ℕ) {y : S.ι → Ω} (hy : S.GeneralPosition y) (O : ValuationSubring Ω) (hO : Over k O)
    (z : S.ι → Ω) (hz : ∀ i, z i ∈ O) (hz' : ∀ P ∈ S.I, O.valuation (aeval z P) < 1)
    (h : ∀ i, O.valuation (S.matrix_linear_exists_lem_20^[l] z i - y i) < 1) :
    ∃ y', S.ArtinGaloisNs2186 y' ∧ S.matrix_linear_exists_lem_20^[l] y' = y ∧ ∀ i, O.valuation (y' i - z i) < 1 := by
  classical
  obtain ⟨K, _, _, ρ, -, h_mem_hyp_3336, hρ, hK⟩ := D.combinatoricsGraphDef_30 O hO
  have : IsAlgClosed K := hK inferInstance
  have h_step_hyp_48934 : ∀ (a b : Ω) (ha : a ∈ O) (hb : b ∈ O),
      ρ ⟨a, ha⟩ = ρ ⟨b, hb⟩ ↔ O.valuation (a - b) < 1 := by
    intro a b ha hb
    rw [← sub_eq_zero, ← map_sub, hρ]
    rfl
  have h_mem_hyp_1824 : S.ArtinGaloisNs2186 y := hy.symm.le
  obtain ⟨w, hw, hwy⟩ := S.polynomial_rings_exists_lem_192 l h_mem_hyp_1824
  have h_step_hyp_20044 : S.GeneralPosition w := (S.polynomial_rings_iff_lem_370 l hw).1 (hwy ▸ hy)
  have h_eq_hyp_838 : ∀ i, aeval w ((bind₁ S.F)^[l] (X i)) = y i := fun i => by
    rw [S.polynomial_rings_eq_lem_1516, hwy]
  have h_mem_hyp_2126 : ∀ P : S.R, aeval z P ∈ O := polynomial_rings_mem_of_mvpoly_poly_lem_194 O hO z hz
  have h_mem_hyp_2612 : ∀ i, y i ∈ O := fun i => by
    have h1 : S.matrix_linear_exists_lem_20^[l] z i - y i ∈ O := (O.valuation_le_one_iff _).1 (h i).le
    have h2 := h_mem_hyp_2126 ((bind₁ S.F)^[l] (X i))
    rw [S.polynomial_rings_eq_lem_1516] at h2
    have h3 := O.sub_mem h2 h1
    rwa [sub_sub_cancel] at h3
  obtain ⟨ζ, hζ⟩ : ∃ ζ : S.R →ₐ[k] K, ζ = aeval fun i => ρ ⟨z i, hz i⟩ := ⟨_, rfl⟩
  have h_step_hyp_20962 : ∀ P, ρ ⟨aeval z P, h_mem_hyp_2126 P⟩ = ζ P := fun P => by
    rw [hζ]; exact polynomial_rings_eq_of_mvpoly_poly_lem_338 O hO ρ h_mem_hyp_3336 z hz P _ _ rfl
  have h_mem_hyp_4144 : ∀ P ∈ S.I, ζ P = 0 := fun P hP => by
    rw [← h_step_hyp_20962, hρ]; exact hz' P hP
  have h_mem_hyp_240 : ∀ i, ρ ⟨y i, h_mem_hyp_2612 i⟩ = ζ ((bind₁ S.F)^[l] (X i)) := fun i => by
    rw [← h_step_hyp_20962, h_step_hyp_48934, S.polynomial_rings_eq_lem_1516, Valuation.map_sub_swap]; exact h i
  set A : Subalgebra k Ω := (aeval y : S.R →ₐ[k] Ω).range with hA
  set A' : Subalgebra k Ω := (aeval w : S.R →ₐ[k] Ω).range with hA'
  have h_iff_hyp_24 : ∀ a, a ∈ A ↔ ∃ P, aeval y P = a := fun a => AlgHom.mem_range _
  have h_iff_hyp_100 : ∀ a, a ∈ A' ↔ ∃ P, aeval w P = a := fun a => AlgHom.mem_range _
  have h_le_hyp_2876 : ∀ a ∈ A, a ∈ A' := by
    intro a ha
    obtain ⟨P, rfl⟩ := (h_iff_hyp_24 a).1 ha
    exact (h_iff_hyp_100 _).2 ⟨bind₁ (fun i => (bind₁ S.F)^[l] (X i)) P, by simp only [aeval_bind₁, h_eq_hyp_838]⟩
  have h_step_hyp_18290 : ∀ a ∈ A, a ∈ O := fun a ha => by
    obtain ⟨P, rfl⟩ := (h_iff_hyp_24 a).1 ha
    exact polynomial_rings_mem_of_mvpoly_poly_lem_194 O hO y h_mem_hyp_2612 P
  have polynomialRingsDef_1086 : ∀ x : Ω, (∀ V : ValuationSubring Ω, (∀ a ∈ A, a ∈ V) → x ∈ V) → IsIntegral A' x :=
    fun x hx => (D.artin_galois_mem_lem_652 A' x).2 fun V hV => hx V fun a ha => hV a (h_le_hyp_2876 a ha)
  have h_step_hyp_3576 : ∀ i, IsIntegral A (w i) := fun i =>
    (D.artin_galois_mem_lem_652 A (w i)).2 fun V hV => S.polynomial_rings_mem_lem_258 l hw V
      (fun c => hV _ (A.algebraMap_mem c))
      (fun j => by rw [hwy]; exact hV _ ((h_iff_hyp_24 _).2 ⟨X j, aeval_X _ _⟩)) i
  have := S.normal
  let R : Subring Ω := A.toSubring
  have : IsIntegrallyClosed R := by
    have e : S.R ⧸ S.I ≃+* A := (Ideal.quotEquivOfEq hy.symm).trans
      (Ideal.quotientKerEquivRange (aeval y : S.R →ₐ[k] Ω)).toRingEquiv
    exact IsIntegrallyClosed.of_equiv (S := R) e
  have hRA : ∀ x, IsIntegral R x → ∀ V : ValuationSubring Ω, (∀ a ∈ A, a ∈ V) → x ∈ V :=
    fun x hx => (D.artin_galois_mem_lem_652 A x).1 ((val_iff_lem_236 A x).1 hx)
  let B := integralClosure A' Ω
  have det_exists_lem_30 : ∀ a ∈ RingHom.ker (aeval w : S.R →ₐ[k] Ω), ζ.toRingHom a = 0 := fun a ha => by
    have h4 : a ∈ polyIdealPrimeDef k w := ha
    rw [h_step_hyp_20044] at h4
    exact h_mem_hyp_4144 a h4
  let f : A' →+* K := (Ideal.Quotient.lift (RingHom.ker (aeval w : S.R →ₐ[k] Ω)) ζ.toRingHom
    det_exists_lem_30).comp (Ideal.quotientKerEquivRange (aeval w : S.R →ₐ[k] Ω)).symm.toRingEquiv.toRingHom
  have h_step_hyp_12878 : ∀ (a : Ω) (ha : a ∈ A') (P : S.R), aeval w P = a → f ⟨a, ha⟩ = ζ P := by
    rintro a ha P rfl
    have e : (⟨aeval w P, ha⟩ : A') =
        Ideal.quotientKerEquivRange (aeval w : S.R →ₐ[k] Ω) (Ideal.Quotient.mk _ P) :=
      Subtype.ext rfl
    show (Ideal.Quotient.lift _ ζ.toRingHom det_exists_lem_30)
      ((Ideal.quotientKerEquivRange (aeval w : S.R →ₐ[k] Ω)).symm ⟨aeval w P, ha⟩) = ζ P
    rw [e, AlgEquiv.symm_apply_apply]
    exact Ideal.Quotient.lift_mk _ _ _
  have h_step_hyp_42034 : RingHom.ker (algebraMap A' B) ≤ RingHom.ker f := by
    intro a ha
    have h0 : (a : Ω) = 0 := congrArg Subtype.val (RingHom.mem_ker.1 ha)
    rw [RingHom.mem_ker, show a = 0 from Subtype.ext h0, map_zero]
  obtain ⟨g, hg⟩ := polynomial_rings_eq_lem_2020 (A := A') (B := B) f h_step_hyp_42034
  have h_step_hyp_15664 : ∀ (a : Ω) (ha : a ∈ A') (hb : a ∈ B), g ⟨a, hb⟩ = f ⟨a, ha⟩ :=
    fun a ha _ => RingHom.congr_fun hg ⟨a, ha⟩
  let ξ : integralClosure R Ω →+* K :=
    ρ.comp ((integralClosure R Ω).val.toRingHom.codRestrict O fun b => hRA b b.2 O h_step_hyp_18290)
  let val_fld_48 : integralClosure R Ω →+* K :=
    g.comp ((integralClosure R Ω).val.toRingHom.codRestrict B fun b => polynomialRingsDef_1086 b (hRA b b.2))
  have h_step_hyp_48690 : ∀ a : R, ξ (algebraMap _ _ a) = val_fld_48 (algebraMap _ _ a) := by
    intro a
    obtain ⟨P, hP⟩ := (h_iff_hyp_24 _).1 a.2
    have hb : (a : Ω) ∈ B := polynomialRingsDef_1086 _ fun V hV => hV _ a.2
    have h1 : ξ (algebraMap R (integralClosure R Ω) a) = ρ ⟨(a : Ω), h_step_hyp_18290 _ a.2⟩ := rfl
    have h2 : val_fld_48 (algebraMap R (integralClosure R Ω) a) = g ⟨(a : Ω), hb⟩ := rfl
    rw [h1, h2, h_step_hyp_15664 _ (h_le_hyp_2876 _ a.2), h_step_hyp_12878 _ _ (bind₁ (fun i => (bind₁ S.F)^[l] (X i)) P)
      (by simp only [aeval_bind₁, h_eq_hyp_838]; exact hP), polynomial_rings_eq_of_mvpoly_poly_lem_338 O hO ρ h_mem_hyp_3336 y h_mem_hyp_2612 P _ _ hP]
    simp only [h_mem_hyp_240]
    rw [hζ, aeval_bind₁]
  obtain ⟨τ, hτ⟩ := D.artin_galois_eq_lem_3078 R ξ val_fld_48 h_step_hyp_48690
  have h_mem_hyp_616 : ∀ r ∈ A, τ r = r := fun r hr => τ.commutes ⟨r, hr⟩
  have h_step_hyp_11536 : ∀ P : S.R, aeval (fun i => τ (w i)) P = τ (aeval w P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp only [aeval_C]; exact (h_mem_hyp_616 _ (A.algebraMap_mem c)).symm
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X]
  have h_step_hyp_28538 : ∀ i, IsIntegral R (w i) := fun i => (val_iff_lem_236 A _).2 (h_step_hyp_3576 i)
  refine ⟨fun i => τ (w i), ?_, ?_, ?_⟩
  · intro P hP
    exact RingHom.mem_ker.2 (by rw [h_step_hyp_11536, RingHom.mem_ker.1 (hw hP), map_zero])
  · funext i
    rw [← S.polynomial_rings_eq_lem_1516 l (fun i => τ (w i)) i, h_step_hyp_11536, S.polynomial_rings_eq_lem_1516, hwy]
    exact h_mem_hyp_616 _ ((h_iff_hyp_24 _).2 ⟨X i, aeval_X _ _⟩)
  · intro i
    have hb : IsIntegral R (τ (w i)) := (h_step_hyp_28538 i).map τ
    have h5 := hτ ⟨w i, h_step_hyp_28538 i⟩ ⟨τ (w i), hb⟩ rfl
    have e1 : val_fld_48 ⟨w i, h_step_hyp_28538 i⟩ = ρ ⟨z i, hz i⟩ := by
      show g ⟨w i, _⟩ = _
      refine (h_step_hyp_15664 _ ((h_iff_hyp_100 _).2 ⟨X i, aeval_X _ _⟩) _).trans ?_
      rw [h_step_hyp_12878 _ _ (X i) (aeval_X _ _), hζ, aeval_X]
    have e2 : ξ ⟨τ (w i), hb⟩ = ρ ⟨τ (w i), hRA _ hb O h_step_hyp_18290⟩ := rfl
    rw [e1, e2] at h5
    exact (h_step_hyp_48934 _ _ _ _).1 h5.symm

theorem polynomial_rings_mem_lem_250 {F L : Type} [Field F] [Field L] [Algebra F L] {s B : Set L}
    (h : ∀ x ∈ s, IsAlgebraic (Algebra.adjoin F B) x) :
    ∀ z ∈ IntermediateField.adjoin F s, IsAlgebraic (Algebra.adjoin F B) z := by
  intro z hz
  simp only [← IntermediateField.isAlgebraic_adjoin_iff] at h ⊢
  have hle : IntermediateField.adjoin F s ≤
      (algebraicClosure (IntermediateField.adjoin F B) L).restrictScalars F := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    exact mem_algebraicClosure_iff.2 (h x hx)
  exact mem_algebraicClosure_iff.1 (hle hz)

theorem polynomial_rings_le_lem_818 {F L : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L)
    {B : Set L} (hB : B ⊆ E) (h : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F B) z) :
    Algebra.trdeg F E ≤ Cardinal.mk B := by
  set B' : Set E := Subtype.val ⁻¹' B with hB'
  set A' := Algebra.adjoin F B' with hA'
  have mvpoly_poly_coeff_eq_lem_106 : A'.map E.val = Algebra.adjoin F B := by
    rw [hA', AlgHom.map_adjoin]
    congr 1
    exact Set.image_preimage_eq_of_subset (by simpa using hB)
  let e := A'.equivMapOfInjective E.val E.val.toRingHom.injective
  let _ : Algebra (A'.map E.val) A' := e.symm.toRingHom.toAlgebra
  have : IsScalarTower (A'.map E.val) A' L := .of_algebraMap_eq fun r => by
    show (r : L) = E.val ((e.symm r : A') : E)
    conv_lhs => rw [← e.apply_symm_apply r]
    rfl
  have : Algebra.IsAlgebraic A' E := ⟨fun z => by
    rw [← isAlgebraic_algebraMap_iff (A := L) (algebraMap E L).injective]
    have hz := h z z.2
    rw [← mvpoly_poly_coeff_eq_lem_106] at hz
    exact hz.extendScalars e.symm.injective⟩
  calc Algebra.trdeg F E ≤ Cardinal.mk B' := Algebra.IsAlgebraic.trdeg_le_cardinalMk F B'
    _ ≤ Cardinal.mk B := Cardinal.mk_preimage_of_injective _ _ Subtype.val_injective

theorem polynomial_rings_eq_lem_5902 {F L : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L)
    {B : Set L} (hB : B ⊆ E) (hi : AlgebraicIndepOn F id B)
    (h : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F B) z) : Algebra.trdeg F E = Cardinal.mk B := by
  refine le_antisymm (polynomial_rings_le_lem_818 E hB h) ?_
  let g : B → E := fun b => ⟨b.1, hB b.2⟩
  have hg : AlgebraicIndependent F g := AlgebraicIndependent.of_comp E.val hi
  exact hg.cardinalMk_le_trdeg

theorem polynomial_rings_eq_lem_4140 {F L : Type} [Field F] [Field L] [Algebra F L] {s s' : Set L} (hss : s ⊆ s')
    (h : ∀ x ∈ s', IsAlgebraic (Algebra.adjoin F s) x) :
    Algebra.trdeg F (IntermediateField.adjoin F s) =
      Algebra.trdeg F (IntermediateField.adjoin F s') := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid F L).exists_isBasis s (by simp)
  rw [AlgebraicIndependent.matroid_isBasis_iff] at hB
  obtain ⟨hi, hBs, halg⟩ := hB
  rw [polynomial_rings_eq_lem_5902 _ (hBs.trans (IntermediateField.subset_adjoin F s)) hi (polynomial_rings_mem_lem_250 halg),
    polynomial_rings_eq_lem_5902 _ ((hBs.trans hss).trans (IntermediateField.subset_adjoin F s')) hi
      (polynomial_rings_mem_lem_250 fun x hx => (h x hx).adjoin_of_forall_isAlgebraic fun z hz => halg z hz.1)]

theorem polynomial_rings_prop_lem_60 {F L : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L)
    {m : ℕ} (hm : Algebra.trdeg F E = m) (v : Fin m → L) (core_arithmetic_eq_lem_15176 : ∀ a, v a ∈ E)
    (h : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F (Set.range v)) z) : AlgebraicIndependent F v := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid F L).exists_isBasis (Set.range v) (by simp)
  rw [AlgebraicIndependent.matroid_isBasis_iff] at hB
  obtain ⟨hi, hBs, halg⟩ := hB
  have hE : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F B) z := fun z hz =>
    (h z hz).adjoin_of_forall_isAlgebraic fun x hx => halg x hx.1
  have h1 := polynomial_rings_le_lem_818 E (hBs.trans (Set.range_subset_iff.2 core_arithmetic_eq_lem_15176)) hE
  rw [hm] at h1
  have hfin : (Set.range v).Finite := Set.finite_range v
  have h_supp_finite_hyp_4 : B.Finite := hfin.subset hBs
  have h_eq_hyp_5226 : (B.ncard : Cardinal) = Cardinal.mk B := by
    have := h_supp_finite_hyp_4.to_subtype
    rw [← Nat.card_coe_set_eq, Nat.cast_card]
  have h_abs_le_hyp_60 : m ≤ B.ncard := by exact_mod_cast h1.trans h_eq_hyp_5226.symm.le
  have hrv : (Set.range v).ncard ≤ m := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  have h_step_hyp_31994 : B = Set.range v :=
    Set.eq_of_subset_of_ncard_le hBs (hrv.trans h_abs_le_hyp_60) hfin
  have hinj : Function.Injective v := by
    have hb := (Set.rangeFactorization_surjective (f := v)).bijective_of_nat_card_le
      (by rw [Nat.card_coe_set_eq, ← h_step_hyp_31994, Nat.card_eq_fintype_card, Fintype.card_fin]; exact h_abs_le_hyp_60)
    intro a b hab
    exact hb.1 (Subtype.ext hab)
  rw [h_step_hyp_31994] at hi
  exact (algebraicIndependent_subtype_range hinj).1 hi

theorem polynomial_rings_eq_lem_6300 {L ι : Type} [Field L] [Fintype ι] (O : ValuationSubring L) (w : ι → L)
    {e : ℕ} (he : 0 < e) : max 1 (valDef_34 O fun a => w a ^ e) = max 1 (valDef_34 O w) ^ e := by
  have core_arithmetic_eq_lem_15176 : valDef_34 O (fun a => w a ^ e) = valDef_34 O w ^ e := by
    apply le_antisymm
    · exact Finset.sup_le fun a _ => by
        rw [map_pow]
        exact pow_le_pow_left'
          (Finset.le_sup (f := fun i => O.valuation (w i)) (Finset.mem_univ a)) e
    · show (Finset.univ.sup fun i => O.valuation (w i)) ^ e ≤
        Finset.univ.sup fun i => O.valuation (w i ^ e)
      rcases isEmpty_or_nonempty ι with hι | hι
      · have h0 : (⊥ : O.ValueGroup) = 0 := le_antisymm bot_le zero_le
        simp [Finset.univ_eq_empty, h0, zero_pow he.ne']
      · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun i => O.valuation (w i))
        rw [ha, ← map_pow]
        exact Finset.le_sup (f := fun i => O.valuation (w i ^ e)) (Finset.mem_univ a)
  rw [core_arithmetic_eq_lem_15176]
  rcases le_total (valDef_34 O w) 1 with h | h
  · rw [max_eq_left h, max_eq_left (pow_le_one' h e), one_pow]
  · rw [max_eq_right h, max_eq_right (one_le_pow_of_one_le' h e)]

theorem finrank_lt_lem_72 (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) {m : ℕ} (hm : mvpoly_poly_eq_lem_4 Ψ (Set.range y) = m)
    (u : Fin m → Ω) (hu : ∀ a, u a ∈ S.polynomialRingsDef_528 y) (e : ℕ) (he : 0 < e) (core_arithmetic_eq_lem_15176 : ∀ O : ValuationSubring Ω, Over Ψ O →
      max 1 (valDef_34 O u) = max 1 (valDef_34 O fun i => y (.inl i)) ^ e) :
    0 < S.matrix_linear_le_lem_12 Ψ y ∧ (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.polynomialRingsDef_528 y) = e ^ m * S.matrix_linear_le_lem_12 Ψ y := by
  classical
  set t : Fin S.n → Ω := fun i => y (.inl i) with ht
  set E : IntermediateField Ψ Ω := IntermediateField.adjoin Ψ (Set.range y) with h_step_hyp_46612
  have h_step_hyp_43500 : Algebra.trdeg Ψ E = m := hm
  have h_step_hyp_2238 : ∀ O : ValuationSubring Ω, Over Ψ O → Over k O := fun O hO c => by
    rw [IsScalarTower.algebraMap_apply k Ψ Ω]; exact hO _
  have hint : ∀ j, IsIntegral (Algebra.adjoin k (Set.range t)) (y (.inr j)) := by
    intro j
    obtain ⟨χ, hχ, hmem⟩ := S.integral j
    have h0 : aeval y (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 :=
      (RingHom.mem_ker).1 (h hmem)
    let φ := (aeval (fun i => (⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
      Algebra.adjoin k (Set.range t))) : MvPolynomial (Fin S.n) k →ₐ[k] _).toRingHom
    have hφ : (algebraMap (Algebra.adjoin k (Set.range t)) Ω).comp φ =
        (aeval (R := k) y).toRingHom.comp (rename Sum.inl : _ →ₐ[k] _).toRingHom := by
      apply MvPolynomial.ringHom_ext <;> intro <;> simp [φ, t]
    refine ⟨χ.map φ, hχ.map _, ?_⟩
    have hy : y (.inr j) = (aeval (R := k) y).toRingHom (X (Sum.inr j)) := by simp
    rw [Polynomial.eval₂_map, hφ, hy, ← Polynomial.hom_eval₂]
    exact h0
  have h_step_hyp_55358 : ∀ O : ValuationSubring Ω, Over k O → (∀ i, t i ∈ O) → ∀ i, y i ∈ O := by
    intro O hO ht' i
    cases i with
    | inl i => exact ht' i
    | inr j =>
      refine (D.artin_galois_mem_lem_652 (Algebra.adjoin k (Set.range t)) (y (.inr j))).1 (hint j) O
        fun a ha => ?_
      let A : Subalgebra k Ω := { O.toSubring with algebraMap_mem' := hO }
      exact (Algebra.adjoin_le (S := A) (by rintro _ ⟨i, rfl⟩; exact ht' i)) ha
  have h_step_hyp_7018 : ∀ {ι' : Type} [Fintype ι'] (w : ι' → Ω),
      (∀ O : ValuationSubring Ω, Over Ψ O → valDef_34 O t ≤ max 1 (valDef_34 O w)) →
      ∀ i, IsIntegral (Algebra.adjoin Ψ (Set.range w)) (y i) := by
    intro ι' _ w hw i
    rw [D.artin_galois_mem_lem_652]
    intro O hO
    have h_step_hyp_50934 : Over Ψ O := fun c => hO _ (Subalgebra.algebraMap_mem _ c)
    have hw1 : valDef_34 O w ≤ 1 := Finset.sup_le fun a _ =>
      (O.valuation_le_one_iff _).2 (hO _ (Algebra.subset_adjoin ⟨a, rfl⟩))
    have core_arithmetic_eq_lem_1284 : ∀ i, t i ∈ O := fun i => (O.valuation_le_one_iff _).1 <|
      (Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i)).trans
        ((hw O h_step_hyp_50934).trans (max_le le_rfl hw1))
    exact h_step_hyp_55358 O (h_step_hyp_2238 O h_step_hyp_50934) core_arithmetic_eq_lem_1284 i
  have h_step_hyp_9890 : ∀ {ι' : Type} [Fintype ι'] (w : ι' → Ω),
      (∀ O : ValuationSubring Ω, Over Ψ O → valDef_34 O t ≤ max 1 (valDef_34 O w)) →
      ∀ z ∈ E, IsAlgebraic (Algebra.adjoin Ψ (Set.range w)) z := fun w hw =>
    polynomial_rings_mem_lem_250 (by rintro _ ⟨i, rfl⟩; exact (h_step_hyp_7018 w hw i).isAlgebraic)
  have hindep : ∀ w : Fin m → Ω, (∀ a, w a ∈ E) →
      (∀ O : ValuationSubring Ω, Over Ψ O → valDef_34 O t ≤ max 1 (valDef_34 O w)) →
      AlgebraicIndependent Ψ w := fun w h_val_hyp_36 hw => polynomial_rings_prop_lem_60 E h_step_hyp_43500 w h_val_hyp_36 (h_step_hyp_9890 w hw)
  have hpos : ∀ w : Fin m → Ω, (∀ a, w a ∈ E) →
      (∀ O : ValuationSubring Ω, Over Ψ O → valDef_34 O t ≤ max 1 (valDef_34 O w)) →
      0 < (IntermediateField.adjoin Ψ (Set.range w)).relfinrank E := by
    intro w h_val_hyp_36 hw
    have hle : IntermediateField.adjoin Ψ (Set.range w) ≤ E :=
      IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h_val_hyp_36)
    rw [IntermediateField.relfinrank_eq_finrank_of_le hle, IntermediateField.extendScalars_adjoin]
    have : FiniteDimensional (IntermediateField.adjoin Ψ (Set.range w))
        (IntermediateField.adjoin (IntermediateField.adjoin Ψ (Set.range w)) (Set.range y)) :=
      IntermediateField.finiteDimensional_adjoin fun x hx => by
        obtain ⟨i, rfl⟩ := hx
        exact (IntermediateField.isAlgebraic_adjoin_iff.2 (h_step_hyp_7018 w hw i).isAlgebraic).isIntegral
    exact Module.finrank_pos
  have hmt : mvpoly_poly_eq_lem_4 Ψ (Set.range t) = m := by
    show Algebra.trdeg Ψ (IntermediateField.adjoin Ψ (Set.range t)) = m
    rw [polynomial_rings_eq_lem_4140 (s' := Set.range y) (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩)
      (by rintro _ ⟨i, rfl⟩; exact (h_step_hyp_7018 t (fun O _ => le_max_right _ _) i).isAlgebraic)]
    exact hm
  obtain ⟨u₀, h_step_hyp_29736, h_step_hyp_62600⟩ := D.artin_galois_le_of_submodule_lem_12 Ψ t hmt
  have h_submodule_mem_hyp_64 : ∀ x ∈ Submodule.span k (Set.range t), x ∈ E := fun x hx =>
    (Submodule.span_le (p := (E.restrictScalars k).toSubalgebra.toSubmodule)).2
      (by rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin Ψ _ ⟨.inl i, rfl⟩) hx
  have h_step_hyp_22788 : ∀ O : ValuationSubring Ω, Over k O → ∀ x ∈ Submodule.span k (Set.range t),
      O.valuation x ≤ valDef_34 O t := by
    intro O hO x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i)
    | zero => simp
    | add x z _ _ hx hz => exact (Valuation.map_add _ _ _).trans (max_le hx hz)
    | smul a x _ hx =>
      rw [Algebra.smul_def, Valuation.map_mul]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO a))).trans hx
  have h_mem_hyp_1722 : ∀ x ∈ S.polynomialRingsDef_528 y, x ∈ E := fun x hx =>
    (IntermediateField.adjoin_le_iff.2
      (fun z hz => (IntermediateField.subset_adjoin Ψ _ hz : z ∈ E)) :
      S.polynomialRingsDef_528 y ≤ E.restrictScalars k) hx
  have h_mem_hyp_2220 : ∀ a, u₀ a ∈ E := fun a => h_submodule_mem_hyp_64 _ (h_step_hyp_29736 a)
  have h_step_hyp_60124 : ∀ O : ValuationSubring Ω, Over Ψ O → max 1 (valDef_34 O u₀) = max 1 (valDef_34 O t) :=
    fun O hO => le_antisymm
      (max_le_max le_rfl (Finset.sup_le fun a _ => h_step_hyp_22788 O (h_step_hyp_2238 O hO) _ (h_step_hyp_29736 a)))
      (max_le (le_max_left _ _) (h_step_hyp_62600 O hO))
  have h_eq_hyp_9392 : ∀ O : ValuationSubring Ω, Over Ψ O →
      max 1 (valDef_34 O u) = max 1 (valDef_34 O fun a => u₀ a ^ e) := fun O hO => by
    rw [core_arithmetic_eq_lem_15176 O hO, polynomial_rings_eq_lem_6300 O u₀ he, h_step_hyp_60124 O hO]
  have h_step_hyp_44868 : ∀ O : ValuationSubring Ω, Over Ψ O →
      valDef_34 O t ≤ max 1 (valDef_34 O fun a => u₀ a ^ e) := fun O hO => by
    rw [polynomial_rings_eq_lem_6300 O u₀ he, h_step_hyp_60124 O hO]
    exact (le_max_right _ _).trans (le_self_pow (le_max_left _ _) he.ne')
  have h_eq_hyp_5514 := hindep u₀ h_mem_hyp_2220 h_step_hyp_62600
  have h_mem_hyp_3390 : ∀ a, u₀ a ^ e ∈ E := fun a => pow_mem (h_mem_hyp_2220 a) e
  have h_eq_hyp_6522 := hindep _ h_mem_hyp_3390 h_step_hyp_44868
  have h_mem_hyp_1296 : ∀ a, u a ∈ E := fun a => h_mem_hyp_1722 _ (hu a)
  have h_step_hyp_12242 : ∀ O : ValuationSubring Ω, Over Ψ O → valDef_34 O t ≤ max 1 (valDef_34 O u) :=
    fun O hO => by rw [h_eq_hyp_9392 O hO]; exact h_step_hyp_44868 O hO
  have hui := hindep u h_mem_hyp_1296 h_step_hyp_12242
  have h1 := D.convex_measure_le_lem_1108 u (fun a => u₀ a ^ e) hui E h_mem_hyp_1296 h_mem_hyp_3390 (hpos u h_mem_hyp_1296 h_step_hyp_12242)
    (fun O hO => (le_max_right _ _).trans (h_eq_hyp_9392 O hO).ge)
  have h2 := D.convex_measure_le_lem_1108 (fun a => u₀ a ^ e) u h_eq_hyp_6522 E h_mem_hyp_3390 h_mem_hyp_1296 (hpos _ h_mem_hyp_3390 h_step_hyp_44868)
    (fun O hO => (le_max_right _ _).trans (h_eq_hyp_9392 O hO).le)
  have deriv_coeff_nat_deg_le_lem_6 := D.finrank_eq_lem_260 u₀ h_eq_hyp_5514 he
  have h_val_hyp_138 : IntermediateField.adjoin Ψ (Set.range fun a => u₀ a ^ e) ≤
      IntermediateField.adjoin Ψ (Set.range u₀) :=
    IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨a, rfl⟩; exact pow_mem (IntermediateField.subset_adjoin Ψ (Set.range u₀) ⟨a, rfl⟩ :
        u₀ a ∈ IntermediateField.adjoin Ψ (Set.range u₀)) e)
  have h_sum_hyp_116 : IntermediateField.adjoin Ψ (Set.range u₀) ≤ E :=
    IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h_mem_hyp_2220)
  have h_finrank_hyp_4 := IntermediateField.relfinrank_mul_relfinrank h_val_hyp_138 h_sum_hyp_116
  have hconv : ∀ w : Fin m → Ω, (Ψ ⊔ adjoin k (Set.range w)).relfinrank (Ψ ⊔ S.polynomialRingsDef_528 y) =
      (IntermediateField.adjoin Ψ (Set.range w)).relfinrank E := by
    intro w
    rw [ArtinGaloisNs1976.polynomialRingsDef_528, ← IntermediateField.restrictScalars_adjoin_eq_sup,
      ← IntermediateField.restrictScalars_adjoin_eq_sup]
    rfl
  have matrix_linear_eq_lem_5466 : S.matrix_linear_le_lem_12 Ψ y = (IntermediateField.adjoin Ψ (Set.range u₀)).relfinrank E := by
    unfold ArtinGaloisNs1976.matrix_linear_le_lem_12
    apply IsGreatest.csSup_eq
    refine ⟨⟨m, u₀, hm, h_step_hyp_29736, (hconv u₀).symm⟩, ?_⟩
    rintro N ⟨m', u', hm', hu', rfl⟩
    obtain rfl : m' = m := by exact_mod_cast hm'.symm.trans hm
    rw [hconv]
    exact D.convex_measure_le_lem_1108 u₀ u' h_eq_hyp_5514 E h_mem_hyp_2220 (fun a => h_submodule_mem_hyp_64 _ (hu' a)) (hpos u₀ h_mem_hyp_2220 h_step_hyp_62600)
      (fun O hO => (Finset.sup_le fun a _ => h_step_hyp_22788 O (h_step_hyp_2238 O hO) _ (hu' a)).trans (h_step_hyp_62600 O hO))
  refine ⟨?_, ?_⟩
  · rw [matrix_linear_eq_lem_5466]; exact hpos u₀ h_mem_hyp_2220 h_step_hyp_62600
  · rw [hconv, matrix_linear_eq_lem_5466, le_antisymm h2 h1, ← h_finrank_hyp_4, deriv_coeff_nat_deg_le_lem_6]
theorem polynomial_rings_eq_lem_5976 (Ψ : IntermediateField k Ω) (y : S.ι → Ω) : ∃ m : ℕ, mvpoly_poly_eq_lem_4 Ψ (Set.range y) = m := by
  classical
  have : Algebra.EssFiniteType Ψ (adjoin Ψ (Set.range y)) :=
    IntermediateField.essFiniteType_iff.mpr ⟨(Set.range y).toFinset, by simp⟩
  exact Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 _ _)

theorem polynomial_rings_eq_lem_1750 (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) (i : S.ι) :
    IsIntegral (adjoin Ψ (Set.range fun j => y (.inl j))) (y i) := by
  set E₀ := adjoin Ψ (Set.range fun j => y (.inl j))
  have hmem : ∀ j, y (.inl j) ∈ E₀ := fun j => subset_adjoin _ _ ⟨j, rfl⟩
  rcases i with i | j
  · exact isIntegral_algebraMap (R := E₀) (A := Ω) (x := ⟨_, hmem i⟩)
  · obtain ⟨χ, hχ, hI⟩ := S.integral j
    have h1 := RingHom.mem_ker.mp (h hI)
    let φ : MvPolynomial (Fin S.n) k →+* E₀ :=
      eval₂Hom ((algebraMap Ψ E₀).comp (algebraMap k Ψ)) fun j => ⟨_, hmem j⟩
    refine ⟨χ.map φ, hχ.map φ, ?_⟩
    have hφ : (algebraMap E₀ Ω).comp φ =
        (aeval y).toRingHom.comp (rename Sum.inl : _ →ₐ[k] S.R).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
      · simp only [φ, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, rename_C, aeval_C]
        rw [← IsScalarTower.algebraMap_apply Ψ E₀ Ω, ← IsScalarTower.algebraMap_apply k Ψ Ω]
      · simp [φ]
    have hy : y (.inr j) = (aeval y : S.R →ₐ[k] Ω).toRingHom (X (.inr j)) := by simp
    rw [Polynomial.eval₂_map, hφ, hy, ← Polynomial.hom_eval₂]
    exact h1

theorem polynomial_rings_eq_lem_6242 (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) :
    mvpoly_poly_eq_lem_4 Ψ (Set.range y) = mvpoly_poly_eq_lem_4 Ψ (Set.range fun i => y (.inl i)) := by
  set E₀ := adjoin Ψ (Set.range fun j => y (.inl j))
  set E' : IntermediateField E₀ Ω := adjoin E₀ (Set.range y)
  have hE : E'.restrictScalars Ψ = adjoin Ψ (Set.range y) := by
    rw [adjoin_adjoin_left]
    congr 1
    exact Set.union_eq_right.mpr (Set.range_comp_subset_range Sum.inl y)
  have : Algebra.IsAlgebraic E₀ E' := by
    refine isAlgebraic_adjoin fun x hx => ?_
    obtain ⟨i, rfl⟩ := hx
    exact S.polynomial_rings_eq_lem_1750 Ψ h i
  have : FaithfulSMul Ψ E₀ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap Ψ E₀).injective
  have : FaithfulSMul E₀ E' :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap E₀ E').injective
  have h0 := trdeg_add_eq Ψ E₀ (A := E')
  rw [trdeg_eq_zero (R := E₀) (A := E'), add_zero] at h0
  unfold mvpoly_poly_eq_lem_4
  rw [← hE]
  exact h0.symm

theorem val_le_of_submodule_lem_2 (Ψ : IntermediateField k Ω) (y : S.ι → Ω) (O : ValuationSubring Ω)
    (hO : Over Ψ O) {x : Ω} (hx : x ∈ Submodule.span k (Set.range fun i => y (.inl i))) :
    O.valuation x ≤ max 1 (valDef_34 O fun i => y (.inl i)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact le_max_of_le_right
      (Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ i))
  | zero => simp
  | add x z _ _ hx hz => exact (Valuation.map_add _ _ _).trans (max_le hx hz)
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul]
    have hc : O.valuation (algebraMap k Ω c) ≤ 1 := by
      rw [O.valuation_le_one_iff, IsScalarTower.algebraMap_apply k Ψ Ω]
      exact hO _
    exact (mul_le_of_le_one_left' hc).trans hx

theorem polynomial_rings_lt_lem_36 (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) : 0 < S.matrix_linear_le_lem_12 Ψ y := by
  obtain ⟨m, hm⟩ := S.polynomial_rings_eq_lem_5976 Ψ y
  obtain ⟨u, hu, core_arithmetic_eq_lem_15176⟩ := ArtinGaloisNs3042.D.artin_galois_le_of_submodule_lem_12 Ψ (fun i : Fin S.n => y (.inl i))
    ((S.polynomial_rings_eq_lem_6242 Ψ h).symm.trans hm)
  refine (S.finrank_lt_lem_72 Ψ h hm u (fun a => ?_) 1 one_pos (fun O hO => ?_)).1
  · refine Submodule.span_le (p := (S.polynomialRingsDef_528 y).toSubalgebra.toSubmodule).mpr ?_ (hu a)
    rintro _ ⟨i, rfl⟩
    exact subset_adjoin _ _ ⟨_, rfl⟩
  · rw [pow_one]
    apply le_antisymm
    · exact max_le le_sup_left (Finset.sup_le fun a _ => S.val_le_of_submodule_lem_2 Ψ y O hO (hu a))
    · exact max_le le_sup_left (core_arithmetic_eq_lem_15176 O hO)
theorem polynomial_rings_le_of_inj_surj_lem_2 {R R' A A' : Type} [Field R] [Field R'] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R' A'] (f : R →+* R') (g : A →+* A') (hf : Function.Surjective f)
    (hg : Function.Injective g) (h : ∀ r, algebraMap R' A' (f r) = g (algebraMap R A r)) :
    Algebra.trdeg R A ≤ Algebra.trdeg R' A' := by
  rw [Algebra.trdeg]
  exact ciSup_le' fun i ↦
    (i.2.ringHom_of_comp_eq f g hf hg (RingHom.ext fun r ↦ h r)).cardinalMk_le_trdeg
theorem polynomial_rings_le_of_inj_surj_lem_6 {R R' A A' : Type} [Field R] [Field R'] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R' A'] (f : R →+* R') (g : A →+* A') (hf : Function.Injective f)
    (hg : Function.Surjective g) (h : ∀ r, algebraMap R' A' (f r) = g (algebraMap R A r)) :
    Algebra.trdeg R' A' ≤ Algebra.trdeg R A := by
  rw [Algebra.trdeg]
  refine ciSup_le' fun i ↦ ?_
  have hx : AlgebraicIndependent R (fun a : i.1 ↦ Function.invFun g (a : A')) := by
    refine AlgebraicIndependent.of_ringHom_of_comp_eq f g ?_ hf (RingHom.ext fun r ↦ h r)
    convert i.2 using 1
    funext a
    exact Function.invFun_eq (hg a)
  exact hx.cardinalMk_le_trdeg
theorem polynomial_rings_eq_lem_1988 {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω')
    (Ψ : IntermediateField k Ω) (s : Set Ω) :
    ((adjoin Ψ s).restrictScalars k).map φ = (adjoin (Ψ.map φ) (φ '' s)).restrictScalars k := by
  rw [restrictScalars_adjoin, restrictScalars_adjoin, adjoin_map, Set.image_union, coe_map]
theorem polynomial_rings_eq_lem_4876 {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω')
    (Ψ : IntermediateField k Ω) (s : Set Ω) : mvpoly_poly_eq_lem_4 (Ψ.map φ) (φ '' s) = mvpoly_poly_eq_lem_4 Ψ s := by
  have hinj : Function.Injective φ := (φ : Ω →+* Ω').injective
  have hmem : ∀ x : Ω, x ∈ adjoin Ψ s → φ x ∈ adjoin (Ψ.map φ) (φ '' s) := fun x hx ↦ by
    have : φ x ∈ ((adjoin Ψ s).restrictScalars k).map φ :=
      (IntermediateField.mem_map _).mpr ⟨x, hx, rfl⟩
    rwa [polynomial_rings_eq_lem_1988] at this
  let f : Ψ →+* Ψ.map φ :=
    { toFun := fun r ↦ ⟨φ r, (IntermediateField.mem_map _).mpr ⟨r, r.2, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := fun a b ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b ↦ by ext; simp }
  let g : adjoin Ψ s →+* adjoin (Ψ.map φ) (φ '' s) :=
    { toFun := fun x ↦ ⟨φ x, hmem x x.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b ↦ by ext; simp }
  have hf : Function.Injective f := fun a b hab ↦ Subtype.ext (hinj (congrArg Subtype.val hab))
  have hf' : Function.Surjective f := fun b ↦ by
    obtain ⟨x, hx, hxb⟩ := (IntermediateField.mem_map _).mp b.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxb⟩
  have hg : Function.Injective g := fun a b hab ↦ Subtype.ext (hinj (congrArg Subtype.val hab))
  have hg' : Function.Surjective g := fun b ↦ by
    have hb : (b : Ω') ∈ ((adjoin Ψ s).restrictScalars k).map φ := by
      rw [polynomial_rings_eq_lem_1988]; exact b.2
    obtain ⟨x, hx, hxb⟩ := (IntermediateField.mem_map _).mp hb
    exact ⟨⟨x, hx⟩, Subtype.ext hxb⟩
  have h : ∀ r, algebraMap (Ψ.map φ) (adjoin (Ψ.map φ) (φ '' s)) (f r) =
      g (algebraMap Ψ (adjoin Ψ s) r) := fun r ↦ Subtype.ext rfl
  exact le_antisymm (polynomial_rings_le_of_inj_surj_lem_6 f g hf hg' h) (polynomial_rings_le_of_inj_surj_lem_2 f g hf' hg h)
theorem polynomial_rings_eq_lem_6472 {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω') (Ψ : IntermediateField k Ω) (y : S.ι → Ω) :
    S.matrix_linear_le_lem_12 (Ψ.map φ) (φ ∘ y) = S.matrix_linear_le_lem_12 Ψ y := by
  have h_step_hyp_54886 : S.polynomialRingsDef_528 (φ ∘ y) = (S.polynomialRingsDef_528 y).map φ := by
    unfold ArtinGaloisNs1976.polynomialRingsDef_528; rw [adjoin_map, Set.range_comp]
  have hsup : ∀ {m : ℕ} (v : Fin m → Ω),
      Ψ.map φ ⊔ adjoin k (Set.range (φ ∘ v)) = (Ψ ⊔ adjoin k (Set.range v)).map φ := by
    intro m v; rw [IntermediateField.map_sup, adjoin_map, Set.range_comp]
  have matrix_linear_mem_lem_1702 : mvpoly_poly_eq_lem_4 (Ψ.map φ) (Set.range (φ ∘ y)) = mvpoly_poly_eq_lem_4 Ψ (Set.range y) := by
    rw [Set.range_comp]; exact polynomial_rings_eq_lem_4876 φ Ψ _
  have h_mem_hyp_2074 : Submodule.span k (Set.range fun i ↦ (φ ∘ y) (.inl i)) =
      (Submodule.span k (Set.range fun i ↦ y (.inl i))).map φ.toLinearMap := by
    rw [← Submodule.span_image]
    congr 1
    ext x
    simp
  unfold ArtinGaloisNs1976.matrix_linear_le_lem_12
  congr 1
  ext N
  constructor
  · rintro ⟨m, u, hm, hu, rfl⟩
    have hex : ∀ a, ∃ v, v ∈ Submodule.span k (Set.range fun i ↦ y (.inl i)) ∧
        φ.toLinearMap v = u a := fun a ↦ by
      have := hu a
      rw [h_mem_hyp_2074] at this
      exact Submodule.mem_map.mp this
    choose v core_arithmetic_eq_lem_15176 hvu using hex
    obtain rfl : u = φ ∘ v := funext fun a ↦ by simpa using (hvu a).symm
    refine ⟨m, v, by rw [← matrix_linear_mem_lem_1702]; exact hm, core_arithmetic_eq_lem_15176, ?_⟩
    rw [hsup, h_step_hyp_54886, ← IntermediateField.map_sup, relfinrank_map_map]
  · rintro ⟨m, v, hm, core_arithmetic_eq_lem_15176, rfl⟩
    refine ⟨m, φ ∘ v, matrix_linear_mem_lem_1702.trans hm, fun a ↦ ?_, ?_⟩
    · rw [h_mem_hyp_2074]; exact Submodule.mem_map_of_mem (core_arithmetic_eq_lem_15176 a)
    · rw [hsup, h_step_hyp_54886, ← IntermediateField.map_sup, relfinrank_map_map]
theorem polynomial_rings_eq_lem_6144 {Ω' : Type} [Field Ω'] [Algebra k Ω'] {y : S.ι → Ω} {y' : S.ι → Ω'}
    (h : polyIdealPrimeDef k y = polyIdealPrimeDef k y') : ∃ φ : IntermediateField.adjoin k (Set.range y) →ₐ[k] Ω',
      ∀ i, φ ⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ = y' i := by
  classical
  let f := (aeval y : S.R →ₐ[k] Ω).rangeRestrict
  have hf : Function.Surjective f := AlgHom.rangeRestrict_surjective _
  let e := Ideal.quotientKerAlgEquivOfSurjective hf
  have det_exists_lem_30 : RingHom.ker f = polyIdealPrimeDef k y := AlgHom.ker_rangeRestrict _
  let g₀ : S.R ⧸ RingHom.ker f →ₐ[k] Ω' := Ideal.Quotient.liftₐ (RingHom.ker f) (aeval y') (by
    intro a ha
    rw [det_exists_lem_30, h] at ha
    exact RingHom.mem_ker.mp ha)
  have hg₀ : Function.Injective g₀ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem, det_exists_lem_30, h]
    simp only [g₀, Ideal.Quotient.liftₐ_apply] at hq
    exact RingHom.mem_ker.mpr hq
  have heq := Algebra.adjoin_range_eq_range_aeval k y
  let g : Algebra.adjoin k (Set.range y) →ₐ[k] Ω' :=
    (g₀.comp e.symm.toAlgHom).comp (Subalgebra.equivOfEq _ _ heq).toAlgHom
  have hg : Function.Injective g :=
    hg₀.comp (e.symm.injective.comp (Subalgebra.equivOfEq _ _ heq).injective)
  open IntermediateField.algebraAdjoinAdjoin in
  refine ⟨IsFractionRing.liftAlgHom (K := IntermediateField.adjoin k (Set.range y)) hg, fun i => ?_⟩
  have hmem : y i ∈ Algebra.adjoin k (Set.range y) := Algebra.subset_adjoin ⟨i, rfl⟩
  have hx : (⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ :
      IntermediateField.adjoin k (Set.range y)) =
      algebraMap (Algebra.adjoin k (Set.range y)) (IntermediateField.adjoin k (Set.range y))
        ⟨y i, hmem⟩ := rfl
  rw [hx, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  have he : e.symm (Subalgebra.equivOfEq _ _ heq ⟨y i, hmem⟩) = Ideal.Quotient.mk _ (X i) := by
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    simp [e, f]
  show g₀ (e.symm (Subalgebra.equivOfEq _ _ heq ⟨y i, hmem⟩)) = y' i
  rw [he]
  exact (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X _ _)
theorem polynomial_rings_eq_lem_3596 {Ω' : Type} [Field Ω'] [Algebra k Ω'] {y : S.ι → Ω} {y' : S.ι → Ω'} (h : polyIdealPrimeDef k y = polyIdealPrimeDef k y') :
    S.matrix_linear_le_lem_12 ⊥ y = S.matrix_linear_le_lem_12 ⊥ y' := by
  obtain ⟨φ, hφ⟩ := S.polynomial_rings_eq_lem_6144 h
  let L := IntermediateField.adjoin k (Set.range y)
  let y₀ : S.ι → L := fun i => ⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have h1 := S.polynomial_rings_eq_lem_6472 L.val ⊥ y₀
  have h2 := S.polynomial_rings_eq_lem_6472 φ ⊥ y₀
  rw [IntermediateField.map_bot] at h1 h2
  have e1 : (L.val ∘ y₀) = y := rfl
  have e2 : (φ ∘ y₀) = y' := funext hφ
  rw [e1] at h1
  rw [e2] at h2
  exact h1.trans h2.symm
theorem val_le_of_submodule_lem_16 (O : ValuationSubring Ω) (hO : Over k O) {ι : Type} [Fintype ι] (t : ι → Ω)
    {x : Ω} (hx : x ∈ Submodule.span k (Set.range t)) : O.valuation x ≤ max 1 (valDef_34 O t) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i))
  | zero => rw [map_zero]; exact zero_le
  | add x y _ _ hx hy => exact (Valuation.map_add _ _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hO c⟩)).trans hx

theorem polynomial_rings_mem_lem_348 (Ψ : IntermediateField k Ω) {s : Set Ω} {x : Ω} (hx : x ∈ adjoin k s) :
    x ∈ adjoin Ψ s :=
  (adjoin_le_iff.mpr (subset_adjoin Ψ s) : adjoin k s ≤ (adjoin Ψ s).restrictScalars k) hx

theorem polynomial_rings_prop_lem_460 (Ψ : IntermediateField k Ω) {A : Subalgebra k Ω} {s : Set Ω}
    (hA : ∀ a ∈ A, a ∈ adjoin Ψ s) {x : Ω} (hx : IsIntegral A x) : IsIntegral (adjoin Ψ s) x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let φ : A →+* adjoin Ψ s :=
    { toFun := fun a => ⟨a, hA a a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨p.map φ, hp.map φ, ?_⟩
  have e : (algebraMap (adjoin Ψ s) Ω).comp φ = algebraMap A Ω := RingHom.ext fun _ => rfl
  rw [Polynomial.eval₂_map, e]
  exact hpx

theorem polynomial_rings_eq_lem_2978 (Ψ : IntermediateField k Ω) {s t : Set Ω} (h₁ : s ⊆ adjoin Ψ t)
    (h₂ : ∀ x ∈ t, IsIntegral (adjoin Ψ s) x) : mvpoly_poly_eq_lem_4 Ψ s = mvpoly_poly_eq_lem_4 Ψ t := by
  show Algebra.trdeg Ψ (adjoin Ψ s) = Algebra.trdeg Ψ (adjoin Ψ t)
  have hle : adjoin Ψ s ≤ adjoin Ψ t := adjoin_le_iff.mpr h₁
  let _ : Algebra (adjoin Ψ s) (adjoin Ψ t) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower Ψ (adjoin Ψ s) (adjoin Ψ t) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (adjoin Ψ s) (adjoin Ψ t) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hc : adjoin Ψ t ≤ (algebraicClosure (adjoin Ψ s) Ω).restrictScalars Ψ :=
    adjoin_le_iff.mpr fun x hx => mem_algebraicClosure_iff.mpr (h₂ x hx).isAlgebraic
  have : Algebra.IsAlgebraic (adjoin Ψ s) (adjoin Ψ t) := by
    constructor
    intro z
    rw [← isAlgebraic_algebraMap_iff (FaithfulSMul.algebraMap_injective (adjoin Ψ t) Ω)]
    exact mem_algebraicClosure_iff.mp (hc z.2)
  have : FaithfulSMul Ψ (adjoin Ψ s) :=
    (faithfulSMul_iff_algebraMap_injective (R := Ψ) (A := adjoin Ψ s)).mpr
      (algebraMap Ψ (adjoin Ψ s)).injective
  have : FaithfulSMul (adjoin Ψ s) (adjoin Ψ t) :=
    (faithfulSMul_iff_algebraMap_injective (R := adjoin Ψ s) (A := adjoin Ψ t)).mpr
      (algebraMap (adjoin Ψ s) (adjoin Ψ t)).injective
  have h0 : Algebra.trdeg (adjoin Ψ s) (adjoin Ψ t) = 0 := trdeg_eq_zero
  rw [← trdeg_add_eq Ψ (adjoin Ψ s) (A := adjoin Ψ t), h0, add_zero]

theorem polynomial_rings_eq_lem_5838 {z : S.ι → Ω} (hz : S.ArtinGaloisNs2186 z) (j : Fin S.M) :
    IsIntegral (Algebra.adjoin k (Set.range fun i => z (.inl i))) (z (.inr j)) := by
  obtain ⟨χ, hχ, hI⟩ := S.integral j
  let φ : MvPolynomial (Fin S.n) k →ₐ[k] Algebra.adjoin k (Set.range fun i => z (.inl i)) :=
    aeval fun i => ⟨z (.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine ⟨χ.map φ.toRingHom, hχ.map _, ?_⟩
  have h0 : (aeval z : S.R →ₐ[k] Ω).toRingHom
      (χ.eval₂ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom (X (Sum.inr j))) = 0 :=
    RingHom.mem_ker.mp (hz hI)
  rw [Polynomial.hom_eval₂] at h0
  rw [Polynomial.eval₂_map]
  convert h0 using 2
  · refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_) <;> simp [φ]
  · simp

theorem finrank_eq_lem_120 (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) {m : ℕ} (hm : mvpoly_poly_eq_lem_4 Ψ (Set.range y) = m) :
    (Ψ ⊔ S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y)).relfinrank (Ψ ⊔ S.polynomialRingsDef_528 y) * S.matrix_linear_le_lem_12 Ψ (S.matrix_linear_exists_lem_20 y) = S.d ^ m * S.matrix_linear_le_lem_12 Ψ y := by
  have hz : S.ArtinGaloisNs2186 (S.matrix_linear_exists_lem_20 y) := ArtinGaloisNs1976.ArtinGaloisNs2186.matrix_linear_exists_lem_20 h
  have h_step_hyp_54886 : S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y) ≤ S.polynomialRingsDef_528 y := by
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    refine algebra_adjoin_le_adjoin k _ ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨S.F i, rfl⟩
  have hm1 : mvpoly_poly_eq_lem_4 Ψ (Set.range (S.matrix_linear_exists_lem_20 y)) = m := by
    refine (polynomial_rings_eq_lem_2978 Ψ ?_ ?_).trans hm
    · rintro _ ⟨i, rfl⟩
      exact polynomial_rings_mem_lem_348 Ψ (h_step_hyp_54886 (subset_adjoin k _ ⟨i, rfl⟩))
    · rintro _ ⟨i, rfl⟩
      exact polynomial_rings_prop_lem_460 Ψ (fun a ha => polynomial_rings_mem_lem_348 Ψ (algebra_adjoin_le_adjoin k _ ha))
        (S.polynomial_rings_eq_lem_5718 h i)
  have matrix_linear_eq_zero_lem_508 : mvpoly_poly_eq_lem_4 Ψ (Set.range fun i => S.matrix_linear_exists_lem_20 y (.inl i)) = m := by
    refine (polynomial_rings_eq_lem_2978 Ψ ?_ ?_).trans hm1
    · rintro _ ⟨i, rfl⟩
      exact subset_adjoin Ψ _ ⟨.inl i, rfl⟩
    · rintro _ ⟨j, rfl⟩
      cases j with
      | inl i =>
        have hmem : S.matrix_linear_exists_lem_20 y (.inl i) ∈ adjoin Ψ (Set.range fun i => S.matrix_linear_exists_lem_20 y (.inl i)) :=
          subset_adjoin Ψ _ ⟨i, rfl⟩
        exact isIntegral_algebraMap (A := Ω)
          (x := (⟨_, hmem⟩ : adjoin Ψ (Set.range fun i => S.matrix_linear_exists_lem_20 y (.inl i))))
      | inr j =>
        exact polynomial_rings_prop_lem_460 Ψ (fun a ha => polynomial_rings_mem_lem_348 Ψ (algebra_adjoin_le_adjoin k _ ha))
          (S.polynomial_rings_eq_lem_5838 hz j)
  obtain ⟨u, hu, core_arithmetic_eq_lem_15176⟩ := ArtinGaloisNs3042.D.artin_galois_le_of_submodule_lem_12 Ψ (fun i => S.matrix_linear_exists_lem_20 y (.inl i)) matrix_linear_eq_zero_lem_508
  have hv' : ∀ O : ValuationSubring Ω, Over Ψ O →
      max 1 (valDef_34 O u) = max 1 (valDef_34 O fun i => S.matrix_linear_exists_lem_20 y (.inl i)) := by
    intro O hO
    have h_step_hyp_2238 : Over k O := fun c => by
      have := hO (algebraMap k Ψ c)
      rwa [← IsScalarTower.algebraMap_apply] at this
    refine le_antisymm (max_le (le_max_left _ _) ?_) (max_le (le_max_left _ _) (core_arithmetic_eq_lem_15176 O hO))
    exact Finset.sup_le (f := fun a => O.valuation (u a)) fun a _ => val_le_of_submodule_lem_16 O h_step_hyp_2238 _ (hu a)
  have hu1 : ∀ a, u a ∈ S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y) := by
    intro a
    have hs : Submodule.span k (Set.range fun i => S.matrix_linear_exists_lem_20 y (.inl i)) ≤
        (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y)).toSubalgebra.toSubmodule := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact subset_adjoin k _ ⟨.inl i, rfl⟩
    exact hs (hu a)
  obtain ⟨-, h1⟩ := S.finrank_lt_lem_72 Ψ hz hm1 u hu1 1 one_pos fun O hO => by rw [pow_one]; exact hv' O hO
  obtain ⟨-, h2⟩ := S.finrank_lt_lem_72 Ψ h hm u (fun a => h_step_hyp_54886 (hu1 a)) S.d (by have := S.two_le; omega)
    fun O hO => by
      have h_step_hyp_2238 : Over k O := fun c => by
        have := hO (algebraMap k Ψ c)
        rwa [← IsScalarTower.algebraMap_apply] at this
      rw [hv' O hO]
      exact S.pole Ω y O h_step_hyp_2238 h
  rw [one_pow, one_mul] at h1
  have h_val_hyp_138 : Ψ ⊔ adjoin k (Set.range u) ≤ Ψ ⊔ S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y) :=
    sup_le_sup_left (adjoin_le_iff.mpr (Set.range_subset_iff.mpr hu1)) _
  have h_sum_hyp_116 : Ψ ⊔ S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y) ≤ Ψ ⊔ S.polynomialRingsDef_528 y := sup_le_sup_left h_step_hyp_54886 _
  rw [← h1, ← h2, ← IntermediateField.relfinrank_mul_relfinrank h_val_hyp_138 h_sum_hyp_116]
  exact mul_comm _ _
theorem finrank_le_of_submodule_lem_26 (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) {m : ℕ} (hm : mvpoly_poly_eq_lem_4 Ψ (Set.range y) = m)
    (u : Fin m → Ω) (hu : ∀ a, u a ∈ Submodule.span k (Set.range fun i => y (.inl i))) :
    (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.polynomialRingsDef_528 y) ≤ S.matrix_linear_le_lem_12 Ψ y := by
  have hpos := S.polynomial_rings_lt_lem_36 Ψ h
  by_cases hb : BddAbove {N | ∃ (m : ℕ) (u : Fin m → Ω), mvpoly_poly_eq_lem_4 Ψ (Set.range y) = m ∧
      (∀ a, u a ∈ Submodule.span k (Set.range fun i => y (.inl i))) ∧
        N = (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.polynomialRingsDef_528 y)}
  · exact le_csSup hb ⟨m, u, hm, hu, rfl⟩
  · exfalso
    have h0 : S.matrix_linear_le_lem_12 Ψ y = 0 := Nat.sSup_of_not_bddAbove hb
    omega
theorem polynomial_rings_eq_lem_2946 (s : Set Ω) : mvpoly_poly_eq_lem_4 (⊥ : IntermediateField k Ω) s = mvpoly_poly_eq_lem_4 k s := by
  unfold mvpoly_poly_eq_lem_4
  have : FaithfulSMul (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (algebraMap (⊥ : IntermediateField k Ω)
        (adjoin (⊥ : IntermediateField k Ω) s)).injective
  have : FaithfulSMul k (⊥ : IntermediateField k Ω) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (algebraMap k (⊥ : IntermediateField k Ω)).injective
  have h1 := trdeg_add_eq k (⊥ : IntermediateField k Ω)
    (A := adjoin (⊥ : IntermediateField k Ω) s)
  rw [trdeg_eq_zero, zero_add] at h1
  rw [h1]
  have h2 : (adjoin (⊥ : IntermediateField k Ω) s).restrictScalars k = adjoin k s := by
    rw [restrictScalars_adjoin]
    refine le_antisymm (adjoin_le_iff.2 (Set.union_subset ?_ (subset_adjoin k s)))
      (adjoin.mono _ _ _ Set.subset_union_right)
    exact fun x hx => (bot_le : ⊥ ≤ adjoin k s) hx
  exact (equivOfEq h2).trdeg_eq
theorem finrank_eq_lem_274 {y : S.ι → Ω} (h : S.GeneralPosition y) : (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y)).relfinrank (S.polynomialRingsDef_528 y) = S.d ^ S.n := by
  have h_mem_hyp_1824 : S.ArtinGaloisNs2186 y := h.ge
  have hm : mvpoly_poly_eq_lem_4 (⊥ : IntermediateField k Ω) (Set.range y) = S.n := by
    rw [polynomial_rings_eq_lem_2946]; exact (S.prime_iff_lem_2 h_mem_hyp_1824).1 h
  have key := S.finrank_eq_lem_120 ⊥ h_mem_hyp_1824 hm
  have hg : S.GeneralPosition (S.matrix_linear_exists_lem_20 y) := (S.polynomial_rings_iff_lem_516 h_mem_hyp_1824).2 h
  have matrix_linear_eq_lem_5466 : S.matrix_linear_le_lem_12 ⊥ (S.matrix_linear_exists_lem_20 y) = S.matrix_linear_le_lem_12 ⊥ y := S.polynomial_rings_eq_lem_3596 (hg.trans h.symm)
  have hpos := S.polynomial_rings_lt_lem_36 ⊥ h_mem_hyp_1824
  simp only [bot_sup_eq] at key
  rw [matrix_linear_eq_lem_5466] at key
  exact Nat.eq_of_mul_eq_mul_right hpos key
theorem polynomial_rings_le_lem_1162 (z : S.ι → Ω) : S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 z) ≤ S.polynomialRingsDef_528 z := by
  refine adjoin_le_iff.mpr ?_
  rintro _ ⟨i, rfl⟩
  show aeval z (S.F i) ∈ adjoin k (Set.range z)
  have : aeval z (S.F i) ∈ Algebra.adjoin k (Set.range z) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨S.F i, rfl⟩
  exact algebra_adjoin_le_adjoin k _ this

theorem abs_le_lem_124 (z : S.ι → Ω) (l : ℕ) : S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] z) ≤ S.polynomialRingsDef_528 z := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.polynomial_rings_le_lem_1162 _).trans ih

theorem abs_eq_lem_834 {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) (l : ℕ) : S.ArtinGaloisNs2186 (S.matrix_linear_exists_lem_20^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact ih.matrix_linear_exists_lem_20

theorem polynomial_rings_eq_lem_640 (Ψ : IntermediateField k Ω) {z : S.ι → Ω} (h : S.ArtinGaloisNs2186 z) :
    mvpoly_poly_eq_lem_4 Ψ (Set.range (S.matrix_linear_exists_lem_20 z)) = mvpoly_poly_eq_lem_4 Ψ (Set.range z) := by
  set A := adjoin Ψ (Set.range (S.matrix_linear_exists_lem_20 z)) with hA
  set B := adjoin Ψ (Set.range z) with hB
  have hAB : A ≤ B := by
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    have h1 := S.polynomial_rings_le_lem_1162 z (subset_adjoin k _ ⟨i, rfl⟩)
    have h2 : S.polynomialRingsDef_528 z ≤ B.restrictScalars k :=
      adjoin_le_iff.mpr (fun x hx => subset_adjoin Ψ _ hx)
    exact h2 h1
  have hle : Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20 z)) ≤ (A.restrictScalars k).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact subset_adjoin Ψ _ ⟨i, rfl⟩)
  let φ : Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20 z)) →+* A :=
    { toFun := fun r => ⟨r.1, hle r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hint : ∀ x ∈ Set.range z, IsIntegral A x := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, hp, hpx⟩ := S.polynomial_rings_eq_lem_5718 h i
    refine ⟨p.map φ, hp.map φ, ?_⟩
    have hφ : (algebraMap A Ω).comp φ = algebraMap (Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20 z))) Ω :=
      RingHom.ext fun _ => rfl
    rw [Polynomial.eval₂_map, hφ]
    exact hpx
  let C := adjoin A (Set.range z)
  have hC : Algebra.IsAlgebraic A C := isAlgebraic_adjoin hint
  have hBC : B ≤ C.restrictScalars Ψ := adjoin_le_iff.mpr (fun x hx => subset_adjoin A _ hx)
  let B' := extendScalars hAB
  have halg : Algebra.IsAlgebraic A B' := by
    refine ⟨fun x => ?_⟩
    have hx : IsAlgebraic A (⟨x.1, hBC x.2⟩ : C) := Algebra.IsAlgebraic.isAlgebraic _
    have hx' : IsAlgebraic A (x.1 : Ω) :=
      (IntermediateField.isAlgebraic_iff (x := (⟨x.1, hBC x.2⟩ : C))).mp hx
    exact IntermediateField.isAlgebraic_iff.mpr hx'
  have : FaithfulSMul Ψ A :=
    (faithfulSMul_iff_algebraMap_injective Ψ A).mpr (algebraMap Ψ A).injective
  have : FaithfulSMul A B' :=
    (faithfulSMul_iff_algebraMap_injective A B').mpr (algebraMap A B').injective
  have h_le_hyp_7034 := trdeg_add_eq (A := B') Ψ A
  have h0 : Algebra.trdeg A B' = 0 := trdeg_eq_zero_iff.mpr halg
  rw [h0, add_zero] at h_le_hyp_7034
  let e : B' ≃ₐ[Ψ] B :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl,
      commutes' := fun _ => rfl }
  show Algebra.trdeg Ψ A = Algebra.trdeg Ψ B
  rw [h_le_hyp_7034]
  exact e.trdeg_eq

theorem polynomial_rings_eq_lem_4312 (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) (l : ℕ) :
    mvpoly_poly_eq_lem_4 Ψ (Set.range (S.matrix_linear_exists_lem_20^[l] y)) = mvpoly_poly_eq_lem_4 Ψ (Set.range y) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', S.polynomial_rings_eq_lem_640 Ψ (S.abs_eq_lem_834 h l), ih]


theorem finrank_eq_lem_258 (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) {m : ℕ} (hm : mvpoly_poly_eq_lem_4 Ψ (Set.range y) = m) (l : ℕ) :
    (Ψ ⊔ S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y)).relfinrank (Ψ ⊔ S.polynomialRingsDef_528 y) * S.matrix_linear_le_lem_12 Ψ (S.matrix_linear_exists_lem_20^[l] y) = S.d ^ (l * m) * S.matrix_linear_le_lem_12 Ψ y := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h_mem_hyp_1824 := S.abs_eq_lem_834 h l
    have key := S.finrank_eq_lem_120 Ψ h_mem_hyp_1824 ((S.polynomial_rings_eq_lem_4312 Ψ h l).trans hm)
    have witt_subspace_le_of_fin_place_ideal_lem_2 : Ψ ⊔ S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 (S.matrix_linear_exists_lem_20^[l] y)) ≤ Ψ ⊔ S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y) :=
      sup_le_sup_left (S.polynomial_rings_le_lem_1162 _) Ψ
    have matrix_linear_le_lem_2210 : Ψ ⊔ S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y) ≤ Ψ ⊔ S.polynomialRingsDef_528 y :=
      sup_le_sup_left (S.abs_le_lem_124 y l) Ψ
    rw [Function.iterate_succ_apply', ← relfinrank_mul_relfinrank witt_subspace_le_of_fin_place_ideal_lem_2 matrix_linear_le_lem_2210]
    calc _ = ((Ψ ⊔ S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 (S.matrix_linear_exists_lem_20^[l] y))).relfinrank (Ψ ⊔ S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y)) *
          S.matrix_linear_le_lem_12 Ψ (S.matrix_linear_exists_lem_20 (S.matrix_linear_exists_lem_20^[l] y))) * (Ψ ⊔ S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y)).relfinrank (Ψ ⊔ S.polynomialRingsDef_528 y) := by
          ring
      _ = S.d ^ m * ((Ψ ⊔ S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y)).relfinrank (Ψ ⊔ S.polynomialRingsDef_528 y) *
          S.matrix_linear_le_lem_12 Ψ (S.matrix_linear_exists_lem_20^[l] y)) := by rw [key]; ring
      _ = _ := by rw [ih]; ring
theorem polynomial_rings_eq_lem_7154 {w : S.ι → Ω} (h : S.GeneralPosition w) : S.ArtinGaloisNs2186 w := by
  have h' : polyIdealPrimeDef k w = S.I := h
  show S.I ≤ polyIdealPrimeDef k w
  rw [h']

theorem abs_le_lem_742 (l : ℕ) {y : S.ι → Ω} (h : S.GeneralPosition y) : S.GeneralPosition (S.matrix_linear_exists_lem_20^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.polynomial_rings_iff_lem_516 (S.polynomial_rings_eq_lem_7154 ih)).mpr ih

theorem polynomial_rings_le_lem_352 (w : S.ι → Ω) : S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 w) ≤ S.polynomialRingsDef_528 w := by
  unfold ArtinGaloisNs1976.polynomialRingsDef_528
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨j, rfl⟩
  have hj : S.matrix_linear_exists_lem_20 w j ∈ Algebra.adjoin k (Set.range w) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨S.F j, rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin k _ hj

theorem finrank_abs_le_lem_2 (l : ℕ) (w : S.ι → Ω) : S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] w) ≤ S.polynomialRingsDef_528 w := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.polynomial_rings_le_lem_352 _).trans ih

theorem finrank_eq_lem_176 (l : ℕ) {y : S.ι → Ω} (h : S.GeneralPosition y) :
    (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y)).relfinrank (S.polynomialRingsDef_528 y) = S.d ^ (l * S.n) := by
  induction l with
  | zero => simp [IntermediateField.relfinrank_self]
  | succ l ih =>
    rw [Function.iterate_succ_apply', ← IntermediateField.relfinrank_mul_relfinrank
      (S.polynomial_rings_le_lem_352 _) (S.finrank_abs_le_lem_2 l y), ih,
      S.finrank_eq_lem_274 (S.abs_le_lem_742 l h)]
    ring

theorem polynomial_rings_mem_lem_88 (l : ℕ) (y : S.ι → Ω) (h : S.ArtinGaloisNs2186 y) (O : ValuationSubring Ω)
    (hO : ∀ a ∈ Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20^[l] y)), a ∈ O) (i : S.ι) : y i ∈ O := by
  induction l generalizing y i with
  | zero => exact hO _ (Algebra.subset_adjoin ⟨i, rfl⟩)
  | succ l ih =>
    have h1 : ∀ j, S.matrix_linear_exists_lem_20 y j ∈ O := fun j => ih (S.matrix_linear_exists_lem_20 y) h.matrix_linear_exists_lem_20 hO j
    have h2 : ∀ a ∈ Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20 y)), a ∈ O := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact h1 j
      | algebraMap c =>
        exact hO _ (Subalgebra.algebraMap_mem _ c)
      | add x x' _ _ hx hx' => exact O.add_mem _ _ hx hx'
      | mul x x' _ _ hx hx' => exact O.mul_mem _ _ hx hx'
    exact (D.artin_galois_mem_lem_652 _ _).mp (S.polynomial_rings_eq_lem_5718 h i) O h2

theorem polynomial_rings_prop_lem_820 (l : ℕ) {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) (i : S.ι) :
    IsIntegral (Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20^[l] y))) (y i) :=
  (D.artin_galois_mem_lem_652 _ _).mpr fun O hO => S.polynomial_rings_mem_lem_88 l y h O hO i

theorem polynomial_rings_prop_lem_1382 {w : S.ι → Ω} (h : S.GeneralPosition w) :
    IsIntegrallyClosed (Algebra.adjoin k (Set.range w)) := by
  have h' : polyIdealPrimeDef k w = S.I := h
  have hk : S.I = RingHom.ker (aeval w : S.R →ₐ[k] Ω).rangeRestrict := by
    rw [AlgHom.ker_rangeRestrict]
    exact h'.symm
  let e1 : (S.R ⧸ S.I) ≃ₐ[k] (aeval w : S.R →ₐ[k] Ω).range :=
    (Ideal.quotientEquivAlgOfEq k hk).trans
      (Ideal.quotientKerAlgEquivOfSurjective (aeval w : S.R →ₐ[k] Ω).rangeRestrict_surjective)
  let e2 : Algebra.adjoin k (Set.range w) ≃ₐ[k] (aeval w : S.R →ₐ[k] Ω).range :=
    Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval k w)
  have := S.normal
  exact IsIntegrallyClosed.of_equiv (e1.trans e2.symm).toRingEquiv

theorem ncard_abs_le_lem_64 (l : ℕ) (z : S.ι → Ω) : {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[l] y = z}.ncard ≤ S.d ^ (l * S.n) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp only [Function.iterate_zero, id_eq, zero_mul, pow_zero]
    calc _ ≤ ({z} : Set (S.ι → Ω)).ncard :=
          Set.ncard_le_ncard (fun y hy => hy.2) (Set.finite_singleton z)
      _ = 1 := Set.ncard_singleton z
  obtain ⟨G, hG, -⟩ := S.PolynomialRingsStruct162 l hl
  obtain ⟨Ω₀, _, _, y₀, hy₀, -⟩ := S.prod_eq_zero_of_coeff_lem
  have hu : (fun a => aeval y₀ (G a)) = S.matrix_linear_exists_lem_20^[l] y₀ := hG Ω₀ y₀
  have hn : IsIntegrallyClosed (Algebra.adjoin k (Set.range fun a => aeval y₀ (G a))) := by
    rw [hu]
    exact S.polynomial_rings_prop_lem_1382 (S.abs_le_lem_742 l hy₀)
  have hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y₀ (G a))) (y₀ i) := by
    rw [hu]
    exact S.polynomial_rings_prop_lem_820 l (S.polynomial_rings_eq_lem_7154 hy₀)
  have key := D.ncard_abs_le_lem_64 y₀ G hn hi Ω z
  have h_closed_hyp_32 : {y' : S.ι → Ω | polyIdealPrimeDef k y₀ ≤ polyIdealPrimeDef k y' ∧ ∀ a, aeval y' (G a) = z a} =
      {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[l] y = z} := by
    ext y'
    have h0 : polyIdealPrimeDef k y₀ = S.I := hy₀
    simp only [Set.mem_ofPred_eq]
    rw [h0, ← hG Ω y', funext_iff]
    exact Iff.rfl
  have hr : (adjoin k (Set.range (S.matrix_linear_exists_lem_20^[l] y₀))).relfinrank (adjoin k (Set.range y₀)) =
      S.d ^ (l * S.n) := S.finrank_eq_lem_176 l hy₀
  rw [h_closed_hyp_32, hu, hr] at key
  have hfin := Set.finite_of_encard_le_coe key
  rw [← hfin.cast_ncard_eq] at key
  exact_mod_cast key
theorem PolynomialRingsStruct92 (u : ℕ) : ∃ G : S.ι → S.R, ∀ (K : Type) [Field K] [Algebra k K]
    (y : S.ι → K) (i : S.ι), aeval y (G i) = S.matrix_linear_exists_lem_20^[u] y i := by
  induction u with
  | zero => exact ⟨X, fun K _ _ y i => by simp⟩
  | succ u ih =>
    obtain ⟨G, hG⟩ := ih
    refine ⟨fun i => bind₁ G (S.F i), fun K _ _ y i => ?_⟩
    rw [Function.iterate_succ_apply', aeval_bind₁]
    have h_eq_hyp_9734 : (fun j => aeval y (G j)) = S.matrix_linear_exists_lem_20^[u] y := funext (hG K y)
    rw [h_eq_hyp_9734]
    rfl

theorem abs_le_lem_2386 {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) (l : ℕ) : S.ArtinGaloisNs2186 (S.matrix_linear_exists_lem_20^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact ih.matrix_linear_exists_lem_20

theorem polynomial_rings_le_lem_402 (z : S.ι → Ω) : S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 z) ≤ S.polynomialRingsDef_528 z := by
  refine adjoin_le_iff.mpr ?_
  rintro _ ⟨i, rfl⟩
  show aeval z (S.F i) ∈ adjoin k (Set.range z)
  have : aeval z (S.F i) ∈ Algebra.adjoin k (Set.range z) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨S.F i, rfl⟩
  exact algebra_adjoin_le_adjoin k _ this

theorem abs_le_lem_2382 (z : S.ι → Ω) (l : ℕ) : S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] z) ≤ S.polynomialRingsDef_528 z := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.polynomial_rings_le_lem_402 _).trans ih

theorem polynomial_rings_eq_lem_3254 {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) (O : ValuationSubring Ω) (hO : Over k O)
    (u : ℕ) : max 1 (valDef_34 O fun i => S.matrix_linear_exists_lem_20^[u] y (.inl i)) =
      max 1 (valDef_34 O fun i => y (.inl i)) ^ (S.d ^ u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Function.iterate_succ_apply']
    have key := S.pole Ω (S.matrix_linear_exists_lem_20^[u] y) O hO (S.abs_le_lem_2386 h u)
    have h_eq_hyp_9734 : (fun i => S.matrix_linear_exists_lem_20 (S.matrix_linear_exists_lem_20^[u] y) (.inl i)) =
        fun i => aeval (S.matrix_linear_exists_lem_20^[u] y) (S.F (.inl i)) := rfl
    rw [h_eq_hyp_9734, key, ih, ← pow_mul, pow_succ]

theorem val_le_of_submodule_lem_14 (t : Fin S.n → Ω) (O : ValuationSubring Ω) (hO : Over k O) {x : Ω}
    (hx : x ∈ Submodule.span k (Set.range t)) : O.valuation x ≤ max 1 (valDef_34 O t) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i))
  | zero => simp
  | add x z _ _ hx hz => exact (Valuation.map_add _ _ _).trans (max_le hx hz)
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul]
    have hc : O.valuation (algebraMap k Ω c) ≤ 1 := by
      rw [O.valuation_le_one_iff]; exact hO c
    exact (mul_le_of_le_one_left' hc).trans hx

theorem polynomial_rings_prop_lem_1840 (O : ValuationSubring Ω) (hO : Over k O) :
    Over (⊥ : IntermediateField k Ω) O := by
  intro c
  obtain ⟨c', hc'⟩ := IntermediateField.mem_bot.mp c.2
  show (c : Ω) ∈ O
  rw [← hc']
  exact hO c'

theorem polynomial_rings_prop_lem_200 (O : ValuationSubring Ω)
    (hO : Over (⊥ : IntermediateField k Ω) O) : Over k O := fun c =>
  hO ⟨algebraMap k Ω c, IntermediateField.algebraMap_mem _ c⟩

theorem polynomial_rings_mem_lem_636 (y : S.ι → Ω) (O : ValuationSubring Ω) {α : Type} [Fintype α]
    (a : α → Ω) (ha : ∀ i, a i ∈ O) {e : ℕ} (he : 0 < e)
    (hrel : max 1 (valDef_34 O a) = max 1 (valDef_34 O fun i => y (.inl i)) ^ e) (j : Fin S.n) :
    y (.inl j) ∈ O := by
  have h1 : valDef_34 O a ≤ 1 := Finset.sup_le fun i _ => (O.valuation_le_one_iff _).mpr (ha i)
  rw [max_eq_left h1] at hrel
  have h3 : max 1 (valDef_34 O fun i => y (.inl i)) ≤ 1 := by
    by_contra hc
    push Not at hc
    have h4 := one_lt_pow' hc he.ne'
    rw [← hrel] at h4
    exact lt_irrefl _ h4
  rw [← O.valuation_le_one_iff]
  exact (Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ j)).trans
    ((le_max_right _ _).trans h3)

theorem polynomial_rings_eq_lem_672 {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) (i : S.ι) :
    IsIntegral (Algebra.adjoin k (Set.range fun j => y (.inl j))) (y i) := by
  set E₀ := Algebra.adjoin k (Set.range fun j => y (.inl j))
  have hmem : ∀ j, y (.inl j) ∈ E₀ := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  rcases i with i | j
  · exact isIntegral_algebraMap (R := E₀) (A := Ω) (x := ⟨_, hmem i⟩)
  · obtain ⟨χ, hχ, hI⟩ := S.integral j
    have h1 := RingHom.mem_ker.mp (h hI)
    let φ : MvPolynomial (Fin S.n) k →+* E₀ := eval₂Hom (algebraMap k E₀) fun j => ⟨_, hmem j⟩
    refine ⟨χ.map φ, hχ.map φ, ?_⟩
    have hφ : (algebraMap E₀ Ω).comp φ =
        (aeval y).toRingHom.comp (rename Sum.inl : _ →ₐ[k] S.R).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
      · simp only [φ, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, rename_C, aeval_C]
        rfl
      · simp [φ]
    have hy : y (.inr j) = (aeval y : S.R →ₐ[k] Ω).toRingHom (X (.inr j)) := by simp
    rw [Polynomial.eval₂_map, hφ, hy, ← Polynomial.hom_eval₂]
    exact h1

theorem polynomial_rings_prop_lem_464 {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) {α : Type} (a : α → Ω)
    (ha : ∀ O : ValuationSubring Ω, Over k O → (∀ i, a i ∈ O) → ∀ j, y (.inl j) ∈ O) (i : S.ι) :
    IsIntegral (Algebra.adjoin k (Set.range a)) (y i) := by
  rw [ArtinGaloisNs3042.D.artin_galois_mem_lem_652]
  intro O hA
  have hO : Over k O := fun c => hA _ (Subalgebra.algebraMap_mem _ c)
  have hinl := ha O hO (fun i => hA _ (Algebra.subset_adjoin ⟨i, rfl⟩))
  have hE : ∀ x ∈ Algebra.adjoin k (Set.range fun j => y (.inl j)), x ∈ O := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hinl j
    | algebraMap c => exact hO c
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
  exact (ArtinGaloisNs3042.D.artin_galois_mem_lem_652 _ (y i)).mp (S.polynomial_rings_eq_lem_672 h i) O hE

omit [IsAlgClosed k] in
theorem polynomial_rings_eq_zero_lem_80 (s : Set Ω) : mvpoly_poly_eq_lem_4 (⊥ : IntermediateField k Ω) s = mvpoly_poly_eq_lem_4 k s := by
  unfold mvpoly_poly_eq_lem_4
  have h0 : Algebra.trdeg k (⊥ : IntermediateField k Ω) = 0 := trdeg_eq_zero_iff.mpr inferInstance
  have : FaithfulSMul k (⊥ : IntermediateField k Ω) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap k (⊥ : IntermediateField k Ω)).injective
  have : FaithfulSMul (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s)).injective
  have h1 := trdeg_add_eq k (⊥ : IntermediateField k Ω) (A := adjoin (⊥ : IntermediateField k Ω) s)
  rw [h0, zero_add] at h1
  rw [h1]
  have h2 : (adjoin (⊥ : IntermediateField k Ω) s).restrictScalars k = adjoin k s := by
    rw [restrictScalars_adjoin_eq_sup, bot_sup_eq]
  rw [← h2]
  rfl

omit [IsAlgClosed k] in
theorem polynomial_rings_eq_lem_3204 (Ψ : IntermediateField k Ω) {α β : Type} (a : α → Ω) (b : β → Ω)
    (hab : ∀ i, a i ∈ adjoin Ψ (Set.range b))
    (hint : ∀ j, IsIntegral (Algebra.adjoin k (Set.range a)) (b j)) :
    mvpoly_poly_eq_lem_4 Ψ (Set.range a) = mvpoly_poly_eq_lem_4 Ψ (Set.range b) := by
  set A := adjoin Ψ (Set.range a) with hA
  set B := adjoin Ψ (Set.range b) with hB
  have hAB : A ≤ B := adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hab i)
  have hle : Algebra.adjoin k (Set.range a) ≤ (A.restrictScalars k).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact subset_adjoin Ψ _ ⟨i, rfl⟩)
  let φ : Algebra.adjoin k (Set.range a) →+* A :=
    { toFun := fun r => ⟨r.1, hle r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hint' : ∀ x ∈ Set.range b, IsIntegral A x := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨p, hp, hpx⟩ := hint j
    refine ⟨p.map φ, hp.map φ, ?_⟩
    have hφ : (algebraMap A Ω).comp φ = algebraMap (Algebra.adjoin k (Set.range a)) Ω :=
      RingHom.ext fun _ => rfl
    rw [Polynomial.eval₂_map, hφ]
    exact hpx
  let C := adjoin A (Set.range b)
  have hC : Algebra.IsAlgebraic A C := isAlgebraic_adjoin hint'
  have hBC : B ≤ C.restrictScalars Ψ := adjoin_le_iff.mpr (fun x hx => subset_adjoin A _ hx)
  let B' := extendScalars hAB
  have halg : Algebra.IsAlgebraic A B' := by
    refine ⟨fun x => ?_⟩
    have hx : IsAlgebraic A (⟨x.1, hBC x.2⟩ : C) := Algebra.IsAlgebraic.isAlgebraic _
    have hx' : IsAlgebraic A (x.1 : Ω) :=
      (IntermediateField.isAlgebraic_iff (x := (⟨x.1, hBC x.2⟩ : C))).mp hx
    exact IntermediateField.isAlgebraic_iff.mpr hx'
  have : FaithfulSMul Ψ A :=
    (faithfulSMul_iff_algebraMap_injective Ψ A).mpr (algebraMap Ψ A).injective
  have : FaithfulSMul A B' :=
    (faithfulSMul_iff_algebraMap_injective A B').mpr (algebraMap A B').injective
  have h_le_hyp_7034 := trdeg_add_eq (A := B') Ψ A
  have h0 : Algebra.trdeg A B' = 0 := trdeg_eq_zero_iff.mpr halg
  rw [h0, add_zero] at h_le_hyp_7034
  let e : B' ≃ₐ[Ψ] B :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl,
      commutes' := fun _ => rfl }
  show Algebra.trdeg Ψ A = Algebra.trdeg Ψ B
  rw [h_le_hyp_7034]
  exact e.trdeg_eq

omit [IsAlgClosed k] in
theorem polynomial_rings_prop_lem_718 {m : ℕ} (w : Fin m → Ω) (hw : mvpoly_poly_eq_lem_4 k (Set.range w) = m) :
    AlgebraicIndependent k w := by
  set F := adjoin k (Set.range w)
  let x : Fin m → F := fun a => ⟨w a, subset_adjoin k _ ⟨a, rfl⟩⟩
  have htop : ∀ e : F, e ∈ adjoin k (Set.range x) := by
    intro e
    have hm : (e : Ω) ∈ (adjoin k (Set.range x)).map F.val := by
      rw [adjoin_map, ← Set.range_comp]
      exact e.2
    obtain ⟨e', matrix_linear_eq_zero_lem_1192, hee'⟩ := hm
    have : e' = e := Subtype.val_injective hee'
    exact this ▸ matrix_linear_eq_zero_lem_1192
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact ⟨fun e => isAlgebraic_algebraMap (⟨e, htop e⟩ : adjoin k (Set.range x))⟩
  have : FaithfulSMul k F :=
    (faithfulSMul_iff_algebraMap_injective k F).mpr (algebraMap k F).injective
  have hle : Cardinal.mk (Fin m) ≤ Algebra.trdeg k F := by
    rw [Cardinal.mk_fin]
    exact (show Algebra.trdeg k F = m from hw).ge
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k x hle
  exact hb.1.map' (f := F.val) Subtype.val_injective

theorem NcardAbsIdealStruct {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) {m : ℕ} (hm : Algebra.trdeg k (S.R ⧸ D) = m) :
    ∃ C : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (u : ℕ) (z : S.ι → Ω),
      {y | D ≤ polyIdealPrimeDef k y ∧ S.matrix_linear_exists_lem_20^[u] y = z}.ncard ≤ C * S.d ^ (u * m) := by
  classical
  obtain ⟨K, _, _, _, y₀, hy₀⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem h
  have h_mem_hyp_1824 : S.ArtinGaloisNs2186 y₀ := by unfold ArtinGaloisNs2186; rw [hy₀]; exact h'
  refine ⟨S.matrix_linear_le_lem_12 ⊥ y₀, fun Ω' _ _ u z => ?_⟩
  have hm0 : mvpoly_poly_eq_lem_4 (⊥ : IntermediateField k K) (Set.range y₀) = m := by
    rw [polynomial_rings_eq_zero_lem_80, ArtinGaloisNs3042.D.card_exists_lem_116, hy₀, hm]
  have hd : 0 < S.d ^ u := pow_pos (by have := S.two_le; omega) u
  have h_step_hyp_54886 : ∀ x ∈ S.polynomialRingsDef_528 y₀, x ∈ adjoin (⊥ : IntermediateField k K) (Set.range y₀) := by
    intro x hx
    have hle : S.polynomialRingsDef_528 y₀ ≤ (adjoin (⊥ : IntermediateField k K) (Set.range y₀)).restrictScalars k :=
      adjoin_le_iff.mpr (fun x hx => subset_adjoin (⊥ : IntermediateField k K) _ hx)
    exact hle hx
  set t : Fin S.n → K := fun i => S.matrix_linear_exists_lem_20^[u] y₀ (.inl i) with ht
  have h_step_hyp_22414 : ∀ i, t i ∈ S.polynomialRingsDef_528 y₀ := fun i =>
    S.abs_le_lem_2382 y₀ u (subset_adjoin k _ ⟨.inl i, rfl⟩)
  have h_step_hyp_59630 : ∀ O : ValuationSubring K, Over k O →
      max 1 (valDef_34 O t) = max 1 (valDef_34 O fun i => y₀ (.inl i)) ^ (S.d ^ u) :=
    fun O hO => S.polynomial_rings_eq_lem_3254 h_mem_hyp_1824 O hO u
  have h_step_hyp_13588 : ∀ j, IsIntegral (Algebra.adjoin k (Set.range t)) (y₀ j) :=
    S.polynomial_rings_prop_lem_464 h_mem_hyp_1824 t
      (fun O hO h_eq_hyp_4800 => S.polynomial_rings_mem_lem_636 y₀ O t h_eq_hyp_4800 hd (h_step_hyp_59630 O hO))
  have matrix_linear_mem_lem_1702 : mvpoly_poly_eq_lem_4 (⊥ : IntermediateField k K) (Set.range t) = m :=
    (polynomial_rings_eq_lem_3204 ⊥ t y₀ (fun i => h_step_hyp_54886 _ (h_step_hyp_22414 i)) h_step_hyp_13588).trans hm0
  obtain ⟨w, h_eq_hyp_8874, hwv⟩ := ArtinGaloisNs3042.D.artin_galois_le_of_submodule_lem_12 (⊥ : IntermediateField k K) t matrix_linear_mem_lem_1702
  have h_mem_hyp_1828 : ∀ a, w a ∈ S.polynomialRingsDef_528 y₀ := fun a =>
    (Submodule.span_le (p := (S.polynomialRingsDef_528 y₀).toSubalgebra.toSubmodule)).mpr
      (by rintro _ ⟨i, rfl⟩; exact h_step_hyp_22414 i) (h_eq_hyp_8874 a)
  have hrel : ∀ O : ValuationSubring K, Over k O →
      max 1 (valDef_34 O w) = max 1 (valDef_34 O fun i => y₀ (.inl i)) ^ (S.d ^ u) := by
    intro O hO
    rw [← h_step_hyp_59630 O hO]
    apply le_antisymm
    · exact max_le le_sup_left
        (Finset.sup_le fun a _ => S.val_le_of_submodule_lem_14 t O hO (h_eq_hyp_8874 a))
    · exact max_le le_sup_left (hwv O (polynomial_rings_prop_lem_1840 O hO))
  have h_step_hyp_35872 : ∀ j, IsIntegral (Algebra.adjoin k (Set.range w)) (y₀ j) :=
    S.polynomial_rings_prop_lem_464 h_mem_hyp_1824 w
      (fun O hO h_eq_hyp_4800 => S.polynomial_rings_mem_lem_636 y₀ O w h_eq_hyp_4800 hd (hrel O hO))
  have h_step_hyp_9186 : mvpoly_poly_eq_lem_4 k (Set.range w) = m := by
    rw [← polynomial_rings_eq_zero_lem_80]
    exact (polynomial_rings_eq_lem_3204 ⊥ w y₀ (fun a => h_step_hyp_54886 _ (h_mem_hyp_1828 a)) h_step_hyp_35872).trans hm0
  have hind := polynomial_rings_prop_lem_718 w h_step_hyp_9186
  obtain ⟨-, IsPolyCoeffNatDegLePred6⟩ := S.finrank_lt_lem_72 ⊥ h_mem_hyp_1824 hm0 w h_mem_hyp_1828 (S.d ^ u) hd
    (fun O hO => hrel O (polynomial_rings_prop_lem_200 O hO))
  rw [bot_sup_eq, bot_sup_eq] at IsPolyCoeffNatDegLePred6
  obtain ⟨G, hG⟩ := S.PolynomialRingsStruct92 u
  choose c hc using fun a => (Submodule.mem_span_range_iff_exists_fun k).mp (h_eq_hyp_8874 a)
  let P : Fin m → S.R := fun a => ∑ i, c a i • G (.inl i)
  have hP : ∀ (K' : Type) [Field K'] [Algebra k K'] (y : S.ι → K') (a : Fin m),
      aeval y (P a) = ∑ i, c a i • S.matrix_linear_exists_lem_20^[u] y (.inl i) := by
    intro K' _ _ y a
    simp [P, map_sum, map_smul, hG]
  have h_eq_hyp_998 : (fun a => aeval y₀ (P a)) = w := funext fun a => by rw [hP]; exact hc a
  have hn : IsIntegrallyClosed (Algebra.adjoin k (Set.range fun a => aeval y₀ (P a))) := by
    rw [h_eq_hyp_998]
    exact IsIntegrallyClosed.of_equiv hind.aevalEquiv.toRingEquiv
  have hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y₀ (P a))) (y₀ i) := by
    rw [h_eq_hyp_998]; exact h_step_hyp_35872
  have hcard := ArtinGaloisNs3042.D.ncard_abs_le_lem_64 y₀ P hn hi Ω' (fun a => ∑ i, c a i • z (.inl i))
  rw [h_eq_hyp_998] at hcard
  have hsub : {y | D ≤ polyIdealPrimeDef k y ∧ S.matrix_linear_exists_lem_20^[u] y = z} ⊆
      {y' : S.ι → Ω' | polyIdealPrimeDef k y₀ ≤ polyIdealPrimeDef k y' ∧ ∀ a, aeval y' (P a) = ∑ i, c a i • z (.inl i)} := by
    rintro y ⟨hy1, hy2⟩
    refine ⟨by rw [hy₀]; exact hy1, fun a => ?_⟩
    rw [hP, hy2]
  have hfin := (Set.encard_le_encard hsub).trans hcard
  have zmodDef_48 : (adjoin k (Set.range w)).relfinrank (adjoin k (Set.range y₀)) =
      S.matrix_linear_le_lem_12 ⊥ y₀ * S.d ^ (u * m) := by
    rw [show adjoin k (Set.range y₀) = S.polynomialRingsDef_528 y₀ from rfl, IsPolyCoeffNatDegLePred6, pow_mul]
    ring
  rw [zmodDef_48] at hfin
  rw [Set.ncard_def]
  exact ENat.toNat_le_of_le_natCast hfin
def PolynomialRingsDegreesNs (g : S.R) (H : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (O : ValuationSubring Ω),
  Over k O → S.ArtinGaloisNs2186 y → O.valuation (aeval y g) ≤ max 1 (valDef_34 O fun i => y (.inl i)) ^ H
theorem polynomial_rings_le_of_poly_coeff_lem_2 {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (p : Polynomial K) (hp : p.Monic) {x : K} (hx : p.eval x = 0) {C : Γ}
    (hC : 1 ≤ C) (h : ∀ i < p.natDegree, v (p.coeff i) ≤ C ^ (p.natDegree - i)) : v x ≤ C := by
  by_contra hlt
  rw [not_le] at hlt
  have hx0 : v x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hC.trans hlt.le))
  have hsum : v (∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i) < v (x ^ p.natDegree) := by
    apply Valuation.map_sum_lt _ (by rw [map_pow]; exact pow_ne_zero _ hx0)
    intro i hi
    have hi' : i < p.natDegree := Finset.mem_range.mp hi
    have hpos : p.natDegree - i ≠ 0 := by omega
    rw [map_mul, map_pow, map_pow]
    calc v (p.coeff i) * v x ^ i ≤ C ^ (p.natDegree - i) * v x ^ i :=
          mul_le_mul' (h i hi') le_rfl
      _ < v x ^ (p.natDegree - i) * v x ^ i :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt zero_le hpos)
            (pow_pos (zero_lt_iff.mpr hx0) _)
      _ = v x ^ p.natDegree := by rw [← pow_add]; congr 1; omega
  have heq : p.eval x = x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul,
      add_comm]
  have := Valuation.map_add_eq_of_lt_left v hsum
  rw [← heq, hx, map_zero, map_pow] at this
  exact pow_ne_zero _ hx0 this.symm

theorem tot_deg_val_le_of_mvpoly_poly_lem_2 {L σ : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (w : σ → L) {B : O.ValueGroup} (hB : 1 ≤ B) (hw : ∀ s, O.valuation (w s) ≤ B)
    (P : MvPolynomial σ k) : O.valuation (aeval w P) ≤ B ^ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  apply Valuation.map_sum_le
  intro d hd
  rw [map_mul, map_prod]
  calc O.valuation (algebraMap k L (P.coeff d)) * ∏ i ∈ d.support, O.valuation (w i ^ d i)
        ≤ 1 * ∏ i ∈ d.support, B ^ d i := by
          apply mul_le_mul' ((O.valuation_le_one_iff _).mpr (hO _))
          apply Finset.prod_le_prod'
          intro i _
          rw [map_pow]
          exact pow_le_pow_left' (hw i) _
    _ = B ^ (d.sum fun _ e => e) := by rw [one_mul, Finset.prod_pow_eq_pow_sum]; rfl
    _ ≤ B ^ P.totalDegree := pow_le_pow_right' hB (le_totalDegree hd)

theorem polynomial_rings_exists_lem_578 (g : S.R) : ∃ H, S.PolynomialRingsDegreesNs g H := by
  choose χ h_step_hyp_57550 hχ using S.integral
  let T : Fin S.M → ℕ := fun j =>
    (Finset.range ((χ j).natDegree + 1)).sup fun i => ((χ j).coeff i).totalDegree
  refine ⟨(1 + ∑ j, T j) * g.totalDegree, ?_⟩
  intro Ω _ _ y O hO hy
  have hB : (1 : O.ValueGroup) ≤ max 1 (valDef_34 O fun i => y (.inl i)) := le_max_left _ _
  set B := max 1 (valDef_34 O fun i => y (.inl i)) with h_step_hyp_21066
  have hl : ∀ i, O.valuation (y (.inl i)) ≤ B := fun i =>
    le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ i))
  have hr : ∀ j, O.valuation (y (.inr j)) ≤ B ^ T j := by
    intro j
    have hm := (h_step_hyp_57550 j).map (aeval fun i => y (.inl i) : MvPolynomial (Fin S.n) k →ₐ[k] Ω).toRingHom
    apply polynomial_rings_le_of_poly_coeff_lem_2 O.valuation _ hm _ (one_le_pow₀ hB)
    · intro i hi
      rw [(h_step_hyp_57550 j).natDegree_map] at hi ⊢
      rw [Polynomial.coeff_map]
      have hT : ((χ j).coeff i).totalDegree ≤ T j :=
        Finset.le_sup (f := fun i => ((χ j).coeff i).totalDegree) (Finset.mem_range.mpr (by omega))
      calc _ ≤ B ^ ((χ j).coeff i).totalDegree :=
            tot_deg_val_le_of_mvpoly_poly_lem_2 O hO _ hB (fun i => hl i) _
        _ ≤ B ^ T j := pow_le_pow_right' hB hT
        _ = (B ^ T j) ^ 1 := (pow_one _).symm
        _ ≤ (B ^ T j) ^ ((χ j).natDegree - i) :=
            pow_le_pow_right' (one_le_pow₀ hB) (by omega)
    · have h0 := hy (hχ j)
      rw [polyIdealPrimeDef, RingHom.mem_ker] at h0
      have h1 : (aeval y : S.R →ₐ[k] Ω).toRingHom
          (Polynomial.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr j)) (χ j)) = 0 := h0
      rw [Polynomial.hom_eval₂] at h1
      rw [Polynomial.eval_map]
      convert h1 using 2
      all_goals first | (ext <;> simp) | simp
  have core_arithmetic_eq_lem_7230 : ∀ s, O.valuation (y s) ≤ B ^ (1 + ∑ j, T j) := by
    rintro (i | j)
    · exact (hl i).trans (by
        simpa using pow_le_pow_right' hB (Nat.le_add_right 1 (∑ j, T j)))
    · refine (hr j).trans (pow_le_pow_right' hB ?_)
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Nat.le_add_left _ _)
  calc O.valuation (aeval y g) ≤ (B ^ (1 + ∑ j, T j)) ^ g.totalDegree :=
        tot_deg_val_le_of_mvpoly_poly_lem_2 O hO y (one_le_pow₀ hB) core_arithmetic_eq_lem_7230 g
    _ = B ^ ((1 + ∑ j, T j) * g.totalDegree) := (pow_mul _ _ _).symm
theorem abelian_heights_le_lem_190 (hS : S.ArtinGaloisNs2378) (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.GeneralPosition y) {m : ℕ} (hm : mvpoly_poly_eq_lem_4 Ψ (Set.range y) = m) : ∃ C : ℕ,
    ∀ H, Module.rank Ψ (Submodule.span Ψ {a | ∃ g, S.PolynomialRingsDegreesNs g H ∧ a = aeval y g}) ≤ (C * (H + 1) ^ m : ℕ) :=
  by exact D.abelian_heights_le_lem_190 S hS S.polynomial_rings_exists_lem_578 Ψ h hm

theorem prime_le_of_ideal_lem_10 {D : Ideal S.R} (hD : S.ArtinGaloisNs28 D) : D.IsPrime ∧ S.I ≤ D ∧ 0 < S.n ∧
    Algebra.trdeg k (S.R ⧸ D) = ((S.n - 1 : ℕ) : Cardinal) := by
  obtain ⟨h1, h2, h⟩ := hD
  have hlt : Algebra.trdeg k (S.R ⧸ D) < Cardinal.aleph0 :=
    lt_of_le_of_lt le_self_add (by rw [h]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.1 hlt
  rw [ha] at h ⊢
  have e : a + 1 = S.n := by exact_mod_cast h
  refine ⟨h1, h2, by omega, ?_⟩
  congr 1
  omega
theorem NcardAbsStruct8 {g : S.R} (hg : g ∉ S.I) : ∃ C : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (u : ℕ) (z : S.ι → Ω),
    {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[u] y = z ∧ aeval y g = 0}.ncard * S.d ^ u ≤ C * S.d ^ (u * S.n) := by
  classical
  have hT := S.abs_mem_lem_112 hg
  have hex : ∀ D ∈ {D | S.ArtinGaloisNs28 D ∧ g ∈ D}, ∃ C : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
      (u : ℕ) (z : S.ι → Ω),
        {y | D ≤ polyIdealPrimeDef k y ∧ S.matrix_linear_exists_lem_20^[u] y = z}.ncard ≤ C * S.d ^ (u * (S.n - 1)) :=
    fun D hD => S.NcardAbsIdealStruct (S.prime_le_of_ideal_lem_10 hD.1).1
      (S.prime_le_of_ideal_lem_10 hD.1).2.1 (S.prime_le_of_ideal_lem_10 hD.1).2.2.2
  choose! C hC using hex
  refine ⟨∑ D ∈ hT.toFinset, C D, fun Ω _ _ u z => ?_⟩
  have key : ∀ y : S.ι → Ω, S.ArtinGaloisNs2186 y → aeval y g = 0 →
      ∃ D, S.ArtinGaloisNs28 D ∧ g ∈ D ∧ D ≤ polyIdealPrimeDef k y := by
    intro y hy hy0
    have hP : (polyIdealPrimeDef k y).IsPrime := RingHom.ker_isPrime (aeval y : S.R →ₐ[k] Ω)
    have hgy : g ∈ polyIdealPrimeDef k y := RingHom.mem_ker.2 hy0
    exact S.polynomial_rings_exists_of_ideal_prime_lem_8 hP hy hg hgy
  rcases Nat.eq_zero_or_pos S.n with hn | hn
  · have h0 : {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[u] y = z ∧ aeval y g = 0} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hy, -, hy0⟩
      obtain ⟨D, hD, -, -⟩ := key y hy hy0
      have := (S.prime_le_of_ideal_lem_10 hD).2.2.1
      omega
    rw [h0, Set.ncard_empty, zero_mul]
    exact Nat.zero_le _
  · have hsub : {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[u] y = z ∧ aeval y g = 0} ⊆
        ⋃ D ∈ hT.toFinset, {y | D ≤ polyIdealPrimeDef k y ∧ S.matrix_linear_exists_lem_20^[u] y = z} := by
      rintro y ⟨hy, hyz, hy0⟩
      obtain ⟨D, hD, h_mem_hyp_16, h_step_hyp_13630⟩ := key y hy hy0
      exact Set.mem_iUnion₂.2 ⟨D, hT.mem_toFinset.2 ⟨hD, h_mem_hyp_16⟩, h_step_hyp_13630, hyz⟩
    have hfin : (⋃ D ∈ hT.toFinset, {y | D ≤ polyIdealPrimeDef k y ∧ S.matrix_linear_exists_lem_20^[u] y = z}).Finite := by
      refine (S.abs_eq_lem_744 u z).subset fun y hy => ?_
      obtain ⟨D, hD, h_step_hyp_13630, hyz⟩ := Set.mem_iUnion₂.1 hy
      exact ⟨le_trans (S.prime_le_of_ideal_lem_10 (hT.mem_toFinset.1 hD).1).2.1 h_step_hyp_13630, hyz⟩
    have hle : {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[u] y = z ∧ aeval y g = 0}.ncard ≤
        (∑ D ∈ hT.toFinset, C D) * S.d ^ (u * (S.n - 1)) :=
      calc _ ≤ (⋃ D ∈ hT.toFinset, {y | D ≤ polyIdealPrimeDef k y ∧ S.matrix_linear_exists_lem_20^[u] y = z}).ncard :=
            Set.ncard_le_ncard hsub hfin
        _ ≤ ∑ D ∈ hT.toFinset, {y | D ≤ polyIdealPrimeDef k y ∧ S.matrix_linear_exists_lem_20^[u] y = z}.ncard :=
            hT.toFinset.set_ncard_biUnion_le _
        _ ≤ ∑ D ∈ hT.toFinset, C D * S.d ^ (u * (S.n - 1)) :=
            Finset.sum_le_sum fun D hD => hC D (hT.mem_toFinset.1 hD) Ω u z
        _ = _ := (Finset.sum_mul _ _ _).symm
    have e : u * (S.n - 1) + u = u * S.n := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hn]
    calc _ ≤ (∑ D ∈ hT.toFinset, C D) * S.d ^ (u * (S.n - 1)) * S.d ^ u :=
          Nat.mul_le_mul_right _ hle
      _ = _ := by rw [mul_assoc, ← pow_add, e]

variable (hS : S.ArtinGaloisNs2378)
omit [IsAlgClosed k] in
theorem polynomial_rings_eq_of_poly_lem_2 (w : S.ι → Ω) (Q : Polynomial S.R) (i : S.ι) :
    aeval w (Q.eval₂ (bind₁ S.F).toRingHom (X i)) =
      Q.eval₂ (aeval (S.matrix_linear_exists_lem_20 w) : S.R →ₐ[k] Ω).toRingHom (w i) := by
  have hc : (aeval w : S.R →ₐ[k] Ω).toRingHom.comp (bind₁ S.F).toRingHom =
      (aeval (S.matrix_linear_exists_lem_20 w) : S.R →ₐ[k] Ω).toRingHom := by
    have : (aeval w : S.R →ₐ[k] Ω).comp (bind₁ S.F) = aeval (S.matrix_linear_exists_lem_20 w) :=
      MvPolynomial.algHom_ext fun j => by simp [matrix_linear_exists_lem_20]
    rw [← this]; rfl
  have key := Polynomial.hom_eval₂ Q (bind₁ S.F).toRingHom (aeval w : S.R →ₐ[k] Ω).toRingHom (X i)
  rw [hc] at key
  have hx : (aeval w : S.R →ₐ[k] Ω).toRingHom (X i) = w i := aeval_X _ _
  rw [hx] at key
  exact key

theorem poly_nat_deg_le_lem_18 (i : S.ι) : ∃ Q : Polynomial S.R, Q.Monic ∧ Q.natDegree ≤ S.d ^ S.n ∧
    Q.eval₂ (bind₁ S.F).toRingHom (X i) ∈ S.I := by
  obtain ⟨Ω₀, _, _, y₀, hg, htop⟩ := S.prod_eq_zero_of_coeff_lem
  have h_mem_hyp_1824 : S.ArtinGaloisNs2186 y₀ := by unfold ArtinGaloisNs2186; rw [hg]
  have hga : S.GeneralPosition (S.matrix_linear_exists_lem_20 y₀) := (S.polynomial_rings_iff_lem_516 h_mem_hyp_1824).2 hg
  let f : S.R →ₐ[k] Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20 y₀)) :=
    aeval fun j => ⟨S.matrix_linear_exists_lem_20 y₀ j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have hcomp : (Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20 y₀))).val.comp f = aeval (S.matrix_linear_exists_lem_20 y₀) :=
    MvPolynomial.algHom_ext fun j => by simp [f]
  have hf : ∀ r, (f r : Ω₀) = aeval (S.matrix_linear_exists_lem_20 y₀) r := fun r =>
    congrArg (fun g : S.R →ₐ[k] Ω₀ => g r) hcomp
  have hsurj : Function.Surjective f := by
    rintro ⟨b, hb⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hb
    obtain ⟨r, hr⟩ := hb
    exact ⟨r, Subtype.ext ((hf r).trans hr)⟩
  have det_exists_lem_30 : RingHom.ker f = S.I := by
    ext r
    rw [RingHom.mem_ker, ← hga, polyIdealPrimeDef, RingHom.mem_ker, ← hf]
    constructor
    · intro h0; rw [h0]; rfl
    · intro h0; exact Subtype.ext h0
  have : IsIntegrallyClosed (S.R ⧸ S.I) := S.normal
  have : IsIntegrallyClosed (Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20 y₀))) := IsIntegrallyClosed.of_equiv
    ((Ideal.quotEquivOfEq det_exists_lem_30.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hsurj).toRingEquiv)
  have hint : IsIntegral (Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20 y₀))) (y₀ i) := S.polynomial_rings_eq_lem_5718 h_mem_hyp_1824 i
  have hfin : Module.finrank (adjoin k (Set.range (S.matrix_linear_exists_lem_20 y₀))) Ω₀ = S.d ^ S.n := by
    rw [← relfinrank_top_right, ← htop]; exact S.finrank_eq_lem_274 hg
  have : FiniteDimensional (adjoin k (Set.range (S.matrix_linear_exists_lem_20 y₀))) Ω₀ :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact pow_pos (by have := S.two_le; omega) _)
  have IsPolyCoeffNatDegLePred6 : (minpoly (Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20 y₀))) (y₀ i)).natDegree ≤ S.d ^ S.n := by
    open IntermediateField.algebraAdjoinAdjoin in
    have artin_galois_exists_of_submodule_matrix_lem := minpoly.isIntegrallyClosed_eq_field_fractions'
      (adjoin k (Set.range (S.matrix_linear_exists_lem_20 y₀))) hint
    have h1 := minpoly.natDegree_le (A := adjoin k (Set.range (S.matrix_linear_exists_lem_20 y₀))) (y₀ i)
    rw [artin_galois_exists_of_submodule_matrix_lem, (minpoly.monic hint).natDegree_map] at h1
    exact h1.trans hfin.le
  obtain ⟨Q, hQ, h_step_hyp_19510, h_eq_hyp_5318⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := f.toRingHom) hsurj _) (minpoly.monic hint)
  refine ⟨Q, h_eq_hyp_5318, h_step_hyp_19510 ▸ IsPolyCoeffNatDegLePred6, ?_⟩
  rw [← hg, polyIdealPrimeDef, RingHom.mem_ker, polynomial_rings_eq_of_poly_lem_2]
  have hc : (aeval (S.matrix_linear_exists_lem_20 y₀) : S.R →ₐ[k] Ω₀).toRingHom =
      (algebraMap (Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20 y₀))) Ω₀).comp f.toRingHom :=
    RingHom.ext fun r => (hf r).symm
  rw [hc, ← Polynomial.eval₂_map, hQ, ← Polynomial.aeval_def, minpoly.aeval]

theorem nat_deg_le_lem_260 {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) (i : S.ι) :
    IsIntegral (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y)) (y i) ∧
      (minpoly (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y)) (y i)).natDegree ≤ S.d ^ S.n := by
  obtain ⟨Q, h_eq_hyp_5318, h_step_hyp_19510, hQ⟩ := S.poly_nat_deg_le_lem_18 i
  let g : S.R →ₐ[k] S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y) := aeval fun j => ⟨S.matrix_linear_exists_lem_20 y j, subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hc : (aeval (S.matrix_linear_exists_lem_20 y) : S.R →ₐ[k] Ω).toRingHom =
      (algebraMap (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y)) Ω).comp g.toRingHom := by
    have : (IsScalarTower.toAlgHom k (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y)) Ω).comp g = aeval (S.matrix_linear_exists_lem_20 y) :=
      MvPolynomial.algHom_ext fun j => by simp [g]
    rw [← this]; rfl
  have h0 : Polynomial.aeval (y i) (Q.map g.toRingHom) = 0 := by
    have h1 := h hQ
    rw [polyIdealPrimeDef, RingHom.mem_ker, polynomial_rings_eq_of_poly_lem_2, hc, ← Polynomial.eval₂_map] at h1
    rw [Polynomial.aeval_def]; exact h1
  have h_step_hyp_18768 : (Q.map g.toRingHom).Monic := h_eq_hyp_5318.map _
  refine ⟨⟨_, h_step_hyp_18768, by rwa [Polynomial.aeval_def] at h0⟩, ?_⟩
  have h2 := Polynomial.natDegree_le_natDegree (minpoly.min (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y)) (y i) h_step_hyp_18768 h0)
  rw [h_eq_hyp_5318.natDegree_map] at h2
  exact h2.trans h_step_hyp_19510

theorem polynomial_rings_lt_of_prime_lem_6 (hS : S.ArtinGaloisNs2378) (p : ℕ) (hp : p.Prime) (hpk : (p : k) = 0) : S.d ^ S.n < p := by
  obtain ⟨Ω₀, _, _, y₀, hg, htop⟩ := S.prod_eq_zero_of_coeff_lem
  have hT := hS p hp hpk Ω₀ y₀ hg
  have hint : ∀ x ∈ Set.range (fun j => y₀ (.inr j)),
      IsIntegral (adjoin k (Set.range fun i => y₀ (.inl i))) x := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨χ, hχ, h_mem_hyp_1272⟩ := S.integral j
    let g : MvPolynomial (Fin S.n) k →ₐ[k] adjoin k (Set.range fun i => y₀ (.inl i)) :=
      aeval fun i => ⟨y₀ (.inl i), subset_adjoin _ _ ⟨i, rfl⟩⟩
    have hc : (aeval y₀ : S.R →ₐ[k] Ω₀).toRingHom.comp (rename Sum.inl : _ →ₐ[k] S.R).toRingHom =
        (algebraMap (adjoin k (Set.range fun i => y₀ (.inl i))) Ω₀).comp g.toRingHom := by
      have : (IsScalarTower.toAlgHom k (adjoin k (Set.range fun i => y₀ (.inl i))) Ω₀).comp g =
          (aeval y₀ : S.R →ₐ[k] Ω₀).comp (rename Sum.inl) :=
        MvPolynomial.algHom_ext fun i => by simp [g]
      exact RingHom.ext fun r => (DFunLike.congr_fun this r).symm
    have h0 : χ.eval₂ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom (X (Sum.inr j)) ∈ polyIdealPrimeDef k y₀ := by
      rw [hg]; exact h_mem_hyp_1272
    rw [polyIdealPrimeDef, RingHom.mem_ker] at h0
    have key := Polynomial.hom_eval₂ χ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom
      (aeval y₀ : S.R →ₐ[k] Ω₀).toRingHom (X (Sum.inr j))
    have hx : (aeval y₀ : S.R →ₐ[k] Ω₀).toRingHom (X (Sum.inr j)) = y₀ (.inr j) := aeval_X _ _
    rw [hc, hx] at key
    refine ⟨χ.map g.toRingHom, hχ.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← key]
    exact h0
  have hfd : FiniteDimensional (adjoin k (Set.range fun i => y₀ (.inl i)))
      (adjoin (adjoin k (Set.range fun i => y₀ (.inl i))) (Set.range fun j => y₀ (.inr j))) :=
    finiteDimensional_adjoin hint
  have h_step_hyp_46966 : adjoin (adjoin k (Set.range fun i => y₀ (.inl i)))
      (Set.range fun j => y₀ (.inr j)) = ⊤ := by
    rw [eq_top_iff]
    have hle : S.polynomialRingsDef_528 y₀ ≤ (adjoin (adjoin k (Set.range fun i => y₀ (.inl i)))
        (Set.range fun j => y₀ (.inr j))).restrictScalars k := by
      rw [polynomialRingsDef_528, adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      rcases j with i | j
      · exact IntermediateField.algebraMap_mem _
          (⟨y₀ (.inl i), subset_adjoin _ _ ⟨i, rfl⟩⟩ : adjoin k (Set.range fun i => y₀ (.inl i)))
      · rw [SetLike.mem_coe, mem_restrictScalars]; exact subset_adjoin _ _ ⟨j, rfl⟩
    intro x _
    have hx : x ∈ S.polynomialRingsDef_528 y₀ := by rw [htop]; trivial
    exact hle hx
  have hpos := Module.finrank_pos (R := adjoin k (Set.range fun i => y₀ (.inl i)))
    (M := adjoin (adjoin k (Set.range fun i => y₀ (.inl i))) (Set.range fun j => y₀ (.inr j)))
  rw [h_step_hyp_46966, IntermediateField.finrank_top', ← relfinrank_top_right, ← htop] at hpos
  calc S.d ^ S.n ≤ (adjoin k (Set.range fun i => y₀ (.inl i))).relfinrank (S.polynomialRingsDef_528 y₀) * S.d ^ S.n :=
        Nat.le_mul_of_pos_left _ hpos
    _ < p := hT

theorem separable_prop_lem_20 (hS : S.ArtinGaloisNs2378) {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) (i : S.ι) :
    IsSeparable (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y)) (y i) := by
  obtain ⟨hint, IsPolyCoeffNatDegLePred6⟩ := S.nat_deg_le_lem_260 h i
  have hirr := minpoly.irreducible hint
  have hpos := minpoly.natDegree_pos hint
  have h_nat_deg_hyp_70 : (((minpoly (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y)) (y i)).natDegree : ℕ) : S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y)) ≠ 0 := by
    intro h0
    have hdvd := (ringChar.spec (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y)) _).1 h0
    have hcp : CharP (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y)) (ringChar (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y))) := ringChar.charP _
    rcases CharP.char_is_prime_or_zero (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y)) (ringChar (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y))) with hp | hp
    · have hpk : ((ringChar (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y)) : ℕ) : k) = 0 := by
        apply (algebraMap k (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y))).injective
        rw [map_natCast, map_zero]; exact ringChar.Nat.cast_ringChar
      have h3 := S.polynomial_rings_lt_of_prime_lem_6 hS _ hp hpk
      have h4 := Nat.le_of_dvd hpos hdvd
      omega
    · rw [hp, zero_dvd_iff] at hdvd; omega
  unfold IsSeparable
  rw [Polynomial.separable_iff_derivative_ne_zero hirr]
  intro hd
  have h5 := congrArg (fun q => q.coeff ((minpoly (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y)) (y i)).natDegree - 1)) hd
  simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h5
  rw [← Nat.cast_succ, Nat.sub_add_cancel hpos, (minpoly.monic hint).coeff_natDegree, one_mul,
    Nat.succ_eq_add_one, Nat.sub_add_cancel hpos] at h5
  exact h_nat_deg_hyp_70 h5

omit [IsAlgClosed k] in
theorem separable_prop_lem_30 {K : Type} [Field K] [Algebra K Ω] (A : IntermediateField k Ω)
    (hA : ∀ a ∈ A, IsSeparable K a) {x : Ω} (hx : IsSeparable A x) : IsSeparable K x := by
  let φ : A →+* separableClosure K Ω := (algebraMap A Ω).codRestrict (separableClosure K Ω)
    (fun a => mem_separableClosure_iff.2 (hA a a.2))
  have h0 : Polynomial.aeval x ((minpoly A x).map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap (separableClosure K Ω) Ω).comp φ = algebraMap A Ω :=
      RingHom.ext fun _ => rfl
    rw [hc, ← Polynomial.aeval_def, minpoly.aeval]
  have hE : IsSeparable (separableClosure K Ω) x :=
    (Polynomial.Separable.map hx (f := φ)).of_dvd (minpoly.dvd _ x h0)
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable K hE

include hS
theorem separable_nat_deg_le_lem {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) (l : ℕ) (i) : IsSeparable (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y)) (y i) ∧
    (minpoly (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y)) (y i)).natDegree ≤ S.d ^ S.n := by
  refine ⟨?_, (S.nat_deg_le_lem_260 h i).2⟩
  induction l generalizing y i with
  | zero =>
    show IsSeparable (S.polynomialRingsDef_528 y) (y i)
    exact isSeparable_algebraMap (⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : S.polynomialRingsDef_528 y)
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    refine separable_prop_lem_30 (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y)) (fun a ha => ?_) (S.separable_prop_lem_20 hS h i)
    have hle : S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y) ≤
        (separableClosure (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] (S.matrix_linear_exists_lem_20 y))) Ω).restrictScalars k := by
      rw [polynomialRingsDef_528, adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact mem_separableClosure_iff.2 (ih h.matrix_linear_exists_lem_20 j)
    exact mem_separableClosure_iff.1 (hle ha)
omit [IsAlgClosed k] hS in
theorem polynomial_rings_eq_lem_4286 {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω') (y : S.ι → Ω) (l : ℕ) :
    S.matrix_linear_exists_lem_20^[l] (φ ∘ y) = φ ∘ S.matrix_linear_exists_lem_20^[l] y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext i
    exact DFunLike.congr_fun (MvPolynomial.comp_aeval y φ).symm (S.F i)

omit [IsAlgClosed k] hS in
theorem abs_le_lem_616 (y : S.ι → Ω) (l : ℕ) : S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y) ≤ S.polynomialRingsDef_528 y := by
  induction l generalizing y with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    refine (ih (S.matrix_linear_exists_lem_20 y)).trans ?_
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hm : S.matrix_linear_exists_lem_20 y i ∈ Algebra.adjoin k (Set.range y) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨S.F i, rfl⟩
    exact IntermediateField.algebra_adjoin_le_adjoin k _ hm

theorem finrank_ncard_abs_eq_lem [IsAlgClosed Ω] {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) (l : ℕ) :
    {y' | polyIdealPrimeDef k y' = polyIdealPrimeDef k y ∧ S.matrix_linear_exists_lem_20^[l] y' = S.matrix_linear_exists_lem_20^[l] y}.ncard = (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y)).relfinrank (S.polynomialRingsDef_528 y) := by
  classical
  have hK := S.abs_le_lem_616 y l
  set K := S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y) with h_step_hyp_26958
  have hsep : ∀ i, IsSeparable K (y i) := fun i => (S.separable_nat_deg_le_lem hS h l i).1
  have key := ArtinGaloisNs3042.D.finrank_ncard_abs_eq_lem (k := K) (Ω := Ω) y hsep
  have h_closed_hyp_32 : {y' | polyIdealPrimeDef k y' = polyIdealPrimeDef k y ∧ S.matrix_linear_exists_lem_20^[l] y' = S.matrix_linear_exists_lem_20^[l] y} =
      {y' | ∃ τ : Ω ≃ₐ[K] Ω, y' = τ ∘ y} := by
    ext y'
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨τ, hτ⟩ := ArtinGaloisNs3042.D.polynomial_rings_eq_lem_90 h1.symm
      have e : (⇑(τ : Ω →ₐ[k] Ω) ∘ y) = y' := hτ
      have h3 := S.polynomial_rings_eq_lem_4286 (τ : Ω →ₐ[k] Ω) y l
      rw [e, h2] at h3
      have hz : ∀ i, τ (S.matrix_linear_exists_lem_20^[l] y i) = S.matrix_linear_exists_lem_20^[l] y i := fun i => (congrFun h3 i).symm
      let M : IntermediateField k Ω :=
        (AlgHom.equalizer (τ : Ω →ₐ[k] Ω) (AlgHom.id k Ω)).toIntermediateField
          (fun x hx => by
            have hx' : τ x = x := hx
            show τ x⁻¹ = x⁻¹
            rw [map_inv₀, hx'])
      have hKM : K ≤ M := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro _ ⟨i, rfl⟩
        exact hz i
      refine ⟨{ τ with commutes' := fun c => hKM c.2 }, ?_⟩
      rw [← hτ]
      rfl
    · rintro ⟨τ, rfl⟩
      let h_step_hyp_42846 : Ω →ₐ[k] Ω := ((τ.restrictScalars k : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω)
      have ev : ∀ P : S.R, aeval (⇑h_step_hyp_42846 ∘ y) P = h_step_hyp_42846 (aeval y P) := fun P =>
        DFunLike.congr_fun (MvPolynomial.comp_aeval y h_step_hyp_42846).symm P
      refine ⟨?_, ?_⟩
      · ext P
        change aeval (⇑h_step_hyp_42846 ∘ y) P = 0 ↔ aeval y P = 0
        rw [ev]
        exact map_eq_zero_iff h_step_hyp_42846 (RingHom.injective (h_step_hyp_42846 : Ω →+* Ω))
      · change S.matrix_linear_exists_lem_20^[l] (⇑h_step_hyp_42846 ∘ y) = S.matrix_linear_exists_lem_20^[l] y
        rw [S.polynomial_rings_eq_lem_4286 h_step_hyp_42846 y l]
        funext i
        exact τ.commutes ⟨S.matrix_linear_exists_lem_20^[l] y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  rw [h_closed_hyp_32, key, IntermediateField.relfinrank_eq_finrank_of_le hK,
    ← IntermediateField.extendScalars_adjoin (S := Set.range y) hK]
  rfl
theorem polynomial_rings_lt_of_prime_lem_4 (p : ℕ) (hp : p.Prime) (h0 : (p : k) = 0) : S.d ^ S.n < p := by
  obtain ⟨Ω', _, _, y, hy, -⟩ := S.prod_eq_zero_of_coeff_lem
  have ht := hS p hp h0 Ω' y hy
  set A := adjoin k (Set.range fun i => y (.inl i)) with hA
  have hle : A ≤ S.polynomialRingsDef_528 y :=
    adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact subset_adjoin _ _ ⟨_, rfl⟩)
  have heq : extendScalars hle = adjoin A (Set.range fun j => y (.inr j)) := by
    apply restrictScalars_injective k
    rw [extendScalars_restrictScalars, adjoin_adjoin_left, ArtinGaloisNs1976.polynomialRingsDef_528]
    congr 1
    ext x
    simp [Sum.exists]
  have hint : ∀ x ∈ Set.range (fun j => y (.inr j)), IsIntegral A x := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨χ, hχ, hmem⟩ := S.integral j
    rw [← hy] at hmem
    let φ : MvPolynomial (Fin S.n) k →+* A :=
      (aeval fun i => (⟨y (.inl i), subset_adjoin _ _ ⟨i, rfl⟩⟩ : A)).toRingHom
    refine ⟨χ.map φ, hχ.map φ, ?_⟩
    have h1 : (aeval y : S.R →ₐ[k] Ω').toRingHom
        (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 :=
      RingHom.mem_ker.1 hmem
    rw [Polynomial.hom_eval₂] at h1
    rw [Polynomial.eval₂_map]
    convert h1 using 2
    · apply MvPolynomial.ringHom_ext
      · intro r
        simp [φ]
      · intro i
        simp [φ]
    · simp
  have : FiniteDimensional A (extendScalars hle) := by
    rw [heq]
    exact finiteDimensional_adjoin hint
  have hpos : 0 < A.relfinrank (S.polynomialRingsDef_528 y) := by
    rw [relfinrank_eq_finrank_of_le hle]
    exact Module.finrank_pos
  calc S.d ^ S.n ≤ A.relfinrank (S.polynomialRingsDef_528 y) * S.d ^ S.n := Nat.le_mul_of_pos_left _ hpos
    _ < p := ht

theorem nat_deg_le_lem_72 {K : IntermediateField k Ω} (E : IntermediateField k Ω)
    (G : IntermediateField K Ω) (hle : ∀ a ∈ E, a ∈ G) {x : Ω} (hx : IsIntegral E x) :
    (minpoly G x).natDegree ≤ (minpoly E x).natDegree := by
  let f : E →+* G :=
    { toFun := fun a => ⟨a, hle a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hm := minpoly.monic hx
  have hf : (algebraMap G Ω).comp f = algebraMap E Ω := RingHom.ext fun _ => rfl
  have hq : Polynomial.aeval x ((minpoly E x).map f) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hf]
    exact minpoly.aeval E x
  have h_step_hyp_56972 : IsIntegral G x := ⟨_, hm.map f, hq⟩
  calc (minpoly G x).natDegree ≤ ((minpoly E x).map f).natDegree :=
        Polynomial.Monic.natDegree_le_of_dvd (minpoly.monic h_step_hyp_56972) (hm.map f).ne_zero
          (minpoly.dvd G x hq)
    _ = (minpoly E x).natDegree := hm.natDegree_map f

theorem polynomial_rings_eq_lem_1346 (σ : Ω →ₐ[k] Ω) (y : S.ι → Ω) (j : ℕ) :
    S.matrix_linear_exists_lem_20^[j] (fun a => σ (y a)) = fun a => σ (S.matrix_linear_exists_lem_20^[j] y a) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext a
    show aeval (fun b => σ (S.matrix_linear_exists_lem_20^[j] y b)) (S.F a) = σ (aeval (S.matrix_linear_exists_lem_20^[j] y) (S.F a))
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem polynomial_rings_exists_of_poly_lem [IsAlgClosed Ω] (j : ℕ) {z w : S.ι → Ω} (hw : S.ArtinGaloisNs2186 w)
    (hwz : S.matrix_linear_exists_lem_20^[j] w = z) (i : S.ι) {x : Ω}
    (hx : Polynomial.aeval x (minpoly (S.polynomialRingsDef_528 z) (w i)) = 0) :
    ∃ w', S.ArtinGaloisNs2186 w' ∧ S.matrix_linear_exists_lem_20^[j] w' = z ∧ w' i = x := by
  have hsep := (S.separable_nat_deg_le_lem hS hw j i).1
  rw [hwz] at hsep
  have hint := hsep.isIntegral
  have artin_galois_exists_of_submodule_matrix_lem : minpoly (S.polynomialRingsDef_528 z) x = minpoly (S.polynomialRingsDef_528 z) (w i) :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hx (minpoly.monic hint)).symm
  have key : ∀ (a : Ω) (P : MvPolynomial Unit (S.polynomialRingsDef_528 z)), aeval (fun _ => a) P =
      Polynomial.aeval a (aeval (fun _ => (Polynomial.X : Polynomial (S.polynomialRingsDef_528 z))) P) := by
    intro a P
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp
  have hidl : polyIdealPrimeDef (S.polynomialRingsDef_528 z) (fun _ : Unit => w i) = polyIdealPrimeDef (S.polynomialRingsDef_528 z) (fun _ : Unit => x) := by
    ext P
    simp only [polyIdealPrimeDef, RingHom.mem_ker]
    rw [key, key, ← minpoly.dvd_iff, ← minpoly.dvd_iff, artin_galois_exists_of_submodule_matrix_lem]
  obtain ⟨τ, hτ⟩ := ArtinGaloisNs3042.D.polynomial_rings_eq_lem_90 hidl
  let σ : Ω →ₐ[k] Ω := τ.toAlgHom.restrictScalars k
  refine ⟨fun a => σ (w a), ?_, ?_, congrFun hτ ()⟩
  · intro P hP
    have h1 : aeval w P = 0 := RingHom.mem_ker.1 (hw hP)
    show aeval (fun a => σ (w a)) P = 0
    rw [← MvPolynomial.comp_aeval, AlgHom.comp_apply, h1, map_zero]
  · rw [S.polynomial_rings_eq_lem_1346 hS σ w j, hwz]
    funext a
    exact τ.commutes ⟨z a, subset_adjoin _ _ ⟨a, rfl⟩⟩

theorem galois_finrank_ne_zero_lem [IsAlgClosed Ω] {z : S.ι → Ω} (j : ℕ) :
    ∃ G : IntermediateField (S.polynomialRingsDef_528 z) Ω, FiniteDimensional (S.polynomialRingsDef_528 z) G ∧
      IsGalois (S.polynomialRingsDef_528 z) G ∧ ((Module.finrank (S.polynomialRingsDef_528 z) G : ℕ) : S.polynomialRingsDef_528 z) ≠ 0 ∧
        ∀ w, S.ArtinGaloisNs2186 w → S.matrix_linear_exists_lem_20^[j] w = z → ∀ i, w i ∈ G := by
  induction j with
  | zero =>
    refine ⟨⊥, inferInstance, inferInstance, by simp, ?_⟩
    intro w _ hwz i
    have h_step_hyp_34710 : w = z := hwz
    exact IntermediateField.mem_bot.2
      ⟨⟨w i, by rw [h_step_hyp_34710]; exact subset_adjoin _ _ ⟨i, rfl⟩⟩, rfl⟩
  | succ j ih =>
    obtain ⟨G, hfin, h_step_hyp_49662, IsPolyCoeffNatDegLePred6, hmem⟩ := ih
    have := hfin
    have := h_step_hyp_49662
    have hT := S.abs_eq_lem_744 (j + 1) z
    set s : Set Ω := ⋃ w ∈ {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[j + 1] y = z}, Set.range w with hs
    have polynomial_rings_eq_of_mvpoly_poly_lem_1140 : s.Finite := hT.biUnion fun w _ => Set.finite_range w
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ x, x ∈ s ↔ ∃ w, (S.ArtinGaloisNs2186 w ∧ S.matrix_linear_exists_lem_20^[j + 1] w = z) ∧ ∃ i, w i = x := by
      intro x
      simp [hs]
    have hsep : ∀ x ∈ s, IsSeparable (S.polynomialRingsDef_528 z) x := by
      intro x hx
      obtain ⟨w, ⟨hw, hwz⟩, i, rfl⟩ := (polynomial_rings_eq_of_mvpoly_poly_lem_560 x).1 hx
      have := (S.separable_nat_deg_le_lem hS hw (j + 1) i).1
      rwa [hwz] at this
    set P : Polynomial (S.polynomialRingsDef_528 z) := ∏ x ∈ polynomial_rings_eq_of_mvpoly_poly_lem_1140.toFinset, minpoly (S.polynomialRingsDef_528 z) x with h_step_hyp_50862
    have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun x hx =>
      minpoly.ne_zero (hsep x (polynomial_rings_eq_of_mvpoly_poly_lem_1140.mem_toFinset.1 hx)).isIntegral
    set H := adjoin (S.polynomialRingsDef_528 z) (P.rootSet Ω) with hH
    have : Polynomial.IsSplittingField (S.polynomialRingsDef_528 z) H P :=
      adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
    have : FiniteDimensional (S.polynomialRingsDef_528 z) H := Polynomial.IsSplittingField.finiteDimensional H P
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ y ∈ P.rootSet Ω, ∃ x ∈ s, Polynomial.aeval y (minpoly (S.polynomialRingsDef_528 z) x) = 0 := by
      intro y hy
      rw [Polynomial.mem_rootSet, h_step_hyp_50862, map_prod] at hy
      obtain ⟨x, hx, h⟩ := Finset.prod_eq_zero_iff.1 hy.2
      exact ⟨x, polynomial_rings_eq_of_mvpoly_poly_lem_1140.mem_toFinset.1 hx, h⟩
    have : Algebra.IsSeparable (S.polynomialRingsDef_528 z) H :=
      (isSeparable_adjoin_iff_isSeparable (S.polynomialRingsDef_528 z) _).2 fun y hy => by
        obtain ⟨x, hx, hyx⟩ := witt_subspace_prop_of_mvpoly_poly_lem_138 y hy
        have hi := (hsep x hx).isIntegral
        have : minpoly (S.polynomialRingsDef_528 z) y = minpoly (S.polynomialRingsDef_528 z) x :=
          (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) hyx (minpoly.monic hi)).symm
        unfold IsSeparable
        rw [this]
        exact hsep x hx
    have : Normal (S.polynomialRingsDef_528 z) H := Normal.of_isSplittingField P
    have : IsGalois (S.polynomialRingsDef_528 z) H := ⟨⟩
    have h_step_hyp_61358 : ∀ p : ℕ, p.Prime → (p : S.polynomialRingsDef_528 z) = 0 → ∀ x ∈ P.rootSet Ω,
        (minpoly G x).natDegree < p := by
      intro p hp hp0 y hy
      have hpk : (p : k) = 0 := by
        apply (algebraMap k (S.polynomialRingsDef_528 z)).injective
        rw [map_natCast, hp0, map_zero]
      obtain ⟨x, hx, hyx⟩ := witt_subspace_prop_of_mvpoly_poly_lem_138 y hy
      obtain ⟨w, ⟨hw, hwz⟩, i, rfl⟩ := (polynomial_rings_eq_of_mvpoly_poly_lem_560 x).1 hx
      obtain ⟨w', hw', h_step_hyp_34710, rfl⟩ := S.polynomial_rings_exists_of_poly_lem hS (j + 1) hw hwz i hyx
      have happ : S.ArtinGaloisNs2186 (S.matrix_linear_exists_lem_20 w') := hw'.matrix_linear_exists_lem_20
      have hE : ∀ a ∈ S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 w'), a ∈ G := by
        intro a ha
        refine (adjoin_le_iff.2 ?_ : S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 w') ≤ G.restrictScalars k) ha
        rintro _ ⟨b, rfl⟩
        exact hmem _ happ (by rw [← Function.iterate_succ_apply]; exact h_step_hyp_34710) b
      have hs1 := S.separable_nat_deg_le_lem hS hw' 1 i
      have hint : IsIntegral (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 w')) (w' i) := hs1.1.isIntegral
      calc (minpoly G (w' i)).natDegree
          ≤ (minpoly (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 w')) (w' i)).natDegree := S.nat_deg_le_lem_72 hS _ G hE hint
        _ ≤ S.d ^ S.n := hs1.2
        _ < p := S.polynomial_rings_lt_of_prime_lem_4 hS p hp hpk
    refine ⟨G ⊔ H, inferInstance, inferInstance,
      ArtinGaloisNs3042.D.finrank_ne_zero_of_galois_lem G (G ⊔ H) (P.rootSet Ω) rfl IsPolyCoeffNatDegLePred6 h_step_hyp_61358, ?_⟩
    intro w hw hwz i
    apply (le_sup_right : H ≤ G ⊔ H)
    apply subset_adjoin
    rw [Polynomial.mem_rootSet]
    refine ⟨hP0, ?_⟩
    rw [h_step_hyp_50862, map_prod]
    exact Finset.prod_eq_zero (polynomial_rings_eq_of_mvpoly_poly_lem_1140.mem_toFinset.2 ((polynomial_rings_eq_of_mvpoly_poly_lem_560 _).2 ⟨w, ⟨hw, hwz⟩, i, rfl⟩))
      (minpoly.aeval _ _)


theorem galois_finrank_exists_lem_2 [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.ArtinGaloisNs2186 z) : ∃ (M : IntermediateField k Ω) (h : S.polynomialRingsDef_528 z ≤ M),
    IsGalois (S.polynomialRingsDef_528 z) (extendScalars h) ∧ (((S.polynomialRingsDef_528 z).relfinrank M : ℕ) : k) ≠ 0 ∧
      ∀ w, S.ArtinGaloisNs2186 w → S.matrix_linear_exists_lem_20^[l] w = z → S.polynomialRingsDef_528 w ≤ M := by
  obtain ⟨G, hfin, h_step_hyp_49662, IsPolyCoeffNatDegLePred6, hmem⟩ := S.galois_finrank_ne_zero_lem hS (z := z) l
  have h : S.polynomialRingsDef_528 z ≤ G.restrictScalars k := fun a ha => G.algebraMap_mem ⟨a, ha⟩
  have he : extendScalars h = G :=
    restrictScalars_injective k (extendScalars_restrictScalars h)
  refine ⟨G.restrictScalars k, h, by rw [he]; exact h_step_hyp_49662, ?_, ?_⟩
  · rw [relfinrank_eq_finrank_of_le h, he]
    intro h0
    apply IsPolyCoeffNatDegLePred6
    rw [← map_natCast (algebraMap k (S.polynomialRingsDef_528 z)), h0, map_zero]
  · intro w hw hwz
    exact adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hmem w hw hwz i)
theorem polynomial_rings_le_lem_1886 (y : S.ι → Ω) : S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y) ≤ S.polynomialRingsDef_528 y := by
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨i, rfl⟩
  have hm : aeval y (S.F i) ∈ Algebra.adjoin k (Set.range y) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨S.F i, rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin k _ hm
theorem polynomial_rings_iff_lem_118 (l : ℕ) {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) :
    S.ArtinGaloisNs2186 (S.matrix_linear_exists_lem_20^[l] y) ∧ (S.GeneralPosition (S.matrix_linear_exists_lem_20^[l] y) ↔ S.GeneralPosition y) := by
  induction l generalizing y with
  | zero => exact ⟨h, Iff.rfl⟩
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2⟩ := ih h.matrix_linear_exists_lem_20
    exact ⟨h1, h2.trans (S.polynomial_rings_iff_lem_516 h)⟩
theorem finrank_le_lem_268 (l : ℕ) {y : S.ι → Ω} (h : S.GeneralPosition y) :
    S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y) ≤ S.polynomialRingsDef_528 y ∧
      (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y)).relfinrank (S.polynomialRingsDef_528 y) = S.d ^ (l * S.n) := by
  induction l generalizing y with
  | zero => simp [IntermediateField.relfinrank_self]
  | succ l ih =>
    have hon : S.ArtinGaloisNs2186 y := le_of_eq (show polyIdealPrimeDef k y = S.I from h).symm
    have hg : S.GeneralPosition (S.matrix_linear_exists_lem_20 y) := (S.polynomial_rings_iff_lem_516 hon).mpr h
    obtain ⟨h1, h2⟩ := ih hg
    have h3 := S.polynomial_rings_le_lem_1886 hS y
    rw [Function.iterate_succ_apply]
    refine ⟨h1.trans h3, ?_⟩
    rw [← IntermediateField.relfinrank_mul_relfinrank h1 h3, h2, S.finrank_eq_lem_274 h]
    ring
theorem polynomial_rings_exists_lem_336 [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.ArtinGaloisNs2186 z) :
    ∃ y, S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[l] y = z := by
  induction l generalizing z with
  | zero => exact ⟨z, hz, rfl⟩
  | succ l ih =>
    obtain ⟨w, hw, rfl⟩ := S.combinatorics_graph_eq_lem_462 hz
    obtain ⟨y, hy, rfl⟩ := ih hw
    exact ⟨y, hy, Function.iterate_succ_apply' _ _ _⟩
theorem ncard_abs_eq_lem_10 [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.GeneralPosition z) :
    {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[l] y = z}.ncard = S.d ^ (l * S.n) := by
  obtain ⟨y, hy, rfl⟩ := S.polynomial_rings_exists_lem_336 hS l (le_of_eq (show polyIdealPrimeDef k z = S.I from hz).symm)
  have hg : S.GeneralPosition y := (S.polynomial_rings_iff_lem_118 hS l hy).2.mp hz
  have h_closed_hyp_32 : {y' | S.ArtinGaloisNs2186 y' ∧ S.matrix_linear_exists_lem_20^[l] y' = S.matrix_linear_exists_lem_20^[l] y} =
      {y' | polyIdealPrimeDef k y' = polyIdealPrimeDef k y ∧ S.matrix_linear_exists_lem_20^[l] y' = S.matrix_linear_exists_lem_20^[l] y} := by
    ext y'
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      have hz' : S.GeneralPosition (S.matrix_linear_exists_lem_20^[l] y') := by rw [h2]; exact hz
      have hg' : S.GeneralPosition y' := (S.polynomial_rings_iff_lem_118 hS l h1).2.mp hz'
      exact (show polyIdealPrimeDef k y' = S.I from hg').trans (show polyIdealPrimeDef k y = S.I from hg).symm
    · rintro ⟨h1, h2⟩
      exact ⟨le_of_eq (h1.trans (show polyIdealPrimeDef k y = S.I from hg)).symm, h2⟩
  rw [h_closed_hyp_32, S.finrank_ncard_abs_eq_lem hS hy l, (S.finrank_le_lem_268 hS l hg).2]
omit hS in
theorem val_iff_lem_48 {K : Type} [Field K] (O : ValuationSubring K) (a : K) :
    O.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ O := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have ha' : a⁻¹ ≠ 0 := inv_ne_zero ha
    simp only [ha, false_or]
    rw [← O.valuation_le_one_iff a⁻¹, not_le, O.valuation.one_lt_val_iff ha', inv_inv]
omit hS in
theorem val_iff_lem_338 {K L : Type} [Field K] [Field L] (f : K →+* L) {O₁ : ValuationSubring K}
    {O₂ : ValuationSubring L} (hO : O₂.comap f = O₁) (a : K) :
    O₂.valuation (f a) < 1 ↔ O₁.valuation a < 1 := by
  have hm : ∀ b, f b ∈ O₂ ↔ b ∈ O₁ := fun b => by rw [← hO]; rfl
  rw [val_iff_lem_48, val_iff_lem_48, ← map_inv₀, hm, map_eq_zero_iff f f.injective]
omit hS in
theorem polynomial_rings_eq_lem_7372 {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) (y : S.ι → Ω₁) (P : S.R) : aeval (f ∘ y) P = f (aeval y P) := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
omit hS in
theorem polynomial_rings_eq_lem_4746 {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) (y : S.ι → Ω₁) : polyIdealPrimeDef k (f ∘ y) = polyIdealPrimeDef k y := by
  ext P
  simp only [polyIdealPrimeDef, RingHom.mem_ker]
  rw [S.polynomial_rings_eq_lem_7372 f y P]
  exact map_eq_zero_iff f f.toRingHom.injective
omit hS in
theorem polynomial_rings_eq_lem_5402 {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) (l : ℕ) (y : S.ι → Ω₁) : S.matrix_linear_exists_lem_20^[l] (f ∘ y) = f ∘ S.matrix_linear_exists_lem_20^[l] y := by
  have h1 : ∀ y : S.ι → Ω₁, S.matrix_linear_exists_lem_20 (f ∘ y) = f ∘ S.matrix_linear_exists_lem_20 y := fun y => by
    funext i; exact S.polynomial_rings_eq_lem_7372 f y (S.F i)
  induction l generalizing y with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1, ih]
omit hS in
theorem polynomial_rings_prop_of_ideal_lem_50 {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) {O₁ : ValuationSubring Ω₁} {O₂ : ValuationSubring Ω₂}
    (hO : O₂.comap f.toRingHom = O₁) {y : S.ι → Ω₁} {D : Ideal S.R} (h : IsMvpolyPolyPropPred34 O₁ y D) :
    IsMvpolyPolyPropPred34 O₂ (f ∘ y) D := by
  have hm : ∀ b, f b ∈ O₂ ↔ b ∈ O₁ := fun b => by rw [← hO]; rfl
  refine ⟨fun c => ?_, fun i => (hm _).2 (h.2.1 i), fun P => ?_⟩
  · rw [← f.commutes]; exact (hm _).2 (h.1 c)
  · rw [h.2.2 P, S.polynomial_rings_eq_lem_7372 f y P]
    exact (val_iff_lem_338 f.toRingHom hO _).symm
omit hS in
theorem abs_eq_lem_390 (l : ℕ) {y : S.ι → Ω} (hy : S.GeneralPosition y) : S.GeneralPosition (S.matrix_linear_exists_lem_20^[l] y) := by
  induction l generalizing y with
  | zero => exact hy
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    exact ih ((S.polynomial_rings_iff_lem_516 hy.ge).2 hy)
theorem ncard_eq_lem_24 {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [IsAlgClosed Ω₁] [Field Ω₂]
    [Algebra k Ω₂] [IsAlgClosed Ω₂] (f : Ω₁ →ₐ[k] Ω₂) {O₁ : ValuationSubring Ω₁}
    {O₂ : ValuationSubring Ω₂} (hO : O₂.comap f.toRingHom = O₁) (l : ℕ) {y : S.ι → Ω₁}
    (hy : S.GeneralPosition y) : (S.sum_ne_zero_of_abs_lem O₂ l (f ∘ y)).ncard = (S.sum_ne_zero_of_abs_lem O₁ l y).ncard := by
  have hinj : Function.Injective fun y' : S.ι → Ω₁ => (f ∘ y' : S.ι → Ω₂) :=
    fun a b hab => funext fun i => f.toRingHom.injective (congrFun hab i)
  have hz : S.GeneralPosition (S.matrix_linear_exists_lem_20^[l] y) := S.abs_eq_lem_390 l hy
  have hz' : S.GeneralPosition (f ∘ S.matrix_linear_exists_lem_20^[l] y) := (S.polynomial_rings_eq_lem_4746 f _).trans hz
  have c₁ := S.ncard_abs_eq_lem_10 hS l hz
  have c₂ := S.ncard_abs_eq_lem_10 hS l hz'
  have hsub : (fun y' : S.ι → Ω₁ => (f ∘ y' : S.ι → Ω₂)) ''
      {y' | S.ArtinGaloisNs2186 y' ∧ S.matrix_linear_exists_lem_20^[l] y' = S.matrix_linear_exists_lem_20^[l] y} ⊆
        {y' | S.ArtinGaloisNs2186 y' ∧ S.matrix_linear_exists_lem_20^[l] y' = f ∘ S.matrix_linear_exists_lem_20^[l] y} := by
    rintro _ ⟨y', ⟨h1, h2⟩, rfl⟩
    exact ⟨by unfold ArtinGaloisNs2186; rw [S.polynomial_rings_eq_lem_4746]; exact h1, by rw [S.polynomial_rings_eq_lem_5402, h2]⟩
  have h_eq_hyp_6878 := S.abs_eq_lem_744 l (f ∘ S.matrix_linear_exists_lem_20^[l] y)
  have heq := Set.eq_of_subset_of_ncard_le hsub
    (by rw [Set.ncard_image_of_injective _ hinj, c₁, c₂]) h_eq_hyp_6878
  have h_step_hyp_47996 : S.sum_ne_zero_of_abs_lem O₂ l (f ∘ y) =
      (fun y' : S.ι → Ω₁ => (f ∘ y' : S.ι → Ω₂)) '' S.sum_ne_zero_of_abs_lem O₁ l y := by
    ext w
    constructor
    · rintro ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩
      have : w ∈ {y' | S.ArtinGaloisNs2186 y' ∧ S.matrix_linear_exists_lem_20^[l] y' = f ∘ S.matrix_linear_exists_lem_20^[l] y} :=
        ⟨abelianHeightsDef_260, by rw [complexAnalyticDef_38, S.polynomial_rings_eq_lem_5402]⟩
      rw [← heq] at this
      obtain ⟨y', ⟨h1, h2⟩, rfl⟩ := this
      refine ⟨y', ⟨h1, h2, fun i => ?_⟩, rfl⟩
      have := complexAnalyticDef_128 i
      simp only [Function.comp_apply] at this
      rw [← map_sub] at this
      exact (val_iff_lem_338 f.toRingHom hO _).1 this
    · rintro ⟨y', ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨by unfold ArtinGaloisNs2186; rw [S.polynomial_rings_eq_lem_4746]; exact h1,
        by rw [S.polynomial_rings_eq_lem_5402, S.polynomial_rings_eq_lem_5402, h2], fun i => ?_⟩
      simp only [Function.comp_apply]
      rw [← map_sub]
      exact (val_iff_lem_338 f.toRingHom hO _).2 (h3 i)
  rw [h_step_hyp_47996, Set.ncard_image_of_injective _ hinj]
omit hS in
theorem polynomial_rings_mem_lem_268 {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] (T : Subalgebra k Ω₁)
    (w : S.ι → Ω₁) (hw : ∀ i, w i ∈ T) (P : S.R) : aeval w P ∈ T := by
  induction P using MvPolynomial.induction_on
  next c => simp
  next p q hp hq => simpa using T.add_mem hp hq
  next p i hp => simpa using T.mul_mem hp (hw i)
omit hS in
theorem polynomial_rings_mem_lem_86 {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] (T : Subalgebra k Ω₁) (l : ℕ)
    (w : S.ι → Ω₁) (hw : ∀ i, w i ∈ T) (i : S.ι) : S.matrix_linear_exists_lem_20^[l] w i ∈ T := by
  induction l generalizing w with
  | zero => exact hw i
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ fun j => S.polynomial_rings_mem_lem_268 T w hw (S.F j)
omit hS in
theorem polynomial_rings_mem_lem_410 {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] (O : ValuationSubring Ω₁)
    (hO : Over k O) (l : ℕ) {w : S.ι → Ω₁} (hw : S.ArtinGaloisNs2186 w) (h : ∀ i, S.matrix_linear_exists_lem_20^[l] w i ∈ O) (i : S.ι) :
    w i ∈ O := by
  let T : Subalgebra k Ω₁ := { O.toSubring with algebraMap_mem' := hO }
  induction l generalizing w i with
  | zero => exact h i
  | succ l ih =>
    have h1 : ∀ j, S.matrix_linear_exists_lem_20 w j ∈ O := fun j =>
      ih (w := S.matrix_linear_exists_lem_20 w) (i := j) hw.matrix_linear_exists_lem_20 (by simpa [Function.iterate_succ_apply] using h)
    refine (ArtinGaloisNs3042.D.artin_galois_mem_lem_652 _ _).1 (S.polynomial_rings_eq_lem_5718 hw i) O fun a ha => ?_
    have hle : Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20 w)) ≤ T :=
      Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact h1 j)
    exact hle ha
theorem ncard_le_of_ideal_lem {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] [IsAlgClosed Ω₁] (l : ℕ)
    {y : S.ι → Ω₁} (hy : S.GeneralPosition y) {D : Ideal S.R} {O O' : ValuationSubring Ω₁} (hO : IsMvpolyPolyPropPred34 O y D)
    (h_eq_hyp_4800 : IsMvpolyPolyPropPred34 O' y D) : (S.sum_ne_zero_of_abs_lem O' l y).ncard ≤ (S.sum_ne_zero_of_abs_lem O l y).ncard := by
  classical
  let PolynomialRingsNs2058 : Subalgebra k Ω₁ := (aeval y : S.R →ₐ[k] Ω₁).range
  let R : Subring Ω₁ := PolynomialRingsNs2058.toSubring
  have hyR : ∀ i, y i ∈ PolynomialRingsNs2058 := fun i => ⟨X i, by simp⟩
  have : IsIntegrallyClosed R := by
    have := S.normal
    have e : (S.R ⧸ S.I) ≃+* (aeval y : S.R →ₐ[k] Ω₁).toRingHom.range :=
      (Ideal.quotEquivOfEq (show S.I = RingHom.ker (aeval y : S.R →ₐ[k] Ω₁) from hy.symm)).trans
        (RingHom.quotientKerEquivRange _)
    have := IsIntegrallyClosed.of_equiv e
    exact this
  have h_step_hyp_18912 : ∀ (V : ValuationSubring Ω₁), IsMvpolyPolyPropPred34 V y D → ∀ b ∈ PolynomialRingsNs2058, b ∈ V := by
    intro V hV b hb
    obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hb
    exact S.polynomial_rings_mem_lem_268 ({ V.toSubring with algebraMap_mem' := hV.1 } : Subalgebra k Ω₁)
      y hV.2.1 P
  let A := integralClosure R Ω₁
  have h_step_hyp_1986 : ∀ (V : ValuationSubring Ω₁), IsMvpolyPolyPropPred34 V y D → ∀ a : A, (a : Ω₁) ∈ V := by
    intro V hV a
    exact (ArtinGaloisNs3042.D.artin_galois_mem_lem_652 PolynomialRingsNs2058 a).1 a.2 V (h_step_hyp_18912 V hV)
  obtain ⟨K, _, _, ρ, -, -, h_lt_hyp_894, h_supp_subset_hyp_14⟩ := ArtinGaloisNs3042.D.combinatoricsGraphDef_30 O hO.1
  have := h_supp_subset_hyp_14 ‹_›
  obtain ⟨K', _, _, ρ', -, -, h_lt_hyp_1078, -⟩ := ArtinGaloisNs3042.D.combinatoricsGraphDef_30 O' h_eq_hyp_4800.1
  let ι : A →+* O :=
    { toFun := fun a => ⟨a, h_step_hyp_1986 O hO a⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ι' : A →+* O' :=
    { toFun := fun a => ⟨a, h_step_hyp_1986 O' h_eq_hyp_4800 a⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ξ : A →+* K := ρ.comp ι
  let val_fld_48 : A →+* K' := ρ'.comp ι'
  have hξ : ∀ a b : A, ξ a = ξ b ↔ O.valuation ((a : Ω₁) - b) < 1 := by
    intro a b
    rw [← sub_eq_zero, ← map_sub]
    exact h_lt_hyp_894 (ι (a - b))
  have h_step_hyp_30254 : ∀ a b : A, val_fld_48 a = val_fld_48 b ↔ O'.valuation ((a : Ω₁) - b) < 1 := by
    intro a b
    rw [← sub_eq_zero, ← map_sub]
    exact h_lt_hyp_1078 (ι' (a - b))
  have det_exists_lem_30 : ∀ r : R, ξ (algebraMap R A r) = 0 ↔ val_fld_48 (algebraMap R A r) = 0 := by
    intro r
    obtain ⟨P, hP⟩ := (AlgHom.mem_range _).1 r.2
    have e1 := h_lt_hyp_894 (ι (algebraMap R A r))
    have e2 := h_lt_hyp_1078 (ι' (algebraMap R A r))
    have c1 := (hO.2.2 P).symm
    have c2 := (h_eq_hyp_4800.2.2 P)
    rw [hP] at c1 c2
    exact e1.trans (c1.trans (c2.trans e2.symm))
  let Q' : Ideal A := RingHom.ker val_fld_48
  have hQ' : Q'.IsPrime := RingHom.ker_isPrime val_fld_48
  let p : Ideal R := Q'.comap (algebraMap R A)
  let h_step_hyp_14176 : R →+* K := ξ.comp (algebraMap R A)
  have hp : ∀ r, r ∈ p ↔ h_step_hyp_14176 r = 0 := fun r => by
    show val_fld_48 (algebraMap R A r) = 0 ↔ _
    exact (det_exists_lem_30 r).symm
  let core_arithmetic_exists_lem_50 : (R ⧸ p) →+* K := Ideal.Quotient.lift p h_step_hyp_14176 fun r hr => (hp r).1 hr
  let : Algebra (R ⧸ p) K := core_arithmetic_exists_lem_50.toAlgebra
  have : FaithfulSMul (R ⧸ p) K := by
    rw [faithfulSMul_iff_algebraMap_injective]
    refine (injective_iff_map_eq_zero core_arithmetic_exists_lem_50).2 fun c hc => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hp r).2 hc)
  have : FaithfulSMul (R ⧸ p) (A ⧸ Q') :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Ideal.algebraMap_quotient_injective
  have : Algebra.IsIntegral (R ⧸ p) (A ⧸ Q') := Algebra.IsIntegral.quotient
  have : p.IsPrime := Ideal.IsPrime.comap _
  have : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
  have : IsDomain (A ⧸ Q') := Ideal.Quotient.isDomain Q'
  have : Module.IsTorsionFree (R ⧸ p) (A ⧸ Q') := FaithfulSMul.to_isTorsionFree (R ⧸ p) (A ⧸ Q')
  have : Module.IsTorsionFree (R ⧸ p) K := FaithfulSMul.to_isTorsionFree (R ⧸ p) K
  have : Algebra.IsAlgebraic (R ⧸ p) (A ⧸ Q') := Algebra.IsIntegral.isAlgebraic
  let θ := IsAlgClosed.lift (M := K) (R := R ⧸ p) (S := A ⧸ Q')
  let h_step_hyp_36140 : A →+* K := θ.toRingHom.comp (Ideal.Quotient.mk Q')
  have h'' : ∀ r : R, ξ (algebraMap R A r) = h_step_hyp_36140 (algebraMap R A r) := by
    intro r
    have := θ.commutes (Ideal.Quotient.mk p r)
    exact this.symm
  have heq : ∀ a b : A, val_fld_48 a = val_fld_48 b → h_step_hyp_36140 a = h_step_hyp_36140 b := by
    intro a b hab
    show θ (Ideal.Quotient.mk Q' a) = θ (Ideal.Quotient.mk Q' b)
    congr 1
    refine Ideal.Quotient.eq.2 ?_
    show val_fld_48 (a - b) = 0
    rw [map_sub, hab, sub_self]
  obtain ⟨τ, hτ⟩ := ArtinGaloisNs3042.D.artin_galois_eq_lem_3078 R ξ h_step_hyp_36140 h''
  let h_step_hyp_42846 : Ω₁ →ₐ[k] Ω₁ := { τ.toRingHom with
    commutes' := fun c => τ.commutes (⟨algebraMap k Ω₁ c, PolynomialRingsNs2058.algebraMap_mem c⟩ : R) }
  have h_mem_hyp_616 : ∀ x ∈ PolynomialRingsNs2058, τ x = x := fun x hx => τ.commutes (⟨x, hx⟩ : R)
  have hyA : ∀ i, y i ∈ A := fun i => A.algebraMap_mem (⟨y i, hyR i⟩ : R)
  have hint : ∀ y' : S.ι → Ω₁, S.ArtinGaloisNs2186 y' → S.matrix_linear_exists_lem_20^[l] y' = S.matrix_linear_exists_lem_20^[l] y → ∀ i, y' i ∈ A := by
    intro y' hy' h i
    refine (ArtinGaloisNs3042.D.artin_galois_mem_lem_652 PolynomialRingsNs2058 (y' i)).2 fun V hV => ?_
    refine S.polynomial_rings_mem_lem_410 V (fun c => hV _ (PolynomialRingsNs2058.algebraMap_mem c)) l hy' (fun j => ?_) i
    rw [h]
    exact hV _ (S.polynomial_rings_mem_lem_86 PolynomialRingsNs2058 l y hyR j)
  have hfin : (S.sum_ne_zero_of_abs_lem O l y).Finite :=
    (S.abs_eq_lem_744 l (S.matrix_linear_exists_lem_20^[l] y)).subset fun y' hy' => by exact ⟨hy'.1, hy'.2.1⟩
  refine Set.ncard_le_ncard_of_injOn (fun y' => h_step_hyp_42846 ∘ y') ?_ ?_ hfin
  · intro y' hy'
    obtain ⟨h_mem_hyp_1824, hap, core_arithmetic_eq_lem_15176⟩ := hy'
    have hA := hint y' h_mem_hyp_1824 hap
    refine ⟨?_, ?_, ?_⟩
    · show S.I ≤ polyIdealPrimeDef k (h_step_hyp_42846 ∘ y')
      rw [S.polynomial_rings_eq_lem_4746 h_step_hyp_42846 y']
      exact h_mem_hyp_1824
    · show S.matrix_linear_exists_lem_20^[l] (h_step_hyp_42846 ∘ y') = S.matrix_linear_exists_lem_20^[l] y
      rw [S.polynomial_rings_eq_lem_5402 h_step_hyp_42846 l y', hap]
      funext i
      exact h_mem_hyp_616 _ (S.polynomial_rings_mem_lem_86 PolynomialRingsNs2058 l y hyR i)
    · intro i
      let a : A := ⟨y' i, hA i⟩
      let mvpolyPolyDef_1426 : A := ⟨y i, hyA i⟩
      let mvpoly_poly_card_le_lem_30 : A := ⟨τ (y' i), (hA i).map τ.toAlgHom⟩
      have e1 : val_fld_48 a = val_fld_48 mvpolyPolyDef_1426 := (h_step_hyp_30254 a mvpolyPolyDef_1426).2 (core_arithmetic_eq_lem_15176 i)
      have e2 : h_step_hyp_36140 a = h_step_hyp_36140 mvpolyPolyDef_1426 := heq a mvpolyPolyDef_1426 e1
      have matrix_linear_eq_lem_9940 : h_step_hyp_36140 a = ξ mvpoly_poly_card_le_lem_30 := hτ a mvpoly_poly_card_le_lem_30 rfl
      have matrix_linear_eq_lem_662 : h_step_hyp_36140 mvpolyPolyDef_1426 = ξ mvpolyPolyDef_1426 := hτ mvpolyPolyDef_1426 mvpolyPolyDef_1426 (h_mem_hyp_616 _ (hyR i)).symm
      exact (hξ mvpoly_poly_card_le_lem_30 mvpolyPolyDef_1426).1 (matrix_linear_eq_lem_9940.symm.trans (e2.trans matrix_linear_eq_lem_662))
  · intro a _ b _ hab
    funext i
    exact τ.injective (congrFun hab i)
omit hS in
theorem PolynomialRingsStruct284 (Ω₁ Ω₂ : Type) [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂] :
    ∃ (h_step_hyp_16796 : Type) (_ : Field h_step_hyp_16796) (_ : Algebra k h_step_hyp_16796) (_ : IsAlgClosed h_step_hyp_16796) (_ : Ω₁ →ₐ[k] h_step_hyp_16796),
      Nonempty (Ω₂ →ₐ[k] h_step_hyp_16796) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (TensorProduct k Ω₁ Ω₂)
  let _ : Field (TensorProduct k Ω₁ Ω₂ ⧸ M) := Ideal.Quotient.field M
  let q : TensorProduct k Ω₁ Ω₂ →ₐ[k] TensorProduct k Ω₁ Ω₂ ⧸ M := Ideal.Quotient.mkₐ k M
  let j := (IsScalarTower.toAlgHom k (TensorProduct k Ω₁ Ω₂ ⧸ M)
    (AlgebraicClosure (TensorProduct k Ω₁ Ω₂ ⧸ M))).comp q
  exact ⟨AlgebraicClosure (TensorProduct k Ω₁ Ω₂ ⧸ M), inferInstance, inferInstance, inferInstance,
    j.comp Algebra.TensorProduct.includeLeft, ⟨j.comp Algebra.TensorProduct.includeRight⟩⟩
omit hS in
theorem polynomial_rings_eq_lem_1830 {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] (f : Ω₁ →+* Ω₂)
    (O : ValuationSubring Ω₁) : ∃ O₂ : ValuationSubring Ω₂, O₂.comap f = O := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing (f.comp O.subtype)
  refine ⟨A, le_antisymm ?_ fun a ha => hA ⟨a, ha⟩⟩
  intro a ha
  rw [ValuationSubring.mem_comap] at ha
  by_contra hna
  have ha0 : a ≠ 0 := fun e => hna (e ▸ O.zero_mem)
  have hinv : a⁻¹ ∈ O := (O.mem_or_inv_mem a).resolve_left hna
  have hu : IsUnit ((f.comp O.subtype).codRestrict A.toSubring hA ⟨a⁻¹, hinv⟩) := by
    refine IsUnit.of_mul_eq_one (b := ⟨f a, ha⟩) ?_
    apply Subtype.ext
    simp [ha0]
  obtain ⟨b, hb⟩ := (hloc.map_nonunit _ hu).exists_right_inv
  have hb' : a⁻¹ * (b : Ω₁) = 1 := congrArg Subtype.val hb
  rw [inv_mul_eq_one₀ ha0] at hb'
  exact hna (hb' ▸ b.2)
omit hS in
theorem IdealPrimeStruct64 {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) :
    ∃ (Ω₁ : Type) (_ : Field Ω₁) (_ : Algebra k Ω₁) (_ : IsAlgClosed Ω₁) (y : S.ι → Ω₁)
      (O : ValuationSubring Ω₁), S.GeneralPosition y ∧ IsMvpolyPolyPropPred34 O y D := by
  obtain ⟨K, _, _, hK, z, hz⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem (k := k) S.prime
  obtain ⟨O, hO⟩ := ArtinGaloisNs3042.D.matrix_linear_eq_lem_3254 z h (hz ▸ h')
  exact ⟨K, _, _, hK, z, O, hz, hO⟩
theorem ncard_eq_of_ideal_lem (l : ℕ) {D : Ideal S.R} {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁]
    [IsAlgClosed Ω₁] [Field Ω₂] [Algebra k Ω₂] [IsAlgClosed Ω₂] {y₁ : S.ι → Ω₁} {y₂ : S.ι → Ω₂}
    {O₁ : ValuationSubring Ω₁} {O₂ : ValuationSubring Ω₂} (h₁ : S.GeneralPosition y₁) (h₂ : S.GeneralPosition y₂)
    (c₁ : IsMvpolyPolyPropPred34 O₁ y₁ D) (c₂ : IsMvpolyPolyPropPred34 O₂ y₂ D) :
    (S.sum_ne_zero_of_abs_lem O₁ l y₁).ncard = (S.sum_ne_zero_of_abs_lem O₂ l y₂).ncard := by
  obtain ⟨h_step_hyp_16796, _, _, _, f₁, ⟨f₂⟩⟩ := PolynomialRingsStruct284 (k := k) Ω₁ Ω₂
  obtain ⟨P₁, hP₁⟩ := polynomial_rings_eq_lem_1830 f₁.toRingHom O₁
  obtain ⟨P₂, hP₂⟩ := polynomial_rings_eq_lem_1830 f₂.toRingHom O₂
  have g₁ : S.GeneralPosition (f₁ ∘ y₁) := (S.polynomial_rings_eq_lem_4746 f₁ y₁).trans h₁
  have g₂ : S.GeneralPosition (f₂ ∘ y₂) := (S.polynomial_rings_eq_lem_4746 f₂ y₂).trans h₂
  obtain ⟨τ, hτ⟩ := ArtinGaloisNs3042.D.polynomial_rings_eq_lem_90 (g₁.trans g₂.symm)
  have e₁ := S.ncard_eq_lem_24 hS f₁ hP₁ l h₁
  have e₂ := S.ncard_eq_lem_24 hS f₂ hP₂ l h₂
  have hc : (P₁.comap τ.symm.toAlgHom.toRingHom).comap τ.toAlgHom.toRingHom = P₁ := by
    ext a; simp [ValuationSubring.mem_comap]
  have e₃ := S.ncard_eq_lem_24 hS τ.toAlgHom hc l g₁
  have d₁ := S.polynomial_rings_prop_of_ideal_lem_50 τ.toAlgHom hc (S.polynomial_rings_prop_of_ideal_lem_50 f₁ hP₁ c₁)
  have d₂ := S.polynomial_rings_prop_of_ideal_lem_50 f₂ hP₂ c₂
  have hτ' : (τ.toAlgHom : h_step_hyp_16796 → h_step_hyp_16796) ∘ (f₁ ∘ y₁) = f₂ ∘ y₂ := hτ
  rw [hτ'] at e₃ d₁
  rw [← e₁, ← e₂, ← e₃]
  exact le_antisymm (S.ncard_le_of_ideal_lem hS l g₂ d₂ d₁) (S.ncard_le_of_ideal_lem hS l g₂ d₁ d₂)
theorem polynomial_rings_exists_of_ideal_prime_lem_4 (l : ℕ) {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) :
    ∃ e, 0 < e ∧ e ≤ S.d ^ (l * S.n) ∧ S.Loc l D e ∧ ∀ e', S.Loc l D e' → e' = e := by
  obtain ⟨Ω₀, _, _, _, y₀, h_step_hyp_54108, hg₀, hc₀⟩ := S.IdealPrimeStruct64 h h'
  have hfin : (S.sum_ne_zero_of_abs_lem h_step_hyp_54108 l y₀).Finite :=
    (S.abs_eq_lem_744 l (S.matrix_linear_exists_lem_20^[l] y₀)).subset fun y' hy' => by exact ⟨hy'.1, hy'.2.1⟩
  have hmem : y₀ ∈ S.sum_ne_zero_of_abs_lem h_step_hyp_54108 l y₀ := ⟨hg₀.ge, rfl, fun i => by simp⟩
  refine ⟨(S.sum_ne_zero_of_abs_lem h_step_hyp_54108 l y₀).ncard, (Set.ncard_pos hfin).2 ⟨_, hmem⟩, ?_, ?_, ?_⟩
  · exact (Set.ncard_le_ncard (fun y' hy' => by exact ⟨hy'.1, hy'.2.1⟩) (S.abs_eq_lem_744 l _)).trans
      (S.ncard_abs_le_lem_64 l _)
  · intro Ω _ _ _ y O hy hO
    exact S.ncard_eq_of_ideal_lem hS l hy hg₀ hO hc₀
  · intro e' matrix_linear_eq_zero_lem_1192
    exact (matrix_linear_eq_zero_lem_1192 Ω₀ y₀ h_step_hyp_54108 hg₀ hc₀).symm
omit hS in
theorem poly_coeff_prod_mem_lem_4 {T : Type} (B : Subring Ω) (s : Finset T) (f : T → Ω) (h : ∀ y ∈ s, f y ∈ B) (n : ℕ) :
    (∏ y ∈ s, (Polynomial.X - Polynomial.C (f y))).coeff n ∈ B := by
  have : ∏ y ∈ s, (Polynomial.X - Polynomial.C (f y)) ∈ Polynomial.lifts B.subtype := prod_mem fun y hy =>
    (Polynomial.mem_lifts _).2 ⟨Polynomial.X - Polynomial.C ⟨f y, h y hy⟩, by simp⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 this
  rw [← hq, Polynomial.coeff_map]; exact (q.coeff n).2

theorem poly_nat_deg_prod_mem_lem_2 [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.GeneralPosition z) (θ : S.R) : ∃ χ : Polynomial S.R, χ.Monic ∧
    χ.natDegree = S.d ^ (l * S.n) ∧ χ.map (aeval z : S.R →ₐ[k] Ω).toRingHom =
      ∏ y ∈ (S.abs_eq_lem_744 l z).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ y ∈ (S.abs_eq_lem_744 l z).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) := ⟨_, rfl⟩
  have hT : ∀ {y}, y ∈ (S.abs_eq_lem_744 l z).toFinset ↔ S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[l] y = z := (S.abs_eq_lem_744 l z).mem_toFinset
  have hst : ∀ (τ : Ω ≃ₐ[S.polynomialRingsDef_528 z] Ω), ∀ y ∈ (S.abs_eq_lem_744 l z).toFinset, τ ∘ y ∈ (S.abs_eq_lem_744 l z).toFinset :=
    fun τ y hy => hT.2 ⟨(hT.1 hy).1.trans (PolynomialRingsNs1896.ideal_mem_lem_218 (τ.restrictScalars k).toAlgHom y).ge,
      (PolynomialRingsNs1896.artin_galois_eq_lem_1950 S (τ.restrictScalars k).toAlgHom y l).trans (by
        rw [(hT.1 hy).2]; exact funext fun i => τ.commutes (PolynomialRingsNs1896.ideal_prime_eq_zero_lem k z i))⟩
  have hfix : ∀ (τ : Ω ≃ₐ[S.polynomialRingsDef_528 z] Ω) n, τ (p.coeff n) = p.coeff n := fun τ n => by
    have : p.map (τ : Ω →+* Ω) = p := by
      rw [hp, Polynomial.map_prod]
      refine Finset.prod_bij (fun y _ => τ ∘ y) (hst τ) (fun a _ b _ h => τ.injective.comp_left h)
        (fun b hb => ⟨τ.symm ∘ b, hst τ.symm b hb, funext fun i => τ.apply_symm_apply _⟩) fun a _ => ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact congrArg (fun c => Polynomial.X - Polynomial.C c) (PolynomialRingsNs1896.schemes_curves_eq_of_mvpoly_poly_lem (τ.restrictScalars k).toAlgHom a θ).symm
    exact (Polynomial.coeff_map (τ : Ω →+* Ω) n).symm.trans (congrArg (·.coeff n) this)
  have hF : ∀ n, p.coeff n ∈ S.polynomialRingsDef_528 z := fun n => by
    have hs : p.coeff n ∈ separableClosure (S.polynomialRingsDef_528 z) Ω := by
      rw [hp]
      refine poly_coeff_prod_mem_lem_4 (separableClosure (S.polynomialRingsDef_528 z) Ω).toSubring _ _ (fun y hy => ?_) n
      have : aeval y θ ∈ Algebra.adjoin k (Set.range y) := by
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨θ, rfl⟩
      refine Algebra.adjoin_le (S := ((separableClosure (S.polynomialRingsDef_528 z) Ω).restrictScalars k).toSubalgebra) ?_ this
      rintro _ ⟨i, rfl⟩
      have := (S.separable_nat_deg_le_lem hS (hT.1 hy).1 l i).1
      rwa [(hT.1 hy).2] at this
    have h1 := D.finrank_ncard_abs_eq_lem (k := S.polynomialRingsDef_528 z) (fun _ : Unit => p.coeff n) fun _ => hs
    replace h1 := h1.symm.trans (Set.ncard_eq_one.2 ⟨fun _ => p.coeff n, Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, rfl⟩, by
      rintro _ ⟨τ, rfl⟩; exact funext fun _ => hfix τ n⟩⟩)
    have h2 : p.coeff n ∈ adjoin (S.polynomialRingsDef_528 z) (Set.range fun _ : Unit => p.coeff n) := subset_adjoin _ _ ⟨(), rfl⟩
    rw [finrank_eq_one_iff.1 h1] at h2
    obtain ⟨c, hc⟩ := mem_bot.1 h2
    exact hc ▸ c.2
  have hl : p ∈ Polynomial.lifts (aeval z : S.R →ₐ[k] Ω).toRingHom := (Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨P, hP⟩ := PolynomialRingsNs1896.mvpoly_poly_eq_lem_706 (y := PolynomialRingsNs1896.ideal_prime_eq_zero_lem k z) (a := ⟨p.coeff n, hF n⟩)
      (by rw [PolynomialRingsNs1896.combinatorics_graph_eq_lem_760, hz]; exact S.normal) (PolynomialRingsNs1896.convex_measure_eq_lem_72 z) ((D.artin_galois_mem_lem_652 _ _).2 fun O' h_eq_hyp_4800 => by
        obtain ⟨O, rfl, -⟩ := sum_eq_lem_2034 O' (Empty.elim : Empty → Ω) algebraicIndependent_empty_type
        have o : Over k O := fun c => h_eq_hyp_4800 _ (Subalgebra.algebraMap_mem _ c)
        change p.coeff n ∈ O.toSubring
        rw [hp]
        exact poly_coeff_prod_mem_lem_4 _ _ _ (fun y hy => PolynomialRingsNs1896.artin_galois_mem_of_mvpoly_poly_lem_90 o (S.polynomial_rings_mem_lem_258 l (hT.1 hy).1 O o (by
          rw [(hT.1 hy).2]; exact fun i => h_eq_hyp_4800 _ (Algebra.subset_adjoin ⟨i, rfl⟩))) θ) n)
    exact ⟨P, (PolynomialRingsNs1896.schemes_curves_eq_of_mvpoly_poly_lem (adjoin k (Set.range z)).val (PolynomialRingsNs1896.ideal_prime_eq_zero_lem k z) P).trans (congrArg Subtype.val hP)⟩
  obtain ⟨χ, h1, h2, h3⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl
    (hp ▸ Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _)
  refine ⟨χ, h3, ?_, h1.trans hp⟩
  rw [h2, hp, Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _, ← S.ncard_abs_eq_lem_10 hS l hz,
    Set.ncard_eq_toFinset_card _ (S.abs_eq_lem_744 l z)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

theorem poly_nat_deg_prod_mem_lem_4 (l : ℕ) (θ : S.R) : ∃ χ : Polynomial S.R, χ.Monic ∧ χ.natDegree = S.d ^ (l * S.n) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (z : S.ι → Ω) (e : (S.ι → Ω) → ℕ), S.ArtinGaloisNs2186 z →
      (∀ y, S.ArtinGaloisNs2186 y → S.matrix_linear_exists_lem_20^[l] y = z → S.Loc l (polyIdealPrimeDef k y) (e y)) → χ.map (aeval z : S.R →ₐ[k] Ω).toRingHom =
        ∏ y ∈ (S.abs_eq_lem_744 l z).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) ^ e y := by
  classical
  obtain ⟨L, _, _, _, z₀, hz₀⟩ := D.core_arithmetic_nonempty_lem S.prime
  obtain ⟨χ, h1, h2, h3⟩ := S.poly_nat_deg_prod_mem_lem_2 hS l hz₀ θ
  refine ⟨χ, h1, h2, fun Ω _ _ _ z e hz he => ?_⟩
  have hT : ∀ {y}, y ∈ (S.abs_eq_lem_744 l z₀).toFinset ↔ S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[l] y = z₀ := (S.abs_eq_lem_744 l z₀).mem_toFinset
  have hT' : ∀ {y}, y ∈ (S.abs_eq_lem_744 l z).toFinset ↔ S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[l] y = z := (S.abs_eq_lem_744 l z).mem_toFinset
  let f := (aeval z₀ : S.R →ₐ[k] L).toRingHom
  let ξ : f.range →+* Ω := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective
    ⟨(aeval z : S.R →ₐ[k] Ω).toRingHom, fun P hP => hz (hz₀.le (congrArg Subtype.val hP))⟩
  have hξ : ∀ P, ξ (f.rangeRestrict P) = aeval z P := fun P => RingHom.liftOfRightInverse_comp_apply _ _ _ _ P
  obtain ⟨O, hle, ρ, r1, r2⟩ := val_iff_lem_320 f.range ξ
  have o : Over k O := fun c => hle ⟨C c, aeval_C _ c⟩
  have hρ : ∀ c, ρ ⟨_, o c⟩ = algebraMap k Ω c := fun c => by
    have := (r1 (f.rangeRestrict (C c))).trans (hξ _)
    rw [aeval_C] at this
    rw [← this]; congr 1; exact Subtype.ext (aeval_C _ c).symm
  have h_mem_hyp_1956 : ∀ i, z₀ i ∈ O := fun i => hle ⟨X i, aeval_X _ i⟩
  let r : L → Ω := fun a => if h : a ∈ O then ρ ⟨a, h⟩ else 0
  have hr : ∀ {a} (h : a ∈ O), r a = ρ ⟨a, h⟩ := fun h => dif_pos h
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ {y : S.ι → L}, (∀ i, y i ∈ O) → ∀ P : S.R, aeval (r ∘ y) P = r (aeval y P) := fun {y} hy P => by
    rw [hr (PolynomialRingsNs1896.artin_galois_mem_of_mvpoly_poly_lem_90 o hy P), polynomial_rings_eq_of_mvpoly_poly_lem_338 O o ρ hρ y hy P _ _ rfl]
    congr 2; exact funext fun i => hr (hy i)
  have h_eq_hyp_7932 : r ∘ z₀ = z := funext fun i => by
    have := (r1 (f.rangeRestrict (X i))).trans (hξ _)
    rw [aeval_X] at this
    rw [← this, Function.comp, hr (h_mem_hyp_1956 i)]; congr 1; exact Subtype.ext (aeval_X _ i).symm
  have hO : ∀ {y}, y ∈ (S.abs_eq_lem_744 l z₀).toFinset → ∀ i, y i ∈ O := fun hy =>
    S.polynomial_rings_mem_lem_258 l (hT.1 hy).1 O o ((hT.1 hy).2.symm ▸ h_mem_hyp_1956)
  have hc : ∀ {y : S.ι → L}, (∀ i, y i ∈ O) → IsMvpolyPolyPropPred34 O y (polyIdealPrimeDef k (r ∘ y)) := fun hy => ⟨o, hy, fun P => by
    change aeval _ P = 0 ↔ _
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12 hy, hr (PolynomialRingsNs1896.artin_galois_mem_of_mvpoly_poly_lem_90 o hy P), r2]⟩
  obtain ⟨G, hG⟩ := PolynomialRingsNs1896.ArtinGaloisStruct152 S l
  have hm : ∀ y ∈ (S.abs_eq_lem_744 l z₀).toFinset, r ∘ y ∈ (S.abs_eq_lem_744 l z).toFinset := fun y hy => hT'.2
    ⟨fun P hP => ((hc (hO hy)).2.2 P).2 (by rw [show aeval y P = 0 from (hT.1 hy).1 hP, map_zero]; exact zero_lt_one), by
      rw [← hG, ← h_eq_hyp_7932, ← (hT.1 hy).2, ← hG]; exact funext fun i => matrix_linear_eq_of_mvpoly_poly_lem_12 (hO hy) _⟩
  have h_step_hyp_26672 : ∀ (θ : S.R) (χ : Polynomial S.R), χ.map f =
      ∏ y ∈ (S.abs_eq_lem_744 l z₀).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) →
      χ.map (aeval z : S.R →ₐ[k] Ω).toRingHom =
        ∏ y ∈ (S.abs_eq_lem_744 l z₀).toFinset, (Polynomial.X - Polynomial.C (aeval (r ∘ y) θ)) := fun θ χ h => by
    let g : S.R →+* O := f.codRestrict O fun P => PolynomialRingsNs1896.artin_galois_mem_of_mvpoly_poly_lem_90 o h_mem_hyp_1956 P
    have e1 : χ.map g = ∏ y ∈ (S.abs_eq_lem_744 l z₀).toFinset.attach,
        (Polynomial.X - Polynomial.C (⟨aeval y.1 θ, PolynomialRingsNs1896.artin_galois_mem_of_mvpoly_poly_lem_90 o (hO y.2) θ⟩ : O)) := by
      apply Polynomial.map_injective O.subtype O.subtype_injective
      rw [Polynomial.map_map, Polynomial.map_prod]
      refine h.trans ((Finset.prod_attach _ _).symm.trans (Finset.prod_congr rfl fun y _ => ?_))
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
    have e2 : (aeval z : S.R →ₐ[k] Ω).toRingHom = ρ.comp g :=
      RingHom.ext fun P => ((r1 (f.rangeRestrict P)).trans (hξ P)).symm
    rw [e2, ← Polynomial.map_map, e1, Polynomial.map_prod, ← Finset.prod_attach (S.abs_eq_lem_744 l z₀).toFinset]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, matrix_linear_eq_of_mvpoly_poly_lem_12 (hO y.2), hr]
  have hsur : ∀ w ∈ (S.abs_eq_lem_744 l z).toFinset, ∃ y ∈ (S.abs_eq_lem_744 l z₀).toFinset, r ∘ y = w := fun w hw => by
    obtain ⟨c, hc⟩ := D.val_ne_lem_10 (k := k) _ (S.abs_eq_lem_744 l z)
    obtain ⟨ψ, -, -, hψ⟩ := S.poly_nat_deg_prod_mem_lem_2 hS l hz₀ (∑ i, c i • X i)
    obtain ⟨y₁, a1, a2⟩ := S.polynomial_rings_exists_lem_192 l (y := z₀) hz₀.ge
    have key : ∀ (K : Type) [Field K] [Algebra k K] (y : S.ι → K), aeval y (ψ.eval₂ (aeval G : S.R →ₐ[k] S.R).toRingHom
        (∑ i, c i • X i)) = (ψ.map (aeval (S.matrix_linear_exists_lem_20^[l] y) : S.R →ₐ[k] K).toRingHom).eval (aeval y (∑ i, c i • X i : S.R)) := by
      intro K _ _ y
      refine (Polynomial.hom_eval₂ ψ _ (aeval y : S.R →ₐ[k] K).toRingHom _).trans ?_
      rw [Polynomial.eval_map, ← hG]
      congr 1
      exact RingHom.ext fun P => comp_aeval_apply G (aeval y) P
    have mvpoly_poly_eq_lem_1986 : ψ.eval₂ (aeval G : S.R →ₐ[k] S.R).toRingHom (∑ i, c i • X i) ∈ S.I :=
      ((S.polynomial_rings_iff_lem_370 l a1).1 (a2.symm ▸ hz₀)).le ((key L y₁).trans (by
        rw [a2, hψ, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (hT.2 ⟨a1, a2⟩) (by
          rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self])))
    have polynomial_rings_eq_lem_4406 := (key Ω w).symm.trans ((hT'.1 hw).1 mvpoly_poly_eq_lem_1986)
    rw [(hT'.1 hw).2, h_step_hyp_26672 _ ψ hψ, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at polynomial_rings_eq_lem_4406
    obtain ⟨y, hy, polynomial_rings_eq_lem_3516⟩ := polynomial_rings_eq_lem_4406
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at polynomial_rings_eq_lem_3516
    simp only [map_sum, map_smul, aeval_X] at polynomial_rings_eq_lem_3516
    exact ⟨y, hy, hc (hT'.1 (hm y hy)) (hT'.1 hw) polynomial_rings_eq_lem_3516.symm⟩
  rw [h_step_hyp_26672 θ χ h3, ← Finset.prod_fiberwise_of_maps_to hm]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [Finset.prod_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2], Finset.prod_const]
  congr 1
  obtain ⟨y, hy, rfl⟩ := hsur w hw
  rw [← he _ (hT'.1 hw).1 (hT'.1 hw).2 L y O ((S.polynomial_rings_iff_lem_370 l (hT.1 hy).1).1 ((hT.1 hy).2.symm ▸ hz₀)) (hc (hO hy)),
    ← Set.ncard_coe_finset]
  congr 1
  ext y'
  rw [Finset.mem_coe, Finset.mem_filter, sum_ne_zero_of_abs_lem, Set.mem_setOf_eq, (hT.1 hy).2, ← and_assoc, ← hT]
  refine and_congr_right fun hy' => funext_iff.trans (forall_congr' fun i => ?_)
  rw [Function.comp, Function.comp, hr (hO hy' i), hr (hO hy i), ← sub_eq_zero, ← map_sub, r2]; rfl

omit hS in
theorem poly_sum_prod_mem_lem {T K : Type} [Field K] [DecidableEq K] (s : Finset T) (f : T → K) (e : T → ℕ)
    (b : K) : (∏ a ∈ s, (Polynomial.X - Polynomial.C (f a)) ^ e a).rootMultiplicity b =
      ∑ a ∈ s, if f a = b then e a else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.rootMultiplicity_mul, ih, Finset.sum_insert ha]
    · congr 1
      split_ifs with h
      · subst h; exact Polynomial.rootMultiplicity_X_sub_C_pow _ _
      · apply Polynomial.rootMultiplicity_eq_zero
        rw [Polynomial.IsRoot.def]
        simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact fun h' => h (sub_eq_zero.mp (pow_eq_zero_iff'.mp h').1).symm
    · exact mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
        (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))

omit hS in
theorem poly_prod_le_lem {T K : Type} [Field K] [DecidableEq K] (s : Finset T) (f : T → K)
    (e : T → ℕ) (Λ : ℕ) (hf : Set.InjOn f s) (he : ∀ a ∈ s, e a ≤ Λ) (b : K) :
    (∏ a ∈ s, (Polynomial.X - Polynomial.C (f a)) ^ e a).rootMultiplicity b ≤ Λ := by
  rw [poly_sum_prod_mem_lem]
  by_cases hb : ∃ a ∈ s, f a = b
  · obtain ⟨a, ha, hab⟩ := hb
    rw [Finset.sum_eq_single a]
    · rw [if_pos hab]; exact he a ha
    · intro c hc hca
      rw [if_neg]
      intro hcb
      exact hca (hf hc ha (hcb.trans hab.symm))
    · intro h; exact absurd ha h
  · rw [Finset.sum_eq_zero]
    · exact Nat.zero_le _
    · intro a ha; rw [if_neg]; exact fun h => hb ⟨a, ha, h⟩

omit hS in
theorem poly_ncard_prod_le_lem {T K : Type} [Field K] [DecidableEq K] (s : Finset T) (f : T → K)
    (e : T → ℕ) (he : ∀ a ∈ s, 0 < e a) (b : K) (t : Set T)
    (ht : ∀ a ∈ t, a ∈ s ∧ f a = b) :
    t.ncard ≤ (∏ a ∈ s, (Polynomial.X - Polynomial.C (f a)) ^ e a).rootMultiplicity b := by
  classical
  rw [poly_sum_prod_mem_lem, ← Finset.sum_filter]
  calc t.ncard ≤ (s.filter fun a => f a = b).card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (fun a ha => by simpa using ht a ha) (Finset.finite_toSet _)
    _ = ∑ a ∈ s.filter (fun a => f a = b), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun a ha => he a (Finset.mem_filter.mp ha).1

omit hS in
theorem prime_eq_lem_40 {T L : Type} [Field L] [Algebra k L] (y : T → L) : (polyIdealPrimeDef k y).IsPrime :=
  RingHom.ker_isPrime _

omit hS in
theorem polynomial_rings_eq_lem_1560 (l : ℕ) (y : S.ι → Ω) :
    polyIdealPrimeDef k (S.matrix_linear_exists_lem_20^[l] y) = S.push^[l] (polyIdealPrimeDef k y) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply' S.matrix_linear_exists_lem_20, Function.iterate_succ_apply' S.push, S.artin_galois_le_lem_2412, ih]

omit hS in
theorem ideal_abs_iff_lem_4 (l : ℕ) {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) : S.ArtinGaloisNs2186 (S.matrix_linear_exists_lem_20^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih => rw [Function.iterate_succ_apply' S.matrix_linear_exists_lem_20]; exact ih.matrix_linear_exists_lem_20

omit hS in
theorem polynomial_rings_iff_of_ideal_lem_8 (l : ℕ) (P : Ideal S.R) (ρ : S.R) :
    ρ ∈ S.push^[l] P ↔ (⇑(bind₁ S.F))^[l] ρ ∈ P := by
  induction l generalizing P with
  | zero => exact Iff.rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply S.push, ih, Function.iterate_succ_apply' (⇑(bind₁ S.F))]
    exact Iff.rfl

omit hS in
theorem polynomial_rings_eq_lem_2726 (l : ℕ) (y : S.ι → Ω) (ρ : S.R) :
    aeval y ((⇑(bind₁ S.F))^[l] ρ) = aeval (S.matrix_linear_exists_lem_20^[l] y) ρ := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply' (⇑(bind₁ S.F)), aeval_bind₁]
    exact ih (S.matrix_linear_exists_lem_20 y)

omit hS in
theorem polynomial_rings_eq_lem_2438 {L : Type} [Field L] [Algebra k L] (φ : Ω →ₐ[k] L) (l : ℕ)
    (y : S.ι → Ω) : S.matrix_linear_exists_lem_20^[l] (φ ∘ y) = φ ∘ S.matrix_linear_exists_lem_20^[l] y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    have h1 : S.matrix_linear_exists_lem_20 (φ ∘ y) = φ ∘ S.matrix_linear_exists_lem_20 y := by
      funext i
      exact (MvPolynomial.comp_aeval_apply y φ (S.F i)).symm
    rw [Function.iterate_succ_apply, h1, ih]
    rfl

omit hS in
theorem polynomial_rings_eq_lem_5682 {L : Type} [Field L] [Algebra k L] (φ : Ω →ₐ[k] L)
    (y : S.ι → Ω) :
    polyIdealPrimeDef k (φ ∘ y) = polyIdealPrimeDef k y := by
  ext P
  show aeval (fun i => φ (y i)) P = 0 ↔ aeval y P = 0
  rw [← MvPolynomial.comp_aeval_apply]
  exact map_eq_zero_iff φ (RingHom.injective φ.toRingHom)

omit hS in
theorem polynomial_rings_mem_of_mvpoly_poly_lem_136 {T L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (y : T → L) (hy : ∀ i, y i ∈ O) (Q : MvPolynomial T k) :
    aeval y Q ∈ O := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hO a
  | add p q hp hq => rw [map_add]; exact O.add_mem _ _ hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hp (hy i)

omit hS in
theorem polynomial_rings_mem_lem_120 {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (s : Set L) (hs : s ⊆ O) : ∀ a ∈ Algebra.adjoin k s, a ∈ O := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact hs hx
  | algebraMap r => exact hO r
  | add _ _ _ _ hx hy => exact O.add_mem _ _ hx hy
  | mul _ _ _ _ hx hy => exact O.mul_mem _ _ hx hy

omit hS in
theorem polynomial_rings_mem_lem_20 {L : Type} [Field L] [Algebra k L] (A : ValuationSubring L)
    (hA : Over k A) (j : ℕ) (w : S.ι → L) (hw : S.ArtinGaloisNs2186 w) (h : ∀ i, S.matrix_linear_exists_lem_20^[j] w i ∈ A)
    (i : S.ι) : w i ∈ A := by
  induction j generalizing w i with
  | zero => exact h i
  | succ j ih =>
    have h1 : ∀ i, S.matrix_linear_exists_lem_20 w i ∈ A := fun i => ih (S.matrix_linear_exists_lem_20 w) hw.matrix_linear_exists_lem_20 h i
    exact (ArtinGaloisNs3042.D.artin_galois_mem_lem_652 _ (w i)).mp (S.polynomial_rings_eq_lem_5718 hw i) A
      (polynomial_rings_mem_lem_120 A hA _ (by rintro _ ⟨i, rfl⟩; exact h1 i))

omit hS in
theorem val_sum_lt_lem_8 {L : Type} [Field L] [Algebra k L] (A : ValuationSubring L) (hA : Over k A)
    (c : S.ι → k) (w u : S.ι → L) (h : ∀ i, A.valuation (w i - u i) < 1) :
    A.valuation (∑ i, c i • w i - ∑ i, c i • u i) < 1 := by
  rw [← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [← smul_sub, Algebra.smul_def, Valuation.map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (A.valuation_le_one ⟨_, hA (c i)⟩)) (h i)

omit hS in
theorem val_lt_lem_182 {K L : Type} [Field K] [Field L] [Algebra K L] (O : ValuationSubring K) :
    ∃ A : ValuationSubring L, (∀ x ∈ O, algebraMap K L x ∈ A) ∧
      ∀ x ∈ O, O.valuation x < 1 → A.valuation (algebraMap K L x) < 1 := by
  obtain ⟨A, hA, hloc⟩ :=
    IsLocalRing.exists_factor_valuationRing ((algebraMap K L).comp O.subtype)
  refine ⟨A, fun x hx => hA ⟨x, hx⟩, fun x hx core_arithmetic_eq_lem_15176 => ?_⟩
  have h1 : ¬ IsUnit (⟨x, hx⟩ : O) := by
    rw [O.valuation_eq_one_iff]; exact ne_of_lt core_arithmetic_eq_lem_15176
  rcases A.valuation_lt_one_or_eq_one ⟨algebraMap K L x, hA ⟨x, hx⟩⟩ with h3 | h3
  · exact h3
  · exact absurd (hloc.map_nonunit _ ((A.valuation_eq_one_iff _).mpr h3)) h1

theorem NcardIdealPrimeStruct {l Λ : ℕ} {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) (hΛ : ∀ D' e, D'.IsPrime → S.I ≤ D' →
    S.push^[l] D' = D → S.Loc l D' e → e ≤ Λ) : ∃ ρ ∉ D, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω)
      (O : ValuationSubring Ω) (P), S.ArtinGaloisNs2186 y → IsMvpolyPolyPropPred34 O y P → ρ ∉ S.push^[l] P → (S.sum_ne_zero_of_abs_lem O l y).ncard ≤ Λ := by
  classical
  obtain ⟨K, _, _, _, z, hz⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem h
  have hfin := S.abs_eq_lem_744 l z
  obtain ⟨c, hc⟩ := ArtinGaloisNs3042.D.val_ne_lem_10 (k := k) _ hfin
  obtain ⟨θ, h_step_hyp_13444⟩ : ∃ θ : S.R, ∀ (L : Type) [Field L] [Algebra k L] (w : S.ι → L),
      aeval w θ = ∑ i, c i • w i :=
    ⟨∑ i, MvPolynomial.C (c i) * X i, fun L _ _ w => by simp [Algebra.smul_def]⟩
  obtain ⟨χ, h_step_hyp_57550, -, hχ⟩ := S.poly_nat_deg_prod_mem_lem_4 hS l θ
  have hE : ∀ (L : Type) [Field L] [Algebra k L] (w : S.ι → L), S.ArtinGaloisNs2186 w →
      ∃ e, S.Loc l (polyIdealPrimeDef k w) e ∧ 0 < e := by
    intro L _ _ w hw
    obtain ⟨e, he, -, hl, -⟩ := S.polynomial_rings_exists_of_ideal_prime_lem_4 hS l (prime_eq_lem_40 w) hw
    exact ⟨e, hl, he⟩
  let E : (S.ι → K) → ℕ := fun w => if hw : S.ArtinGaloisNs2186 w then Classical.choose (hE K w hw) else 0
  have h_step_hyp_4898 : ∀ w, S.ArtinGaloisNs2186 w → S.matrix_linear_exists_lem_20^[l] w = z → S.Loc l (polyIdealPrimeDef k w) (E w) := by
    intro w hw _
    simp only [E, dif_pos hw]
    exact (Classical.choose_spec (hE K w hw)).1
  have h_step_hyp_5284 : S.ArtinGaloisNs2186 z := by show S.I ≤ polyIdealPrimeDef k z; rw [hz]; exact h'
  have h_eq_hyp_8760 := hχ K z E h_step_hyp_5284 h_step_hyp_4898
  obtain ⟨ρ, hρ, h_le_hyp_10960⟩ := ArtinGaloisNs3042.D.artin_galois_exists_of_poly_lem (aeval z : S.R →ₐ[k] K).toRingHom χ h_step_hyp_57550 Λ (by
    intro a
    rw [h_eq_hyp_8760]
    refine poly_prod_le_lem _ _ _ Λ ?_ ?_ a
    · intro w hw w' hw' heq
      have hw1 := (S.abs_eq_lem_744 l z).mem_toFinset.mp hw
      have core_arithmetic_exists_lem_718 := (S.abs_eq_lem_744 l z).mem_toFinset.mp hw'
      apply hc hw1 core_arithmetic_exists_lem_718
      have e1 := h_step_hyp_13444 K w
      have e2 := h_step_hyp_13444 K w'
      simp only at heq ⊢
      rw [← e1, ← e2]
      exact heq
    · intro w hw
      have hw := (S.abs_eq_lem_744 l z).mem_toFinset.mp hw
      exact hΛ _ _ (prime_eq_lem_40 w) hw.1 (by rw [← polynomial_rings_eq_lem_1560, hw.2, hz])
        (h_step_hyp_4898 w hw.1 hw.2))
  refine ⟨ρ, fun hmem => hρ ?_, ?_⟩
  · rw [← hz] at hmem
    simpa [polyIdealPrimeDef] using hmem
  intro Ω' _ _ y O P hy hP h_step_hyp_1722
  obtain ⟨A, h_measurable_hyp_14, hAv⟩ := val_lt_lem_182 (L := AlgebraicClosure Ω') O
  let ι' : Ω' →ₐ[k] AlgebraicClosure Ω' :=
    IsScalarTower.toAlgHom k Ω' (AlgebraicClosure Ω')
  have hι' : ∀ x, ι' x = algebraMap Ω' (AlgebraicClosure Ω') x := fun x => rfl
  have h_step_hyp_2238 : Over k O := hP.1
  have h_mem_hyp_2612 : ∀ i, y i ∈ O := hP.2.1
  have h_step_hyp_5882 : Over k A := fun r => by
    have := h_measurable_hyp_14 _ (h_step_hyp_2238 r)
    rwa [← IsScalarTower.algebraMap_apply] at this
  have hyb : S.ArtinGaloisNs2186 (ι' ∘ y) := by
    show S.I ≤ polyIdealPrimeDef k (ι' ∘ y)
    rw [polynomial_rings_eq_lem_5682]
    exact hy
  have h_step_hyp_21152 : ∀ i, (ι' ∘ y) i ∈ A := fun i => h_measurable_hyp_14 _ (h_mem_hyp_2612 i)
  have h_step_hyp_3528 : S.ArtinGaloisNs2186 (S.matrix_linear_exists_lem_20^[l] (ι' ∘ y)) := ideal_abs_iff_lem_4 S l hyb
  have h_step_hyp_62438 : ∀ i, S.matrix_linear_exists_lem_20^[l] (ι' ∘ y) i ∈ A := fun i => by
    have := polynomial_rings_mem_of_mvpoly_poly_lem_136 A h_step_hyp_5882 _ h_step_hyp_21152 ((⇑(bind₁ S.F))^[l] (X i))
    rwa [polynomial_rings_eq_lem_2726, aeval_X] at this
  have h_step_hyp_26752 : ∀ w, S.ArtinGaloisNs2186 w → S.matrix_linear_exists_lem_20^[l] w = S.matrix_linear_exists_lem_20^[l] (ι' ∘ y) → ∀ i, w i ∈ A :=
    fun w hw core_arithmetic_exists_lem_718 i => polynomial_rings_mem_lem_20 S A h_step_hyp_5882 l w hw (by rw [core_arithmetic_exists_lem_718]; exact h_step_hyp_62438) i
  let E' : (S.ι → AlgebraicClosure Ω') → ℕ := fun w =>
    if hw : S.ArtinGaloisNs2186 w then Classical.choose (hE _ w hw) else 0
  have h_step_hyp_52212 : ∀ w, S.ArtinGaloisNs2186 w → S.matrix_linear_exists_lem_20^[l] w = S.matrix_linear_exists_lem_20^[l] (ι' ∘ y) →
      S.Loc l (polyIdealPrimeDef k w) (E' w) := by
    intro w hw _
    simp only [E', dif_pos hw]
    exact (Classical.choose_spec (hE _ w hw)).1
  have h_lt_hyp_394 : ∀ w, S.ArtinGaloisNs2186 w → 0 < E' w := by
    intro w hw
    simp only [E', dif_pos hw]
    exact (Classical.choose_spec (hE _ w hw)).2
  have h_eq_hyp_1632 := hχ (AlgebraicClosure Ω') (S.matrix_linear_exists_lem_20^[l] (ι' ∘ y)) E' h_step_hyp_3528 h_step_hyp_52212
  have h_iff_hyp_24 : ∀ Q : S.R, aeval (S.matrix_linear_exists_lem_20^[l] (ι' ∘ y)) Q ∈ A :=
    polynomial_rings_mem_of_mvpoly_poly_lem_136 A h_step_hyp_5882 _ h_step_hyp_62438
  obtain ⟨K2, _, _, red, -, -, h_step_hyp_26672, -⟩ := ArtinGaloisNs3042.D.combinatoricsGraphDef_30 A h_step_hyp_5882
  let ev : S.R →+* A :=
    { toFun := fun Q => ⟨aeval (S.matrix_linear_exists_lem_20^[l] (ι' ∘ y)) Q, h_iff_hyp_24 Q⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  let g : (S.ι → AlgebraicClosure Ω') → A := fun w =>
    if hw : aeval w θ ∈ A then ⟨aeval w θ, hw⟩ else 0
  have hg : ∀ w, (∀ i, w i ∈ A) → (g w : AlgebraicClosure Ω') = aeval w θ := by
    intro w hw
    simp only [g, dif_pos (polynomial_rings_mem_of_mvpoly_poly_lem_136 A h_step_hyp_5882 w hw θ)]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : χ.map ev = ∏ w ∈ (S.abs_eq_lem_744 l (S.matrix_linear_exists_lem_20^[l] (ι' ∘ y))).toFinset,
      (Polynomial.X - Polynomial.C (g w)) ^ (E' w) := by
    apply Polynomial.map_injective A.subtype Subtype.val_injective
    rw [Polynomial.map_map, Polynomial.map_prod]
    have h1 : A.subtype.comp ev = (aeval (S.matrix_linear_exists_lem_20^[l] (ι' ∘ y)) : S.R →ₐ[k] _).toRingHom :=
      RingHom.ext fun Q => rfl
    rw [h1, h_eq_hyp_1632]
    refine Finset.prod_congr rfl fun w hw => ?_
    have hw' := (S.abs_eq_lem_744 l _).mem_toFinset.mp hw
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      ValuationSubring.coe_subtype, hg w (h_step_hyp_26752 w hw'.1 hw'.2)]
  have hx : aeval (S.matrix_linear_exists_lem_20^[l] (ι' ∘ y)) ρ = ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ)) := by
    rw [polynomial_rings_eq_lem_2438, polynomial_rings_eq_lem_2726]
    exact (MvPolynomial.comp_aeval_apply (S.matrix_linear_exists_lem_20^[l] y) ι' ρ).symm
  have h_ne_zero_hyp_1236 : (red.comp ev) ρ ≠ 0 := by
    intro h0
    have hlt : A.valuation (aeval (S.matrix_linear_exists_lem_20^[l] (ι' ∘ y)) ρ) < 1 := (h_step_hyp_26672 (ev ρ)).mp h0
    rw [hx] at hlt
    have hnot : ¬ O.valuation (aeval y ((⇑(bind₁ S.F))^[l] ρ)) < 1 := by
      rw [← hP.2.2]
      exact fun hm => h_step_hyp_1722 ((polynomial_rings_iff_of_ideal_lem_8 S l P ρ).mpr hm)
    have h_eq_hyp_5250 := polynomial_rings_mem_of_mvpoly_poly_lem_136 O h_step_hyp_2238 y h_mem_hyp_2612 ((⇑(bind₁ S.F))^[l] ρ)
    have hx1 : O.valuation (aeval y ((⇑(bind₁ S.F))^[l] ρ)) = 1 :=
      le_antisymm (O.valuation_le_one ⟨_, h_eq_hyp_5250⟩) (not_lt.mp hnot)
    have hx0 : aeval y ((⇑(bind₁ S.F))^[l] ρ) ≠ 0 := by
      intro h_deriv_hyp_28
      rw [h_deriv_hyp_28, Valuation.map_zero] at hx1
      exact zero_ne_one hx1
    have hxi : (aeval y ((⇑(bind₁ S.F))^[l] ρ))⁻¹ ∈ O :=
      O.mem_of_valuation_le_one _ (by rw [map_inv₀, hx1, inv_one])
    have h1 : A.valuation (ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ))⁻¹) ≤ 1 :=
      A.valuation_le_one ⟨_, h_measurable_hyp_14 _ hxi⟩
    have h2 : A.valuation (ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ)) *
        ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ))⁻¹) < 1 := by
      rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) hlt
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one, Valuation.map_one] at h2
    exact lt_irrefl _ h2
  have hbound := h_le_hyp_10960 K2 (red.comp ev) h_ne_zero_hyp_1236 (red (g (ι' ∘ y)))
  rw [← Polynomial.map_map, matrix_linear_eq_of_mvpoly_poly_lem_12, Polynomial.map_prod] at hbound
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hbound
  refine le_trans ?_ hbound
  have hinj : Function.Injective (fun w : S.ι → Ω' => ι' ∘ w) := fun a b hab =>
    funext fun i => (ι' : Ω' →+* AlgebraicClosure Ω').injective (congrFun hab i)
  rw [← Set.ncard_image_of_injective _ hinj]
  refine poly_ncard_prod_le_lem _ (fun w => red (g w)) E' (fun w hw => h_lt_hyp_394 w
    ((S.abs_eq_lem_744 l _).mem_toFinset.mp hw).1) _ _ ?_
  rintro _ ⟨y', ⟨h_step_hyp_41982, h_step_hyp_28432, h_step_hyp_59962⟩, rfl⟩
  have h_mem_hyp_1824 : S.ArtinGaloisNs2186 (ι' ∘ y') := by
    show S.I ≤ polyIdealPrimeDef k (ι' ∘ y')
    rw [polynomial_rings_eq_lem_5682]
    exact h_step_hyp_41982
  have happ : S.matrix_linear_exists_lem_20^[l] (ι' ∘ y') = S.matrix_linear_exists_lem_20^[l] (ι' ∘ y) := by
    rw [polynomial_rings_eq_lem_2438, polynomial_rings_eq_lem_2438, h_step_hyp_28432]
  refine ⟨(S.abs_eq_lem_744 l _).mem_toFinset.mpr ⟨h_mem_hyp_1824, happ⟩, ?_⟩
  show red (g (ι' ∘ y')) = red (g (ι' ∘ y))
  rw [← sub_eq_zero, ← map_sub, h_step_hyp_26672]
  have hc1 : ((g (ι' ∘ y') - g (ι' ∘ y) : A) : AlgebraicClosure Ω') =
      aeval (ι' ∘ y') θ - aeval (ι' ∘ y) θ := by
    rw [← hg _ (h_step_hyp_26752 _ h_mem_hyp_1824 happ), ← hg _ h_step_hyp_21152]
    rfl
  rw [hc1, h_step_hyp_13444, h_step_hyp_13444]
  refine val_sum_lt_lem_8 S A h_step_hyp_5882 c _ _ fun i => ?_
  have h_eq_hyp_7176 := h_step_hyp_59962 i
  have hmi : y' i - y i ∈ O := O.mem_of_valuation_le_one _ (le_of_lt h_eq_hyp_7176)
  have := hAv _ hmi h_eq_hyp_7176
  rwa [map_sub] at this
omit hS [IsAlgClosed k] in
theorem poly_deriv_iff_of_nat_deg_lem {K : Type} [Field K] {f : Polynomial K} (hf : f.Monic) {N : ℕ}
    (hN : f.natDegree = N) :
    f.resultant (Polynomial.derivative f) N (N - 1) ≠ 0 ↔ f.Separable := by
  have hg : (Polynomial.derivative f).natDegree ≤ N - 1 :=
    hN ▸ Polynomial.natDegree_derivative_le f
  obtain ⟨j, hj⟩ : ∃ j, N - 1 = (Polynomial.derivative f).natDegree + j :=
    ⟨_, (Nat.add_sub_cancel' hg).symm⟩
  rw [hj, Polynomial.resultant_add_right_deg _ _ _ _ j le_rfl]
  have h1 : f.coeff N = 1 := hN ▸ hf.coeff_natDegree
  rw [h1, one_pow, one_mul, ← hN, ← isUnit_iff_ne_zero,
    Polynomial.isUnit_resultant_iff_isCoprime hf]
  rfl

omit hS [IsAlgClosed k] in
theorem polynomial_rings_mem_of_mvpoly_poly_lem_196 {ι : Type} (O : ValuationSubring Ω) (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) (P : MvPolynomial ι k) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

theorem IdealPrimeNcardStruct : ∃ Δ ∉ S.I, (∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (z : S.ι → Ω), S.ArtinGaloisNs2186 z →
    aeval z Δ ≠ 0 → {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20 y = z}.ncard = S.d ^ S.n) ∧
    (∀ D : Ideal S.R, D.IsPrime → S.I ≤ D → S.CoreArithmeticPointsNs D → Δ ∈ S.push D) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (O : ValuationSubring Ω) (D) (E : IntermediateField k Ω)
      (v : Place k E), O.comap (algebraMap E Ω) = valDef_28 v → S.GeneralPosition y → IsMvpolyPolyPropPred34 O y D → Δ ∉ S.push D → S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y) ≤ E → IsValExistsPred116 O (E ⊔ S.polynomialRingsDef_528 y : IntermediateField k Ω) E := by
  classical
  obtain ⟨K0, _, _, _, sumDef_200, hy0⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem (k := k) S.prime
  have h_step_hyp_60556 : S.ArtinGaloisNs2186 sumDef_200 := hy0.ge
  have h_ne_zero_hyp_1506 : S.GeneralPosition (S.matrix_linear_exists_lem_20 sumDef_200) := (S.polynomial_rings_iff_lem_516 h_step_hyp_60556).2 hy0
  have h_step_hyp_31564 := S.abs_eq_lem_744 1 (S.matrix_linear_exists_lem_20 sumDef_200)
  obtain ⟨c, hc⟩ := ArtinGaloisNs3042.D.val_ne_lem_10 (k := k) _ h_step_hyp_31564
  set θ : S.R := ∑ i, C (c i) * X i with h_step_hyp_38700
  have hθ : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω'),
      aeval y θ = ∑ i, c i • y i := by
    intro Ω' _ _ y
    simp [h_step_hyp_38700, Algebra.smul_def]
  obtain ⟨χ, h_step_hyp_18768, IsPolyCoeffNatDegLePred6, mvpoly_poly_tot_deg_le_lem_206⟩ := S.poly_nat_deg_prod_mem_lem_4 hS 1 θ
  have h_finrank_le_hyp_42 : χ.natDegree = S.d ^ S.n := by simpa using IsPolyCoeffNatDegLePred6
  have val_fld_4070 : 0 < S.d ^ S.n := pow_pos (by have := S.two_le; omega) _
  have hloc : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (_ : S.ArtinGaloisNs2186 y),
      ∃ e, 0 < e ∧ S.Loc 1 (polyIdealPrimeDef k y) e := by
    intro Ω' _ _ y h
    have hp : (polyIdealPrimeDef k y).IsPrime := RingHom.ker_isPrime _
    obtain ⟨e, he, -, hl, -⟩ := S.polynomial_rings_exists_of_ideal_prime_lem_4 hS 1 hp h
    exact ⟨e, he, hl⟩
  have hP : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] [IsAlgClosed Ω'] (z : S.ι → Ω'), S.ArtinGaloisNs2186 z →
      ∃ e : (S.ι → Ω') → ℕ, (∀ y, S.ArtinGaloisNs2186 y → 0 < e y ∧ S.Loc 1 (polyIdealPrimeDef k y) (e y)) ∧
        χ.map (aeval z).toRingHom = ∏ y ∈ (S.abs_eq_lem_744 1 z).toFinset,
          (Polynomial.X - Polynomial.C (aeval y θ)) ^ e y := by
    intro Ω' _ _ _ z hz
    refine ⟨fun y => if h : S.ArtinGaloisNs2186 y then (hloc Ω' y h).choose else 0, fun y hy => ?_, ?_⟩
    · simp only [hy, ↓reduceDIte]; exact (hloc Ω' y hy).choose_spec
    · refine mvpoly_poly_tot_deg_le_lem_206 Ω' z _ hz fun y hy _ => ?_
      simp only [hy, ↓reduceDIte]; exact (hloc Ω' y hy).choose_spec.2
  have hsep : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] (z : S.ι → Ω'),
      aeval z (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1)) ≠ 0 ↔
        (χ.map (aeval z).toRingHom).Separable := by
    intro Ω' _ _ z
    rw [← poly_deriv_iff_of_nat_deg_lem (h_step_hyp_18768.map _) ((h_step_hyp_18768.natDegree_map _).trans h_finrank_le_hyp_42),
      Polynomial.derivative_map, Polynomial.resultant_map_map]
    rfl
  have hinj : ∀ a ∈ (S.abs_eq_lem_744 1 (S.matrix_linear_exists_lem_20 sumDef_200)).toFinset,
      ∀ b ∈ (S.abs_eq_lem_744 1 (S.matrix_linear_exists_lem_20 sumDef_200)).toFinset, aeval a θ = aeval b θ → a = b := by
    intro a ha b hb hab
    refine hc ((Set.Finite.mem_toFinset _).1 ha) ((Set.Finite.mem_toFinset _).1 hb) ?_
    simpa [hθ] using hab
  have hcard0 : (S.abs_eq_lem_744 1 (S.matrix_linear_exists_lem_20 sumDef_200)).toFinset.card = S.d ^ S.n := by
    have := S.ncard_abs_eq_lem_10 hS 1 h_ne_zero_hyp_1506
    rw [Set.ncard_eq_toFinset_card _ (S.abs_eq_lem_744 1 (S.matrix_linear_exists_lem_20 sumDef_200))] at this
    simpa using this
  refine ⟨χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1), ?_, ?_, ?_, ?_⟩
  · intro hmem
    have h_step_hyp_36724 : S.ArtinGaloisNs2186 (S.matrix_linear_exists_lem_20 sumDef_200) := h_ne_zero_hyp_1506.ge
    obtain ⟨e, he, mvpoly_poly_coeff_eq_lem_106⟩ := hP K0 (S.matrix_linear_exists_lem_20 sumDef_200) h_step_hyp_36724
    have h_mem_hyp_3954 : ∀ y ∈ (S.abs_eq_lem_744 1 (S.matrix_linear_exists_lem_20 sumDef_200)).toFinset, S.ArtinGaloisNs2186 y :=
      fun y hy => ((Set.Finite.mem_toFinset _).1 hy).1
    have hsum : ∑ y ∈ (S.abs_eq_lem_744 1 (S.matrix_linear_exists_lem_20 sumDef_200)).toFinset, e y = S.d ^ S.n := by
      have := congrArg Polynomial.natDegree mvpoly_poly_coeff_eq_lem_106
      rw [h_step_hyp_18768.natDegree_map, h_finrank_le_hyp_42, Polynomial.natDegree_prod_of_monic _ _
        (fun y _ => (Polynomial.monic_X_sub_C _).pow _)] at this
      rw [Finset.sum_congr rfl fun y _ => by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]] at this
      exact this.symm
    have h1 : ∀ y ∈ (S.abs_eq_lem_744 1 (S.matrix_linear_exists_lem_20 sumDef_200)).toFinset, e y = 1 := by
      have := (Finset.sum_eq_sum_iff_of_le (f := fun _ => 1) (g := e)
        (s := (S.abs_eq_lem_744 1 (S.matrix_linear_exists_lem_20 sumDef_200)).toFinset)
        fun y hy => (he y (h_mem_hyp_3954 y hy)).1).1
          (by rw [Finset.sum_const, smul_eq_mul, mul_one, hcard0, hsum])
      exact fun y hy => (this y hy).symm
    have mvpoly_poly_submodule_exists_lem_6 : (χ.map (aeval (S.matrix_linear_exists_lem_20 sumDef_200)).toRingHom).Separable := by
      rw [mvpoly_poly_coeff_eq_lem_106, Finset.prod_congr rfl fun y hy => by rw [h1 y hy, pow_one]]
      exact Polynomial.separable_prod_X_sub_C_iff'.2 hinj
    refine (hsep K0 (S.matrix_linear_exists_lem_20 sumDef_200)).2 mvpoly_poly_submodule_exists_lem_6 ?_
    exact (RingHom.mem_ker).1 (h_step_hyp_36724 hmem)
  · intro Ω' _ _ _ z hz hΔ
    obtain ⟨e, he, mvpoly_poly_coeff_eq_lem_106⟩ := hP Ω' z hz
    have mvpoly_poly_submodule_exists_lem_6 := (hsep Ω' z).1 hΔ
    have hle := S.ncard_abs_le_lem_64 1 z
    rw [Set.ncard_eq_toFinset_card _ (S.abs_eq_lem_744 1 z), one_mul] at hle
    show {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[1] y = z}.ncard = S.d ^ S.n
    rw [Set.ncard_eq_toFinset_card _ (S.abs_eq_lem_744 1 z)]
    refine le_antisymm hle ?_
    have core_arithmetic_eq_zero_lem_46 : χ.map (aeval z).toRingHom ≠ 0 := (h_step_hyp_18768.map _).ne_zero
    have hroots : (χ.map (aeval z).toRingHom).roots.toFinset ⊆
        (S.abs_eq_lem_744 1 z).toFinset.image fun y => aeval y θ := by
      intro a ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots core_arithmetic_eq_zero_lem_46, Polynomial.IsRoot, mvpoly_poly_coeff_eq_lem_106,
        Polynomial.eval_prod, Finset.prod_eq_zero_iff] at ha
      obtain ⟨y, hy, hy0⟩ := ha
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hy0
      exact Finset.mem_image.2 ⟨y, hy, (sub_eq_zero.1 (pow_eq_zero_iff'.1 hy0).1).symm⟩
    calc S.d ^ S.n = (χ.map (aeval z).toRingHom).roots.card := by
          rw [IsAlgClosed.card_roots_eq_natDegree, h_step_hyp_18768.natDegree_map, h_finrank_le_hyp_42]
      _ = (χ.map (aeval z).toRingHom).roots.toFinset.card :=
          (Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots mvpoly_poly_submodule_exists_lem_6)).symm
      _ ≤ _ := Finset.card_le_card hroots
      _ ≤ _ := Finset.card_image_le
  · intro D hD hID polynomialRingsDef_1086
    by_contra hnot
    simp only [ArtinGaloisNs1976.CoreArithmeticPointsNs] at polynomialRingsDef_1086
    apply polynomialRingsDef_1086
    obtain ⟨K1, _, _, _, w, hw⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem (k := k) hD
    have h_step_hyp_48108 : S.ArtinGaloisNs2186 w := by show S.I ≤ polyIdealPrimeDef k w; rw [hw]; exact hID
    have h_step_hyp_36724 : S.ArtinGaloisNs2186 (S.matrix_linear_exists_lem_20 w) := h_step_hyp_48108.matrix_linear_exists_lem_20
    obtain ⟨e, he, mvpoly_poly_coeff_eq_lem_106⟩ := hP K1 (S.matrix_linear_exists_lem_20 w) h_step_hyp_36724
    have h_not_hyp_102 : aeval (S.matrix_linear_exists_lem_20 w) (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n)
        (S.d ^ S.n - 1)) ≠ 0 := by
      intro h0
      apply hnot
      show _ ∈ Ideal.comap _ D
      rw [Ideal.mem_comap, ← hw]
      show _ ∈ RingHom.ker _
      rw [RingHom.mem_ker, MvPolynomial.aeval_bind₁]
      exact h0
    have mvpoly_poly_submodule_exists_lem_6 := (hsep K1 (S.matrix_linear_exists_lem_20 w)).1 h_not_hyp_102
    have h_mem_hyp_1828 : w ∈ (S.abs_eq_lem_744 1 (S.matrix_linear_exists_lem_20 w)).toFinset :=
      (Set.Finite.mem_toFinset _).2 ⟨h_step_hyp_48108, rfl⟩
    have hdvd : (Polynomial.X - Polynomial.C (aeval w θ)) ^ e w ∣
        χ.map (aeval (S.matrix_linear_exists_lem_20 w)).toRingHom := by
      rw [mvpoly_poly_coeff_eq_lem_106]; exact Finset.dvd_prod_of_mem _ h_mem_hyp_1828
    have hle : e w ≤ 1 := ((Polynomial.le_rootMultiplicity_iff (h_step_hyp_18768.map _).ne_zero).2 hdvd).trans
      (Polynomial.rootMultiplicity_le_one_of_separable mvpoly_poly_submodule_exists_lem_6 _)
    have h1 : e w = 1 := le_antisymm hle (he w h_step_hyp_48108).1
    have := (he w h_step_hyp_48108).2
    rwa [h1, hw] at this
  · intro Ω' _ _ y O D E v core_arithmetic_eq_lem_15176 hy h_mem_hyp_3636 hΔ hE
    let G : S.ι ⊕ Unit → S.R := Sum.elim S.F fun _ => θ
    have h_mem_hyp_1052 : ∀ P : S.R, aeval sumDef_200 P ∈ S.polynomialRingsDef_528 sumDef_200 := fun P =>
      IntermediateField.algebra_adjoin_le_adjoin k _
        (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
    have h_step_hyp_25244 : S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 sumDef_200) ≤ S.polynomialRingsDef_528 sumDef_200 := by
      rw [ArtinGaloisNs1976.polynomialRingsDef_528, IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩; exact h_mem_hyp_1052 (S.F j)
    have hrank : Module.finrank (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 sumDef_200)) (IntermediateField.extendScalars h_step_hyp_25244) =
        S.d ^ S.n := by
      rw [← IntermediateField.relfinrank_eq_finrank_of_le h_step_hyp_25244]; exact S.finrank_eq_lem_274 hy0
    have : FiniteDimensional (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 sumDef_200)) (IntermediateField.extendScalars h_step_hyp_25244) :=
      Module.finite_of_finrank_pos (hrank ▸ val_fld_4070)
    have h_mem_hyp_1950 : aeval sumDef_200 θ ∈ IntermediateField.extendScalars h_step_hyp_25244 :=
      (IntermediateField.mem_extendScalars h_step_hyp_25244).2 (h_mem_hyp_1052 θ)
    have hint : IsIntegral (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 sumDef_200)) (aeval sumDef_200 θ) :=
      IntermediateField.isIntegral_iff.1
        (IsIntegral.of_finite (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 sumDef_200)) (⟨_, h_mem_hyp_1950⟩ : IntermediateField.extendScalars h_step_hyp_25244))
    have hroots : (S.abs_eq_lem_744 1 (S.matrix_linear_exists_lem_20 sumDef_200)).toFinset.image (fun y => aeval y θ) ⊆
        ((minpoly (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 sumDef_200)) (aeval sumDef_200 θ)).map
          (algebraMap (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 sumDef_200)) K0)).roots.toFinset := by
      intro a ha
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨h_step_hyp_62040, h_abs_hyp_114⟩ := (Set.Finite.mem_toFinset _).1 hy'
      have happ : S.matrix_linear_exists_lem_20 y' = S.matrix_linear_exists_lem_20 sumDef_200 := h_abs_hyp_114
      have hG' : S.GeneralPosition y' := (S.polynomial_rings_iff_lem_516 h_step_hyp_62040).1 (happ ▸ h_ne_zero_hyp_1506)
      obtain ⟨τ, hτ⟩ := ArtinGaloisNs3042.D.polynomial_rings_eq_lem_90 (hy0.trans hG'.symm)
      have h_step_hyp_31498 : ∀ P : S.R, τ (aeval sumDef_200 P) = aeval y' P := by
        intro P
        rw [← hτ]
        induction P using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp => simp [hp]
      have hfix : ∀ x ∈ S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 sumDef_200), τ x = x := by
        intro x hx
        simp only [ArtinGaloisNs1976.polynomialRingsDef_528] at hx
        induction hx using IntermediateField.adjoin_induction with
        | mem x hx =>
          obtain ⟨j, rfl⟩ := hx
          show τ (aeval sumDef_200 (S.F j)) = aeval sumDef_200 (S.F j)
          rw [h_step_hyp_31498]; exact congrFun happ j
        | algebraMap x => exact τ.commutes x
        | add x y _ _ hx hy => rw [map_add, hx, hy]
        | inv x _ hx => rw [map_inv₀, hx]
        | mul x y _ _ hx hy => rw [map_mul, hx, hy]
      let h_step_hyp_36816 : K0 →ₐ[S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 sumDef_200)] K0 :=
        { τ.toAlgHom.toRingHom with commutes' := fun x => hfix x x.2 }
      have h_step_hyp_44154 : h_step_hyp_36816 (aeval sumDef_200 θ) = aeval y' θ := h_step_hyp_31498 θ
      rw [Multiset.mem_toFinset,
        Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hint)),
        Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, ← h_step_hyp_44154,
        Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hA : IntermediateField.adjoin (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 sumDef_200)) {aeval sumDef_200 θ} =
        IntermediateField.extendScalars h_step_hyp_25244 := by
      refine IntermediateField.eq_of_le_of_finrank_le
        ((IntermediateField.adjoin_simple_le_iff).2 h_mem_hyp_1950) ?_
      rw [hrank, IntermediateField.adjoin.finrank hint]
      calc S.d ^ S.n
          = ((S.abs_eq_lem_744 1 (S.matrix_linear_exists_lem_20 sumDef_200)).toFinset.image (fun y => aeval y θ)).card := by
            rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h), hcard0]
        _ ≤ _ := Finset.card_le_card hroots
        _ ≤ _ := Multiset.toFinset_card_le _
        _ ≤ _ := Polynomial.card_roots' _
        _ = _ := Polynomial.natDegree_map _
    have h_mem_hyp_2660 : ∀ i, sumDef_200 i ∈ IntermediateField.adjoin k (Set.range fun j => aeval sumDef_200 (G j)) := by
      intro i
      have h1 : sumDef_200 i ∈
          (IntermediateField.adjoin (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 sumDef_200)) {aeval sumDef_200 θ}).restrictScalars k := by
        show sumDef_200 i ∈ IntermediateField.adjoin (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 sumDef_200)) {aeval sumDef_200 θ}
        rw [hA, IntermediateField.mem_extendScalars]
        exact IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
      rw [IntermediateField.restrictScalars_adjoin] at h1
      refine (IntermediateField.adjoin_le_iff.2 ?_) h1
      rintro x (hx | hx)
      · have hL : S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 sumDef_200) ≤
            IntermediateField.adjoin k (Set.range fun j => aeval sumDef_200 (G j)) := by
          rw [ArtinGaloisNs1976.polynomialRingsDef_528, IntermediateField.adjoin_le_iff]
          rintro _ ⟨j, rfl⟩
          exact IntermediateField.subset_adjoin k _ ⟨Sum.inl j, rfl⟩
        exact hL hx
      · rw [Set.mem_singleton_iff] at hx; subst hx
        exact IntermediateField.subset_adjoin k _ ⟨Sum.inr (), rfl⟩
    have h_step_hyp_44910 : ∀ P : S.R, P ∈ S.I ↔ aeval sumDef_200 P = 0 := fun P => by
      rw [← hy0]; exact RingHom.mem_ker
    have h_step_hyp_57058 : ∀ P : S.R, P ∈ S.I ↔ aeval y P = 0 := fun P => by
      rw [← hy]; exact RingHom.mem_ker
    have hprim : ∀ i, ∃ P Q : MvPolynomial (S.ι ⊕ Unit) k, bind₁ G Q ∉ S.I ∧
        bind₁ G Q * X i - bind₁ G P ∈ S.I := by
      intro i
      obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.1 (h_mem_hyp_2660 i)
      rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
      obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hr
      obtain ⟨Q, rfl⟩ := (AlgHom.mem_range _).1 hs
      by_cases hQ : aeval (fun j => aeval sumDef_200 (G j)) Q = 0
      · refine ⟨0, 1, ?_, ?_⟩
        · rw [h_step_hyp_44910]; simp
        · rw [h_step_hyp_44910]; simp [hrs, hQ]
      · refine ⟨P, Q, ?_, ?_⟩
        · rw [h_step_hyp_44910, MvPolynomial.aeval_bind₁]; exact hQ
        · rw [h_step_hyp_44910, map_sub, map_mul, MvPolynomial.aeval_bind₁, MvPolynomial.aeval_bind₁,
            aeval_X, hrs]
          field_simp
          ring
    obtain ⟨hO, h_mem_hyp_2612, h_step_hyp_49848⟩ := h_mem_hyp_3636
    have h_step_hyp_55358 : ∀ P : S.R, aeval y P ∈ O := polynomial_rings_mem_of_mvpoly_poly_lem_196 O hO h_mem_hyp_2612
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ (Ω'' : Type) [Field Ω''] [Algebra k Ω''] (y : S.ι → Ω'') (p : Polynomial S.R),
        p.eval₂ (aeval (S.matrix_linear_exists_lem_20 y)).toRingHom (aeval y θ) =
          aeval y (p.eval₂ (bind₁ S.F).toRingHom θ) := by
      intro Ω'' _ _ y p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp only [Polynomial.eval₂_add, hp, hq, map_add]
      | monomial n a =>
        simp only [Polynomial.eval₂_monomial, map_mul, map_pow, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_bind₁]
        rfl
    have h_step_hyp_61292 : χ.eval₂ (bind₁ S.F).toRingHom θ ∈ S.I := by
      rw [h_step_hyp_44910, ← matrix_linear_eq_of_mvpoly_poly_lem_12 K0 sumDef_200 χ]
      obtain ⟨e, he, mvpoly_poly_coeff_eq_lem_106⟩ := hP K0 (S.matrix_linear_exists_lem_20 sumDef_200) h_ne_zero_hyp_1506.ge
      rw [← Polynomial.eval_map, mvpoly_poly_coeff_eq_lem_106, Polynomial.eval_prod]
      exact Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 ⟨h_step_hyp_60556, rfl⟩)
        (by rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_pow (he sumDef_200 h_step_hyp_60556).1.ne'])
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : χ.eval₂ (aeval (S.matrix_linear_exists_lem_20 y)).toRingHom (aeval y θ) = 0 := by
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact (h_step_hyp_57058 _).1 h_step_hyp_61292
    obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
      (m := S.d ^ S.n) (n := S.d ^ S.n - 1) χ (Polynomial.derivative χ) h_finrank_le_hyp_42.le
      ((Polynomial.natDegree_derivative_le χ).trans (by rw [h_finrank_le_hyp_42])) (Or.inl val_fld_4070.ne')
    have h2 := congrArg (Polynomial.eval₂ (aeval (S.matrix_linear_exists_lem_20 y)).toRingHom (aeval y θ)) hpq
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      witt_subspace_prop_of_mvpoly_poly_lem_138, zero_mul, zero_add] at h2
    have h_val_hyp_224 : O.valuation ((aeval (S.matrix_linear_exists_lem_20 y)).toRingHom
        (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1))) = 1 := by
      have h3 : (aeval (S.matrix_linear_exists_lem_20 y)).toRingHom
          (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1)) =
          aeval y (bind₁ S.F
            (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1))) := by
        rw [MvPolynomial.aeval_bind₁]; rfl
      rw [h3]
      refine le_antisymm ((O.valuation_le_one_iff _).2 (h_step_hyp_55358 _)) ?_
      rw [← not_lt, ← h_step_hyp_49848]
      exact hΔ
    have h_eq_hyp_6104 : O.valuation ((Polynomial.derivative χ).eval₂ (aeval (S.matrix_linear_exists_lem_20 y)).toRingHom
        (aeval y θ)) = 1 := by
      have ha : (Polynomial.derivative χ).eval₂ (aeval (S.matrix_linear_exists_lem_20 y)).toRingHom (aeval y θ) ∈ O := by
        rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact h_step_hyp_55358 _
      have hb : q.eval₂ (aeval (S.matrix_linear_exists_lem_20 y)).toRingHom (aeval y θ) ∈ O := by
        rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact h_step_hyp_55358 _
      have hab := congrArg O.valuation h2
      rw [map_mul, h_val_hyp_224] at hab
      refine le_antisymm ((O.valuation_le_one_iff _).2 ha) ?_
      calc (1 : _) = _ := hab.symm
        _ ≤ _ := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hb)
    have hV := artin_galois_prop_of_poly_deriv_lem_2 O E v core_arithmetic_eq_lem_15176 (χ.map (aeval (S.matrix_linear_exists_lem_20 y)).toRingHom) (h_step_hyp_18768.map _)
      (fun i => ⟨?_, ?_⟩) (θ := aeval y θ) (by rw [Polynomial.eval_map]; exact witt_subspace_prop_of_mvpoly_poly_lem_138)
      (by rw [Polynomial.derivative_map, Polynomial.eval_map]; exact h_eq_hyp_6104)
    rotate_left
    · rw [Polynomial.coeff_map]
      exact hE (IntermediateField.algebra_adjoin_le_adjoin k _
        (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩))
    · rw [Polynomial.coeff_map]
      have h3 : (aeval (S.matrix_linear_exists_lem_20 y)).toRingHom (χ.coeff i) = aeval y (bind₁ S.F (χ.coeff i)) := by
        rw [MvPolynomial.aeval_bind₁]; rfl
      rw [h3]; exact h_step_hyp_55358 _
    have hfy : S.polynomialRingsDef_528 y ≤ E ⊔ IntermediateField.adjoin k {aeval y θ} := by
      rw [ArtinGaloisNs1976.polynomialRingsDef_528, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      obtain ⟨P, Q, hQ, hPQ⟩ := hprim i
      have h_step_hyp_38968 : aeval y (bind₁ G Q) ≠ 0 := fun h0 => hQ ((h_step_hyp_57058 _).2 h0)
      have h_eq_hyp_7180 := (h_step_hyp_57058 _).1 hPQ
      rw [map_sub, map_mul, aeval_X, sub_eq_zero] at h_eq_hyp_7180
      have h_iff_hyp_24 : ∀ R : MvPolynomial (S.ι ⊕ Unit) k,
          aeval y (bind₁ G R) ∈ E ⊔ IntermediateField.adjoin k {aeval y θ} := by
        intro R
        rw [MvPolynomial.aeval_bind₁]
        have hsub : Algebra.adjoin k (Set.range fun j => aeval y (G j)) ≤
            (E ⊔ IntermediateField.adjoin k {aeval y θ}).toSubalgebra := by
          refine Algebra.adjoin_le ?_
          rintro _ ⟨j, rfl⟩
          rcases j with j | u
          · exact (le_sup_left : E ≤ _) (hE (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩))
          · exact (le_sup_right : IntermediateField.adjoin k {aeval y θ} ≤ _)
              (IntermediateField.mem_adjoin_simple_self k _)
        exact hsub (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨R, rfl⟩)
      have : y i = aeval y (bind₁ G P) / aeval y (bind₁ G Q) := by
        rw [eq_div_iff h_step_hyp_38968, mul_comm]; exact h_eq_hyp_7180
      rw [this]
      exact div_mem (h_iff_hyp_24 P) (h_iff_hyp_24 Q)
    intro a ha
    exact hV a (sup_le le_sup_left hfy ha)

theorem PolynomialRingsStruct208 (l : ℕ) (θ : S.R) : ∃ g' : S.R, ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] (z : S.ι → Ω), S.ArtinGaloisNs2186 z →
      (aeval z g' ≠ 0 ↔ ∀ y, S.ArtinGaloisNs2186 y → S.matrix_linear_exists_lem_20^[l] y = z → aeval y θ ≠ 0) := by
  classical
  obtain ⟨χ, -, -, hχ⟩ := S.poly_nat_deg_prod_mem_lem_4 hS l θ
  refine ⟨χ.coeff 0, fun Ω _ _ _ z hz => ?_⟩
  have hex : ∀ y : S.ι → Ω, S.ArtinGaloisNs2186 y → ∃ e, 0 < e ∧ e ≤ S.d ^ (l * S.n) ∧ S.Loc l (polyIdealPrimeDef k y) e ∧
      ∀ e', S.Loc l (polyIdealPrimeDef k y) e' → e' = e := fun y hy =>
    S.polynomial_rings_exists_of_ideal_prime_lem_4 hS l (RingHom.ker_isPrime (aeval y : S.R →ₐ[k] Ω)) hy
  let e : (S.ι → Ω) → ℕ := fun y => if h : S.ArtinGaloisNs2186 y then Classical.choose (hex y h) else 0
  have he : ∀ y, S.ArtinGaloisNs2186 y → 0 < e y ∧ S.Loc l (polyIdealPrimeDef k y) (e y) := by
    intro y hy
    simp only [e, dif_pos hy]
    exact ⟨(Classical.choose_spec (hex y hy)).1, (Classical.choose_spec (hex y hy)).2.2.1⟩
  have h1 := hχ Ω z e hz fun y hy _ => (he y hy).2
  have h2 : aeval z (χ.coeff 0) = ∏ y ∈ (S.abs_eq_lem_744 l z).toFinset, (0 - aeval y θ) ^ e y := by
    have h3 := congrArg (fun p => Polynomial.coeff p 0) h1
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h3
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h3
    exact h3
  rw [h2, Finset.prod_ne_zero_iff]
  constructor
  · intro h y hy hyz h0
    have hm : y ∈ (S.abs_eq_lem_744 l z).toFinset := by simp [hy, hyz]
    exact h y hm (by rw [h0, sub_zero, zero_pow (he y hy).1.ne'])
  · intro h y hm
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hm
    exact pow_ne_zero _ (by rw [zero_sub, neg_ne_zero]; exact h y hm.1 hm.2)

theorem polynomial_rings_iff_lem_212 {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) (l : ℕ) :
    S.GeneralPosition (S.matrix_linear_exists_lem_20^[l] y) ↔ S.GeneralPosition y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply, ih h.matrix_linear_exists_lem_20, S.polynomial_rings_iff_lem_516 h]

theorem ncard_abs_ne_zero_lem_6 [IsAlgClosed Ω] {Δ : S.R} (h_step_hyp_31388 : ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] (z : S.ι → Ω), S.ArtinGaloisNs2186 z → aeval z Δ ≠ 0 →
      {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20 y = z}.ncard = S.d ^ S.n)
    (z : S.ι → Ω) (j : ℕ) :
    S.d ^ S.n * {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[j] y = z ∧ aeval y Δ ≠ 0}.ncard ≤
      {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[j + 1] y = z}.ncard := by
  classical
  have hT : {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[j] y = z ∧ aeval y Δ ≠ 0}.Finite :=
    (S.abs_eq_lem_744 j z).subset fun y hy => ⟨hy.1, hy.2.1⟩
  rw [Set.ncard_eq_toFinset_card _ hT, Set.ncard_eq_toFinset_card _ (S.abs_eq_lem_744 (j + 1) z)]
  have hcard : ∀ w ∈ hT.toFinset, ((S.abs_eq_lem_744 1 w).toFinset).card = S.d ^ S.n := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    rw [← Set.ncard_eq_toFinset_card _ (S.abs_eq_lem_744 1 w)]
    exact h_step_hyp_31388 Ω w hw.1 hw.2.2
  calc S.d ^ S.n * hT.toFinset.card
      = ∑ w ∈ hT.toFinset, ((S.abs_eq_lem_744 1 w).toFinset).card := by
        rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (hT.toFinset.biUnion fun w => (S.abs_eq_lem_744 1 w).toFinset).card := by
        rw [Finset.card_biUnion]
        intro w _ w' _ coeff_ne_zero_of_val_lem
        rw [Function.onFun, Finset.disjoint_left]
        intro y hy hy'
        simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hy hy'
        exact coeff_ne_zero_of_val_lem (hy.2.symm.trans hy'.2)
    _ ≤ _ := by
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hy ⊢
        obtain ⟨w, hw, hy1, hy2⟩ := hy
        refine ⟨hy1, ?_⟩
        rw [Function.iterate_one] at hy2
        rw [Function.iterate_succ_apply, hy2]
        exact hw.2.1

theorem ncard_abs_ne_zero_lem (P : S.R) (z : S.ι → Ω) (j : ℕ) :
    {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[j] y = z}.ncard =
    {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[j] y = z ∧ aeval y P ≠ 0}.ncard +
      {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[j] y = z ∧ aeval y P = 0}.ncard := by
  have hd : Disjoint {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[j] y = z ∧ aeval y P ≠ 0}
      {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[j] y = z ∧ aeval y P = 0} := by
    rw [Set.disjoint_left]
    intro y h1 h2
    exact h1.2.2 h2.2.2
  rw [← Set.ncard_union_eq hd ((S.abs_eq_lem_744 j z).subset fun y hy => ⟨hy.1, hy.2.1⟩)
    ((S.abs_eq_lem_744 j z).subset fun y hy => ⟨hy.1, hy.2.1⟩)]
  congr 1
  ext y
  simp only [Set.mem_union, Set.mem_setOf_eq]
  by_cases h : aeval y P = 0 <;> simp [h]

theorem NcardAbsStruct18 {g : S.R} (hg : g ∉ S.I) : ∃ g' ∉ S.I, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (z : S.ι → Ω) (i : ℕ), S.ArtinGaloisNs2186 z → aeval z g' ≠ 0 →
      S.d ^ (i * S.n) ≤ 2 * {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[i] y = z ∧ aeval y g ≠ 0}.ncard := by
  classical
  obtain ⟨Δ, hΔ, h_step_hyp_31388, -, -⟩ := S.IdealPrimeNcardStruct hS
  obtain ⟨C1, val_fld_5610⟩ := S.NcardAbsStruct8 hΔ
  obtain ⟨ArtinGaloisNs674, val_fld_1540⟩ := S.NcardAbsStruct8 hg
  have hθ : Δ * g ∉ S.I := fun h => (S.prime.mem_or_mem h).elim hΔ hg
  choose G hG using fun l => S.PolynomialRingsStruct208 hS l (Δ * g)
  set m := 2 * C1 + ArtinGaloisNs674 + 1 with hm
  refine ⟨∏ l ∈ Finset.range m, G l, ?_, ?_⟩
  · intro hI
    obtain ⟨h_lt_hyp_268, _, _, sumDef_200, hy0, -⟩ := S.prod_eq_zero_of_coeff_lem
    let z : S.ι → AlgebraicClosure h_lt_hyp_268 := algebraMap h_lt_hyp_268 (AlgebraicClosure h_lt_hyp_268) ∘ sumDef_200
    have hz : polyIdealPrimeDef k z = S.I := by
      have h_ne_zero_hyp_98 : polyIdealPrimeDef k sumDef_200 = S.I := hy0
      rw [← h_ne_zero_hyp_98]
      ext P
      simp only [polyIdealPrimeDef, RingHom.mem_ker, z]
      exact (MvPolynomial.aeval_algebraMap_eq_zero_iff_of_injective (R := k) (A := h_lt_hyp_268)
        (B := AlgebraicClosure h_lt_hyp_268) (h := (algebraMap h_lt_hyp_268 (AlgebraicClosure h_lt_hyp_268)).injective))
    have h0 : aeval z (∏ l ∈ Finset.range m, G l) = 0 := by
      have : (∏ l ∈ Finset.range m, G l) ∈ polyIdealPrimeDef k z := by rw [hz]; exact hI
      exact RingHom.mem_ker.mp this
    rw [map_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨l, -, hl⟩ := h0
    refine ((hG l (AlgebraicClosure h_lt_hyp_268) z hz.ge).mpr fun y hy hyz => ?_) hl
    have hgy : polyIdealPrimeDef k y = S.I := (S.polynomial_rings_iff_lem_212 hS hy l).mp (by rw [hyz]; exact hz)
    intro h
    have hmem : Δ * g ∈ polyIdealPrimeDef k y := RingHom.mem_ker.mpr h
    rw [hgy] at hmem
    exact hθ hmem
  · intro Ω _ _ _ z i hz hg'
    rw [map_prod, Finset.prod_ne_zero_iff] at hg'
    have h_step_hyp_47216 : ∀ j < m, ∀ y, S.ArtinGaloisNs2186 y → S.matrix_linear_exists_lem_20^[j] y = z → aeval y Δ ≠ 0 ∧ aeval y g ≠ 0 := by
      intro j hj y hy hyz
      have := (hG j Ω z hz).mp (hg' j (Finset.mem_range.mpr hj)) y hy hyz
      rw [map_mul] at this
      exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
    have core_arithmetic_eq_lem_7230 : ∀ (P : S.R) j, (∀ y, S.ArtinGaloisNs2186 y → S.matrix_linear_exists_lem_20^[j] y = z → aeval y P ≠ 0) →
        {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[j] y = z ∧ aeval y P ≠ 0} = {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[j] y = z} := by
      intro P j h
      ext y
      exact ⟨fun h' => ⟨h'.1, h'.2.1⟩, fun h' => ⟨h'.1, h'.2, h y h'.1 h'.2⟩⟩
    have has_deriv_eq_lem_62 : (2 : ℝ) ≤ S.d := by exact_mod_cast S.two_le
    have core_arithmetic_exists_lem_828 : (0 : ℝ) < S.d := by linarith
    set r : ℝ := (S.d : ℝ)⁻¹ with hr
    have hr0 : 0 ≤ r := inv_nonneg.mpr core_arithmetic_exists_lem_828.le
    have h_le_hyp_7764 : 2 * r ≤ 1 := by
      rw [hr, ← div_eq_mul_inv, div_le_one core_arithmetic_exists_lem_828]
      exact has_deriv_eq_lem_62
    have h_prod_le_hyp_18 : ∀ j : ℕ, (S.d : ℝ) ^ j * r ^ j = 1 := fun j => by
      rw [← mul_pow, hr, mul_inv_cancel₀ core_arithmetic_exists_lem_828.ne', one_pow]
    have hX : ∀ j : ℕ, (S.d : ℝ) ^ ((j + 1) * S.n) = (S.d : ℝ) ^ S.n * (S.d : ℝ) ^ (j * S.n) := by
      intro j
      rw [add_mul, one_mul, pow_add, mul_comm]
    have h_step_hyp_23802 : ∀ (P : S.R) (C : ℕ),
        (∀ (u : ℕ), {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[u] y = z ∧ aeval y P = 0}.ncard * S.d ^ u ≤
          C * S.d ^ (u * S.n)) → ∀ j : ℕ,
        ({y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[j] y = z ∧ aeval y P = 0}.ncard : ℝ) ≤
          C * (S.d : ℝ) ^ (j * S.n) * r ^ j := by
      intro P C hC j
      have h1 : ({y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[j] y = z ∧ aeval y P = 0}.ncard : ℝ) * (S.d : ℝ) ^ j ≤
          C * (S.d : ℝ) ^ (j * S.n) := by exact_mod_cast hC j
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 j)
      rw [mul_assoc, h_prod_le_hyp_18, mul_one] at h2
      exact h2
    have hb1 := h_step_hyp_23802 Δ C1 fun u => val_fld_5610 Ω u z
    have hb2 := h_step_hyp_23802 g ArtinGaloisNs674 fun u => val_fld_1540 Ω u z
    have core_arithmetic_exists_lem_630 : ∀ j : ℕ, (S.d : ℝ) ^ S.n * ({y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[j] y = z}.ncard -
        {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[j] y = z ∧ aeval y Δ = 0}.ncard : ℝ) ≤
          {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[j + 1] y = z}.ncard := by
      intro j
      have h1 := S.ncard_abs_ne_zero_lem_6 hS h_step_hyp_31388 z j
      have h2 := S.ncard_abs_ne_zero_lem hS Δ z j
      have h3 : (S.d : ℝ) ^ S.n * ({y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[j] y = z ∧ aeval y Δ ≠ 0}.ncard : ℝ) ≤
          {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[j + 1] y = z}.ncard := by exact_mod_cast h1
      have h4 : ({y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[j] y = z}.ncard : ℝ) =
          {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[j] y = z ∧ aeval y Δ ≠ 0}.ncard +
            {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[j] y = z ∧ aeval y Δ = 0}.ncard := by exact_mod_cast h2
      rw [h4, add_sub_cancel_right]
      exact h3
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ j ≤ m, S.d ^ (j * S.n) ≤ {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[j] y = z}.ncard := by
      intro j
      induction j with
      | zero =>
        intro _
        have : {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[0] y = z} = {z} := by
          ext y
          simp only [Function.iterate_zero, id, Set.mem_setOf_eq, Set.mem_singleton_iff]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hz, h⟩⟩
        rw [this, Set.ncard_singleton, zero_mul, pow_zero]
      | succ j ih =>
        intro hj
        have h1 := S.ncard_abs_ne_zero_lem_6 hS h_step_hyp_31388 z j
        rw [core_arithmetic_eq_lem_7230 Δ j fun y hy hyz => (h_step_hyp_47216 j (by omega) y hy hyz).1] at h1
        calc S.d ^ ((j + 1) * S.n) = S.d ^ S.n * S.d ^ (j * S.n) := by
              rw [add_mul, one_mul, pow_add, mul_comm]
          _ ≤ S.d ^ S.n * {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[j] y = z}.ncard :=
              Nat.mul_le_mul_left _ (ih (by omega))
          _ ≤ _ := h1
    have h_step_hyp_34514 : ∀ t : ℕ,
        (S.d : ℝ) ^ ((m + t) * S.n) * (1 - 2 * C1 * r ^ m + 2 * C1 * r ^ (m + t)) ≤
        {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[m + t] y = z}.ncard := by
      intro t
      induction t with
      | zero =>
        have := polynomial_rings_le_of_mvpoly_poly_lem_152 m le_rfl
        rw [add_zero]
        have h' : ((S.d ^ (m * S.n) : ℕ) : ℝ) ≤ {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[m] y = z}.ncard := by
          exact_mod_cast this
        push_cast at h'
        linarith
      | succ t ih =>
        have hs := core_arithmetic_exists_lem_630 (m + t)
        have hb := hb1 (m + t)
        rw [← add_assoc, hX, pow_succ r (m + t)]
        have h_exists_hyp_264 : (0 : ℝ) ≤ (S.d : ℝ) ^ S.n := pow_nonneg core_arithmetic_exists_lem_828.le _
        have h_le_hyp_13642 : (0 : ℝ) ≤ (S.d : ℝ) ^ ((m + t) * S.n) := pow_nonneg core_arithmetic_exists_lem_828.le _
        have e1 := mul_le_mul_of_nonneg_left ih h_exists_hyp_264
        have e2 := mul_le_mul_of_nonneg_left hb h_exists_hyp_264
        have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_left h_le_hyp_7764
          (mul_nonneg (mul_nonneg (mul_nonneg h_exists_hyp_264 h_le_hyp_13642) (Nat.cast_nonneg C1))
            (pow_nonneg hr0 (m + t)))
        nlinarith [e1, e2, matrix_linear_eq_lem_9940, hs]
    have h_eq_hyp_1326 : (S.d : ℝ) ^ (i * S.n) ≤
        2 * {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[i] y = z ∧ aeval y g ≠ 0}.ncard := by
      have mvpoly_poly_submodule_exists_lem_6 : ({y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[i] y = z}.ncard : ℝ) =
          {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[i] y = z ∧ aeval y g ≠ 0}.ncard +
            {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[i] y = z ∧ aeval y g = 0}.ncard := by
        exact_mod_cast S.ncard_abs_ne_zero_lem hS g z i
      have h_le_hyp_13642 : (0 : ℝ) ≤ (S.d : ℝ) ^ (i * S.n) := pow_nonneg core_arithmetic_exists_lem_828.le _
      rcases lt_or_ge i m with hi | hi
      · rw [core_arithmetic_eq_lem_7230 g i fun y hy hyz => (h_step_hyp_47216 i hi y hy hyz).2]
        have : ((S.d ^ (i * S.n) : ℕ) : ℝ) ≤ {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[i] y = z}.ncard := by
          exact_mod_cast polynomial_rings_le_of_mvpoly_poly_lem_152 i hi.le
        push_cast at this
        linarith
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
        have h1 := h_step_hyp_34514 t
        have h2 := hb2 (m + t)
        have hrm : r ^ (m + t) ≤ r ^ m := pow_le_pow_of_le_one hr0 (by linarith) (by omega)
        have h_le_hyp_2286 : 0 ≤ r ^ (m + t) := pow_nonneg hr0 _
        have hK : (2 * (2 * C1 + ArtinGaloisNs674) : ℝ) ≤ (S.d : ℝ) ^ m := by
          have h_le_hyp_4158 : (2 : ℝ) ^ m ≤ (S.d : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) has_deriv_eq_lem_62 m
          have hlt : (2 * C1 + ArtinGaloisNs674 : ℕ) < 2 ^ (2 * C1 + ArtinGaloisNs674) := Nat.lt_two_pow_self
          have hlt' : ((2 * C1 + ArtinGaloisNs674 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * C1 + ArtinGaloisNs674) := by exact_mod_cast hlt
          have : (2 : ℝ) ^ m = 2 * 2 ^ (2 * C1 + ArtinGaloisNs674) := by rw [hm, pow_succ, mul_comm]
          push_cast at hlt'
          nlinarith
        have hKr := mul_le_mul_of_nonneg_right hK (pow_nonneg hr0 m)
        rw [h_prod_le_hyp_18] at hKr
        have f1 := mul_le_mul_of_nonneg_left hrm (mul_nonneg (Nat.cast_nonneg ArtinGaloisNs674) h_le_hyp_13642)
        have f2 := mul_le_mul_of_nonneg_left hKr h_le_hyp_13642
        have linear_recurrence_eq_lem_228 := mul_nonneg (mul_nonneg h_le_hyp_13642 (Nat.cast_nonneg C1)) h_le_hyp_2286
        nlinarith [f1, f2, linear_recurrence_eq_lem_228, h1, h2, mvpoly_poly_submodule_exists_lem_6]
    exact_mod_cast h_eq_hyp_1326
theorem polynomial_rings_mem_lem_344 {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω} (hy : ∀ i, y i ∈ O)
    (P : S.R) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

theorem val_lt_lem_116 {O : ValuationSubring Ω} {a b c : Ω} (h₁ : O.valuation (a - b) < 1)
    (h₂ : O.valuation (c - b) < 1) : O.valuation (a - c) < 1 := by
  have : a - c = (a - b) - (c - b) := by ring
  rw [this]
  exact Valuation.map_sub_lt _ h₁ h₂

theorem val_lt_lem_82 {O : ValuationSubring Ω} (hO : Over k O) {y y' : S.ι → Ω}
    (hy : ∀ i, y i ∈ O) (hc : ∀ i, O.valuation (y' i - y i) < 1) (P : S.R) :
    O.valuation (aeval y' P - aeval y P) < 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have : aeval y' (p + q) - aeval y (p + q) =
        (aeval y' p - aeval y p) + (aeval y' q - aeval y q) := by
      simp only [map_add]; ring
    rw [this]
    exact Valuation.map_add_lt _ hp hq
  | mul_X p i hp =>
    have hy' : O.valuation (y' i) ≤ 1 := by
      have : y' i = (y' i - y i) + y i := by ring
      rw [this]
      exact (O.valuation_le_one_iff _).2 (add_mem (O.mem_of_valuation_le_one _ (hc i).le) (hy i))
    have hp1 : O.valuation (aeval y p) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (S.polynomial_rings_mem_lem_344 hS hO hy p)
    have : aeval y' (p * X i) - aeval y (p * X i) =
        (aeval y' p - aeval y p) * y' i + aeval y p * (y' i - y i) := by
      simp only [map_mul, aeval_X]; ring
    rw [this]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hy') hp
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hp1) (hc i)

theorem polynomial_rings_prop_of_ideal_val_lem {O : ValuationSubring Ω} {y y' : S.ι → Ω} {D : Ideal S.R} (h : IsMvpolyPolyPropPred34 O y D)
    (hc : ∀ i, O.valuation (y' i - y i) < 1) : IsMvpolyPolyPropPred34 O y' D := by
  obtain ⟨hO, hy, hD⟩ := h
  refine ⟨hO, fun i => ?_, fun P => ?_⟩
  · have : y' i = (y' i - y i) + y i := by ring
    rw [this]
    exact add_mem (O.mem_of_valuation_le_one _ (hc i).le) (hy i)
  · have hd := S.val_lt_lem_82 hS hO hy hc P
    rw [hD P]
    constructor
    · intro h1
      have : aeval y' P = (aeval y' P - aeval y P) + aeval y P := by ring
      rw [this]
      exact Valuation.map_add_lt _ hd h1
    · intro h1
      have : aeval y P = aeval y' P - (aeval y' P - aeval y P) := by ring
      rw [this]
      exact Valuation.map_sub_lt _ h1 hd

theorem polynomial_rings_prop_of_ideal_lem_28 {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : IsMvpolyPolyPropPred34 O y D) :
    IsMvpolyPolyPropPred34 O (S.matrix_linear_exists_lem_20 y) (S.push D) := by
  obtain ⟨hO, hy, hD⟩ := h
  refine ⟨hO, fun i => S.polynomial_rings_mem_lem_344 hS hO hy (S.F i), fun P => ?_⟩
  rw [push, Ideal.mem_comap, hD, aeval_bind₁]
  rfl

theorem polynomial_rings_prop_of_ideal_lem_10 {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : IsMvpolyPolyPropPred34 O y D)
    (n : ℕ) : IsMvpolyPolyPropPred34 O (S.matrix_linear_exists_lem_20^[n] y) (S.push^[n] D) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact S.polynomial_rings_prop_of_ideal_lem_28 hS ih

theorem val_lt_of_ideal_lem_4 {O : ValuationSubring Ω} {y y' : S.ι → Ω} {D : Ideal S.R} (h : IsMvpolyPolyPropPred34 O y D)
    (hc : ∀ i, O.valuation (y' i - y i) < 1) (n : ℕ) :
    ∀ i, O.valuation (S.matrix_linear_exists_lem_20^[n] y' i - S.matrix_linear_exists_lem_20^[n] y i) < 1 := by
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨hO, hy, -⟩ := S.polynomial_rings_prop_of_ideal_lem_10 hS h n
    exact S.val_lt_lem_82 hS hO hy ih (S.F i)

theorem abs_iff_lem_80 {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) (n : ℕ) : S.ArtinGaloisNs2186 (S.matrix_linear_exists_lem_20^[n] y) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.matrix_linear_exists_lem_20

theorem ideal_abs_iff_lem {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) (n : ℕ) : S.GeneralPosition (S.matrix_linear_exists_lem_20^[n] y) ↔ S.GeneralPosition y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', S.polynomial_rings_iff_lem_516 (S.abs_iff_lem_80 hS h n), ih]

theorem polynomial_rings_prop_of_ideal_lem_36 {l l' e e' : ℕ} {D : Ideal S.R} (h : S.Loc l D e) (h' : S.Loc l' (S.push^[l] D) e') :
    S.Loc (l + l') D (e * e') := by
  intro Ω _ _ _ y O hy hc
  have h_step_hyp_20758 : S.ArtinGaloisNs2186 y := hy.ge
  have h_step_hyp_37132 : S.GeneralPosition (S.matrix_linear_exists_lem_20^[l] y) := (S.ideal_abs_iff_lem hS h_step_hyp_20758 l).2 hy
  have deriv_card_coeff_prop_lem : IsMvpolyPolyPropPred34 O (S.matrix_linear_exists_lem_20^[l] y) (S.push^[l] D) := S.polynomial_rings_prop_of_ideal_lem_10 hS hc l
  have hB := h' Ω (S.matrix_linear_exists_lem_20^[l] y) O h_step_hyp_37132 deriv_card_coeff_prop_lem
  obtain ⟨hO, h_mem_hyp_2612, hD⟩ := hc
  have h_finite_hyp_14 : (S.sum_ne_zero_of_abs_lem O (l + l') y).Finite := by
    refine (S.abs_eq_lem_744 (l + l') (S.matrix_linear_exists_lem_20^[l + l'] y)).subset fun y' hy' => ?_
    simp only [sum_ne_zero_of_abs_lem, Set.mem_ofPred_eq] at hy' ⊢
    exact ⟨hy'.1, hy'.2.1⟩
  have h_supp_finite_hyp_4 : (S.sum_ne_zero_of_abs_lem O l' (S.matrix_linear_exists_lem_20^[l] y)).Finite := by
    refine (S.abs_eq_lem_744 l' (S.matrix_linear_exists_lem_20^[l'] (S.matrix_linear_exists_lem_20^[l] y))).subset fun y' hy' => ?_
    simp only [sum_ne_zero_of_abs_lem, Set.mem_ofPred_eq] at hy' ⊢
    exact ⟨hy'.1, hy'.2.1⟩
  have h_step_hyp_28920 : ∀ x : S.ι → Ω, S.matrix_linear_exists_lem_20^[l + l'] x = S.matrix_linear_exists_lem_20^[l'] (S.matrix_linear_exists_lem_20^[l] x) := fun x => by
    rw [add_comm, Function.iterate_add_apply]
  classical
  rw [Set.ncard_eq_toFinset_card _ h_finite_hyp_14,
    Finset.card_eq_sum_card_fiberwise (f := S.matrix_linear_exists_lem_20^[l]) (t := h_supp_finite_hyp_4.toFinset)]
  · rw [Finset.sum_const_nat (m := e), ← Set.ncard_eq_toFinset_card _ h_supp_finite_hyp_4, hB, mul_comm]
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    simp only [sum_ne_zero_of_abs_lem, Set.mem_ofPred_eq] at hw
    obtain ⟨hw1, core_arithmetic_exists_lem_718, h_le_hyp_7358⟩ := hw
    have h_step_hyp_53724 : S.GeneralPosition w := by
      rw [← S.ideal_abs_iff_lem hS hw1 l', core_arithmetic_exists_lem_718]
      exact (S.ideal_abs_iff_lem hS (S.abs_iff_lem_80 hS h_step_hyp_20758 l) l').2 h_step_hyp_37132
    obtain ⟨y'', h_step_hyp_33872, h_step_hyp_54098, h_step_hyp_13142⟩ := S.val_exists_lem_166 l h_step_hyp_53724 O hO y h_mem_hyp_2612
      (fun P hP => by
        have : aeval y P = 0 := by
          have hP' : P ∈ polyIdealPrimeDef k y := hy.ge hP
          exact hP'
        rw [this, map_zero]; exact zero_lt_one)
      (fun i => by rw [Valuation.map_sub_swap]; exact h_le_hyp_7358 i)
    have h_step_hyp_35880 : S.GeneralPosition y'' := (S.ideal_abs_iff_lem hS h_step_hyp_33872 l).1 (h_step_hyp_54098 ▸ h_step_hyp_53724)
    have h_step_hyp_8926 : IsMvpolyPolyPropPred34 O y'' D := S.polynomial_rings_prop_of_ideal_val_lem hS ⟨hO, h_mem_hyp_2612, hD⟩ h_step_hyp_13142
    have hL := h Ω y'' O h_step_hyp_35880 h_step_hyp_8926
    rw [← hL, ← Set.ncard_coe_finset]
    congr 1
    ext y'
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, sum_ne_zero_of_abs_lem, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, -, h3⟩, h4⟩
      exact ⟨h1, h4.trans h_step_hyp_54098.symm, fun i => S.val_lt_lem_116 hS (h3 i) (h_step_hyp_13142 i)⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, ?_, fun i => ?_⟩, h2.trans h_step_hyp_54098⟩
      · rw [h_step_hyp_28920, h_step_hyp_28920, h2, h_step_hyp_54098, core_arithmetic_exists_lem_718]
      · have : y' i - y i = (y' i - y'' i) + (y'' i - y i) := by ring
        rw [this]
        exact Valuation.map_add_lt _ (h3 i) (h_step_hyp_13142 i)
  · intro y' hy'
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hy' ⊢
    simp only [sum_ne_zero_of_abs_lem, Set.mem_ofPred_eq] at hy' ⊢
    obtain ⟨h1, h2, h3⟩ := hy'
    refine ⟨S.abs_iff_lem_80 hS h1 l, ?_, S.val_lt_of_ideal_lem_4 hS ⟨hO, h_mem_hyp_2612, hD⟩ h3 l⟩
    rw [← h_step_hyp_28920, ← h_step_hyp_28920, h2]
omit hS in
theorem val_iff_lem_184 {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [← A.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hx), inv_inv]
    simp [hx]

omit hS in
theorem polynomial_rings_iff_of_val_lem_2 (O : ValuationSubring Ω) {K : Type} [Field K] (ρ : O →+* K)
    (hρ : ∀ a : O, ρ a = 0 ↔ O.valuation (a : Ω) < 1) (MatrixLinearNs1792 : ValuationSubring K) :
    ∃ O' : ValuationSubring Ω, O' ≤ O ∧ ∀ a : O, ((a : Ω) ∈ O' ↔ ρ a ∈ MatrixLinearNs1792) := by
  have hmem : ∀ a : O, ((a : Ω) ∈ (MatrixLinearNs1792.toSubring.comap ρ).map O.subtype ↔ ρ a ∈ MatrixLinearNs1792) := by
    intro a
    constructor
    · rintro ⟨b, hb, hba⟩
      have : b = a := Subtype.ext hba
      subst this
      exact hb
    · intro ha
      exact ⟨a, ha, rfl⟩
  have witt_subspace_eq_zero_lem_174 : ∀ a : O, (a : Ω)⁻¹ ∉ O → ρ a = 0 := fun a ha =>
    (hρ a).2 ((val_iff_lem_184 O a).2 (Or.inr ha))
  refine ⟨{ toSubring := (MatrixLinearNs1792.toSubring.comap ρ).map O.subtype, mem_or_inv_mem' := ?_ }, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ O
    · by_cases hx' : x⁻¹ ∈ O
      · by_cases h0 : x = 0
        · left
          subst h0
          exact (MatrixLinearNs1792.toSubring.comap ρ).map O.subtype |>.zero_mem
        · rcases MatrixLinearNs1792.mem_or_inv_mem (ρ ⟨x, hx⟩) with h | h
          · left
            exact (hmem ⟨x, hx⟩).2 h
          · right
            refine (hmem ⟨x⁻¹, hx'⟩).2 ?_
            have hm : ρ ⟨x, hx⟩ * ρ ⟨x⁻¹, hx'⟩ = 1 := by
              rw [← map_mul, ← map_one ρ]
              congr 1
              exact Subtype.ext (mul_inv_cancel₀ h0)
            rwa [eq_inv_of_mul_eq_one_right hm]
      · left
        refine (hmem ⟨x, hx⟩).2 ?_
        rw [witt_subspace_eq_zero_lem_174 ⟨x, hx⟩ hx']
        exact MatrixLinearNs1792.zero_mem
    · right
      have hx' : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
      refine (hmem ⟨x⁻¹, hx'⟩).2 ?_
      rw [witt_subspace_eq_zero_lem_174 ⟨x⁻¹, hx'⟩ (by simpa using hx)]
      exact MatrixLinearNs1792.zero_mem
  · rintro x ⟨b, -, rfl⟩
    exact b.2
  · exact hmem

omit hS in
theorem val_iff_lem_294 (O O' : ValuationSubring Ω) {K : Type} [Field K] (ρ : O →+* K)
    (hρ : ∀ a : O, ρ a = 0 ↔ O.valuation (a : Ω) < 1) (MatrixLinearNs1792 : ValuationSubring K) (hle : O' ≤ O)
    (hmem : ∀ a : O, ((a : Ω) ∈ O' ↔ ρ a ∈ MatrixLinearNs1792)) (a : O) :
    O'.valuation (a : Ω) < 1 ↔ MatrixLinearNs1792.valuation (ρ a) < 1 := by
  rw [val_iff_lem_184, val_iff_lem_184]
  by_cases hb : (a : Ω)⁻¹ ∈ O
  · by_cases h0 : (a : Ω) = 0
    · have : a = 0 := Subtype.ext h0
      simp [this]
    · have hm : ρ a * ρ ⟨_, hb⟩ = 1 := by
        rw [← map_mul, ← map_one ρ]
        congr 1
        exact Subtype.ext (mul_inv_cancel₀ h0)
      have coeff_ne_zero_of_val_lem : ρ a ≠ 0 := left_ne_zero_of_mul_eq_one hm
      rw [← eq_inv_of_mul_eq_one_right hm, ← hmem ⟨_, hb⟩]
      simp [h0, coeff_ne_zero_of_val_lem]
  · have h1 : ρ a = 0 := (hρ a).2 ((val_iff_lem_184 O a).2 (Or.inr hb))
    simp only [h1, true_or, iff_true]
    exact Or.inr fun h => hb (hle h)


theorem polynomial_rings_le_of_ideal_prime_lem {l e e' : ℕ} {D D' : Ideal S.R} (hD : D.IsPrime) (hD' : D'.IsPrime) (hI : S.I ≤ D) (hle : D ≤ D')
    (h : S.Loc l D e) (h' : S.Loc l D' e') : e ≤ e' := by
  obtain ⟨Ω, _, _, _, y, hy⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem (k := k) S.prime
  have hgen : S.GeneralPosition y := hy
  obtain ⟨O, hO⟩ := ArtinGaloisNs3042.D.matrix_linear_eq_lem_3254 y hD (hy ▸ hI)
  obtain ⟨K, _, _, ρ, -, hc, hz, hac⟩ := ArtinGaloisNs3042.D.combinatoricsGraphDef_30 O hO.1
  have : IsAlgClosed K := hac ‹_›
  let c : k →+* O := (algebraMap k Ω).codRestrict O hO.1
  let ψ : S.R →+* O := MvPolynomial.eval₂Hom c fun i => ⟨y i, hO.2.1 i⟩
  let yb : S.ι → K := fun i => ρ ⟨y i, hO.2.1 i⟩
  have hψ : ∀ P : S.R, ((ψ P : O) : Ω) = aeval y P := by
    intro P
    have : O.subtype.comp ψ = (aeval y : S.R →ₐ[k] Ω).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, ψ, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C]
        rfl
      · intro i
        simp only [RingHom.comp_apply, ψ, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X]
        rfl
    exact congrArg (fun f : S.R →+* Ω => f P) this
  have h_step_hyp_61930 : ∀ P : S.R, ρ (ψ P) = aeval yb P := by
    intro P
    have : ρ.comp ψ = (aeval yb : S.R →ₐ[k] K).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, ψ, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C]
        exact hc r
      · intro i
        simp [ψ, yb]
    exact congrArg (fun f : S.R →+* K => f P) this
  have hyb : polyIdealPrimeDef k yb = D := by
    ext P
    simp only [polyIdealPrimeDef, RingHom.mem_ker]
    rw [← h_step_hyp_61930, hz, hψ]
    exact ((hO.2.2 P)).symm
  obtain ⟨MatrixLinearNs1792, h_eq_hyp_3968⟩ := ArtinGaloisNs3042.D.matrix_linear_eq_lem_3254 yb hD' (hyb ▸ hle)
  obtain ⟨O', h_step_hyp_42108, h_step_hyp_59012⟩ := polynomial_rings_iff_of_val_lem_2 O ρ hz MatrixLinearNs1792
  have h_eq_hyp_4800 : IsMvpolyPolyPropPred34 O' y D' := by
    refine ⟨fun r => (h_step_hyp_59012 ⟨_, hO.1 r⟩).2 ?_, fun i => (h_step_hyp_59012 ⟨_, hO.2.1 i⟩).2 (h_eq_hyp_3968.2.1 i), ?_⟩
    · have := hc r
      rw [this]
      exact h_eq_hyp_3968.1 r
    · intro P
      rw [← hψ, val_iff_lem_294 O O' ρ hz MatrixLinearNs1792 h_step_hyp_42108 h_step_hyp_59012, h_step_hyp_61930]
      exact h_eq_hyp_3968.2.2 P
  rw [← h Ω y O hgen hO, ← h' Ω y O' hgen h_eq_hyp_4800]
  refine Set.ncard_le_ncard ?_ ((S.abs_eq_lem_744 l (S.matrix_linear_exists_lem_20^[l] y)).subset ?_)
  · rintro y' ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i => ?_⟩
    have h4 := (val_iff_lem_184 O _).1 (h3 i)
    exact (val_iff_lem_184 O' _).2 (h4.imp id fun h hm => h (h_step_hyp_42108 hm))
  · rintro y' ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
theorem ncard_abs_exists_lem_4 [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.ArtinGaloisNs2186 z) : ∃ y e, S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[l] y = z ∧
    S.Loc l (polyIdealPrimeDef k y) e ∧ S.d ^ (l * S.n) ≤ e * {y | S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[l] y = z}.ncard := by
  classical
  set s := (S.abs_eq_lem_744 l z).toFinset with hs
  let mvpolyPolyMvpolyDef_202 : (S.ι → Ω) → ℕ := fun y => if h : S.ArtinGaloisNs2186 y then
    Classical.choose (S.polynomial_rings_exists_of_ideal_prime_lem_4 hS l (RingHom.ker_isPrime _) h) else 0
  have h_step_hyp_43492 : ∀ y, S.ArtinGaloisNs2186 y → S.Loc l (polyIdealPrimeDef k y) (mvpolyPolyMvpolyDef_202 y) := by
    intro y hy
    have := Classical.choose_spec (S.polynomial_rings_exists_of_ideal_prime_lem_4 hS l (RingHom.ker_isPrime _) hy)
    simp only [mvpolyPolyMvpolyDef_202, hy, ↓reduceDIte]
    exact this.2.2.1
  obtain ⟨χ, h_step_hyp_57550, h_step_hyp_23934, hχ⟩ := S.poly_nat_deg_prod_mem_lem_4 hS l 0
  have mvpoly_poly_coeff_eq_lem_106 := hχ Ω z mvpolyPolyMvpolyDef_202 hz (fun y hy _ => h_step_hyp_43492 y hy)
  have hsum : ∑ y ∈ s, mvpolyPolyMvpolyDef_202 y = S.d ^ (l * S.n) := by
    have h1 := congrArg Polynomial.natDegree mvpoly_poly_coeff_eq_lem_106
    rw [h_step_hyp_57550.natDegree_map, h_step_hyp_23934] at h1
    simp only [map_zero, sub_zero, Finset.prod_pow_eq_pow_sum,
      Polynomial.natDegree_X_pow] at h1
    rw [← hs] at h1
    exact h1.symm
  have hpos : 0 < S.d ^ (l * S.n) := pow_pos (by have := S.two_le; omega) _
  have coeff_ne_zero_of_val_lem : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    rw [h, Finset.sum_empty] at hsum
    omega
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image s mvpolyPolyMvpolyDef_202 coeff_ne_zero_of_val_lem
  have hy' : S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[l] y = z := by simpa [hs] using hy
  refine ⟨y, mvpolyPolyMvpolyDef_202 y, hy'.1, hy'.2, h_step_hyp_43492 y hy'.1, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ (S.abs_eq_lem_744 l z), ← hs, ← hsum, mul_comm]
  calc ∑ y ∈ s, mvpolyPolyMvpolyDef_202 y ≤ ∑ _y ∈ s, mvpolyPolyMvpolyDef_202 y := Finset.sum_le_sum hmax
    _ = s.card * mvpolyPolyMvpolyDef_202 y := by rw [Finset.sum_const, smul_eq_mul]
omit hS in
theorem ideal_prime_abs_iff_lem_2 {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) (l : ℕ) : S.ArtinGaloisNs2186 (S.matrix_linear_exists_lem_20^[l] y) ∧ (S.GeneralPosition (S.matrix_linear_exists_lem_20^[l] y) ↔ S.GeneralPosition y) := by
  induction l with
  | zero => exact ⟨h, Iff.rfl⟩
  | succ l ih => rw [Function.iterate_succ_apply']; exact ⟨ih.1.matrix_linear_exists_lem_20, (S.polynomial_rings_iff_lem_516 ih.1).trans ih.2⟩
theorem ideal_prime_le_lem_10 {l e : ℕ} {D : Ideal S.R} (hD : D.IsPrime) (hI : S.I ≤ D) (h : S.Loc l D e) :
    ∃ ρ ∉ D, ∀ D' : Ideal S.R, D'.IsPrime → D ≤ D' → ρ ∉ D' → S.Loc l D' e := by
  classical
  obtain ⟨K, _, _, _, z₀, rfl⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem hD
  obtain ⟨c, hc⟩ := ArtinGaloisNs3042.D.val_ne_lem_10 (k := k) _ (S.abs_eq_lem_744 l (S.matrix_linear_exists_lem_20^[l] z₀))
  obtain ⟨χ, -, -, hχ⟩ := S.poly_nat_deg_prod_mem_lem_4 hS l (∑ i, C (c i) * X i)
  obtain ⟨G, hG⟩ := PolynomialRingsNs1896.ArtinGaloisStruct152 S l
  have hθ : ∀ y : S.ι → K, aeval y (∑ i, C (c i) * X i : S.R) = ∑ i, c i • y i := fun y => by simp [Algebra.smul_def]
  generalize (∑ i, C (c i) * X i : S.R) = θ at hχ hθ
  have key : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y : S.ι → Ω) (e' : ℕ), S.ArtinGaloisNs2186 y →
      S.Loc l (polyIdealPrimeDef k y) e' → ∃ ν : Polynomial Ω, aeval y (((χ.map (aeval G : S.R →ₐ[k] S.R).toRingHom).comp
        (Polynomial.X + Polynomial.C θ)).coeff e) = (Polynomial.X ^ e' * ν).coeff e ∧
        ((∀ y', S.ArtinGaloisNs2186 y' → S.matrix_linear_exists_lem_20^[l] y' = S.matrix_linear_exists_lem_20^[l] y → aeval y θ = aeval y' θ → y' = y) → ν.coeff 0 ≠ 0) := by
    intro Ω _ _ _ y e' hy h'
    choose! e₁ he₁ using fun (y' : S.ι → Ω) (h : S.ArtinGaloisNs2186 y') => S.polynomial_rings_exists_of_ideal_prime_lem_4 hS l (D := polyIdealPrimeDef k y') (RingHom.ker_isPrime _) h
    obtain rfl := (he₁ y hy).2.2.2 e' h'
    have h1 := hχ Ω _ e₁ (S.ideal_prime_abs_iff_lem_2 hy l).1 fun y' h _ => (he₁ y' h).2.2.1
    have h2 : (aeval y : S.R →ₐ[k] Ω).toRingHom.comp (aeval G : S.R →ₐ[k] S.R).toRingHom =
        (aeval (S.matrix_linear_exists_lem_20^[l] y) : S.R →ₐ[k] Ω).toRingHom := RingHom.ext fun P => by
      rw [← hG Ω y]
      exact comp_aeval_apply (f := G) (aeval y : S.R →ₐ[k] Ω) P
    refine ⟨∏ y' ∈ (S.abs_eq_lem_744 l (S.matrix_linear_exists_lem_20^[l] y)).toFinset.erase y,
      ((Polynomial.X - Polynomial.C (aeval y' θ)) ^ e₁ y').comp (Polynomial.X + Polynomial.C (aeval y θ)), ?_, fun hs => ?_⟩
    · refine (Polynomial.coeff_map (aeval y : S.R →ₐ[k] Ω).toRingHom e).symm.trans (congrArg (fun p : Polynomial Ω => p.coeff e) ?_)
      have h3 : (Polynomial.X + Polynomial.C θ).map (aeval y : S.R →ₐ[k] Ω).toRingHom =
          Polynomial.X + Polynomial.C (aeval y θ) := by rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]; rfl
      rw [Polynomial.map_comp, Polynomial.map_map, h2, h1, h3, Polynomial.prod_comp,
        ← Finset.mul_prod_erase _ _ (((S.abs_eq_lem_744 l (S.matrix_linear_exists_lem_20^[l] y)).mem_toFinset (a := y)).2 ⟨hy, rfl⟩),
        Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun y' hy' e => ?_
      obtain ⟨a1, a2⟩ := Finset.mem_erase.1 hy'
      obtain ⟨a3, polynomial_rings_le_lem_1128⟩ := (Set.Finite.mem_toFinset _).1 a2
      rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, zero_add] at e
      exact a1 (hs y' a3 polynomial_rings_le_lem_1128 (sub_eq_zero.1 (pow_eq_zero_iff'.1 e).1))
  refine ⟨((χ.map (aeval G : S.R →ₐ[k] S.R).toRingHom).comp (Polynomial.X + Polynomial.C θ)).coeff e, fun hm => ?_,
    fun D' hD' hle hρ => ?_⟩
  · obtain ⟨ν, n1, polynomial_rings_not_lem_24⟩ := key K z₀ e hI h
    rw [Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at n1
    exact polynomial_rings_not_lem_24 (fun y' a b c => hc ⟨a, b⟩ ⟨hI, rfl⟩ ((hθ y').symm.trans (c.symm.trans (hθ z₀)))) (n1.symm.trans hm)
  · obtain ⟨K', _, _, _, z, rfl⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem hD'
    obtain ⟨e', -, -, matrix_linear_eq_zero_lem_1192, -⟩ := S.polynomial_rings_exists_of_ideal_prime_lem_4 hS l hD' (hI.trans hle)
    obtain ⟨ν, n1, -⟩ := key K' z e' (hI.trans hle) matrix_linear_eq_zero_lem_1192
    rw [le_antisymm (S.polynomial_rings_le_of_ideal_prime_lem hS hD hD' hI hle h matrix_linear_eq_zero_lem_1192) (not_lt.1 fun hlt => hρ (n1.trans ?_))]
    · exact matrix_linear_eq_zero_lem_1192
    · rw [Polynomial.coeff_X_pow_mul', ite_eq_right hlt.not_ge]

omit hS in
theorem polynomial_rings_eq_lem_1236 {y : S.ι → Ω} (hy : S.GeneralPosition y) (ht : S.polynomialRingsDef_528 y = ⊤) {D} (hD : S.ArtinGaloisNs28 D) {O : ValuationSubring Ω}
    (hc : IsMvpolyPolyPropPred34 O y D) : (∃ w : Place k Ω, valDef_28 w = O) ∧ ∀ a, a ∈ O ↔ ∃ P Q : S.R, Q ∉ D ∧ a = aeval y P / aeval y Q := by
  refine PolynomialRingsNs1896.mvpoly_poly_eq_lem_2242 (by rw [show polyIdealPrimeDef k y = S.I from hy]; exact S.normal) ht hc (hD.2.2.trans ?_)
  rw [← (S.prime_iff_lem_2 hy.ge).1 hy, mvpoly_poly_eq_lem_4, show adjoin k (Set.range y) = ⊤ from ht]
  exact topEquiv.trdeg_eq
omit hS [IsAlgClosed k] in
theorem polynomial_rings_eq_lem_3888 {E : Type} [Field E] [Algebra k E] (φ : E →ₐ[k] Ω) (y : S.ι → E) : S.polynomialRingsDef_528 (φ ∘ y) = (S.polynomialRingsDef_528 y).map φ := by
  rw [polynomialRingsDef_528, polynomialRingsDef_528, adjoin_map, Set.range_comp]
omit hS in
theorem separable_abs_eq_lem_2 {D} (hD : S.ArtinGaloisNs28 D) (l : ℕ) : S.ArtinGaloisNs28 (S.push^[l] D) := by
  induction l with
  | zero => exact hD
  | succ l ih => rw [Function.iterate_succ_apply']; exact (S.polynomial_rings_iff_of_ideal_prime_lem ih.1 ih.2.1).2 ih
theorem separable_finite_lem_2 {y : S.ι → Ω} (hy : S.ArtinGaloisNs2186 y) (ht : S.polynomialRingsDef_528 y = ⊤) (l : ℕ) :
    FiniteDimensional (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y)) Ω ∧ Algebra.IsSeparable (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y)) Ω := by
  have h1 : ∀ a ∈ Set.range y, IsSeparable (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y)) a := by
    rintro _ ⟨i, rfl⟩; exact (S.separable_nat_deg_le_lem hS hy l i).1
  have h2 : adjoin (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y)) (Set.range y) = ⊤ := adjoin_eq_top_of_adjoin_eq_top k ht
  have h3 := finiteDimensional_adjoin fun a ha => (h1 a ha).isIntegral
  rw [h2] at h3
  exact ⟨topEquiv.toLinearEquiv.finiteDimensional, ⟨fun a => mem_separableClosure_iff.1
    ((h2.ge.trans (adjoin_le_iff.2 fun a ha => mem_separableClosure_iff.2 (h1 a ha))) (mem_top (x := a)))⟩⟩
theorem finrank_ncard_abs_lt_lem_4 [IsAlgClosed Ω] {l e : ℕ} {y : S.ι → Ω} (hy : S.GeneralPosition y) {D} (hI : S.I ≤ D) {O : ValuationSubring Ω}
    (hc : IsMvpolyPolyPropPred34 O y D) (h : S.Loc l D e) {K : Type} [Field K] [Algebra k K] [IsAlgClosed K] {r : Ω → K}
    (hr : PolynomialRingsNs1896.ArtinGaloisNs1788 k O r) (hs : ∀ b, ∃ a ∈ O, r a = b) : 0 < (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] (r ∘ y))).relfinrank (S.polynomialRingsDef_528 (r ∘ y)) ∧
    {y' | S.ArtinGaloisNs2186 y' ∧ S.matrix_linear_exists_lem_20^[l] y' = S.matrix_linear_exists_lem_20^[l] y ∧ IsMvpolyPolyPropPred34 O y' D}.ncard =
      e * (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] (r ∘ y))).relfinrank (S.polynomialRingsDef_528 (r ∘ y)) := by
  have h0 := hr.artin_galois_eq_of_mvpoly_poly_lem_322 hc
  have hY : {b | polyIdealPrimeDef k b = polyIdealPrimeDef k (r ∘ y) ∧ S.matrix_linear_exists_lem_20^[l] b = S.matrix_linear_exists_lem_20^[l] (r ∘ y)}.Finite :=
    (S.abs_eq_lem_744 l _).subset fun b hb => ⟨hI.trans (hb.1.trans h0).ge, hb.2⟩
  have hg := (S.ideal_prime_abs_iff_lem_2 hy.ge l).2.2 hy
  rw [← S.finrank_ncard_abs_eq_lem hS (hI.trans h0.ge) l]
  refine ⟨(Set.ncard_pos hY).2 ⟨_, rfl, rfl⟩, PolynomialRingsNs1896.ncard_eq_of_abs_lem ((S.abs_eq_lem_744 l _).subset fun b hb => ⟨hb.1, hb.2.1⟩) hY
    (fun y' => r ∘ y') (fun y' hy' => ⟨(hr.artin_galois_eq_of_mvpoly_poly_lem_322 hy'.2.2).trans h0.symm, ?_⟩) e fun b hb => ?_⟩
  · rw [(hr.matrix_linear_exists_lem_20 hc.1 S hy'.2.2.2.1 l).1, (hr.matrix_linear_exists_lem_20 hc.1 S hc.2.1 l).1, hy'.2.1]
  choose ζ matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 using fun i => hs (b i)
  obtain rfl : r ∘ ζ = b := funext matrix_linear_ne_zero_lem_38
  have sum_ne_zero_of_abs_lem : ∀ {a b : S.ι → Ω}, (∀ i, b i ∈ O) → (∀ i, O.valuation (a i - b i) < 1) → (∀ i, a i ∈ O) ∧ r ∘ a = r ∘ b :=
    fun {a b} hb hab => by
      have ha : ∀ i, a i ∈ O := fun i => by simpa using add_mem ((O.valuation_le_one_iff _).1 (hab i).le) (hb i)
      exact ⟨ha, funext fun i => (hr.polynomial_rings_iff_of_mvpoly_poly_lem (ha i) (hb i)).2 (hab i)⟩
  obtain ⟨y', a1, a2, a3⟩ := S.val_exists_lem_166 l hg O hc.1 ζ matrix_linear_mem_lem_1776
    (fun P hP => ((hr.matrix_linear_eq_lem_3254 hc.1 matrix_linear_mem_lem_1776).2.2 P).1 ((hb.1.trans h0).ge (hI hP))) fun i =>
      (hr.polynomial_rings_iff_of_mvpoly_poly_lem ((hr.matrix_linear_exists_lem_20 hc.1 S matrix_linear_mem_lem_1776 l).2 i) ((hr.matrix_linear_exists_lem_20 hc.1 S hc.2.1 l).2 i)).1
        (congrFun ((hr.matrix_linear_exists_lem_20 hc.1 S matrix_linear_mem_lem_1776 l).1.symm.trans (hb.2.trans (hr.matrix_linear_exists_lem_20 hc.1 S hc.2.1 l).1)) i)
  obtain ⟨polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := sum_ne_zero_of_abs_lem matrix_linear_mem_lem_1776 a3
  have matrix_linear_eq_lem_3254 : ∀ {a : S.ι → Ω}, (∀ i, a i ∈ O) → r ∘ a = r ∘ ζ → IsMvpolyPolyPropPred34 O a D := fun {a} ha e => by
    have := hr.matrix_linear_eq_lem_3254 hc.1 ha
    rwa [e, hb.1, h0] at this
  refine Eq.trans (congrArg Set.ncard ?_) (h Ω y' O ((S.ideal_prime_abs_iff_lem_2 a1 l).2.1 (by rw [a2]; exact hg)) (matrix_linear_eq_lem_3254 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056))
  refine Set.ext fun a => ⟨fun ha => ⟨ha.1.1, ha.1.2.1.trans a2.symm, fun i => ?_⟩, fun ha => ?_⟩
  · exact (hr.polynomial_rings_iff_of_mvpoly_poly_lem (ha.1.2.2.2.1 i) (polynomial_rings_le_lem_1128 i)).1 (congrFun (ha.2.trans polynomial_rings_le_lem_1056.symm) i)
  · obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := sum_ne_zero_of_abs_lem polynomial_rings_le_lem_1128 ha.2.2
    exact ⟨⟨ha.1, ha.2.1.trans a2, matrix_linear_eq_lem_3254 mvpoly_poly_eq_lem_1986 (polynomial_rings_eq_lem_4406.trans polynomial_rings_le_lem_1056)⟩, polynomial_rings_eq_lem_4406.trans polynomial_rings_le_lem_1056⟩
theorem polynomial_rings_eq_lem_5698 {l e e₀ : ℕ} {y : S.ι → Ω} (hy : S.GeneralPosition y) (ht : S.polynomialRingsDef_528 y = ⊤) {D} (hD : S.ArtinGaloisNs28 D) {w : Place k Ω}
    (hc : IsMvpolyPolyPropPred34 (valDef_28 w) y D) (h : S.Loc l D e) {v : Place k (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y))}
    (hl : IsArtinGaloisPropPred20 (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y)).val w v e₀) : e₀ = e := by
  classical
  obtain ⟨_, _⟩ := S.separable_finite_lem_2 hS hy.ge ht l
  have hvw : (valDef_28 w).comap (algebraMap (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y)) Ω) = valDef_28 v := by
    ext a
    refine (w.artin_galois_iff_lem_30 (u := (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y)).val a)).symm.trans (Iff.trans ?_ v.artin_galois_iff_lem_30)
    rw [w.artin_galois_iff_lem_442, v.artin_galois_iff_lem_442, map_eq_zero, hl.2]
    exact or_congr_right (mul_nonneg_iff_of_pos_left (by exact_mod_cast hl.1))
  have h_exp_le_hyp_16 : IsMvpolyPolyPropPred34 (valDef_28 v) (PolynomialRingsNs1896.ideal_prime_eq_zero_lem k (S.matrix_linear_exists_lem_20^[l] y)) (S.push^[l] D) := by
    rw [← hvw]
    exact (PolynomialRingsNs1896.artin_galois_iff_of_mvpoly_poly_lem_6 (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y)).val (PolynomialRingsNs1896.ideal_prime_eq_zero_lem k (S.matrix_linear_exists_lem_20^[l] y)) _).2 (PolynomialRingsNs1896.polynomial_rings_prop_of_ideal_lem_20 S hc l)
  have absMeasurableDef := (PolynomialRingsNs1896.mvpoly_poly_val_mem_lem_2 v).top (PolynomialRingsNs1896.combinatorics_graph_exists_of_prime_zmod_lem v) h_exp_le_hyp_16 (S.polynomial_rings_eq_lem_1236 ((PolynomialRingsNs1896.combinatorics_graph_eq_lem_760 _).trans ((S.ideal_prime_abs_iff_lem_2 hy.ge l).2.2 hy)) (PolynomialRingsNs1896.convex_measure_eq_lem_72 (S.matrix_linear_exists_lem_20^[l] y))
    (S.separable_abs_eq_lem_2 hD l) h_exp_le_hyp_16).2
  have lw := (S.polynomial_rings_eq_lem_1236 hy ht hD hc).2
  have absDef_436 := (PolynomialRingsNs1896.mvpoly_poly_val_mem_lem_2 w).top (PolynomialRingsNs1896.combinatorics_graph_exists_of_prime_zmod_lem w) hc lw
  obtain ⟨ψ, hψ⟩ := artin_galois_eq_lem_8590 _ hl
  obtain ⟨O, hO, -⟩ := sum_eq_lem_2034 (L := AlgebraicClosure Ω) (valDef_28 w) (Empty.elim : Empty → AlgebraicClosure Ω)
    (algebraicIndependent_empty_type_iff.2 (algebraMap Ω (AlgebraicClosure Ω)).injective)
  let ι₀ := IsScalarTower.toAlgHom k Ω (AlgebraicClosure Ω)
  have h_eq_hyp_4800 : O.comap (ι₀ : Ω →+* AlgebraicClosure Ω) = valDef_28 w := hO
  have hc' : IsMvpolyPolyPropPred34 O (ι₀ ∘ y) D := (PolynomialRingsNs1896.artin_galois_iff_of_mvpoly_poly_lem_6 ι₀ y D).1 (by rw [h_eq_hyp_4800]; exact hc)
  obtain ⟨K, _, _, ρ, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := ArtinGaloisNs3042.D.combinatoricsGraphDef_30 O hc'.1
  have := matrix_linear_le_lem_1950 inferInstance
  obtain ⟨r, hr⟩ : ∃ r : AlgebraicClosure Ω → K, ∀ a (ha : a ∈ O), r a = ρ ⟨a, ha⟩ :=
    ⟨fun a => if h : a ∈ O then ρ ⟨a, h⟩ else 0, fun a ha => dite_eq_left ha⟩
  have hm : ∀ a : valDef_28 w, ((ι₀ : Ω →+* AlgebraicClosure Ω).comp (valDef_28 w).subtype) a ∈ O := fun a => h_eq_hyp_4800.ge a.2
  obtain ⟨j, hj⟩ : ∃ j : TensorRestricts w →ₐ[k] K, j ∘ zmodZmodDef w ∘ y = r ∘ ι₀ ∘ y := by
    let j₀ : TensorRestricts w →+* K := Ideal.Quotient.lift (IsLocalRing.maximalIdeal (valDef_28 w)) (ρ.comp (RingHom.codRestrict _ O hm))
      fun a ha => (matrix_linear_le_lem_238 _).2 ((PolynomialRingsNs1896.val_iff_lem_312 (ι₀ : Ω →+* AlgebraicClosure Ω) (a : Ω)).1 (by
        rw [h_eq_hyp_4800]; exact ((valDef_28 w).valuation_lt_one_iff a).1 ha))
    have prop_fld_236 : ∀ a (ha : a ∈ valDef_28 w), j₀ (IsLocalRing.residue (valDef_28 w) ⟨a, ha⟩) = r (ι₀ a) := fun a ha =>
      (hr (ι₀ a) (hm ⟨a, ha⟩)).symm
    refine ⟨⟨j₀, fun c => (prop_fld_236 _ (artin_galois_mem_lem_718 w c)).trans ?_⟩, funext fun i => ?_⟩
    · rw [ι₀.commutes, hr _ (hc'.1 c), r2]
    · have e : zmodZmodDef w (y i) = IsLocalRing.residue (valDef_28 w) ⟨y i, hc.2.1 i⟩ := dite_eq_left (hc.2.1 i)
      exact (congrArg j₀ e).trans (prop_fld_236 _ _)
  obtain ⟨c1, c2⟩ := S.finrank_ncard_abs_lt_lem_4 hS ((PolynomialRingsNs1896.ideal_mem_lem_218 ι₀ y).trans hy) hD.2.1 hc' h (PolynomialRingsNs1896.artin_galois_prop_of_val_lem_36 hc'.1 ρ r2 matrix_linear_le_lem_238 hr)
    fun b => by obtain ⟨a, rfl⟩ := r1 b; exact ⟨a, a.2, hr a a.2⟩
  have matrix_linear_eq_lem_12938 : S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] (zmodZmodDef w ∘ y)) = ψ.fieldRange := by
    rw [((PolynomialRingsNs1896.mvpoly_poly_val_mem_lem_2 w).matrix_linear_exists_lem_20 hc.1 S hc.2.1 l).1, show zmodZmodDef w ∘ S.matrix_linear_exists_lem_20^[l] y = ψ ∘ zmodZmodDef v ∘ PolynomialRingsNs1896.ideal_prime_eq_zero_lem k (S.matrix_linear_exists_lem_20^[l] y) from
      funext fun i => (hψ (PolynomialRingsNs1896.ideal_prime_eq_zero_lem k (S.matrix_linear_exists_lem_20^[l] y) i)).symm, S.polynomial_rings_eq_lem_3888, AlgHom.fieldRange_eq_map]
    exact congrArg (IntermediateField.map ψ) absMeasurableDef
  rw [← hj, PolynomialRingsNs1896.artin_galois_eq_lem_1950 S j, S.polynomial_rings_eq_lem_3888 j, S.polynomial_rings_eq_lem_3888 j, relfinrank_map_map, matrix_linear_eq_lem_12938, show S.polynomialRingsDef_528 (zmodZmodDef w ∘ y) = ⊤ from absDef_436,
    relfinrank_top_right] at c1 c2
  have combinatoricsGraphDef_634 := ArtinGaloisNs3042.D.finrank_card_abs_ne_zero_lem O v (by
    rw [IsScalarTower.algebraMap_eq _ Ω (AlgebraicClosure Ω), ← ValuationSubring.comap_comap, hO, hvw]) w e₀ hl ψ hψ
  refine Nat.eq_of_mul_eq_mul_right c1 (combinatoricsGraphDef_634.symm.trans (Eq.trans ?_ c2))
  refine Set.ncard_congr (fun σ _ => σ.restrictScalars k ∘ y) (fun σ hσ => ⟨((PolynomialRingsNs1896.ideal_mem_lem_218 _ y).trans hy).ge, ?_, ?_⟩)
    (fun σ σ' _ _ e => AlgHom.ext fun a => PolynomialRingsNs1896.convex_measure_eq_lem_3074 (σ.restrictScalars k) (σ'.restrictScalars k) e a (ht.ge mem_top))
    fun y' hy' => ?_
  · rw [PolynomialRingsNs1896.artin_galois_eq_lem_1950, PolynomialRingsNs1896.artin_galois_eq_lem_1950]
    exact funext fun i => (σ.commutes (PolynomialRingsNs1896.ideal_prime_eq_zero_lem k (S.matrix_linear_exists_lem_20^[l] y) i)).trans (IsScalarTower.algebraMap_apply _ Ω _ _)
  · have e : O.comap (σ.restrictScalars k : Ω →+* AlgebraicClosure Ω) = valDef_28 w := hσ
    exact (PolynomialRingsNs1896.artin_galois_iff_of_mvpoly_poly_lem_6 _ y D).1 (by rw [e]; exact hc)
  · have matrixLinearDef_936 : S.GeneralPosition (ι₀ ∘ y) := (PolynomialRingsNs1896.ideal_mem_lem_218 ι₀ y).trans hy
    have g1 : S.GeneralPosition y' := (S.ideal_prime_abs_iff_lem_2 hy'.1 l).2.1 (by rw [hy'.2.1]; exact (S.ideal_prime_abs_iff_lem_2 matrixLinearDef_936.ge l).2.2 matrixLinearDef_936)
    obtain ⟨τ, hτ⟩ := ArtinGaloisNs3042.D.polynomial_rings_eq_lem_90 (k := k) (matrixLinearDef_936.trans g1.symm)
    obtain ⟨φ, hφ⟩ : ∃ φ : Ω →ₐ[k] AlgebraicClosure Ω, φ ∘ y = y' := ⟨τ.toAlgHom.comp ι₀, hτ⟩
    have g2 : φ ∘ S.matrix_linear_exists_lem_20^[l] y = ι₀ ∘ S.matrix_linear_exists_lem_20^[l] y := by rw [← PolynomialRingsNs1896.artin_galois_eq_lem_1950, ← PolynomialRingsNs1896.artin_galois_eq_lem_1950, hφ, hy'.2.1]
    refine ⟨⟨(φ : Ω →+* AlgebraicClosure Ω), fun a => (PolynomialRingsNs1896.convex_measure_eq_lem_3074 φ ι₀ g2 a a.2).trans
      (IsScalarTower.algebraMap_apply _ Ω _ a).symm⟩, ?_, hφ⟩
    have coreArithmeticDef_2204 := (S.polynomial_rings_eq_lem_1236 hy ht hD ((PolynomialRingsNs1896.artin_galois_iff_of_mvpoly_poly_lem_6 φ y D).2 (by rw [hφ]; exact hy'.2.2))).2
    exact SetLike.ext fun a => (coreArithmeticDef_2204 a).trans (lw a).symm
theorem val_exists_lem_134 {l e : ℕ} {y : S.ι → Ω} (hy : S.GeneralPosition y) {O : ValuationSubring Ω} {D} (hD : S.ArtinGaloisNs28 D) (hc : IsMvpolyPolyPropPred34 O y D)
    (h : S.Loc l D e) : ∃ u ∈ S.polynomialRingsDef_528 y, O.valuation u < 1 ∧ u ≠ 0 ∧
      (∀ a ∈ S.polynomialRingsDef_528 y, a ≠ 0 → ∃ n : ℤ, O.valuation a = O.valuation u ^ n) ∧
      (∀ a ∈ S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y), a ≠ 0 → ∃ n : ℤ, O.valuation a = O.valuation u ^ (e * n)) ∧
      ∃ a ∈ S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y), O.valuation a = O.valuation u ^ e := by
  obtain ⟨L, _, _, φ, y, rfl, ht⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (φ : L →ₐ[k] Ω) (y' : S.ι → L),
      y = φ ∘ y' ∧ S.polynomialRingsDef_528 y' = ⊤ := ⟨adjoin k (Set.range y), _, _, (adjoin k (Set.range y)).val, PolynomialRingsNs1896.ideal_prime_eq_zero_lem k y, rfl, PolynomialRingsNs1896.convex_measure_eq_lem_72 y⟩
  replace hy : S.GeneralPosition y := (PolynomialRingsNs1896.ideal_mem_lem_218 φ y).symm.trans hy
  replace hc := (PolynomialRingsNs1896.artin_galois_iff_of_mvpoly_poly_lem_6 φ y D).2 hc
  obtain ⟨w, hw⟩ := (S.polynomial_rings_eq_lem_1236 hy ht hD hc).1
  have := (S.separable_finite_lem_2 hS hy.ge ht l).1
  obtain ⟨⟨v, e₀⟩, hl, -⟩ := val_iff_lem_112 (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y)).val (by
    rw [artinGaloisDef_56, fieldRange_val]; exact Module.finrank_pos) w
  obtain rfl : e₀ = e := S.polynomial_rings_eq_lem_5698 hS hy ht hD (by rw [hw]; exact hc) h hl
  have le : ∀ a b, w.val a ≤ w.val b → O.valuation (φ a) ≤ O.valuation (φ b) := fun a b hab =>
    (PolynomialRingsNs1896.val_iff_lem_42 (φ : L →+* Ω) a b).1 (by rw [← hw]; exact (w.val.isEquiv_valuation_valuationSubring a b).1 hab)
  have key : ∀ a, a ≠ 0 → O.valuation (φ a) = O.valuation (φ w.deriv_norm_eventually_lem) ^ w.nat_deg_exists_lem a := fun a ha => by
    have e : w.val a = w.val (w.deriv_norm_eventually_lem ^ w.nat_deg_exists_lem a) := by
      rw [w.matrix_linear_eq_lem_226 ha, w.matrix_linear_eq_lem_226 (zpow_ne_zero _ w.artin_galois_ne_zero_lem_320), w.artin_galois_eq_zero_lem_668, w.artin_galois_eq_zero_lem_734, mul_one]
    rw [← map_zpow₀, ← map_zpow₀]
    exact le_antisymm (le _ _ e.le) (le _ _ e.ge)
  rw [PolynomialRingsNs1896.artin_galois_eq_lem_1950, S.polynomial_rings_eq_lem_3888, S.polynomial_rings_eq_lem_3888, ht]
  refine ⟨φ w.deriv_norm_eventually_lem, ⟨_, mem_top, rfl⟩, (PolynomialRingsNs1896.val_iff_lem_312 (φ : L →+* Ω) _).1 (by
    rw [← hw]; exact (PolynomialRingsNs1896.mvpoly_poly_ideal_iff_lem_32 w).2 (w.artin_galois_iff_lem_208.1 w.artin_galois_ne_zero_lem_228.le)), (map_ne_zero φ).2 w.artin_galois_ne_zero_lem_320, ?_, ?_,
    φ v.deriv_norm_eventually_lem, ⟨_, v.deriv_norm_eventually_lem.2, rfl⟩, ?_⟩
  · rintro _ ⟨a, -, rfl⟩ ha
    exact ⟨_, key a ((map_ne_zero φ).1 ha)⟩
  · rintro _ ⟨a, ha', rfl⟩ ha
    exact ⟨v.nat_deg_exists_lem ⟨a, ha'⟩, (key a ((map_ne_zero φ).1 ha)).trans (congrArg _ (hl.2 ⟨a, ha'⟩))⟩
  · have e1 : w.nat_deg_exists_lem v.deriv_norm_eventually_lem = e₀ * v.nat_deg_exists_lem v.deriv_norm_eventually_lem := hl.2 v.deriv_norm_eventually_lem
    rw [key _ fun e => v.artin_galois_ne_zero_lem_320 (Subtype.ext e), e1, v.artin_galois_eq_zero_lem_734, mul_one, zpow_natCast]

theorem abs_eq_lem_828 : {D | S.ArtinGaloisNs28 D ∧ S.CoreArithmeticPointsNs D}.Finite := by
  obtain ⟨Δ, hΔ, -, polynomialRingsDef_1086, -⟩ := S.IdealPrimeNcardStruct hS
  obtain ⟨Ω', _, _, y, hy, -⟩ := S.prod_eq_zero_of_coeff_lem
  have h_step_hyp_31246 : S.push S.I = S.I := by
    have h1 := S.artin_galois_le_lem_2412 y
    have h2 : S.GeneralPosition (S.matrix_linear_exists_lem_20 y) := (S.polynomial_rings_iff_lem_516 hy.ge).2 hy
    rw [hy] at h1
    rw [← h1]
    exact h2
  have hg : bind₁ S.F Δ ∉ S.I := by
    intro h
    have h' : Δ ∈ S.push S.I := Ideal.mem_comap.2 h
    rw [h_step_hyp_31246] at h'
    exact hΔ h'
  refine (S.abs_mem_lem_112 hg).subset ?_
  rintro D ⟨hD, hc⟩
  exact ⟨hD, Ideal.mem_comap.1 (polynomialRingsDef_1086 D hD.1 hD.2.1 hc)⟩
omit hS in
theorem ideal_abs_exists_lem_8 {D : Ideal S.R} (h : S.ArtinGaloisNs28 D) (j : ℕ) : S.ArtinGaloisNs28 (S.push^[j] D) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (S.polynomial_rings_iff_of_ideal_prime_lem ih.1 ih.2.1).2 ih

omit hS in
theorem polynomial_rings_exists_of_ideal_lem_6 {D : Ideal S.R} (h : S.ArtinGaloisNs28 D) : ∃ D', S.ArtinGaloisNs28 D' ∧ S.push D' = D := by
  obtain ⟨K, _, _, _, z, hz⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem (k := k) h.1
  have h_step_hyp_5284 : S.ArtinGaloisNs2186 z := by unfold ArtinGaloisNs2186; rw [hz]; exact h.2.1
  obtain ⟨y, hy, rfl⟩ := S.combinatorics_graph_eq_lem_462 h_step_hyp_5284
  have hp : (polyIdealPrimeDef k y).IsPrime := by unfold polyIdealPrimeDef; exact RingHom.ker_isPrime _
  refine ⟨polyIdealPrimeDef k y, ?_, ?_⟩
  · exact (S.polynomial_rings_iff_of_ideal_prime_lem hp hy).1 (by rw [← S.artin_galois_le_lem_2412 y, hz]; exact h)
  · rw [← S.artin_galois_le_lem_2412 y, hz]

omit hS in
theorem polynomial_rings_iff_of_ideal_lem {D : Ideal S.R} (h : S.ArtinGaloisNs28 D) :
    S.MatrixLinearNs2246 D ↔ ∃ π, 0 < π ∧ ∀ D', S.ArtinGaloisNs28 D' → (S.push^[π] D' = D ↔ D' = D) := by
  constructor
  · intro hE
    set B : Set (Ideal S.R) := {D' | S.ArtinGaloisNs28 D' ∧ ∃ j, S.push^[j] D' = D} with hB
    have hfin : B.Finite := hE
    have : Finite B := hfin.to_subtype
    have hpre : ∀ x : B, ∃ y : B, S.push y.1 = x.1 := by
      rintro ⟨x, hx, j, hj⟩
      obtain ⟨y, hy, hyx⟩ := S.polynomial_rings_exists_of_ideal_lem_6 hx
      exact ⟨⟨y, hy, j + 1, by rw [Function.iterate_succ_apply, hyx, hj]⟩, hyx⟩
    choose g hg using hpre
    have ginj : Function.Injective g := fun a b hab => Subtype.ext (by rw [← hg a, ← hg b, hab])
    have h_eq_hyp_2020 := Finite.injective_iff_surjective.1 ginj
    have hclosed : ∀ x : B, S.push x.1 ∈ B := by
      intro x
      obtain ⟨y, rfl⟩ := h_eq_hyp_2020 x
      rw [hg]
      exact y.2
    obtain ⟨f, hf⟩ : ∃ f : B → B, ∀ x, (f x).1 = S.push x.1 :=
      ⟨fun x => ⟨_, hclosed x⟩, fun _ => rfl⟩
    have finj : Function.Injective f := by
      intro a b hab
      obtain ⟨a', rfl⟩ := h_eq_hyp_2020 a
      obtain ⟨b', rfl⟩ := h_eq_hyp_2020 b
      have h1 := congrArg Subtype.val hab
      rw [hf, hf, hg, hg] at h1
      rw [Subtype.ext h1]
    have h_eq_hyp_4328 := Finite.injective_iff_surjective.1 finj
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm B, ⇑σ = f := ⟨Equiv.ofBijective f ⟨finj, h_eq_hyp_4328⟩, rfl⟩
    have zmodDef_48 : ∀ n (x : B), ((f^[n]) x).1 = S.push^[n] x.1 := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, ih]
    have key : ∀ x : B, S.push^[orderOf σ] x.1 = x.1 := by
      intro x
      rw [← zmodDef_48, ← hσ, Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
      rfl
    refine ⟨orderOf σ, orderOf_pos σ, fun D' hD' => ⟨fun h' => ?_, fun h' => ?_⟩⟩
    · have h2 : S.push^[orderOf σ] D' = D' := key ⟨D', hD', _, h'⟩
      exact h2.symm.trans h'
    · rw [h']
      exact key ⟨D, h, 0, rfl⟩
  · rintro ⟨π, hπ, hD⟩
    have hper : Function.IsPeriodicPt S.push π D := (hD D h).2 rfl
    have h1 : ∀ q D', S.ArtinGaloisNs28 D' → S.push^[q * π] D' = D → D' = D := by
      intro q
      induction q with
      | zero => intro D' _ h'; simpa using h'
      | succ q ih =>
        intro D' hD' h'
        have h3 : S.push^[q * π] (S.push^[π] D') = D := by
          rw [← Function.iterate_add_apply]
          rw [show (q + 1) * π = q * π + π by ring] at h'
          exact h'
        exact (hD D' hD').1 (ih _ (S.ideal_abs_exists_lem_8 hD' π) h3)
    have h2 : ∀ r D', S.ArtinGaloisNs28 D' → ∃ D'', S.ArtinGaloisNs28 D'' ∧ S.push^[r] D'' = D' := by
      intro r
      induction r with
      | zero => intro D' hD'; exact ⟨D', hD', rfl⟩
      | succ r ih =>
        intro D' hD'
        obtain ⟨E, hE, h_exp_le_hyp_114⟩ := ih D' hD'
        obtain ⟨F, hF, rfl⟩ := S.polynomial_rings_exists_of_ideal_lem_6 hE
        exact ⟨F, hF, by rw [Function.iterate_succ_apply]; exact h_exp_le_hyp_114⟩
    apply Set.Finite.subset (Set.finite_range (fun r : Fin π => S.push^[r] D))
    rintro D' ⟨hD', j, hj⟩
    obtain ⟨E, hE, h_exp_le_hyp_114⟩ := h2 (j * π - j) D' hD'
    have h_le_hyp_950 : j ≤ j * π := Nat.le_mul_of_pos_right _ hπ
    have h4 : S.push^[j * π] E = D := by
      rw [show j * π = j + (j * π - j) by omega, Function.iterate_add_apply, h_exp_le_hyp_114, hj]
    have h_le_hyp_2940 : E = D := h1 j E hE h4
    refine ⟨⟨(j * π - j) % π, Nat.mod_lt _ hπ⟩, ?_⟩
    show S.push^[(j * π - j) % π] D = D'
    rw [hper.iterate_mod_apply, ← h_le_hyp_2940, h_exp_le_hyp_114]
omit [IsAlgClosed k] hS in
theorem polynomial_rings_eq_zero_lem_42 (s : Set Ω) : mvpoly_poly_eq_lem_4 (⊥ : IntermediateField k Ω) s = mvpoly_poly_eq_lem_4 k s := by
  unfold mvpoly_poly_eq_lem_4
  have h0 : Algebra.trdeg k (⊥ : IntermediateField k Ω) = 0 := by
    rw [trdeg_eq_zero_iff]; infer_instance
  have : FaithfulSMul (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have h1 := trdeg_add_eq k (⊥ : IntermediateField k Ω) (A := adjoin (⊥ : IntermediateField k Ω) s)
  rw [h0, zero_add] at h1
  rw [h1]
  have h2 : (adjoin (⊥ : IntermediateField k Ω) s).restrictScalars k = adjoin k s := by
    rw [restrictScalars_adjoin]
    refine le_antisymm (adjoin_le_iff.mpr (Set.union_subset ?_ (subset_adjoin k s)))
      (adjoin.mono _ _ _ Set.subset_union_right)
    intro x hx
    exact (bot_le : (⊥ : IntermediateField k Ω) ≤ adjoin k s) hx
  rw [← h2]
  rfl



omit hS in
theorem polynomial_rings_eq_lem_128 (l : ℕ) (y : S.ι → Ω) :
    polyIdealPrimeDef k (S.matrix_linear_exists_lem_20^[l] y) = S.push^[l] (polyIdealPrimeDef k y) := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply, ih, S.artin_galois_le_lem_2412, Function.iterate_succ_apply]

omit hS [IsAlgClosed k] in
theorem polynomial_rings_eq_lem_4310 {Ω' : Type} [Field Ω'] [Algebra k Ω'] (τ : Ω →ₐ[k] Ω') (l : ℕ)
    (y : S.ι → Ω) : S.matrix_linear_exists_lem_20^[l] (τ ∘ y) = τ ∘ S.matrix_linear_exists_lem_20^[l] y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext i
    show aeval (τ ∘ y) (S.F i) = τ (aeval y (S.F i))
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl

omit hS [IsAlgClosed k] in
theorem polynomial_rings_eq_lem_4736 {ι Ω' : Type} [Field Ω'] [Algebra k Ω'] (τ : Ω →ₐ[k] Ω')
    (y : ι → Ω) : polyIdealPrimeDef k (τ ∘ y) = polyIdealPrimeDef k y := by
  ext P
  simp only [polyIdealPrimeDef, RingHom.mem_ker]
  rw [show aeval (⇑τ ∘ y) P = τ (aeval y P) by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl]
  exact map_eq_zero_iff τ τ.toRingHom.injective

omit hS in
theorem polynomial_rings_exists_of_ideal_lem_8 [IsAlgClosed Ω] {D : Ideal S.R} {π : ℕ} (hπ : S.push^[π] D = D)
    {z : S.ι → Ω} (hz : polyIdealPrimeDef k z = D) : ∃ y, polyIdealPrimeDef k y = D ∧ S.matrix_linear_exists_lem_20^[π] y = z := by
  obtain ⟨τ, hτ⟩ := ArtinGaloisNs3042.D.polynomial_rings_eq_lem_90 (y := S.matrix_linear_exists_lem_20^[π] z) (y' := z)
    (by rw [S.polynomial_rings_eq_lem_128, hz, hπ])
  refine ⟨(τ : Ω →ₐ[k] Ω) ∘ z, ?_, ?_⟩
  · rw [polynomial_rings_eq_lem_4736, hz]
  · rw [S.polynomial_rings_eq_lem_4310]
    exact hτ

theorem ncard_abs_eq_of_ideal_lem [IsAlgClosed Ω] {D : Ideal S.R} (h : S.ArtinGaloisNs28 D) {π : ℕ}
    (hπ : S.push^[π] D = D) {z : S.ι → Ω} (hz : polyIdealPrimeDef k z = D) :
    {y | polyIdealPrimeDef k y = D ∧ S.matrix_linear_exists_lem_20^[π] y = z}.ncard * S.d ^ π = S.d ^ (π * S.n) := by
  obtain ⟨sumDef_200, h_step_hyp_22582, h_step_hyp_24120⟩ := S.polynomial_rings_exists_of_ideal_lem_8 hπ hz
  have h_mem_hyp_1824 : S.ArtinGaloisNs2186 sumDef_200 := by
    show S.I ≤ polyIdealPrimeDef k sumDef_200
    rw [h_step_hyp_22582]; exact h.2.1
  have hc := S.finrank_ncard_abs_eq_lem hS h_mem_hyp_1824 π
  rw [h_step_hyp_22582, h_step_hyp_24120] at hc
  rw [hc]
  have hlt : Algebra.trdeg k (S.R ⧸ D) < Cardinal.aleph0 :=
    lt_of_le_of_lt le_self_add (by rw [h.2.2]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hlt
  have hmn : m + 1 = S.n := by
    have := h.2.2
    rw [hm] at this
    exact_mod_cast this
  have matrix_linear_mem_lem_1702 : mvpoly_poly_eq_lem_4 (⊥ : IntermediateField k Ω) (Set.range sumDef_200) = (m : Cardinal) := by
    rw [polynomial_rings_eq_zero_lem_42, ArtinGaloisNs3042.D.card_exists_lem_116, h_step_hyp_22582, hm]
  have core_arithmetic_le_of_exp_norm_lem := S.finrank_eq_lem_258 ⊥ h_mem_hyp_1824 matrix_linear_mem_lem_1702 π
  rw [h_step_hyp_24120, bot_sup_eq, bot_sup_eq] at core_arithmetic_le_of_exp_norm_lem
  have matrix_linear_eq_lem_5466 : S.matrix_linear_le_lem_12 ⊥ z = S.matrix_linear_le_lem_12 ⊥ sumDef_200 := S.polynomial_rings_eq_lem_3596 (hz.trans h_step_hyp_22582.symm)
  rw [matrix_linear_eq_lem_5466] at core_arithmetic_le_of_exp_norm_lem
  have hr := Nat.eq_of_mul_eq_mul_right (S.polynomial_rings_lt_lem_36 ⊥ h_mem_hyp_1824) core_arithmetic_le_of_exp_norm_lem
  rw [hr, ← pow_add, ← hmn]
  ring_nf


omit hS [IsAlgClosed k] in
theorem polynomial_rings_le_lem_1360 (x : S.ι → Ω) (P : S.R) : aeval x P ∈ S.polynomialRingsDef_528 x := by
  apply IntermediateField.algebra_adjoin_le_adjoin k (Set.range x)
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨P, rfl⟩

omit hS [IsAlgClosed k] in
theorem abs_le_lem_110 (l : ℕ) (y : S.ι → Ω) : S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y) ≤ S.polynomialRingsDef_528 y := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    refine le_trans ?_ ih
    rw [polynomialRingsDef_528, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact polynomial_rings_le_lem_1360 S _ _

omit hS in
theorem abs_eq_lem_1330 {y : S.ι → Ω} (hy : S.ArtinGaloisNs2186 y) (l : ℕ) : S.ArtinGaloisNs2186 (S.matrix_linear_exists_lem_20^[l] y) := by
  induction l with
  | zero => exact hy
  | succ l ih => rw [Function.iterate_succ_apply']; exact ih.matrix_linear_exists_lem_20

omit hS in
theorem abs_eq_lem_1204 {y : S.ι → Ω} (hy : S.GeneralPosition y) (l : ℕ) : S.GeneralPosition (S.matrix_linear_exists_lem_20^[l] y) := by
  induction l with
  | zero => exact hy
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.polynomial_rings_iff_lem_516 (abs_eq_lem_1330 S (le_of_eq hy.symm) l)).2 ih

omit hS in
theorem polynomial_rings_eq_lem_4812 : Algebra.trdeg k (S.R ⧸ S.I) = S.n := by
  obtain ⟨Ω', _, _, y, hy, -⟩ := S.prod_eq_zero_of_coeff_lem
  rw [← hy, ← ArtinGaloisNs3042.D.card_exists_lem_116]
  exact (S.prime_iff_lem_2 (le_of_eq hy.symm)).1 hy

omit hS in
theorem polynomial_rings_prop_of_ideal_lem_12 {y : S.ι → Ω} (hy : S.ArtinGaloisNs2186 y) {D : Ideal S.R} (h : S.ArtinGaloisNs28 D) {l : ℕ}
    (hl : polyIdealPrimeDef k (S.matrix_linear_exists_lem_20^[l] y) = D) : S.ArtinGaloisNs28 (polyIdealPrimeDef k y) := by
  refine ⟨by unfold polyIdealPrimeDef; exact RingHom.ker_isPrime _, hy, ?_⟩
  have hD := h.2.2
  rw [← hl, ← ArtinGaloisNs3042.D.card_exists_lem_116] at hD
  rw [← ArtinGaloisNs3042.D.card_exists_lem_116]
  have h1 : mvpoly_poly_eq_lem_4 k (Set.range (S.matrix_linear_exists_lem_20^[l] y)) ≤ mvpoly_poly_eq_lem_4 k (Set.range y) :=
    trdeg_le_of_injective (IntermediateField.inclusion (abs_le_lem_110 S l y))
      (IntermediateField.inclusion_injective _)
  have h2 : mvpoly_poly_eq_lem_4 k (Set.range y) ≤ S.n := by
    rw [ArtinGaloisNs3042.D.card_exists_lem_116, ← polynomial_rings_eq_lem_4812 S]
    refine trdeg_le_of_surjective (Ideal.Quotient.factorₐ k hy) ?_
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ p, rfl⟩
  have h3 : mvpoly_poly_eq_lem_4 k (Set.range y) ≠ S.n := by
    intro he
    have hg := abs_eq_lem_1204 S ((S.prime_iff_lem_2 hy).2 he) l
    rw [ArtinGaloisNs3042.D.card_exists_lem_116, hg, polynomial_rings_eq_lem_4812 S] at hD
    norm_cast at hD
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, mvpoly_poly_eq_lem_4 k (Set.range y) = m :=
    Cardinal.lt_aleph0.1 (lt_of_le_of_lt h2 (Cardinal.natCast_lt_aleph0))
  obtain ⟨j, hj⟩ : ∃ j : ℕ, mvpoly_poly_eq_lem_4 k (Set.range (S.matrix_linear_exists_lem_20^[l] y)) = j :=
    Cardinal.lt_aleph0.1 (lt_of_le_of_lt (h1.trans h2) (Cardinal.natCast_lt_aleph0))
  rw [hm] at h1 h2 h3 ⊢
  rw [hj] at h1 hD
  norm_cast at h1 h2 h3 hD ⊢
  omega

theorem sum_lt_lem_132 [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.ArtinGaloisNs2186 z) :
    ∃ f : (S.ι → Ω) → ℕ, ∑ y ∈ (S.abs_eq_lem_744 l z).toFinset, f y = S.d ^ (l * S.n) ∧
      ∀ y, S.ArtinGaloisNs2186 y → 0 < f y ∧ ∀ e', S.Loc l (polyIdealPrimeDef k y) e' → e' = f y := by
  classical
  have hp : ∀ y : S.ι → Ω, (polyIdealPrimeDef k y).IsPrime := fun y => RingHom.ker_isPrime _
  let f : (S.ι → Ω) → ℕ := fun y =>
    if hy : S.ArtinGaloisNs2186 y then (S.polynomial_rings_exists_of_ideal_prime_lem_4 hS l (hp y) hy).choose else 0
  have hf : ∀ y (hy : S.ArtinGaloisNs2186 y), f y = (S.polynomial_rings_exists_of_ideal_prime_lem_4 hS l (hp y) hy).choose := fun y hy => dif_pos hy
  obtain ⟨χ, hm, hd, hχ⟩ := S.poly_nat_deg_prod_mem_lem_4 hS l 0
  have hc := hχ Ω z f hz fun y hy _ => by
    rw [hf y hy]; exact (S.polynomial_rings_exists_of_ideal_prime_lem_4 hS l (hp y) hy).choose_spec.2.2.1
  refine ⟨f, ?_, fun y hy => ?_⟩
  · have h2 := congrArg Polynomial.natDegree hc
    rw [hm.natDegree_map, hd, Polynomial.natDegree_prod_of_monic] at h2
    · rw [h2]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [(Polynomial.monic_X_sub_C _).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    · intro y _
      exact (Polynomial.monic_X_sub_C _).pow _
  · rw [hf y hy]
    exact ⟨(S.polynomial_rings_exists_of_ideal_prime_lem_4 hS l (hp y) hy).choose_spec.1,
      (S.polynomial_rings_exists_of_ideal_prime_lem_4 hS l (hp y) hy).choose_spec.2.2.2⟩

theorem polynomial_rings_iff_of_ideal_lem_6 [IsAlgClosed Ω] {D : Ideal S.R} (h : S.ArtinGaloisNs28 D) {π e : ℕ}
    (hπ : S.push^[π] D = D) (he : S.Loc π D e) {z : S.ι → Ω} (hz : polyIdealPrimeDef k z = D) :
    ∃ c r : ℕ, 0 < c ∧ c * S.d ^ π = S.d ^ (π * S.n) ∧ e * c + r = S.d ^ (π * S.n) ∧
      (r = 0 ↔ ∀ y, S.ArtinGaloisNs2186 y → S.matrix_linear_exists_lem_20^[π] y = z → polyIdealPrimeDef k y = D) := by
  classical
  have h_mem_hyp_1824 : S.ArtinGaloisNs2186 z := show S.I ≤ polyIdealPrimeDef k z by rw [hz]; exact h.2.1
  obtain ⟨f, hsum, hf⟩ := S.sum_lt_lem_132 hS π h_mem_hyp_1824
  have hcard := S.ncard_abs_eq_of_ideal_lem hS h hπ hz
  set T := (S.abs_eq_lem_744 π z).toFinset
  have hT : ∀ y, y ∈ T ↔ S.ArtinGaloisNs2186 y ∧ S.matrix_linear_exists_lem_20^[π] y = z := fun y => Set.Finite.mem_toFinset _
  have h_eq_hyp_1016 : ((T.filter fun y => polyIdealPrimeDef k y = D : Finset _) : Set (S.ι → Ω)) =
      {y | polyIdealPrimeDef k y = D ∧ S.matrix_linear_exists_lem_20^[π] y = z} := by
    ext y
    simp only [Finset.coe_filter, hT, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩; exact ⟨⟨show S.I ≤ polyIdealPrimeDef k y by rw [h3]; exact h.2.1, h2⟩, h3⟩
  have hpos : 0 < S.d ^ (π * S.n) := pow_pos (by have := S.two_le; omega) _
  refine ⟨(T.filter fun y => polyIdealPrimeDef k y = D).card, ∑ y ∈ T.filter (fun y => ¬ polyIdealPrimeDef k y = D), f y,
    ?_, ?_, ?_, ?_⟩
  · rw [← Set.ncard_coe_finset, h_eq_hyp_1016]
    rcases Nat.eq_zero_or_pos {y | polyIdealPrimeDef k y = D ∧ S.matrix_linear_exists_lem_20^[π] y = z}.ncard with h0 | h0
    · rw [h0, zero_mul] at hcard; omega
    · exact h0
  · rw [← Set.ncard_coe_finset, h_eq_hyp_1016, hcard]
  · rw [← hsum, ← Finset.sum_filter_add_sum_filter_not T (fun y => polyIdealPrimeDef k y = D)]
    congr 1
    rw [Finset.card_eq_sum_ones, Finset.mul_sum, mul_one]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_filter, hT] at hy
    exact (hf y hy.1.1).2 e (hy.2 ▸ he)
  · rw [Finset.sum_eq_zero_iff]
    constructor
    · intro h0 y hy hyz
      by_contra coeff_ne_zero_of_val_lem
      have := h0 y (by rw [Finset.mem_filter, hT]; exact ⟨⟨hy, hyz⟩, coeff_ne_zero_of_val_lem⟩)
      have := (hf y hy).1
      omega
    · intro core_arithmetic_eq_lem_7230 y hy
      rw [Finset.mem_filter, hT] at hy
      exact absurd (core_arithmetic_eq_lem_7230 y hy.1.1 hy.1.2) hy.2

theorem polynomial_rings_iff_of_ideal_lem_2 {D : Ideal S.R} (h : S.ArtinGaloisNs28 D) {π e : ℕ} (hπ : S.push^[π] D = D) (he : S.Loc π D e) :
    e ≤ S.d ^ π ∧ (e = S.d ^ π ↔ ∀ D', S.ArtinGaloisNs28 D' → S.push^[π] D' = D → D' = D) := by
  obtain ⟨K, _, _, _, z, hz⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem (k := k) h.1
  obtain ⟨c, r, hc, hcd, hs, hr⟩ := S.polynomial_rings_iff_of_ideal_lem_6 hS h hπ he hz
  refine ⟨?_, ⟨fun hed D' hD' h_step_hyp_31246 => ?_, fun core_arithmetic_eq_lem_7230 => ?_⟩⟩
  · refine Nat.le_of_mul_le_mul_right ?_ hc
    rw [mul_comm (S.d ^ π), hcd, ← hs]
    exact Nat.le_add_right _ _
  · by_contra coeff_ne_zero_of_val_lem
    obtain ⟨K', _, _, _, w, hw⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem (k := k) hD'.1
    have hz' : polyIdealPrimeDef k (S.matrix_linear_exists_lem_20^[π] w) = D := by rw [S.polynomial_rings_eq_lem_128, hw, h_step_hyp_31246]
    obtain ⟨c', r', hc', h_le_hyp_3746, hs', hr'⟩ := S.polynomial_rings_iff_of_ideal_lem_6 hS h hπ he hz'
    have hr0 : r' ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (hw ▸ hr'.1 h0 w
      (show S.I ≤ polyIdealPrimeDef k w by rw [hw]; exact hD'.2.1) rfl)
    rw [hed] at hs'
    rw [mul_comm] at h_le_hyp_3746
    omega
  · have : r = 0 := hr.2 fun y hy hyz => by
      have hl : polyIdealPrimeDef k (S.matrix_linear_exists_lem_20^[π] y) = D := by rw [hyz, hz]
      exact core_arithmetic_eq_lem_7230 _ (S.polynomial_rings_prop_of_ideal_lem_12 hy h hl) (by rw [← S.polynomial_rings_eq_lem_128, hl])
    rw [this, add_zero, ← hcd] at hs
    exact Nat.eq_of_mul_eq_mul_right hc (hs.trans (mul_comm _ _))
theorem polynomial_rings_prop_of_ideal_lem_18 {D : Ideal S.R} (l : ℕ) (hc : ∀ j ≤ l, ¬ S.CoreArithmeticPointsNs (S.push^[j] D)) :
    S.Loc (l + 1) D 1 := by
  induction l with
  | zero => simpa [CoreArithmeticPointsNs] using hc 0 le_rfl
  | succ l ih =>
    have h1 := ih (fun j hj => hc j (by omega))
    have h2 : S.Loc 1 (S.push^[l + 1] D) 1 := by
      have := hc (l + 1) le_rfl
      simpa [CoreArithmeticPointsNs] using this
    simpa using S.polynomial_rings_prop_of_ideal_lem_36 hS h1 h2

omit hS in
theorem abs_eq_of_ideal_lem {D : Ideal S.R} (hD : S.ArtinGaloisNs28 D) (j : ℕ) : S.ArtinGaloisNs28 (S.push^[j] D) := by
  induction j with
  | zero => simpa using hD
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2, -⟩ := id ih
    exact (S.polynomial_rings_iff_of_ideal_prime_lem h1 h2).2 ih

theorem polynomial_rings_exists_of_ideal_lem_12 {D : Ideal S.R} (hD : S.ArtinGaloisNs28 D) (hE : S.MatrixLinearNs2246 D) :
    ∃ π, 0 < π ∧ S.push^[π] D = D ∧ ∃ j < π, S.CoreArithmeticPointsNs (S.push^[j] D) := by
  obtain ⟨π, hπ, h⟩ := (S.polynomial_rings_iff_of_ideal_lem hD).1 hE
  have hper : S.push^[π] D = D := (h D hD).2 rfl
  refine ⟨π, hπ, hper, ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨hP, hI, -⟩ := id hD
  obtain ⟨e, -, -, hl, hu⟩ := S.polynomial_rings_exists_of_ideal_prime_lem_4 hS π hP hI
  have h_step_hyp_31388 := (S.polynomial_rings_iff_of_ideal_lem_2 hS hD hper hl).2.2 (fun D' hD' h' => (h D' hD').1 h')
  have h1 : S.Loc π D 1 := by
    obtain ⟨l, rfl⟩ : ∃ l, π = l + 1 := ⟨π - 1, by omega⟩
    exact S.polynomial_rings_prop_of_ideal_lem_18 hS l (fun j hj => hno j (by omega))
  have he := hu 1 h1
  subst he
  have hd : 1 < S.d ^ π := Nat.one_lt_pow (by omega) (by have := S.two_le; omega)
  rw [← h_step_hyp_31388] at hd
  exact lt_irrefl 1 hd

theorem abs_eq_lem_204 : {D | S.ArtinGaloisNs28 D ∧ S.MatrixLinearNs2246 D}.Finite := by
  refine ((S.abs_eq_lem_828 hS).biUnion fun c _ =>
    (Set.finite_Iio (Function.minimalPeriod S.push c)).image fun i => S.push^[i] c).subset ?_
  rintro D ⟨hD, hE⟩
  obtain ⟨π, hπ, hper, j, hj, hc⟩ := S.polynomial_rings_exists_of_ideal_lem_12 hS hD hE
  have hcp : Function.IsPeriodicPt S.push π (S.push^[j] D) := by
    show S.push^[π] (S.push^[j] D) = S.push^[j] D
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
  have hmp := hcp.minimalPeriod_pos hπ
  refine Set.mem_biUnion (x := S.push^[j] D) ⟨S.abs_eq_of_ideal_lem hD j, hc⟩
    ⟨(π - j) % Function.minimalPeriod S.push (S.push^[j] D), Nat.mod_lt _ hmp, ?_⟩
  show S.push^[(π - j) % Function.minimalPeriod S.push (S.push^[j] D)] (S.push^[j] D) = D
  rw [Function.iterate_mod_minimalPeriod_eq, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hj.le, hper]
theorem polynomial_rings_iff_of_ideal_lem_4 {D : Ideal S.R} (h : S.ArtinGaloisNs28 D) : S.MatrixLinearNs2246 (S.push D) ↔ S.MatrixLinearNs2246 D := by
  constructor
  · intro hE
    refine hE.subset ?_
    rintro D' ⟨hD', j, hj⟩
    exact ⟨hD', j + 1, by rw [Function.iterate_succ_apply', hj]⟩
  · intro hE
    obtain ⟨π, hπ, H⟩ := (S.polynomial_rings_iff_of_ideal_lem h).1 hE
    have hper : S.push^[π] D = D := (H D h).2 rfl
    refine hE.subset ?_
    rintro D' ⟨hD', j, hj⟩
    refine ⟨hD', (π - 1) + j, ?_⟩
    have hπ' : π - 1 + 1 = π := Nat.sub_add_cancel hπ
    rw [Function.iterate_add_apply, hj, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, hπ', hper]
omit hS in
theorem ideal_abs_eq_lem_2 {D : Ideal S.R} (h : S.ArtinGaloisNs28 D) (j : ℕ) : S.ArtinGaloisNs28 (S.push^[j] D) := by
  induction j with
  | zero => simpa only [Function.iterate_zero, id] using h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (S.polynomial_rings_iff_of_ideal_prime_lem ih.1 ih.2.1).2 ih
theorem polynomial_rings_not_of_ideal_abs_lem {D : Ideal S.R} (h : S.ArtinGaloisNs28 D) (hf : S.WittSubspaceNs64 (S.push '' {c | S.ArtinGaloisNs28 c ∧ S.CoreArithmeticPointsNs c}) D) :
    ¬ S.MatrixLinearNs2246 D := by
  intro hE
  obtain ⟨π, hπ, hu⟩ := (S.polynomial_rings_iff_of_ideal_lem h).1 hE
  have hfix : S.push^[π] D = D := (hu D h).2 rfl
  have hnc : ∀ j, j < π → S.Loc 1 (S.push^[j] D) 1 := by
    intro j hj
    by_contra hc
    apply hf (π - j - 1) (S.push (S.push^[j] D)) ⟨_, ⟨S.ideal_abs_eq_lem_2 h j, hc⟩, rfl⟩
    rw [← Function.iterate_succ_apply' S.push j D, ← Function.iterate_add_apply]
    rw [show π - j - 1 + (j + 1) = π by omega, hfix]
  have hloc : ∀ m, 1 ≤ m → m ≤ π → S.Loc m D 1 := by
    intro m h1 hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · have h0 := hnc 0 (by omega)
        simpa only [Function.iterate_zero, id] using h0
      · have h2 := S.polynomial_rings_prop_of_ideal_lem_36 hS (ih hm0 (by omega)) (hnc m (by omega))
        rwa [one_mul] at h2
  have h1 : 1 = S.d ^ π :=
    (S.polynomial_rings_iff_of_ideal_lem_2 hS h hfix (hloc π hπ le_rfl)).2.2 (fun D' hD' hp => (hu D' hD').1 hp)
  have h2 : 1 < S.d ^ π := Nat.one_lt_pow (by omega) (by have := S.two_le; omega)
  omega
omit hS in
theorem prime_exists_of_ideal_lem_4 {A B : Type*} [CommRing A] [CommRing B] [IsDomain A]
    [IsIntegrallyClosed A] [IsDomain B] (f : A →+* B) (hf : Function.Injective f)
    (hi : f.IsIntegral) {p : Ideal A} [p.IsPrime]
    (Q : Ideal B) [Q.IsPrime] (hle : p ≤ Q.comap f) : ∃ P ≤ Q, P.IsPrime ∧ P.comap f = p := by
  let _ := f.toAlgebra
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hf
  have : Algebra.IsIntegral A B := ⟨hi⟩
  obtain ⟨P, hPQ, hP, hlo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p) (q := Q.under A) Q hle
  exact ⟨P, hPQ, hP, hlo.over.symm⟩

omit hS in
theorem polynomial_rings_eq_lem_4000 : S.push S.I = S.I := by
  obtain ⟨Ω, _, _, y, hy, -⟩ := S.prod_eq_zero_of_coeff_lem
  have h_mem_hyp_1824 : S.ArtinGaloisNs2186 y := hy.ge
  have h := (S.polynomial_rings_iff_lem_516 h_mem_hyp_1824).mpr hy
  unfold GeneralPosition at h
  rwa [S.artin_galois_le_lem_2412, hy] at h

omit hS in
theorem inj_prop_of_ideal_lem_2 (φ : S.R ⧸ S.I →ₐ[k] S.R ⧸ S.I)
    (hφ : ∀ a, φ (Ideal.Quotient.mk S.I a) = Ideal.Quotient.mk S.I (bind₁ S.F a)) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [hφ, Ideal.Quotient.eq_zero_iff_mem] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have h : a ∈ S.push S.I := hx
  rwa [S.polynomial_rings_eq_lem_4000] at h

omit hS in
theorem polynomial_rings_prop_of_ideal_lem_44 (φ : S.R ⧸ S.I →ₐ[k] S.R ⧸ S.I)
    (hφ : ∀ a, φ (Ideal.Quotient.mk S.I a) = Ideal.Quotient.mk S.I (bind₁ S.F a)) :
    φ.toRingHom.IsIntegral := by
  have := S.prime
  let ι : (S.R ⧸ S.I) →ₐ[k] FractionRing (S.R ⧸ S.I) :=
    IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
  have hι : Function.Injective ι := IsFractionRing.injective (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
  let y : S.ι → FractionRing (S.R ⧸ S.I) := fun i => ι (Ideal.Quotient.mk S.I (X i))
  have hy : ∀ P : S.R, aeval y P = ι (Ideal.Quotient.mk S.I P) := by
    intro P
    have h : aeval y = ι.comp (Ideal.Quotient.mkₐ k S.I) :=
      MvPolynomial.algHom_ext (fun i => by simp [y])
    rw [h]
    rfl
  have h_mem_hyp_1824 : S.ArtinGaloisNs2186 y := fun P hP => by
    show P ∈ RingHom.ker (aeval y : S.R →ₐ[k] FractionRing (S.R ⧸ S.I))
    rw [RingHom.mem_ker, hy, Ideal.Quotient.eq_zero_iff_mem.mpr hP, map_zero]
  have hX : ∀ i, φ.toRingHom.IsIntegralElem (Ideal.Quotient.mk S.I (X i)) := by
    intro i
    obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := S.polynomial_rings_eq_lem_5718 h_mem_hyp_1824 i
    let g : (S.R ⧸ S.I) →ₐ[k] FractionRing (S.R ⧸ S.I) := ι.comp φ
    have hT : Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20 y)) ≤ g.range := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨Ideal.Quotient.mk S.I (X j), ?_⟩
      show ι (φ _) = aeval y (S.F j)
      rw [hφ, bind₁_X_right, hy]
    have hlift :
        p.map (algebraMap (Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20 y))) (FractionRing (S.R ⧸ S.I)))
        ∈ Polynomial.lifts g.toRingHom := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      obtain ⟨b, hb⟩ := hT (p.coeff n).2
      exact ⟨b, hb⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (matrix_linear_eq_lem_7668.map _)
    refine ⟨q, hqm, hι ?_⟩
    rw [map_zero]
    show ι.toRingHom (Polynomial.eval₂ φ.toRingHom (Ideal.Quotient.mk S.I (X i)) q) = 0
    rw [Polynomial.hom_eval₂]
    show Polynomial.eval₂ g.toRingHom (y i) q = 0
    rw [← Polynomial.eval_map, hq, Polynomial.eval_map]
    exact hp
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction a using MvPolynomial.induction_on with
  | C c =>
    have h : Ideal.Quotient.mk S.I (C c) = φ.toRingHom (Ideal.Quotient.mk S.I (C c)) := by
      show _ = φ _
      rw [hφ, bind₁_C_right]
    rw [h]
    exact φ.toRingHom.isIntegralElem_map
  | add p q hp hq =>
    rw [map_add]
    exact RingHom.IsIntegralElem.add _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact RingHom.IsIntegralElem.mul _ hp (hX i)

theorem polynomial_rings_exists_of_ideal_prime_lem_6 {P : Ideal S.R} (hP : P.IsPrime) (hI : S.I ≤ P) {D} (h : S.ArtinGaloisNs28 D) (he : S.MatrixLinearNs2246 D) (hle : D ≤ S.push P) :
    ∃ D', S.ArtinGaloisNs28 D' ∧ S.MatrixLinearNs2246 D' ∧ D' ≤ P := by
  have := S.prime
  have := S.normal
  have := hP
  let φ : (S.R ⧸ S.I) →ₐ[k] (S.R ⧸ S.I) :=
    Ideal.Quotient.liftₐ S.I ((Ideal.Quotient.mkₐ k S.I).comp (bind₁ S.F))
      (fun a ha => by
        show Ideal.Quotient.mk S.I (bind₁ S.F a) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (S.maps a ha))
  have hφ : ∀ a, φ (Ideal.Quotient.mk S.I a) = Ideal.Quotient.mk S.I (bind₁ S.F a) := fun a => rfl
  have hinj := S.inj_prop_of_ideal_lem_2 φ hφ
  have hint := S.polynomial_rings_prop_of_ideal_lem_44 φ hφ
  have : (P.map (Ideal.Quotient.mk S.I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have : (D.map (Ideal.Quotient.mk S.I)).IsPrime := by
    have := h.1
    exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact h.2.1)
  have hle' :
      D.map (Ideal.Quotient.mk S.I) ≤ (P.map (Ideal.Quotient.mk S.I)).comap φ.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_comap]
    show φ (Ideal.Quotient.mk S.I a) ∈ _
    rw [hφ]
    exact Ideal.mem_map_of_mem _ (hle ha)
  obtain ⟨Q, hQP, hQ, val_fld_6416⟩ := prime_exists_of_ideal_lem_4 φ.toRingHom hinj hint _ hle'
  have := hQ
  have h_step_hyp_31246 : S.push (Q.comap (Ideal.Quotient.mk S.I)) = D := by
    ext a
    show Ideal.Quotient.mk S.I (bind₁ S.F a) ∈ Q ↔ a ∈ D
    rw [← hφ]
    show Ideal.Quotient.mk S.I a ∈ Q.comap φ.toRingHom ↔ a ∈ D
    rw [val_fld_6416, Ideal.mem_quotient_iff_mem h.2.1]
  have hIQ : S.I ≤ Q.comap (Ideal.Quotient.mk S.I) := fun a ha => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact Q.zero_mem
  have hDiv : S.ArtinGaloisNs28 (Q.comap (Ideal.Quotient.mk S.I)) :=
    (S.polynomial_rings_iff_of_ideal_prime_lem (Ideal.comap_isPrime _ Q) hIQ).mp (h_step_hyp_31246 ▸ h)
  refine ⟨_, hDiv, (S.polynomial_rings_iff_of_ideal_lem_4 hS hDiv).mp (h_step_hyp_31246 ▸ he), fun a ha => ?_⟩
  exact (Ideal.mem_quotient_iff_mem hI).mp (hQP ha)
omit hS in
theorem polynomial_rings_prop_of_prod_lem_20 {α : Type} (p : α → α) (K : Finset α) (φ : α → ℕ) (w : α → ℝ) (B Q : ℕ)
    (lam : ℝ)
    (hB : 1 ≤ B) (val_fld_4140 : 1 ≤ lam) (O : α → Prop) (hO : ∀ y, O y → O (p y)) (hw : ∀ y, 1 ≤ w y)
    (h_step_hyp_34598 : ∀ y, O y → φ y ≤ B) (h_step_hyp_18098 : ∀ y, O y → y ∉ K → φ y = 1)
    (hφw : ∀ y, O y → y ∈ K → Function.minimalPeriod p y = 0 → (φ y : ℝ) ≤ w y)
    (hQ : ∀ y ∈ K, Function.minimalPeriod p y ≤ Q)
    (hper : ∀ y, O y → y ∈ K → 0 < Function.minimalPeriod p y →
      ((∏ t ∈ Finset.range (Function.minimalPeriod p y), φ (p^[t] y) : ℕ) : ℝ) ≤
        lam ^ Function.minimalPeriod p y) (i : ℕ) :
    ∀ y, O y → ((∏ t ∈ Finset.range i, φ (p^[t] y) : ℕ) : ℝ) ≤
      (∏ t ∈ Finset.range i, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ i := by
  have hB' : (1 : ℝ) ≤ (B : ℝ) ^ Q := one_le_pow₀ (by exact_mod_cast hB)
  have hW : ∀ (j : ℕ) (z : α), 1 ≤ ∏ t ∈ Finset.range j, w (p^[t] z) := by
    intro j z
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.prod_range_succ]; exact one_le_mul_of_one_le_of_one_le ih (hw _)
  have h_step_hyp_61246 : ∀ (t : ℕ) (z : α), O z → O (p^[t] z) := by
    intro t
    induction t with
    | zero => intro z hz; simpa using hz
    | succ t ih => intro z hz; rw [Function.iterate_succ_apply']; exact hO _ (ih z hz)
  have key : ∀ (a W CoreArithmeticNs3740 : ℝ) (m n : ℕ), a ≤ W * (B : ℝ) ^ Q * lam ^ m → 0 ≤ W → W ≤ CoreArithmeticNs3740 → m ≤ n →
      a ≤ CoreArithmeticNs3740 * (B : ℝ) ^ Q * lam ^ n := by
    intro a W CoreArithmeticNs3740 m n ha h_prod_ne_zero_hyp_6 h_step_hyp_848 hmn
    refine ha.trans ?_
    have h1 : lam ^ m ≤ lam ^ n := pow_le_pow_right₀ val_fld_4140 hmn
    have h2 : (0 : ℝ) ≤ (B : ℝ) ^ Q := by positivity
    have h3 : (0 : ℝ) ≤ lam ^ m := by positivity
    calc W * (B : ℝ) ^ Q * lam ^ m ≤ CoreArithmeticNs3740 * (B : ℝ) ^ Q * lam ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_hyp_848 h2) h3
      _ ≤ CoreArithmeticNs3740 * (B : ℝ) ^ Q * lam ^ n := mul_le_mul_of_nonneg_left h1 (mul_nonneg (h_prod_ne_zero_hyp_6.trans h_step_hyp_848) h2)
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro y hy
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simpa using hB'
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hs : ∀ t, p^[t + 1] y = p^[t] (p y) := fun t => by
    rw [Function.iterate_add_apply, Function.iterate_one]
  by_cases hK : y ∈ K
  · by_cases hm : Function.minimalPeriod p y = 0
    · rw [Finset.prod_range_succ', Finset.prod_range_succ']
      simp only [hs, Function.iterate_zero_apply]
      push_cast
      have h1 := ih j (by omega) (p y) (hO y hy)
      have h2 := hφw y hy hK hm
      have h0 : (0 : ℝ) ≤ (∏ t ∈ Finset.range j, w (p^[t] (p y))) * (B : ℝ) ^ Q * lam ^ j := by
        have := hW j (p y); positivity
      push_cast at h1
      have h3 : (∏ t ∈ Finset.range j, (φ (p^[t] (p y)) : ℝ)) * (φ y : ℝ) ≤
          ((∏ t ∈ Finset.range j, w (p^[t] (p y))) * w y) * (B : ℝ) ^ Q * lam ^ j := by
        calc (∏ t ∈ Finset.range j, (φ (p^[t] (p y)) : ℝ)) * (φ y : ℝ)
            ≤ ((∏ t ∈ Finset.range j, w (p^[t] (p y))) * (B : ℝ) ^ Q * lam ^ j) * w y :=
              mul_le_mul h1 h2 (Nat.cast_nonneg _) h0
          _ = ((∏ t ∈ Finset.range j, w (p^[t] (p y))) * w y) * (B : ℝ) ^ Q * lam ^ j := by ring
      exact key _ _ _ j (j + 1) h3 (by have := hW j (p y); have := hw y; positivity) le_rfl
        (by omega)
    · have hπ : 0 < Function.minimalPeriod p y := Nat.pos_of_ne_zero hm
      set π := Function.minimalPeriod p y with h_step_hyp_21618
      have hfix : p^[π] y = y := (Function.isPeriodicPt_minimalPeriod p y).eq
      by_cases hle : π ≤ j + 1
      · obtain ⟨r, hr⟩ : ∃ r, j + 1 = π + r := ⟨j + 1 - π, by omega⟩
        have hshift : ∀ t, p^[π + t] y = p^[t] y := fun t => by
          rw [add_comm, Function.iterate_add_apply, hfix]
        rw [hr, Finset.prod_range_add, Finset.prod_range_add]
        simp only [hshift]
        push_cast
        have h1 := hper y hy hK hπ
        have h2 := ih r (by omega) y hy
        push_cast at h1 h2
        have hr0 : (0 : ℝ) ≤ ∏ t ∈ Finset.range r, (φ (p^[t] y) : ℝ) := by positivity
        have hWr := hW r y
        have h_eq_hyp_1340 := hW π y
        have h3 : (∏ t ∈ Finset.range π, (φ (p^[t] y) : ℝ)) *
            ∏ t ∈ Finset.range r, (φ (p^[t] y) : ℝ) ≤
            (∏ t ∈ Finset.range r, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ (π + r) := by
          calc (∏ t ∈ Finset.range π, (φ (p^[t] y) : ℝ)) * ∏ t ∈ Finset.range r, (φ (p^[t] y) : ℝ)
              ≤ lam ^ π * ((∏ t ∈ Finset.range r, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ r) :=
                mul_le_mul h1 h2 hr0 (by positivity)
            _ = (∏ t ∈ Finset.range r, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ (π + r) := by ring
        exact key _ _ _ (π + r) (π + r) h3 (by positivity)
          (le_mul_of_one_le_left (by positivity) h_eq_hyp_1340) le_rfl
      · have hbound : (∏ t ∈ Finset.range (j + 1), φ (p^[t] y)) ≤ B ^ Q := by
          refine (Finset.prod_le_pow_card _ _ B (fun t _ => h_step_hyp_34598 _ (h_step_hyp_61246 t y hy))).trans ?_
          rw [Finset.card_range]
          exact Nat.pow_le_pow_right hB (by have := hQ y hK; omega)
        have h1 : ((∏ t ∈ Finset.range (j + 1), φ (p^[t] y) : ℕ) : ℝ) ≤
            1 * (B : ℝ) ^ Q * lam ^ 0 := by
          simp only [one_mul, pow_zero, mul_one]; exact_mod_cast hbound
        exact key _ _ _ 0 (j + 1) h1 zero_le_one (hW _ _) (Nat.zero_le _)
  · rw [Finset.prod_range_succ', Finset.prod_range_succ']
    simp only [hs, Function.iterate_zero_apply, h_step_hyp_18098 y hy hK, mul_one]
    have h1 := ih j (by omega) (p y) (hO y hy)
    have hW' := hW j (p y)
    exact key _ _ _ j (j + 1) h1 (by positivity) (le_mul_of_one_le_right (by positivity) (hw y))
      (by omega)
theorem polynomial_rings_le_lem_1344 : ∃ C lam : ℝ, 0 < lam ∧ lam < S.d ∧ ∀ (i e : ℕ) (D), S.ArtinGaloisNs28 D → ¬ S.MatrixLinearNs2246 D → S.Loc i D e →
    (e : ℝ) ≤ C * lam ^ i := by
  classical
  have hd : (2 : ℝ) ≤ S.d := by exact_mod_cast S.two_le
  have hex : ∀ D, ∃ e, S.ArtinGaloisNs28 D → 0 < e ∧ e ≤ S.d ^ S.n ∧ S.Loc 1 D e := by
    intro D
    by_cases hD : S.ArtinGaloisNs28 D
    · obtain ⟨e, he0, hed, h_le_hyp_4608, -⟩ := S.polynomial_rings_exists_of_ideal_prime_lem_4 hS 1 hD.1 hD.2.1
      exact ⟨e, fun _ => ⟨he0, by simpa using hed, h_le_hyp_4608⟩⟩
    · exact ⟨1, fun h => absurd h hD⟩
  choose φ hφ using hex
  have huniq : ∀ (l : ℕ) (D) (e e' : ℕ), S.ArtinGaloisNs28 D → S.Loc l D e → S.Loc l D e' → e = e' := by
    intro l D e e' hD he matrix_linear_eq_zero_lem_1192
    obtain ⟨e0, -, -, -, h0⟩ := S.polynomial_rings_exists_of_ideal_prime_lem_4 hS l hD.1 hD.2.1
    rw [h0 e he, h0 e' matrix_linear_eq_zero_lem_1192]
  have hDiv : ∀ (t : ℕ) (D), S.ArtinGaloisNs28 D → S.ArtinGaloisNs28 (S.push^[t] D) := by
    intro t
    induction t with
    | zero => intro D hD; simpa using hD
    | succ t ih =>
      intro D hD
      rw [Function.iterate_succ_apply']
      exact (S.polynomial_rings_iff_of_ideal_prime_lem (ih D hD).1 (ih D hD).2.1).2 (ih D hD)
  have h_step_hyp_25470 : ∀ (t : ℕ) (D), ¬ S.MatrixLinearNs2246 D → ¬ S.MatrixLinearNs2246 (S.push^[t] D) := by
    intro t D hD hE
    apply hD
    refine Set.Finite.subset hE ?_
    rintro D' ⟨hD', j, hj⟩
    exact ⟨hD', t + j, by rw [Function.iterate_add_apply, hj]⟩
  have h_step_hyp_62268 : ∀ D, S.Loc 0 D 1 := by
    intro D Ω _ _ _ y O hy _
    have : S.sum_ne_zero_of_abs_lem O 0 y = {y} := by
      ext y'
      simp only [sum_ne_zero_of_abs_lem, Function.iterate_zero_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, h, -⟩; exact h
      · rintro rfl; exact ⟨hy.ge, rfl, fun i => by simp⟩
    rw [this, Set.ncard_singleton]
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ (i : ℕ) (D), S.ArtinGaloisNs28 D → S.Loc i D (∏ t ∈ Finset.range i, φ (S.push^[t] D)) := by
    intro i
    induction i with
    | zero => intro D _; simpa using h_step_hyp_62268 D
    | succ i ih =>
      intro D hD
      rw [Finset.prod_range_succ]
      exact S.polynomial_rings_prop_of_ideal_lem_36 hS (ih D hD) ((hφ _ (hDiv i D hD)).2.2)
  set K := (S.abs_eq_lem_828 hS).toFinset with h_step_hyp_26958
  have h_iff_hyp_38 : ∀ D, D ∈ K ↔ S.ArtinGaloisNs28 D ∧ S.CoreArithmeticPointsNs D := fun D => by
    rw [h_step_hyp_26958, Set.Finite.mem_toFinset]; exact Iff.rfl
  set Q := ∑ c ∈ K, Function.minimalPeriod S.push c with h_step_hyp_55996
  have hQ : ∀ c ∈ K, Function.minimalPeriod S.push c ≤ Q := fun c hc =>
    Finset.single_le_sum (f := fun c => Function.minimalPeriod S.push c) (fun _ _ => Nat.zero_le _)
      hc
  set B := S.d ^ S.n with h_step_hyp_21066
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by have := S.two_le; omega)
  set ε : ℝ := 1 / (((Q : ℝ) + 1) * (S.d : ℝ) ^ Q) with h_step_hyp_16728
  have hε0 : 0 < ε := by positivity
  have prop_fld_734 : ε ≤ 1 := by
    rw [h_step_hyp_16728, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (S.d : ℝ) ^ Q := one_le_pow₀ (by linarith)
    nlinarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  set lam : ℝ := S.d - ε with h_step_hyp_52304
  have h_le_hyp_9244 : 1 ≤ lam := by rw [h_step_hyp_52304]; linarith
  have h_lt_hyp_162 : lam < S.d := by rw [h_step_hyp_52304]; linarith
  have h_step_hyp_37110 : ∀ π : ℕ, π ≤ Q → (S.d : ℝ) ^ π - 1 ≤ lam ^ π := by
    intro π h_mem_hyp_3928
    have core_arithmetic_exists_lem_828 : (0 : ℝ) < S.d := by linarith
    have ha : (-2 : ℝ) ≤ -ε / S.d := by
      rw [le_div_iff₀ core_arithmetic_exists_lem_828]; nlinarith
    have hb := one_add_mul_le_pow ha π
    have hl : lam = S.d * (1 + -ε / S.d) := by
      rw [h_step_hyp_52304]; field_simp; ring
    have deriv_coeff_nat_deg_le_lem_6 : (S.d : ℝ) ^ π ≤ (S.d : ℝ) ^ Q := pow_le_pow_right₀ (by linarith) h_mem_hyp_3928
    have h_step_hyp_53726 : (π : ℝ) * (S.d : ℝ) ^ π ≤ ((Q : ℝ) + 1) * (S.d : ℝ) ^ Q :=
      mul_le_mul (by exact_mod_cast (by omega : π ≤ Q + 1)) deriv_coeff_nat_deg_le_lem_6 (by positivity) (by positivity)
    have h_step_hyp_47216 : (π : ℝ) * ε * (S.d : ℝ) ^ π ≤ 1 := by
      rw [h_step_hyp_16728]
      have hden : (0 : ℝ) < ((Q : ℝ) + 1) * (S.d : ℝ) ^ Q := by positivity
      rw [show (π : ℝ) * (1 / (((Q : ℝ) + 1) * (S.d : ℝ) ^ Q)) * (S.d : ℝ) ^ π =
        (π : ℝ) * (S.d : ℝ) ^ π / (((Q : ℝ) + 1) * (S.d : ℝ) ^ Q) by ring]
      rw [div_le_one hden]; exact h_step_hyp_53726
    have core_arithmetic_prop_of_abs_lem_6 : (0 : ℝ) ≤ (S.d : ℝ) ^ π := by positivity
    have e1 : lam ^ π = (S.d : ℝ) ^ π * (1 + -ε / S.d) ^ π := by rw [hl, mul_pow]
    have e2 : (S.d : ℝ) ^ π * (1 + π * (-ε / S.d)) =
        (S.d : ℝ) ^ π - π * ε * (S.d : ℝ) ^ π / S.d := by
      field_simp
      ring
    have matrix_linear_eq_lem_9940 : (π : ℝ) * ε * (S.d : ℝ) ^ π / S.d ≤ 1 := by
      rw [div_le_one core_arithmetic_exists_lem_828]; linarith
    calc (S.d : ℝ) ^ π - 1 ≤ (S.d : ℝ) ^ π - π * ε * (S.d : ℝ) ^ π / S.d := by linarith
      _ = (S.d : ℝ) ^ π * (1 + π * (-ε / S.d)) := e2.symm
      _ ≤ (S.d : ℝ) ^ π * (1 + -ε / S.d) ^ π := mul_le_mul_of_nonneg_left hb core_arithmetic_prop_of_abs_lem_6
      _ = lam ^ π := e1.symm
  refine ⟨(B : ℝ) ^ K.card * (B : ℝ) ^ Q, lam, by linarith, h_lt_hyp_162, ?_⟩
  intro i e D hD hE he
  have heq : e = ∏ t ∈ Finset.range i, φ (S.push^[t] D) := huniq i D _ _ hD he (mvpoly_poly_tot_deg_le_lem_206 i D hD)
  let O : Ideal S.R → Prop := fun y => S.ArtinGaloisNs28 y ∧ ¬ S.MatrixLinearNs2246 y
  have hO : ∀ y, O y → O (S.push y) := fun y hy => by
    refine ⟨?_, ?_⟩
    · simpa using hDiv 1 y hy.1
    · simpa using h_step_hyp_25470 1 y hy.2
  let w : Ideal S.R → ℝ := fun y =>
    if y ∈ K ∧ Function.minimalPeriod S.push y = 0 then (B : ℝ) else 1
  have hw : ∀ y, 1 ≤ w y := fun y => by
    simp only [w]; split_ifs
    · exact_mod_cast hB
    · exact le_rfl
  have h_step_hyp_34598 : ∀ y, O y → φ y ≤ B := fun y hy => (hφ y hy.1).2.1
  have h_step_hyp_18098 : ∀ y, O y → y ∉ K → φ y = 1 := fun y hy h_step_hyp_17542 => by
    have hnc : ¬ S.CoreArithmeticPointsNs y := fun hc => h_step_hyp_17542 ((h_iff_hyp_38 y).2 ⟨hy.1, hc⟩)
    have h1 : S.Loc 1 y 1 := by simpa [CoreArithmeticPointsNs] using hnc
    exact huniq 1 y _ _ hy.1 (hφ y hy.1).2.2 h1
  have hφw : ∀ y, O y → y ∈ K → Function.minimalPeriod S.push y = 0 → (φ y : ℝ) ≤ w y := by
    intro y hy h_step_hyp_17542 hm
    have hwy : w y = B := by simp [w, h_step_hyp_17542, hm]
    rw [hwy]
    exact_mod_cast h_step_hyp_34598 y hy
  have hper : ∀ y, O y → y ∈ K → 0 < Function.minimalPeriod S.push y →
      ((∏ t ∈ Finset.range (Function.minimalPeriod S.push y), φ (S.push^[t] y) : ℕ) : ℝ) ≤
        lam ^ Function.minimalPeriod S.push y := by
    intro y hy h_step_hyp_17542 hπ
    set π := Function.minimalPeriod S.push y
    have hfix : S.push^[π] y = y := (Function.isPeriodicPt_minimalPeriod S.push y).eq
    have hl := mvpoly_poly_tot_deg_le_lem_206 π y hy.1
    obtain ⟨hle, hiff⟩ := S.polynomial_rings_iff_of_ideal_lem_2 hS hy.1 hfix hl
    have coeff_ne_zero_of_val_lem : (∏ t ∈ Finset.range π, φ (S.push^[t] y)) ≠ S.d ^ π := by
      intro h
      apply hy.2
      refine (S.polynomial_rings_iff_of_ideal_lem hy.1).2 ⟨π, hπ, fun D' hD' => ⟨hiff.1 h D' hD', fun h' => h' ▸ hfix⟩⟩
    have hlt : (∏ t ∈ Finset.range π, φ (S.push^[t] y)) + 1 ≤ S.d ^ π := by
      have := lt_of_le_of_ne hle coeff_ne_zero_of_val_lem; omega
    have hlt' : ((∏ t ∈ Finset.range π, φ (S.push^[t] y) : ℕ) : ℝ) + 1 ≤ (S.d : ℝ) ^ π := by
      exact_mod_cast hlt
    have := h_step_hyp_37110 π (hQ y h_step_hyp_17542)
    linarith
  have h_eq_hyp_1326 :=
    polynomial_rings_prop_of_prod_lem_20 S.push K φ w B Q lam hB h_le_hyp_9244 O hO hw h_step_hyp_34598 h_step_hyp_18098 hφw hQ hper i D ⟨hD, hE⟩
  have h_le_hyp_9018 : (∏ t ∈ Finset.range i, w (S.push^[t] D)) ≤ (B : ℝ) ^ K.card := by
    have hsplit : (∏ t ∈ Finset.range i, w (S.push^[t] D)) = (B : ℝ) ^ ((Finset.range i).filter
        (fun t => S.push^[t] D ∈ K ∧ Function.minimalPeriod S.push (S.push^[t] D) = 0)).card := by
      simp only [w]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [hsplit]
    refine pow_le_pow_right₀ (by exact_mod_cast hB) ?_
    refine Finset.card_le_card_of_injOn (fun t => S.push^[t] D) ?_ ?_
    · intro t ht
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht
      exact ht.2.1
    · intro t ht t' ht' h_ne_hyp_304
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht ht'
      simp only at h_ne_hyp_304
      by_contra coeff_ne_zero_of_val_lem
      rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hlt | hlt
      · have hp : Function.IsPeriodicPt S.push (t' - t) (S.push^[t] D) := by
          show S.push^[t' - t] (S.push^[t] D) = S.push^[t] D
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, h_ne_hyp_304]
        exact absurd ht.2.2 (Nat.pos_iff_ne_zero.1 (hp.minimalPeriod_pos (by omega)))
      · have hp : Function.IsPeriodicPt S.push (t - t') (S.push^[t'] D) := by
          show S.push^[t - t'] (S.push^[t'] D) = S.push^[t'] D
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, h_ne_hyp_304]
        exact absurd ht'.2.2 (Nat.pos_iff_ne_zero.1 (hp.minimalPeriod_pos (by omega)))
  rw [heq]
  refine h_eq_hyp_1326.trans ?_
  have h0 : (0 : ℝ) ≤ (B : ℝ) ^ Q * lam ^ i := by positivity
  calc (∏ t ∈ Finset.range i, w (S.push^[t] D)) * (B : ℝ) ^ Q * lam ^ i
      = (∏ t ∈ Finset.range i, w (S.push^[t] D)) * ((B : ℝ) ^ Q * lam ^ i) := by ring
    _ ≤ (B : ℝ) ^ K.card * ((B : ℝ) ^ Q * lam ^ i) := mul_le_mul_of_nonneg_right h_le_hyp_9018 h0
    _ = (B : ℝ) ^ K.card * (B : ℝ) ^ Q * lam ^ i := by ring
theorem NcardAbsStruct30 {D} (h : S.ArtinGaloisNs28 D) : ∃ c : ℕ, ∀ (l e : ℕ) (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (y : S.ι → Ω) (O : ValuationSubring Ω), S.GeneralPosition y → S.Loc l D e →
      {y' | S.ArtinGaloisNs2186 y' ∧ S.matrix_linear_exists_lem_20^[l] y' = y ∧ IsMvpolyPolyPropPred34 O y' D}.ncard * S.d ^ l ≤ c * e * S.d ^ (l * S.n) := by
  classical
  obtain ⟨h_step_hyp_15138, hID, matrix_linear_mem_lem_1702⟩ := h
  obtain ⟨m, hm, hmn⟩ : ∃ m : ℕ, Algebra.trdeg k (S.R ⧸ D) = m ∧ m + 1 = S.n := by
    have hlt : Algebra.trdeg k (S.R ⧸ D) < Cardinal.aleph0 := by
      by_contra hc'
      have hc := not_lt.1 hc'
      rw [Cardinal.add_one_of_aleph0_le hc] at matrix_linear_mem_lem_1702
      exact absurd (matrix_linear_mem_lem_1702 ▸ hc) (not_le.2 (Cardinal.natCast_lt_aleph0 (n := S.n)))
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hlt
    refine ⟨m, hm, ?_⟩
    rw [hm] at matrix_linear_mem_lem_1702
    exact_mod_cast matrix_linear_mem_lem_1702
  obtain ⟨C, hC⟩ := S.NcardAbsIdealStruct h_step_hyp_15138 hID hm
  refine ⟨C, fun l e Ω _ _ _ y O hy hl => ?_⟩
  have deriv_coeff_nat_deg_le_lem_6 : S.d ^ (l * S.n) = S.d ^ (l * m) * S.d ^ l := by
    rw [← hmn, mul_add, mul_one, pow_add]
  rw [deriv_coeff_nat_deg_le_lem_6]
  set T := {y' | S.ArtinGaloisNs2186 y' ∧ S.matrix_linear_exists_lem_20^[l] y' = y ∧ IsMvpolyPolyPropPred34 O y' D} with hT
  rcases T.eq_empty_or_nonempty with val_fld_2864 | ⟨sumDef_200, hy0⟩
  · rw [val_fld_2864]; simp
  have hO : Over k O := hy0.2.2.1
  let φ : k →+* O := (algebraMap k Ω).codRestrict O hO
  let res : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  let _ : Algebra k (IsLocalRing.ResidueField O) := (res.comp φ).toAlgebra
  let h_eq_hyp_5026 : (S.ι → O) → (S.ι → O) := fun w i => eval₂ φ w (S.F i)
  have hsub : ∀ (w : S.ι → O) (P : S.R),
      ((eval₂ φ w P : O) : Ω) = aeval (fun i => (w i : Ω)) P := by
    intro w P
    have := MvPolynomial.eval₂_comp_left O.subtype φ w P
    rw [ValuationSubring.subtype_apply] at this
    rw [this, aeval_def]
    rfl
  have hres : ∀ (w : S.ι → O) (P : S.R),
      res (eval₂ φ w P) = aeval (fun i => res (w i)) P := by
    intro w P
    rw [MvPolynomial.eval₂_comp_left, aeval_def]
    rfl
  have h_step_hyp_59424 : ∀ (j : ℕ) (w : S.ι → O),
      S.matrix_linear_exists_lem_20^[j] (fun i => (w i : Ω)) = fun i => ((h_eq_hyp_5026^[j] w i : O) : Ω) := by
    intro j
    induction j with
    | zero => intro w; rfl
    | succ j ih =>
      intro w
      have step : S.matrix_linear_exists_lem_20 (fun i => (w i : Ω)) = fun i => ((h_eq_hyp_5026 w i : O) : Ω) :=
        funext fun i => (hsub w (S.F i)).symm
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step, ih]
  have h_step_hyp_18322 : ∀ (j : ℕ) (w : S.ι → O),
      S.matrix_linear_exists_lem_20^[j] (fun i => res (w i)) = fun i => res (h_eq_hyp_5026^[j] w i) := by
    intro j
    induction j with
    | zero => intro w; rfl
    | succ j ih =>
      intro w
      have step : S.matrix_linear_exists_lem_20 (fun i => res (w i)) = fun i => res (h_eq_hyp_5026 w i) :=
        funext fun i => (hres w (S.F i)).symm
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step, ih]
  let lift : (S.ι → Ω) → (S.ι → O) := fun x i =>
    if hx : x i ∈ O then ⟨x i, hx⟩ else 0
  have hlift : ∀ x : S.ι → Ω, (∀ i, x i ∈ O) → (fun i => (lift x i : Ω)) = x := by
    intro x hx
    funext i
    simp [lift, hx i]
  have h_mem_hyp_2612 : ∀ y' ∈ T, ∀ i, y i ∈ O ∧ h_eq_hyp_5026^[l] (lift y') i = lift y i := by
    intro y' hy' i
    have h1 := h_step_hyp_59424 l (lift y')
    rw [hlift y' hy'.2.2.2.1, hy'.2.1] at h1
    have h2 : y i = ((h_eq_hyp_5026^[l] (lift y') i : O) : Ω) := congrFun h1 i
    have hyi : y i ∈ O := h2 ▸ (h_eq_hyp_5026^[l] (lift y') i).2
    refine ⟨hyi, Subtype.ext ?_⟩
    rw [← h2]
    simp [lift, hyi]
  let red : (S.ι → Ω) → (S.ι → IsLocalRing.ResidueField O) := fun x i => res (lift x i)
  let z := red y
  let W := {w : S.ι → IsLocalRing.ResidueField O | D ≤ polyIdealPrimeDef k w ∧ S.matrix_linear_exists_lem_20^[l] w = z}
  have hW : ∀ y' ∈ T, red y' ∈ W := by
    intro y' hy'
    refine ⟨fun P hP => ?_, ?_⟩
    · show P ∈ RingHom.ker _
      rw [RingHom.mem_ker]
      have core_arithmetic_eq_lem_15176 := (hy'.2.2.2.2 P).1 hP
      have e1 := hsub (lift y') P
      rw [hlift y' hy'.2.2.2.1] at e1
      rw [← e1] at core_arithmetic_eq_lem_15176
      have hm' := (ValuationSubring.valuation_lt_one_iff O _).2 core_arithmetic_eq_lem_15176
      show aeval (fun i => res (lift y' i)) P = 0
      rw [← hres]
      exact (Ideal.Quotient.eq_zero_iff_mem).2 hm'
    · show S.matrix_linear_exists_lem_20^[l] (fun i => res (lift y' i)) = fun i => res (lift y i)
      rw [h_step_hyp_18322]
      funext i
      rw [(h_mem_hyp_2612 y' hy' i).2]
  have hTfin : T.Finite := (S.abs_eq_lem_744 l y).subset fun y' hy' => ⟨hy'.1, hy'.2.1⟩
  have h_finite_hyp_196 : W.Finite := (S.abs_eq_lem_744 l z).subset fun w hw => ⟨le_trans hID hw.1, hw.2⟩
  have hgen : ∀ (j : ℕ) (x : S.ι → Ω), S.ArtinGaloisNs2186 x → S.GeneralPosition (S.matrix_linear_exists_lem_20^[j] x) → S.GeneralPosition x := by
    intro j
    induction j with
    | zero => intro x _ hx; exact hx
    | succ j ih =>
      intro x hx hg
      rw [Function.iterate_succ_apply] at hg
      exact (S.polynomial_rings_iff_lem_516 hx).1 (ih _ hx.matrix_linear_exists_lem_20 hg)
  have h_step_hyp_26934 : ∀ y' ∈ hTfin.toFinset,
      (hTfin.toFinset.filter fun a => red a = red y').card ≤ e := by
    intro y' hy'
    rw [Set.Finite.mem_toFinset] at hy'
    have h_step_hyp_47996 : (S.sum_ne_zero_of_abs_lem O l y').ncard = e :=
      hl Ω y' O (hgen l y' hy'.1 (by rw [hy'.2.1]; exact hy)) hy'.2.2
    have h_eq_hyp_6202 : (S.sum_ne_zero_of_abs_lem O l y').Finite :=
      (S.abs_eq_lem_744 l (S.matrix_linear_exists_lem_20^[l] y')).subset fun x hx => ⟨hx.1, hx.2.1⟩
    rw [← h_step_hyp_47996, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun a ha => ?_) h_eq_hyp_6202
    rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset] at ha
    obtain ⟨ha, hra⟩ := ha
    refine ⟨ha.1, by rw [ha.2.1, hy'.2.1], fun i => ?_⟩
    have hri : res (lift a i) = res (lift y' i) := congrFun hra i
    have h_step_hyp_62116 := Ideal.Quotient.eq.1 hri
    have := (ValuationSubring.valuation_lt_one_iff O _).1 h_step_hyp_62116
    have matrix_linear_eq_lem_13958 : ((lift a i : O) : Ω) = a i := congrFun (hlift a ha.2.2.2.1) i
    have mvpolyPolyMvpolyDef_202 : ((lift y' i : O) : Ω) = y' i := congrFun (hlift y' hy'.2.2.2.1) i
    simpa [matrix_linear_eq_lem_13958, mvpolyPolyMvpolyDef_202] using this
  have h_step_hyp_6472 : ((hTfin.toFinset.image red : Finset _) : Set _) ⊆ W := by
    intro w hw
    rw [Finset.coe_image, Set.Finite.coe_toFinset] at hw
    obtain ⟨y', hy', rfl⟩ := hw
    exact hW y' hy'
  have hcard : T.ncard ≤ e * (C * S.d ^ (l * m)) := by
    rw [Set.ncard_eq_toFinset_card T hTfin]
    refine (Finset.card_le_mul_card_image (f := red) _ e fun b hb => ?_).trans
      (Nat.mul_le_mul_left e ?_)
    · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hb
      exact h_step_hyp_26934 y' hy'
    · calc (hTfin.toFinset.image red).card
          = (↑(hTfin.toFinset.image red) : Set (S.ι → IsLocalRing.ResidueField O)).ncard :=
            (Set.ncard_coe_finset _).symm
        _ ≤ W.ncard := Set.ncard_le_ncard h_step_hyp_6472 h_finite_hyp_196
        _ ≤ C * S.d ^ (l * m) := hC _ l z
  calc T.ncard * S.d ^ l ≤ e * (C * S.d ^ (l * m)) * S.d ^ l := Nat.mul_le_mul_right _ hcard
    _ = C * e * (S.d ^ (l * m) * S.d ^ l) := by ring
omit hS in
theorem polynomial_rings_mem_lem_142 {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω} (hy : ∀ i, y i ∈ O) (P : S.R) :
    aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

omit hS in
theorem polynomial_rings_prop_of_ideal_lem_26 {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : IsMvpolyPolyPropPred34 O y D) :
    IsMvpolyPolyPropPred34 O (S.matrix_linear_exists_lem_20 y) (S.push D) := by
  obtain ⟨hO, hy, hD⟩ := h
  refine ⟨hO, fun i => S.polynomial_rings_mem_lem_142 hO hy _, fun P => ?_⟩
  rw [push, Ideal.mem_comap, hD, aeval_bind₁]
  rfl

omit hS in
theorem ideal_prop_lem_12 {O : ValuationSubring Ω} (l : ℕ) : ∀ {y : S.ι → Ω} {D : Ideal S.R}, IsMvpolyPolyPropPred34 O y D →
    IsMvpolyPolyPropPred34 O (S.matrix_linear_exists_lem_20^[l] y) (S.push^[l] D) := by
  induction l with
  | zero => intro y D h; simpa using h
  | succ l ih =>
    intro y D h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (S.polynomial_rings_prop_of_ideal_lem_26 h)

omit hS in
theorem polynomial_rings_eq_of_ideal_lem_22 {O : ValuationSubring Ω} {y : S.ι → Ω} {D D' : Ideal S.R} (h : IsMvpolyPolyPropPred34 O y D)
    (h' : IsMvpolyPolyPropPred34 O y D') : D = D' := by
  ext P
  rw [h.2.2, h'.2.2]

omit hS in
theorem prime_le_of_ideal_lem_16 {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (hon : S.ArtinGaloisNs2186 y)
    (h : IsMvpolyPolyPropPred34 O y D) : D.IsPrime ∧ S.I ≤ D := by
  obtain ⟨hO, hy, hD⟩ := h
  have hle : ∀ P : S.R, O.valuation (aeval y P) ≤ 1 := fun P =>
    (O.valuation_le_one_iff _).2 (S.polynomial_rings_mem_lem_142 hO hy P)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, hD]
    simp
  · intro a b hab
    rw [hD, map_mul, Valuation.map_mul] at hab
    rw [hD, hD]
    by_contra hc
    push_neg at hc
    have ha : O.valuation (aeval y a) = 1 := le_antisymm (hle a) hc.1
    have hb : O.valuation (aeval y b) = 1 := le_antisymm (hle b) hc.2
    rw [ha, hb, one_mul] at hab
    exact lt_irrefl _ hab
  · intro P hP
    have h0 : aeval y P = 0 := RingHom.mem_ker.1 (hon hP)
    rw [hD, h0]
    simp

omit hS in
theorem prime_le_of_ideal_lem_6 {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) :
    (S.push D).IsPrime ∧ S.I ≤ S.push D :=
  ⟨Ideal.IsPrime.comap _, fun P hP => h' (S.maps P hP)⟩

omit hS in
theorem ideal_prime_iff_lem_20 (l : ℕ) : ∀ {D : Ideal S.R}, D.IsPrime → S.I ≤ D →
    (S.ArtinGaloisNs28 (S.push^[l] D) ↔ S.ArtinGaloisNs28 D) := by
  induction l with
  | zero => intro D _ _; rfl
  | succ l ih =>
    intro D h h'
    obtain ⟨h1, h2⟩ := S.prime_le_of_ideal_lem_6 h h'
    rw [Function.iterate_succ_apply, ih h1 h2, S.polynomial_rings_iff_of_ideal_prime_lem h h']

theorem ideal_abs_iff_lem_2 (l : ℕ) : ∀ {D : Ideal S.R}, S.ArtinGaloisNs28 D → (S.MatrixLinearNs2246 (S.push^[l] D) ↔ S.MatrixLinearNs2246 D) := by
  induction l with
  | zero => intro D _; rfl
  | succ l ih =>
    intro D h
    have hp : S.ArtinGaloisNs28 (S.push D) := (S.polynomial_rings_iff_of_ideal_prime_lem h.1 h.2.1).2 h
    rw [Function.iterate_succ_apply, ih hp, S.polynomial_rings_iff_of_ideal_lem_4 hS h]

omit hS in
theorem abs_exists_of_ideal_lem (c D : Ideal S.R) :
    {D' | ∃ j, S.push^[j] c = D' ∧ ∃ m, S.push^[m] D' = D}.Finite := by
  classical
  by_cases hT : ∃ t, S.push^[t] c = D
  swap
  · convert Set.finite_empty
    ext D'
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨j, rfl, m, hm⟩
    exact hT ⟨m + j, by rw [Function.iterate_add_apply]; exact hm⟩
  have matrix_linear_exists_lem_1318 : S.push^[Nat.find hT] c = D := Nat.find_spec hT
  by_cases hP : ∃ π, 0 < π ∧ S.push^[π] D = D
  · obtain ⟨π, hπ, h_dvd_hyp_146⟩ := hP
    have hper : Function.IsPeriodicPt S.push π D := h_dvd_hyp_146
    refine (((Set.finite_Iic (Nat.find hT)).image fun j => S.push^[j] c).union
      ((Set.finite_Iio π).image fun i => S.push^[i] D)).subset ?_
    rintro D' ⟨j, rfl, m, hm⟩
    by_cases hj : j ≤ Nat.find hT
    · exact Or.inl ⟨j, hj, rfl⟩
    · right
      refine ⟨(j - Nat.find hT) % π, Nat.mod_lt _ hπ, ?_⟩
      calc S.push^[(j - Nat.find hT) % π] D = S.push^[j - Nat.find hT] D := hper.iterate_mod_apply _
        _ = S.push^[j - Nat.find hT] (S.push^[Nat.find hT] c) := by rw [matrix_linear_exists_lem_1318]
        _ = S.push^[j] c := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  · push_neg at hP
    refine ((Set.finite_Iic (Nat.find hT)).image fun j => S.push^[j] c).subset ?_
    rintro D' ⟨j, rfl, m, hm⟩
    refine ⟨j, ?_, rfl⟩
    rw [← Function.iterate_add_apply] at hm
    have hle : Nat.find hT ≤ m + j := Nat.find_min' hT hm
    by_contra hj
    simp only [Set.mem_Iic, not_le] at hj
    apply hP (m + j - Nat.find hT) (by omega)
    calc S.push^[m + j - Nat.find hT] D = S.push^[m + j - Nat.find hT] (S.push^[Nat.find hT] c) := by
          rw [matrix_linear_exists_lem_1318]
      _ = S.push^[m + j] c := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
      _ = D := hm

omit hS in
theorem ncard_sum_le_lem {α β : Type} (s : Finset β) (T : β → Set α) :
    (⋃ b ∈ s, T b).ncard ≤ ∑ b ∈ s, (T b).ncard := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

theorem ncard_abs_exists_of_ideal_lem_2 [IsAlgClosed Ω] {y : S.ι → Ω} (hy : S.GeneralPosition y) (O : ValuationSubring Ω) {D} (hD : S.ArtinGaloisNs28 D) (hc : IsMvpolyPolyPropPred34 O y D)
    (he : ¬ S.MatrixLinearNs2246 D) (C : Set (Ideal S.R)) (hC : C.Finite) (N : ℕ) : ∃ l₀, ∀ l ≥ l₀,
    N * {y' | S.ArtinGaloisNs2186 y' ∧ S.matrix_linear_exists_lem_20^[l] y' = y ∧ ∃ D', IsMvpolyPolyPropPred34 O y' D' ∧ ¬ S.WittSubspaceNs64 C D'}.ncard < S.d ^ (l * S.n) := by
  classical
  obtain ⟨Cb, lam, h_le_hyp_11608, h_lt_hyp_162, hb⟩ := S.polynomial_rings_le_lem_1344 hS
  set Φ : Set (Ideal S.R) := {D' | D'.IsPrime ∧ S.I ≤ D' ∧ (∃ c ∈ C, ∃ j, S.push^[j] c = D') ∧
    ∃ m, S.push^[m] D' = D} with h_step_hyp_9482
  have hΦ : Φ.Finite := by
    refine (hC.biUnion fun c _ => S.abs_exists_of_ideal_lem c D).subset ?_
    rintro D' ⟨-, -, ⟨c, hc, j, hj⟩, m, hm⟩
    exact Set.mem_biUnion hc ⟨j, hj, m, hm⟩
  have log_height_le_lem_26 : ∀ D' ∈ Φ, S.ArtinGaloisNs28 D' ∧ ¬ S.MatrixLinearNs2246 D' := by
    rintro D' ⟨hp, hI, -, m, hm⟩
    have h1 : S.ArtinGaloisNs28 D' := (S.ideal_prime_iff_lem_20 m hp hI).1 (by rw [hm]; exact hD)
    refine ⟨h1, fun h2 => he ?_⟩
    have h3 := (S.ideal_abs_iff_lem_2 hS m h1).2 h2
    rwa [hm] at h3
  let cf : Ideal S.R → ℕ := fun D' => if h : S.ArtinGaloisNs28 D' then Classical.choose (S.NcardAbsStruct30 hS h) else 0
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < S.d := by
    have := S.two_le
    exact_mod_cast (show 0 < S.d by omega)
  set M0 : ℝ := max Cb 0 with prop_fld_1538
  set r : ℝ := lam / S.d with hr
  have hr0 : 0 ≤ r := div_nonneg h_le_hyp_11608.le core_arithmetic_exists_lem_828.le
  have hr1 : r < 1 := (div_lt_one core_arithmetic_exists_lem_828).2 h_lt_hyp_162
  set K : ℝ := N * ((∑ D' ∈ hΦ.toFinset, cf D' : ℕ) : ℝ) * M0 with hK
  have hlim : Tendsto (fun l : ℕ => K * r ^ l) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul K
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds one_pos))
  refine ⟨l₀, fun l hl => ?_⟩
  let T : Ideal S.R → Set (S.ι → Ω) := fun D' => {y' | S.ArtinGaloisNs2186 y' ∧ S.matrix_linear_exists_lem_20^[l] y' = y ∧ IsMvpolyPolyPropPred34 O y' D'}
  have hsub : {y' | S.ArtinGaloisNs2186 y' ∧ S.matrix_linear_exists_lem_20^[l] y' = y ∧ ∃ D', IsMvpolyPolyPropPred34 O y' D' ∧ ¬ S.WittSubspaceNs64 C D'} ⊆
      ⋃ D' ∈ hΦ.toFinset, T D' := by
    rintro y' ⟨hon, happ, D', hc', hf⟩
    have hpr := S.prime_le_of_ideal_lem_16 hon hc'
    have h_step_hyp_31246 : S.push^[l] D' = D := by
      have h4 := S.ideal_prop_lem_12 l hc'
      rw [happ] at h4
      exact S.polynomial_rings_eq_of_ideal_lem_22 h4 hc
    simp only [WittSubspaceNs64] at hf
    push_neg at hf
    obtain ⟨j, c, h_eq_zero_hyp_128, hj⟩ := hf
    exact Set.mem_iUnion₂.2 ⟨D', hΦ.mem_toFinset.2 ⟨hpr.1, hpr.2, ⟨c, h_eq_zero_hyp_128, j, hj⟩, l, h_step_hyp_31246⟩,
      ⟨hon, happ, hc'⟩⟩
  have hfin : (⋃ D' ∈ hΦ.toFinset, T D').Finite :=
    (S.abs_eq_lem_744 l y).subset (Set.iUnion₂_subset fun D' _ y' hy' => ⟨hy'.1, hy'.2.1⟩)
  have h_card_hyp_132 : {y' | S.ArtinGaloisNs2186 y' ∧ S.matrix_linear_exists_lem_20^[l] y' = y ∧ ∃ D', IsMvpolyPolyPropPred34 O y' D' ∧ ¬ S.WittSubspaceNs64 C D'}.ncard ≤
      ∑ D' ∈ hΦ.toFinset, (T D').ncard :=
    (Set.ncard_le_ncard hsub hfin).trans (ncard_sum_le_lem _ _)
  have hper : ∀ D' ∈ hΦ.toFinset,
      ((T D').ncard : ℝ) ≤ cf D' * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n) := by
    intro D' hD'
    obtain ⟨h_step_hyp_42908, coeff_ne_zero_of_val_lem⟩ := log_height_le_lem_26 D' (hΦ.mem_toFinset.1 hD')
    obtain ⟨e, -, -, hloc, -⟩ := S.polynomial_rings_exists_of_ideal_prime_lem_4 hS l h_step_hyp_42908.1 h_step_hyp_42908.2.1
    have h_step_hyp_39664 : cf D' = Classical.choose (S.NcardAbsStruct30 hS h_step_hyp_42908) := dif_pos h_step_hyp_42908
    have h1 := Classical.choose_spec (S.NcardAbsStruct30 hS h_step_hyp_42908) l e Ω y O hy hloc
    rw [← h_step_hyp_39664] at h1
    have h_eq_hyp_8490 : ((T D').ncard : ℝ) * (S.d : ℝ) ^ l ≤ cf D' * e * (S.d : ℝ) ^ (l * S.n) := by
      exact_mod_cast h1
    have h2 : (e : ℝ) ≤ M0 * lam ^ l :=
      (hb l e D' h_step_hyp_42908 coeff_ne_zero_of_val_lem hloc).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg h_le_hyp_11608.le _))
    have hdl : (0 : ℝ) < (S.d : ℝ) ^ l := pow_pos core_arithmetic_exists_lem_828 _
    have h_sum_eq_hyp_28 : r ^ l * (S.d : ℝ) ^ l = lam ^ l := by
      rw [← mul_pow, hr, div_mul_cancel₀ _ core_arithmetic_exists_lem_828.ne']
    have key : (cf D' : ℝ) * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n) * (S.d : ℝ) ^ l =
        cf D' * (M0 * lam ^ l) * (S.d : ℝ) ^ (l * S.n) := by
      linear_combination ((cf D' : ℝ) * M0 * (S.d : ℝ) ^ (l * S.n)) * h_sum_eq_hyp_28
    refine le_of_mul_le_mul_right ?_ hdl
    rw [key]
    refine h_eq_hyp_8490.trans ?_
    have hM : (0 : ℝ) ≤ M0 := le_max_right _ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
      (pow_nonneg core_arithmetic_exists_lem_828.le _)
  have hsum : (N : ℝ) * ({y' | S.ArtinGaloisNs2186 y' ∧ S.matrix_linear_exists_lem_20^[l] y' = y ∧ ∃ D', IsMvpolyPolyPropPred34 O y' D' ∧ ¬ S.WittSubspaceNs64 C D'}.ncard : ℝ) ≤
      K * r ^ l * (S.d : ℝ) ^ (l * S.n) := by
    have hs : ∑ D' ∈ hΦ.toFinset, ((cf D' : ℝ) * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n)) =
        (∑ D' ∈ hΦ.toFinset, (cf D' : ℝ)) * (M0 * r ^ l * (S.d : ℝ) ^ (l * S.n)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    calc (N : ℝ) * ({y' | S.ArtinGaloisNs2186 y' ∧ S.matrix_linear_exists_lem_20^[l] y' = y ∧ ∃ D', IsMvpolyPolyPropPred34 O y' D' ∧ ¬ S.WittSubspaceNs64 C D'}.ncard : ℝ)
        ≤ N * ∑ D' ∈ hΦ.toFinset, ((T D').ncard : ℝ) := by
          gcongr
          exact_mod_cast h_card_hyp_132
      _ ≤ N * ∑ D' ∈ hΦ.toFinset, ((cf D' : ℝ) * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n)) := by
          gcongr with D' hD'
          exact hper D' hD'
      _ = K * r ^ l * (S.d : ℝ) ^ (l * S.n) := by
          rw [hs, hK]
          push_cast
          ring
  have hX : (0 : ℝ) < (S.d : ℝ) ^ (l * S.n) := pow_pos core_arithmetic_exists_lem_828 _
  have hlt : K * r ^ l < 1 := hl₀ l hl
  have h_card_le_hyp_212 := hsum.trans_lt (mul_lt_of_lt_one_left hX hlt)
  exact_mod_cast h_card_le_hyp_212
omit hS [IsAlgClosed k] in
theorem polynomial_rings_mem_of_mvpoly_poly_lem_12 {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (h : ∀ i, y i ∈ O) (P : MvPolynomial ι k) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa [map_add] using add_mem hp hq
  | mul_X p i hp => simpa [map_mul] using mul_mem hp (h i)

omit hS [IsAlgClosed k] in
theorem mvpoly_poly_ideal_prop_lem_4 {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (h : ∀ i, y i ∈ O) : ∃ P : Ideal (MvPolynomial ι k), IsMvpolyPolyPropPred34 O y P := by
  refine ⟨{ carrier := {P | O.valuation (aeval y P) < 1}
            zero_mem' := by simp
            add_mem' := fun {a b} ha hb => ?_
            smul_mem' := fun c a ha => ?_ }, hO, h, fun P => Iff.rfl⟩
  · show O.valuation (aeval y (a + b)) < 1
    rw [map_add]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha hb)
  · show O.valuation (aeval y (c * a)) < 1
    rw [map_mul, Valuation.map_mul]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (polynomial_rings_mem_of_mvpoly_poly_lem_12 hO h c))) ha

omit hS [IsAlgClosed k] in
theorem prime_prop_of_mvpoly_poly_lem {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {P : Ideal (MvPolynomial ι k)} (hc : IsMvpolyPolyPropPred34 O y P) : P.IsPrime := by
  refine ⟨fun h1 => ?_, fun {a b} hab => ?_⟩
  · have := (hc.2.2 1).1 (by rw [h1]; exact Submodule.mem_top)
    simp at this
  · rw [hc.2.2, map_mul, Valuation.map_mul] at hab
    rw [hc.2.2, hc.2.2]
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    have ha := le_antisymm ((O.valuation_le_one_iff _).2 (polynomial_rings_mem_of_mvpoly_poly_lem_12 hc.1 hc.2.1 a)) hn.1
    have hb := le_antisymm ((O.valuation_le_one_iff _).2 (polynomial_rings_mem_of_mvpoly_poly_lem_12 hc.1 hc.2.1 b)) hn.2
    rw [ha, hb, one_mul] at hab
    exact lt_irrefl _ hab

omit hS [IsAlgClosed k] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1146 {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {P P' : Ideal (MvPolynomial ι k)} (hc : IsMvpolyPolyPropPred34 O y P) (hc' : IsMvpolyPolyPropPred34 O y P') : P = P' :=
  Ideal.ext fun Q => (hc.2.2 Q).trans (hc'.2.2 Q).symm

omit hS [IsAlgClosed k] in
theorem polynomial_rings_prop_of_ideal_lem_52 {O : ValuationSubring Ω} {y : S.ι → Ω} {P : Ideal S.R}
    (hc : IsMvpolyPolyPropPred34 O y P) : IsMvpolyPolyPropPred34 O (S.matrix_linear_exists_lem_20 y) (S.push P) := by
  refine ⟨hc.1, fun i => polynomial_rings_mem_of_mvpoly_poly_lem_12 hc.1 hc.2.1 (S.F i), fun Q => ?_⟩
  show Q ∈ P.comap (bind₁ S.F) ↔ _
  rw [Ideal.mem_comap, hc.2.2, MvPolynomial.aeval_bind₁]
  rfl

omit hS in
theorem polynomial_rings_mem_lem_390 {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω}
    (hy : S.ArtinGaloisNs2186 y) (h : ∀ i, S.matrix_linear_exists_lem_20 y i ∈ O) (i : S.ι) : y i ∈ O := by
  refine (ArtinGaloisNs3042.D.artin_galois_mem_lem_652 _ _).1 (S.polynomial_rings_eq_lem_5718 hy i) O fun a ha => ?_
  rw [Algebra.adjoin_range_eq_range_aeval] at ha
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 ha
  exact polynomial_rings_mem_of_mvpoly_poly_lem_12 hO h P

omit hS in
theorem abs_eq_lem_1222 {y : S.ι → Ω} (hy : S.GeneralPosition y) (l : ℕ) : S.GeneralPosition (S.matrix_linear_exists_lem_20^[l] y) := by
  induction l with
  | zero => exact hy
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.polynomial_rings_iff_lem_516 (le_of_eq (Eq.symm ih))).2 ih

theorem abs_prop_lem_14 {y : S.ι → Ω} (hy : S.GeneralPosition y) {O : ValuationSubring Ω} (l : ℕ) :
    ∀ {D}, S.ArtinGaloisNs28 D → IsMvpolyPolyPropPred34 O (S.matrix_linear_exists_lem_20^[l] y) D → S.WittSubspaceNs64 (S.push '' {c | S.ArtinGaloisNs28 c ∧ S.CoreArithmeticPointsNs c}) D →
      IsValExistsPred116 O (S.polynomialRingsDef_528 y) (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y)) := by
  induction l with
  | zero => intro D _ _ _ a ha; exact ⟨a, ha, rfl⟩
  | succ l ih =>
    intro D hD hc hf
    have hz : S.GeneralPosition (S.matrix_linear_exists_lem_20^[l] y) := S.abs_eq_lem_1222 hy l
    rw [Function.iterate_succ_apply'] at hc ⊢
    have hmem : ∀ i, S.matrix_linear_exists_lem_20^[l] y i ∈ O :=
      S.polynomial_rings_mem_lem_390 hc.1 (le_of_eq (Eq.symm hz)) hc.2.1
    obtain ⟨D', hc'⟩ := mvpoly_poly_ideal_prop_lem_4 hc.1 hmem
    have h_step_hyp_31246 : S.push D' = D := polynomial_rings_eq_of_mvpoly_poly_lem_1146 (S.polynomial_rings_prop_of_ideal_lem_52 hc') hc
    have hprime : D'.IsPrime := prime_prop_of_mvpoly_poly_lem hc'
    have hI : S.I ≤ D' := fun P hP => by
      have h0 : P ∈ polyIdealPrimeDef k (S.matrix_linear_exists_lem_20^[l] y) := by
        rw [show polyIdealPrimeDef k (S.matrix_linear_exists_lem_20^[l] y) = S.I from hz]; exact hP
      have h_deriv_hyp_28 : aeval (S.matrix_linear_exists_lem_20^[l] y) P = 0 := RingHom.mem_ker.1 h0
      rw [hc'.2.2, h_deriv_hyp_28, Valuation.map_zero]
      exact zero_lt_one
    have hD' : S.ArtinGaloisNs28 D' := (S.polynomial_rings_iff_of_ideal_prime_lem hprime hI).1 (h_step_hyp_31246 ▸ hD)
    have hf' : S.WittSubspaceNs64 (S.push '' {c | S.ArtinGaloisNs28 c ∧ S.CoreArithmeticPointsNs c}) D' := fun j c h_eq_zero_hyp_128 hj =>
      hf (j + 1) c h_eq_zero_hyp_128 (by rw [Function.iterate_succ_apply', hj, h_step_hyp_31246])
    have hnc : S.Loc 1 D' 1 := by
      by_contra hn
      exact hf 0 (S.push D') ⟨D', ⟨hD', hn⟩, rfl⟩ h_step_hyp_31246
    obtain ⟨u, -, -, -, core_arithmetic_eq_lem_7230, -, a, ha, hau⟩ := S.val_exists_lem_134 hS hz hD' hc' hnc
    intro x hx
    obtain ⟨b, hb, hxb⟩ := ih hD' hc' hf' x hx
    by_cases polynomial_rings_eq_lem_496 : b = 0
    · exact ⟨0, zero_mem _, by rw [hxb, polynomial_rings_eq_lem_496]⟩
    obtain ⟨n, hn⟩ := core_arithmetic_eq_lem_7230 b hb polynomial_rings_eq_lem_496
    refine ⟨a ^ n, zpow_mem ha n, ?_⟩
    rw [hxb, hn, map_zpow₀, hau, pow_one]

theorem polynomial_rings_prop_of_abs_lem_20 {l : ℕ} {y : S.ι → Ω} (hy : S.GeneralPosition y) {O : ValuationSubring Ω} {D} (hD : S.ArtinGaloisNs28 D)
    (hc : IsMvpolyPolyPropPred34 O (S.matrix_linear_exists_lem_20^[l] y) D) (hf : S.WittSubspaceNs64 (S.push '' {c | S.ArtinGaloisNs28 c ∧ S.CoreArithmeticPointsNs c}) D) :
    IsValExistsPred116 O (S.polynomialRingsDef_528 y) (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y)) :=
  S.abs_prop_lem_14 hS hy l hD hc hf
theorem prime_iff_of_ideal_lem (j : ℕ) (D : Ideal S.R) (h : D.IsPrime) (hI : S.I ≤ D) :
    (S.push^[j] D).IsPrime ∧ S.I ≤ S.push^[j] D ∧ (S.ArtinGaloisNs28 (S.push^[j] D) ↔ S.ArtinGaloisNs28 D) ∧
      (S.ArtinGaloisNs28 D → (S.MatrixLinearNs2246 (S.push^[j] D) ↔ S.MatrixLinearNs2246 D)) := by
  induction j with
  | zero => exact ⟨h, hI, Iff.rfl, fun _ => Iff.rfl⟩
  | succ j ih =>
    obtain ⟨hp, hI', hd, he⟩ := ih
    rw [Function.iterate_succ_apply']
    have hp2 : (S.push (S.push^[j] D)).IsPrime := by
      have := hp
      show (Ideal.comap (bind₁ S.F) (S.push^[j] D)).IsPrime
      exact Ideal.comap_isPrime _ _
    have hI2 : S.I ≤ S.push (S.push^[j] D) := fun P hP => Ideal.mem_comap.mpr (hI' (S.maps P hP))
    refine ⟨hp2, hI2, (S.polynomial_rings_iff_of_ideal_prime_lem hp hI').trans hd, fun hD => ?_⟩
    exact (S.polynomial_rings_iff_of_ideal_lem_4 hS (hd.2 hD)).trans (he hD)

theorem ncard_exists_lem_6 : ∃ C lam : ℝ, 0 < lam ∧ lam < S.d ∧ ∀ (i : ℕ) (D), S.ArtinGaloisNs28 D → ¬ S.MatrixLinearNs2246 D → ∃ ρ ∉ D,
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (O : ValuationSubring Ω) (P), S.ArtinGaloisNs2186 y → IsMvpolyPolyPropPred34 O y P →
      ρ ∉ S.push^[i] P → ((S.sum_ne_zero_of_abs_lem O i y).ncard : ℝ) ≤ C * lam ^ i := by
  obtain ⟨C, lam, h0, hd, hb⟩ := S.polynomial_rings_le_lem_1344 hS
  refine ⟨max C 0, lam, h0, hd, fun i D hD hE => ?_⟩
  have hx : 0 ≤ max C 0 * lam ^ i := mul_nonneg (le_max_right _ _) (pow_nonneg h0.le _)
  obtain ⟨ρ, hρ, H⟩ := S.NcardIdealPrimeStruct hS (l := i) (Λ := ⌊max C 0 * lam ^ i⌋₊) hD.1 hD.2.1 (by
    intro D' e hp hI h_step_hyp_31246 hloc
    obtain ⟨-, -, log_height_le_lem_26, h_step_hyp_41356⟩ := S.prime_iff_of_ideal_lem hS i D' hp hI
    have hD' : S.ArtinGaloisNs28 D' := log_height_le_lem_26.1 (by rw [h_step_hyp_31246]; exact hD)
    have h_exp_le_hyp_114 : ¬ S.MatrixLinearNs2246 D' := fun h => by
      have h2 := (h_step_hyp_41356 hD').2 h
      rw [h_step_hyp_31246] at h2
      exact hE h2
    apply Nat.le_floor
    exact (hb i e D' hD' h_exp_le_hyp_114 hloc).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg h0.le _)))
  refine ⟨ρ, hρ, fun Ω _ _ y O P hy hc hP => ?_⟩
  have h1 := H Ω y O P hy hc hP
  calc ((S.sum_ne_zero_of_abs_lem O i y).ncard : ℝ) ≤ (⌊max C 0 * lam ^ i⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ max C 0 * lam ^ i := Nat.floor_le hx
omit hS in
theorem polynomial_rings_eq_lem_6592 {y : ℤ → S.ι → Ω} (hy : S.IsIdealEqPred10 y) (a : ℤ) (l : ℕ) :
    S.matrix_linear_exists_lem_20^[l] (y (a + l)) = y a := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    have h : S.matrix_linear_exists_lem_20 (y (a + ((l + 1 : ℕ) : ℤ))) = y (a + l) := by
      rw [show a + ((l + 1 : ℕ) : ℤ) = a + l + 1 by push_cast; ring]
      exact hy.2 (a + l)
    rw [h, ih]

omit hS in
theorem polynomial_rings_eq_lem_2822 (τ : Ω ≃ₐ[k] Ω) (Y : S.ι → Ω) (l : ℕ) :
    τ ∘ S.matrix_linear_exists_lem_20^[l] Y = S.matrix_linear_exists_lem_20^[l] (τ ∘ Y) := by
  induction l generalizing Y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    congr 1
    funext i
    exact MvPolynomial.comp_aeval_apply Y τ.toAlgHom (S.F i)

omit hS in
theorem mvpoly_poly_eq_lem_1536 (τ : Ω ≃ₐ[k] Ω) (Y : S.ι → Ω) : polyIdealPrimeDef k (τ ∘ Y) = polyIdealPrimeDef k Y := by
  ext P
  simp only [polyIdealPrimeDef, RingHom.mem_ker]
  rw [show (aeval (τ ∘ Y) : S.R →ₐ[k] Ω) P = τ (aeval Y P) from
    (MvPolynomial.comp_aeval_apply Y τ.toAlgHom P).symm]
  exact map_eq_zero_iff τ τ.injective

omit hS in
theorem polynomial_rings_prop_lem_1738 (l : ℕ) {Y : S.ι → Ω} (h : S.ArtinGaloisNs2186 Y) (hg : S.GeneralPosition (S.matrix_linear_exists_lem_20^[l] Y)) :
    S.GeneralPosition Y := by
  induction l generalizing Y with
  | zero => exact hg
  | succ l ih =>
    rw [Function.iterate_succ_apply] at hg
    exact (S.polynomial_rings_iff_lem_516 h).1 (ih h.matrix_linear_exists_lem_20 hg)

omit hS in
theorem polynomial_rings_mem_lem_404 (O : ValuationSubring Ω) (hO : Over k O) (l : ℕ) {Y : S.ι → Ω}
    (h : S.ArtinGaloisNs2186 Y) (hY : ∀ i, S.matrix_linear_exists_lem_20^[l] Y i ∈ O) : ∀ i, Y i ∈ O := by
  induction l generalizing Y with
  | zero => exact hY
  | succ l ih =>
    simp only [Function.iterate_succ_apply] at hY
    have h1 : ∀ j, S.matrix_linear_exists_lem_20 Y j ∈ O := ih h.matrix_linear_exists_lem_20 hY
    intro i
    let A : Subalgebra k Ω := { O.toSubring with algebraMap_mem' := hO }
    have hA : Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20 Y)) ≤ A :=
      Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact h1 j)
    exact (ArtinGaloisNs3042.D.artin_galois_mem_lem_652 _ (Y i)).1 (S.polynomial_rings_eq_lem_5718 h i) O (fun x hx => hA hx)

omit hS in
theorem ideal_prop_lem_30 (O : ValuationSubring Ω) (hO : Over k O) {Y : S.ι → Ω}
    (hY : ∀ i, Y i ∈ O) : ∃ D' : Ideal S.R, IsMvpolyPolyPropPred34 O Y D' := by
  let A : Subalgebra k Ω := { O.toSubring with algebraMap_mem' := hO }
  have hA : Algebra.adjoin k (Set.range Y) ≤ A :=
    Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hY j)
  have hm : ∀ P : S.R, aeval Y P ∈ O := fun P =>
    hA (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  refine ⟨
    { carrier := {P | O.valuation (aeval Y P) < 1}
      add_mem' := ?_
      zero_mem' := ?_
      smul_mem' := ?_ }, hO, hY, fun P => Iff.rfl⟩
  · intro P Q hP hQ
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact lt_of_le_of_lt (O.valuation.map_add _ _) (max_lt hP hQ)
  · simp
  · intro c P hP
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
    have h1 : O.valuation (aeval Y c) ≤ 1 := (O.valuation_le_one_iff _).2 (hm c)
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hP

omit hS in
theorem polynomial_rings_eq_lem_5066 {K' : Type} [Field K'] [Algebra K' Ω] (σ : Ω ≃ₐ[K'] Ω)
    (h : ∀ c : k, ∃ c' : K', algebraMap K' Ω c' = algebraMap k Ω c) :
    ∃ τ : Ω ≃ₐ[k] Ω, ∀ x, τ x = σ x :=
  ⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun c => by
      obtain ⟨c', hc'⟩ := h c
      rw [← hc']
      exact σ.commutes c'), fun _ => rfl⟩

omit hS in
theorem polynomial_rings_eq_lem_7346 (E : IntermediateField k Ω) (τ : Ω ≃ₐ[k] Ω) (h : ∀ x ∈ E, τ x = x) :
    ∃ σ : Ω ≃ₐ[E] Ω, ∀ x, σ x = τ x :=
  ⟨AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) (fun c => h _ c.2), fun _ => rfl⟩

omit hS in
theorem polynomial_rings_mem_lem_550 (τ : Ω ≃ₐ[k] Ω) (s : Set Ω) (h : ∀ x ∈ s, τ x = x) :
    ∀ x ∈ adjoin k s, τ x = x := by
  have hle : adjoin k s ≤ fixedField (Subgroup.zpowers τ) := by
    rw [adjoin_le_iff]
    intro x hx
    rw [SetLike.mem_coe, mem_fixedField_iff]
    intro f hf
    have hτ : τ ∈ MulAction.stabilizer (Ω ≃ₐ[k] Ω) x := by
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
      exact h x hx
    have := MulAction.mem_stabilizer_iff.1 (Subgroup.zpowers_le.2 hτ hf)
    rwa [AlgEquiv.smul_def] at this
  intro x hx
  exact (mem_fixedField_iff _ x).1 (hle hx) τ (Subgroup.mem_zpowers τ)

theorem mvpoly_poly_eq_zero_lem_158 [IsAlgClosed Ω] {y : ℤ → S.ι → Ω} (hy : S.IsIdealEqPred10 y) (a : ℤ) (O : ValuationSubring Ω) {D} (hD : S.ArtinGaloisNs28 D)
    (hc : IsMvpolyPolyPropPred34 O (y a) D) (he : ¬ S.MatrixLinearNs2246 D) (L : Finset Ω) (C : Set (Ideal S.R)) (hC : C.Finite) : ∃ b₀, ∀ b ≥ b₀,
    ∃ (τ : Ω ≃ₐ[k] Ω) (D' : Ideal S.R), (∀ x ∈ L, τ x = x) ∧ (∀ i, τ (y a i) = y a i) ∧ IsMvpolyPolyPropPred34 O (τ ∘ y b) D' ∧
      S.WittSubspaceNs64 C D' := by
  classical
  obtain ⟨N, -, hN⟩ := ArtinGaloisNs3042.D.finrank_separable_le_lem (k := S.polynomialRingsDef_528 (y a)) L
  obtain ⟨l₀, hl₀⟩ := S.ncard_abs_exists_of_ideal_lem_2 hS (hy.1 a) O hD hc he C hC N
  refine ⟨a + l₀, fun b hb => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, b = a + l := ⟨(b - a).toNat, by omega⟩
  have hll : l₀ ≤ l := by omega
  have h_step_hyp_52078 : S.matrix_linear_exists_lem_20^[l] (y (a + l)) = y a := S.polynomial_rings_eq_lem_6592 hy a l
  have h_step_hyp_3030 : S.ArtinGaloisNs2186 (y (a + l)) := (hy.1 (a + l)).ge
  have hsep : ∀ i, IsSeparable (S.polynomialRingsDef_528 (y a)) (y (a + l) i) := fun i => by
    have := (S.separable_nat_deg_le_lem hS h_step_hyp_3030 l i).1
    rwa [h_step_hyp_52078] at this
  have hint : ∀ x ∈ Set.range (y (a + l)), IsIntegral (S.polynomialRingsDef_528 (y a)) x := by
    rintro _ ⟨i, rfl⟩
    exact (hsep i).isIntegral
  have : FiniteDimensional (S.polynomialRingsDef_528 (y a)) (adjoin (S.polynomialRingsDef_528 (y a)) (Set.range (y (a + l)))) :=
    IntermediateField.finiteDimensional_adjoin hint
  have : Algebra.IsSeparable (S.polynomialRingsDef_528 (y a)) (adjoin (S.polynomialRingsDef_528 (y a)) (Set.range (y (a + l)))) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable _ _).2
      (by rintro _ ⟨i, rfl⟩; exact hsep i)
  have h_step_hyp_62672 := hN (adjoin (S.polynomialRingsDef_528 (y a)) (Set.range (y (a + l)))) inferInstance inferInstance
  have h_eq_hyp_3116 := ArtinGaloisNs3042.D.finrank_ncard_abs_eq_lem (k := S.polynomialRingsDef_528 (y a)) (y (a + l)) hsep
  have h_separable_hyp_22 : ∀ i, IsSeparable (adjoin (S.polynomialRingsDef_528 (y a)) (L : Set Ω)) (y (a + l) i) :=
    fun i => (hsep i).tower_top _
  have h_eq_hyp_5888 := ArtinGaloisNs3042.D.finrank_ncard_abs_eq_lem (k := adjoin (S.polynomialRingsDef_528 (y a)) (L : Set Ω)) (y (a + l)) h_separable_hyp_22
  have hrel : (adjoin (S.polynomialRingsDef_528 (y a)) (L : Set Ω)).relfinrank (adjoin (S.polynomialRingsDef_528 (y a)) (L : Set Ω) ⊔
      adjoin (S.polynomialRingsDef_528 (y a)) (Set.range (y (a + l)))) = Module.finrank
      (adjoin (S.polynomialRingsDef_528 (y a)) (L : Set Ω)) (adjoin (adjoin (S.polynomialRingsDef_528 (y a)) (L : Set Ω))
        (Set.range (y (a + l)))) := by
    rw [relfinrank_eq_finrank_of_le le_sup_left]
    have heq : extendScalars (le_sup_left : adjoin (S.polynomialRingsDef_528 (y a)) (L : Set Ω) ≤
        adjoin (S.polynomialRingsDef_528 (y a)) (L : Set Ω) ⊔ adjoin (S.polynomialRingsDef_528 (y a)) (Set.range (y (a + l)))) =
        adjoin (adjoin (S.polynomialRingsDef_528 (y a)) (L : Set Ω)) (Set.range (y (a + l))) :=
      restrictScalars_injective (S.polynomialRingsDef_528 (y a)) (by
        rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup])
    rw [heq]
  have h_step_hyp_26934 : {y' | S.ArtinGaloisNs2186 y' ∧ S.matrix_linear_exists_lem_20^[l] y' = y a} ⊆
      {y' | ∃ τ : Ω ≃ₐ[S.polynomialRingsDef_528 (y a)] Ω, y' = τ ∘ y (a + l)} := by
    rintro y' ⟨hon, hap⟩
    have hg : S.GeneralPosition y' := S.polynomial_rings_prop_lem_1738 l hon (by rw [hap]; exact hy.1 a)
    obtain ⟨τ, hτ⟩ := ArtinGaloisNs3042.D.polynomial_rings_eq_lem_90 (k := k) (show polyIdealPrimeDef k (y (a + l)) = polyIdealPrimeDef k y' by
      rw [hy.1 (a + l), hg])
    have h_mem_hyp_2466 : ∀ x ∈ Set.range (y a), τ x = x := by
      rintro _ ⟨i, rfl⟩
      have h1 := S.polynomial_rings_eq_lem_2822 τ (y (a + l)) l
      rw [h_step_hyp_52078, hτ, hap] at h1
      exact congrFun h1 i
    obtain ⟨σ, hσ⟩ := polynomial_rings_eq_lem_7346 (S.polynomialRingsDef_528 (y a)) τ (polynomial_rings_mem_lem_550 τ _ h_mem_hyp_2466)
    exact ⟨σ, by rw [← hτ]; funext i; exact (hσ _).symm⟩
  have h_abs_exists_hyp_2 : {y' | ∃ τ : Ω ≃ₐ[S.polynomialRingsDef_528 (y a)] Ω, y' = τ ∘ y (a + l)}.Finite := by
    apply Set.finite_of_ncard_pos
    rw [h_eq_hyp_3116]
    exact Module.finrank_pos
  have h_abs_exists_hyp : {y' | S.ArtinGaloisNs2186 y' ∧ S.matrix_linear_exists_lem_20^[l] y' = y a ∧ ∃ D', IsMvpolyPolyPropPred34 O y' D' ∧ ¬ S.WittSubspaceNs64 C D'}.Finite :=
    (S.abs_eq_lem_744 l (y a)).subset (fun y' h => ⟨h.1, h.2.1⟩)
  by_contra hno
  push Not at hno
  have hsub : {y' | ∃ σ : Ω ≃ₐ[adjoin (S.polynomialRingsDef_528 (y a)) (L : Set Ω)] Ω, y' = σ ∘ y (a + l)} ⊆
      {y' | S.ArtinGaloisNs2186 y' ∧ S.matrix_linear_exists_lem_20^[l] y' = y a ∧ ∃ D', IsMvpolyPolyPropPred34 O y' D' ∧ ¬ S.WittSubspaceNs64 C D'} := by
    rintro y' ⟨σ, rfl⟩
    obtain ⟨τ, hτ⟩ := polynomial_rings_eq_lem_5066 σ
      (fun c => ⟨algebraMap (S.polynomialRingsDef_528 (y a)) (adjoin (S.polynomialRingsDef_528 (y a)) (L : Set Ω))
        (algebraMap k (S.polynomialRingsDef_528 (y a)) c), rfl⟩)
    have h_eq_hyp_9734 : ⇑τ ∘ y (a + l) = ⇑σ ∘ y (a + l) := funext fun i => hτ _
    have h_mem_hyp_522 : ∀ x ∈ adjoin (S.polynomialRingsDef_528 (y a)) (L : Set Ω), σ x = x :=
      fun x hx => σ.commutes ⟨x, hx⟩
    have hL : ∀ x ∈ L, τ x = x := fun x hx => by
      rw [hτ]; exact h_mem_hyp_522 x (subset_adjoin _ _ (Finset.mem_coe.2 hx))
    have ha : ∀ i, τ (y a i) = y a i := fun i => by
      rw [hτ]
      exact h_mem_hyp_522 _ ((adjoin (S.polynomialRingsDef_528 (y a)) (L : Set Ω)).algebraMap_mem
        ⟨y a i, subset_adjoin k _ ⟨i, rfl⟩⟩)
    have hon : S.ArtinGaloisNs2186 (⇑τ ∘ y (a + l)) := by
      unfold ArtinGaloisNs2186
      rw [S.mvpoly_poly_eq_lem_1536 τ]
      exact (hy.1 _).ge
    have hap : S.matrix_linear_exists_lem_20^[l] (⇑τ ∘ y (a + l)) = y a := by
      rw [← S.polynomial_rings_eq_lem_2822 τ, h_step_hyp_52078]
      exact funext ha
    have hmem : ∀ i, (⇑τ ∘ y (a + l)) i ∈ O :=
      S.polynomial_rings_mem_lem_404 O hc.1 l hon (by rw [hap]; exact hc.2.1)
    obtain ⟨D', hD'⟩ := S.ideal_prop_lem_30 O hc.1 hmem
    rw [Set.mem_ofPred_eq, ← h_eq_hyp_9734]
    exact ⟨hon, hap, D', hD', hno τ D' hL ha hD'⟩
  have h1 := hl₀ l hll
  have h2 := Set.ncard_le_ncard hsub h_abs_exists_hyp
  have h3 : S.d ^ (l * S.n) ≤ {y' | ∃ τ : Ω ≃ₐ[S.polynomialRingsDef_528 (y a)] Ω, y' = τ ∘ y (a + l)}.ncard := by
    rw [← S.ncard_abs_eq_lem_10 hS l (hy.1 a)]
    exact Set.ncard_le_ncard h_step_hyp_26934 h_abs_exists_hyp_2
  rw [h_eq_hyp_3116] at h3
  rw [hrel, ← h_eq_hyp_5888] at h_step_hyp_62672
  have h4 := Nat.mul_le_mul_left N h2
  exact absurd (lt_of_le_of_lt (h3.trans (h_step_hyp_62672.trans h4)) h1) (lt_irrefl _)
omit hS in
theorem val_iff_lem_310 {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L)
    (x y : K) :
    (O.comap f).valuation x ≤ (O.comap f).valuation y ↔ O.valuation (f x) ≤ O.valuation (f y) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨f a, ValuationSubring.mem_comap.1 a.2⟩, by simp⟩
  · rintro ⟨a, ha⟩
    by_cases hy : y = 0
    · subst hy
      refine ⟨0, ?_⟩
      have : f x = 0 := by simpa using ha.symm
      simp [(map_eq_zero f).1 this]
    · have hfy : f y ≠ 0 := (map_ne_zero f).2 hy
      refine ⟨⟨x / y, ValuationSubring.mem_comap.2 ?_⟩, ?_⟩
      · rw [map_div₀, ← ha, mul_div_assoc, div_self hfy, mul_one]
        exact a.2
      · simp [div_mul_cancel₀ _ hy]

omit hS in
theorem val_iff_lem_374 {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L)
    (x : K) : (O.comap f).valuation x < 1 ↔ O.valuation (f x) < 1 := by
  have h := val_iff_lem_310 O f 1 x
  simp only [map_one] at h
  rw [← not_le, ← not_le, h]

omit hS in
theorem val_iff_lem_390 {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L)
    (x y : K) :
    (O.comap f).valuation x = (O.comap f).valuation y ↔ O.valuation (f x) = O.valuation (f y) := by
  rw [le_antisymm_iff, le_antisymm_iff, val_iff_lem_310, val_iff_lem_310]

omit hS in
theorem polynomial_rings_mem_of_mvpoly_poly_lem_72 {ι : Type} (O : ValuationSubring Ω) (hO : Over k O) {z : ι → Ω}
    (hz : ∀ i, z i ∈ O) (P : MvPolynomial ι k) : aeval z P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hz i)

omit hS in
theorem polynomial_rings_prop_of_ideal_lem_8 {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : IsMvpolyPolyPropPred34 O y D) :
    IsMvpolyPolyPropPred34 O (S.matrix_linear_exists_lem_20 y) (S.push D) := by
  refine ⟨h.1, fun i => polynomial_rings_mem_of_mvpoly_poly_lem_72 O h.1 h.2.1 _, fun P => ?_⟩
  rw [ArtinGaloisNs1976.push, Ideal.mem_comap, h.2.2]
  simp only [MvPolynomial.aeval_bind₁]
  rfl

omit hS in
theorem polynomial_rings_prop_of_ideal_lem {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : IsMvpolyPolyPropPred34 O y D)
    (j : ℕ) : IsMvpolyPolyPropPred34 O (S.matrix_linear_exists_lem_20^[j] y) (S.push^[j] D) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact S.polynomial_rings_prop_of_ideal_lem_8 ih

omit hS in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_100 {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D D' : Ideal (MvPolynomial ι k)} (h : IsMvpolyPolyPropPred34 O y D) (h' : IsMvpolyPolyPropPred34 O y D') : D = D' :=
  Ideal.ext fun P => (h.2.2 P).trans (h'.2.2 P).symm

omit hS in
theorem prime_prop_of_mvpoly_poly_lem_10 {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D : Ideal (MvPolynomial ι k)} (h : IsMvpolyPolyPropPred34 O y D) : D.IsPrime := by
  refine ⟨fun htop => ?_, fun {P Q} hPQ => ?_⟩
  · have h1 : (1 : MvPolynomial ι k) ∈ D := by rw [htop]; trivial
    have := (h.2.2 1).1 h1
    simp at this
  · rw [h.2.2, map_mul, map_mul] at hPQ
    rw [h.2.2, h.2.2]
    have hP := (O.valuation_le_one_iff _).2 (polynomial_rings_mem_of_mvpoly_poly_lem_72 O h.1 h.2.1 P)
    have hQ := (O.valuation_le_one_iff _).2 (polynomial_rings_mem_of_mvpoly_poly_lem_72 O h.1 h.2.1 Q)
    by_contra hc
    push Not at hc
    have h1 : O.valuation (aeval y P) = 1 := le_antisymm hP hc.1
    have h2 : O.valuation (aeval y Q) = 1 := le_antisymm hQ hc.2
    rw [h1, h2, one_mul] at hPQ
    exact lt_irrefl _ hPQ

omit hS in
theorem mvpoly_poly_ideal_prop_lem_6 {ι : Type} (O : ValuationSubring Ω) (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) : ∃ D : Ideal (MvPolynomial ι k), IsMvpolyPolyPropPred34 O y D := by
  let D : Ideal (MvPolynomial ι k) :=
    { carrier := {P | O.valuation (aeval y P) < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add] at *
        exact Valuation.map_add_lt _ ha hb
      zero_mem' := by simp
      smul_mem' := fun c P hP => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at *
        calc _ ≤ O.valuation (aeval y P) :=
              mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (polynomial_rings_mem_of_mvpoly_poly_lem_72 O hO hy c))
          _ < 1 := hP }
  exact ⟨D, hO, hy, fun P => Iff.rfl⟩

omit hS in
theorem polynomial_rings_eq_lem_2146 {y : ℤ → S.ι → Ω} (h : S.IsIdealEqPred10 y) (c : ℤ) (j : ℕ) :
    S.matrix_linear_exists_lem_20^[j] (y (c + j)) = y c := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    rw [Function.iterate_succ_apply, ← add_assoc, h.2, ih]

omit hS in
theorem polynomial_rings_eq_lem_1656 {y : ℤ → S.ι → Ω} (h : S.IsIdealEqPred10 y) {c b : ℤ} (hcb : c ≤ b) :
    S.matrix_linear_exists_lem_20^[(b - c).toNat] (y b) = y c := by
  have := S.polynomial_rings_eq_lem_2146 h c (b - c).toNat
  have e : c + ((b - c).toNat : ℤ) = b := by omega
  rwa [e] at this

omit hS in
theorem polynomial_rings_mem_lem_198 {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y)
    (hy : ∀ i, S.matrix_linear_exists_lem_20 y i ∈ O) (i : S.ι) : y i ∈ O := by
  refine (ArtinGaloisNs3042.D.artin_galois_mem_lem_652 _ (y i)).1 (S.polynomial_rings_eq_lem_5718 h i) O ?_
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hy j
  | algebraMap r => exact hO r
  | add x z _ _ hx hz => exact add_mem hx hz
  | mul x z _ _ hx hz => exact mul_mem hx hz

omit hS in
theorem polynomial_rings_mem_lem_114 {O : ValuationSubring Ω} (hO : Over k O) {y : ℤ → S.ι → Ω} (h : S.IsIdealEqPred10 y)
    (c : ℤ) (hc : ∀ i, y c i ∈ O) (j : ℕ) (i : S.ι) : y (c + j) i ∈ O := by
  induction j generalizing i with
  | zero => simpa using hc i
  | succ j ih =>
    have e : c + ((j + 1 : ℕ) : ℤ) = c + j + 1 := by push_cast; ring
    rw [e]
    refine S.polynomial_rings_mem_lem_198 hO (h.1 _).ge ?_ i
    rw [h.2]
    exact ih

omit hS in
theorem prime_le_of_ideal_lem_8 {D : Ideal S.R} (hD : D.IsPrime) (hI : S.I ≤ D) (j : ℕ) :
    (S.push^[j] D).IsPrime ∧ S.I ≤ S.push^[j] D := by
  induction j with
  | zero => exact ⟨hD, hI⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have := ih.1
    exact ⟨show (Ideal.comap (bind₁ S.F) (S.push^[j] D)).IsPrime from Ideal.IsPrime.comap _,
      fun P hP => show P ∈ Ideal.comap (bind₁ S.F) (S.push^[j] D) from
        Ideal.mem_comap.2 (ih.2 (S.maps P hP))⟩

omit hS in
theorem polynomial_rings_iff_of_ideal_prime_lem_2 {D : Ideal S.R} (hD : D.IsPrime) (hI : S.I ≤ D) (j : ℕ) :
    S.ArtinGaloisNs28 (S.push^[j] D) ↔ S.ArtinGaloisNs28 D := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', S.polynomial_rings_iff_of_ideal_prime_lem (S.prime_le_of_ideal_lem_8 hD hI j).1
      (S.prime_le_of_ideal_lem_8 hD hI j).2, ih]

theorem ideal_abs_iff_lem_6 {D : Ideal S.R} (hD : S.ArtinGaloisNs28 D) (j : ℕ) : S.MatrixLinearNs2246 (S.push^[j] D) ↔ S.MatrixLinearNs2246 D := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', S.polynomial_rings_iff_of_ideal_lem_4 hS ((S.polynomial_rings_iff_of_ideal_prime_lem_2 hD.1 hD.2.1 j).2 hD), ih]

omit hS in
theorem polynomial_rings_prop_of_ideal_lem_46 {C : Set (Ideal S.R)} {D₁ D₂ : Ideal S.R} (h : S.WittSubspaceNs64 C D₁) (j : ℕ)
    (he : S.push^[j] D₂ = D₁) : S.WittSubspaceNs64 C D₂ := by
  intro m c hc hm
  apply h (j + m) c hc
  rw [Function.iterate_add_apply, hm, he]

omit hS in
theorem mvpoly_poly_le_lem_162 {y : S.ι → Ω} : S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 y) ≤ S.polynomialRingsDef_528 y := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i, rfl⟩
  refine IntermediateField.algebra_adjoin_le_adjoin k (Set.range y) ?_
  rw [← MvPolynomial.aeval_range]
  exact AlgHom.mem_range_self _ _

omit hS in
theorem abs_le_lem_618 {y : S.ι → Ω} (j : ℕ) : S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[j] y) ≤ S.polynomialRingsDef_528 y := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [Function.iterate_succ_apply']; exact S.mvpoly_poly_le_lem_162.trans ih

omit hS in
theorem polynomial_rings_mem_lem_58 {ι : Type} {z : ι → Ω} (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ i, τ (z i) = z i) :
    ∀ x ∈ IntermediateField.adjoin k (Set.range z), τ x = x := by
  intro x hx
  have := IntermediateField.adjoin_algHom_ext k (s := Set.range z)
    (φ₁ := (τ : Ω →ₐ[k] Ω).comp (IntermediateField.val _)) (φ₂ := IntermediateField.val _)
    (by rintro _ ⟨i, rfl⟩; simp [hτ])
  simpa using DFunLike.congr_fun this ⟨x, hx⟩

omit hS in
theorem polynomial_rings_iff_of_mvpoly_poly_lem_80 {ι : Type} (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (z : ι → Ω)
    (D : Ideal (MvPolynomial ι k)) : IsMvpolyPolyPropPred34 (O.comap (τ : Ω →+* Ω)) z D ↔ IsMvpolyPolyPropPred34 O (τ ∘ z) D := by
  have e : ∀ P : MvPolynomial ι k, (τ : Ω →+* Ω) (aeval z P) = aeval (τ ∘ z) P := fun P => by
    rw [RingHom.coe_coe, Function.comp_def]
    exact DFunLike.congr_fun (MvPolynomial.comp_aeval (f := z) (τ : Ω →ₐ[k] Ω)) P
  unfold IsMvpolyPolyPropPred34 Over
  simp only [ValuationSubring.mem_comap, val_iff_lem_374, e]
  simp

omit hS in
theorem polynomial_rings_eq_of_ideal_lem_8 {O : ValuationSubring Ω} (hO : Over k O) {z : S.ι → Ω} (hz : S.GeneralPosition z)
    {D : Ideal S.R} (hD : S.ArtinGaloisNs28 D) (hc : IsMvpolyPolyPropPred34 O z D) :
    ∃ v : Place k (S.polynomialRingsDef_528 z), O.comap (algebraMap (S.polynomialRingsDef_528 z) Ω) = valDef_28 v := by
  let t : S.ι → S.polynomialRingsDef_528 z := fun i => ⟨z i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have htop : IntermediateField.adjoin k (Set.range t) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    have hx : (x : Ω) ∈ (IntermediateField.adjoin k (Set.range t)).map (S.polynomialRingsDef_528 z).val := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      exact x.2
    obtain ⟨w, hw, hwx⟩ := hx
    have : w = x := Subtype.ext hwx
    exact this ▸ hw
  have : FiniteDimensional (IntermediateField.adjoin k (Set.range t)) (S.polynomialRingsDef_528 z) := by
    refine ⟨⟨{1}, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin k (Set.range t) := htop ▸ IntermediateField.mem_top
    have : x = (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range t)) • (1 : S.polynomialRingsDef_528 z) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hct : IsMvpolyPolyPropPred34 (O.comap (algebraMap (S.polynomialRingsDef_528 z) Ω)) t D := by
    refine ⟨fun r => ?_, fun i => ?_, fun P => ?_⟩
    · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hO r
    · rw [ValuationSubring.mem_comap]; exact hc.2.1 i
    · rw [val_iff_lem_374, hc.2.2]
      have : algebraMap (S.polynomialRingsDef_528 z) Ω (aeval t P) = aeval z P :=
        DFunLike.congr_fun (MvPolynomial.comp_aeval (f := t) (S.polynomialRingsDef_528 z).val) P
      rw [this]
  have matrix_linear_mem_lem_1702 : Algebra.trdeg k (S.R ⧸ D) + 1 = Algebra.trdeg k (S.polynomialRingsDef_528 z) :=
    hD.2.2.trans ((S.prime_iff_lem_2 hz.ge).1 hz).symm
  obtain ⟨v, core_arithmetic_eq_lem_15176, -⟩ := ArtinGaloisNs3042.artin_galois_eq_of_mvpoly_poly_lem_384 t _ D hct matrix_linear_mem_lem_1702
  exact ⟨v, core_arithmetic_eq_lem_15176.symm⟩

theorem PolynomialRingsNs34.polynomial_rings_prop_of_abs_lem_2 [IsAlgClosed Ω] {y y' : ℤ → S.ι → Ω} (h : S.PolynomialRingsNs34 y y') (b : ℤ) (O : ValuationSubring Ω) {D}
    (hD : S.ArtinGaloisNs28 D) (hc : IsMvpolyPolyPropPred34 O (y b) D) (hf : S.WittSubspaceNs64 (S.push '' {c | S.ArtinGaloisNs28 c ∧ S.CoreArithmeticPointsNs c}) D) :
    IsValExistsPred116 O (S.polynomialRingsDef_528 (y b) ⊔ S.polynomialRingsDef_528 (y' b) : IntermediateField k Ω) (S.polynomialRingsDef_528 (y b)) := by
  classical
  obtain ⟨a, ha⟩ := h.meet
  obtain ⟨C₀, hC₀, hex⟩ := h.exact
  have h_compact_hyp_6 : (S.push '' {c | S.ArtinGaloisNs28 c ∧ S.CoreArithmeticPointsNs c}).Finite := (S.abs_eq_lem_828 hS).image _
  have hC₁ : (C₀ ∪ S.push '' {c | S.ArtinGaloisNs28 c ∧ S.CoreArithmeticPointsNs c}).Finite := hC₀.union h_compact_hyp_6
  have hO : Over k O := hc.1
  have he : ¬ S.MatrixLinearNs2246 D := S.polynomial_rings_not_of_ideal_abs_lem hS hD hf
  have hcb : min a b ≤ b := min_le_right _ _
  have hca : min a b ≤ a := min_le_left _ _
  have hyc : y (min a b) = y' (min a b) := by
    rw [← S.polynomial_rings_eq_lem_1656 h.val_fld_2856 hca, ← S.polynomial_rings_eq_lem_1656 h.val_fld_5460 hca, ha]
  have artin_galois_eq_lem_3756 : S.matrix_linear_exists_lem_20^[(b - min a b).toNat] (y b) = y (min a b) := S.polynomial_rings_eq_lem_1656 h.val_fld_2856 hcb
  have h_step_hyp_2294 : S.matrix_linear_exists_lem_20^[(b - min a b).toNat] (y' b) = y (min a b) := by
    rw [hyc]; exact S.polynomial_rings_eq_lem_1656 h.val_fld_5460 hcb
  have hcc : IsMvpolyPolyPropPred34 O (y (min a b)) (S.push^[(b - min a b).toNat] D) := by
    have := S.polynomial_rings_prop_of_ideal_lem hc (b - min a b).toNat
    rwa [artin_galois_eq_lem_3756] at this
  have h_mem_hyp_1988 : ∀ i, y' b i ∈ O := by
    intro i
    have := S.polynomial_rings_mem_lem_114 hO h.val_fld_5460 (min a b) (hyc ▸ hcc.2.1) (b - min a b).toNat i
    have e : min a b + ((b - min a b).toNat : ℤ) = b := by omega
    rwa [e] at this
  obtain ⟨D₂, h_le_hyp_440⟩ := mvpoly_poly_ideal_prop_lem_6 O hO h_mem_hyp_1988
  have h_eq_hyp_3644 := prime_prop_of_mvpoly_poly_lem_10 h_le_hyp_440
  have h_step_hyp_30904 : S.push^[(b - min a b).toNat] D₂ = S.push^[(b - min a b).toNat] D := by
    have := S.polynomial_rings_prop_of_ideal_lem h_le_hyp_440 (b - min a b).toNat
    rw [h_step_hyp_2294] at this
    exact polynomial_rings_eq_of_mvpoly_poly_lem_100 this hcc
  have h_le_hyp_7316 : S.I ≤ D₂ := fun P hP => (h_le_hyp_440.2.2 P).2 (by
    have : aeval (y' b) P = 0 := RingHom.mem_ker.1 ((h.val_fld_5460.1 b).ge hP)
    simp [this])
  have h_step_hyp_9536 : S.ArtinGaloisNs28 D₂ := (S.polynomial_rings_iff_of_ideal_prime_lem_2 h_eq_hyp_3644 h_le_hyp_7316 _).1
    (h_step_hyp_30904 ▸ (S.polynomial_rings_iff_of_ideal_prime_lem_2 hD.1 hD.2.1 _).2 hD)
  have he₂ : ¬ S.MatrixLinearNs2246 D₂ := by
    intro hx
    apply he
    rw [← S.ideal_abs_iff_lem_6 hS hD (b - min a b).toNat, ← h_step_hyp_30904, S.ideal_abs_iff_lem_6 hS h_step_hyp_9536]
    exact hx
  obtain ⟨b₁, hb₁⟩ := S.mvpoly_poly_eq_zero_lem_158 hS h.val_fld_2856 b O hD hc he (Finset.univ.image (y' b)) _ hC₁
  obtain ⟨τ₁, D₁, h_step_hyp_58826, h_step_hyp_50350, h_step_hyp_33056, h_step_hyp_30692⟩ := hb₁ (max b₁ b) (le_max_left _ _)
  have h_step_hyp_3608 : ∀ i, τ₁ (y' b i) = y' b i := fun i =>
    h_step_hyp_58826 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have h_step_hyp_19094 : IsMvpolyPolyPropPred34 (O.comap (τ₁ : Ω →+* Ω)) (y b) D := by
    rw [polynomial_rings_iff_of_mvpoly_poly_lem_80, show (τ₁ ∘ y b) = y b from funext h_step_hyp_50350]; exact hc
  have h_step_hyp_37418 : IsMvpolyPolyPropPred34 (O.comap (τ₁ : Ω →+* Ω)) (y' b) D₂ := by
    rw [polynomial_rings_iff_of_mvpoly_poly_lem_80, show (τ₁ ∘ y' b) = y' b from funext h_step_hyp_3608]; exact h_le_hyp_440
  have h_step_hyp_52630 : IsMvpolyPolyPropPred34 (O.comap (τ₁ : Ω →+* Ω)) (y (max b₁ b)) D₁ := (polynomial_rings_iff_of_mvpoly_poly_lem_80 _ _ _ _).2 h_step_hyp_33056
  obtain ⟨b₂, hb₂⟩ := S.mvpoly_poly_eq_zero_lem_158 hS h.val_fld_5460 b (O.comap (τ₁ : Ω →+* Ω)) h_step_hyp_9536 h_step_hyp_37418 he₂
    (Finset.univ.image (y (max b₁ b)) ∪ Finset.univ.image (y b)) _ hC₁
  obtain ⟨τ₂, D₃, h_step_hyp_57976, h_step_hyp_23846, h_step_hyp_58588, h_step_hyp_6330⟩ := hb₂ (max b₂ (max b₁ b)) (le_max_left _ _)
  have h_step_hyp_48516 : ∀ i, τ₂ (y (max b₁ b) i) = y (max b₁ b) i := fun i =>
    h_step_hyp_57976 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have h_step_hyp_47092 : ∀ i, τ₂ (y b i) = y b i := fun i =>
    h_step_hyp_57976 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have h_step_hyp_10344 : IsMvpolyPolyPropPred34 ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (y' (max b₂ (max b₁ b))) D₃ :=
    (polynomial_rings_iff_of_mvpoly_poly_lem_80 _ _ _ _).2 h_step_hyp_58588
  have h_step_hyp_38278 : IsMvpolyPolyPropPred34 ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (y (max b₁ b)) D₁ := by
    rw [polynomial_rings_iff_of_mvpoly_poly_lem_80, show (τ₂ ∘ y (max b₁ b)) = y (max b₁ b) from funext h_step_hyp_48516]; exact h_step_hyp_52630
  have h_step_hyp_5090 : IsMvpolyPolyPropPred34 ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (y b) D := by
    rw [polynomial_rings_iff_of_mvpoly_poly_lem_80, show (τ₂ ∘ y b) = y b from funext h_step_hyp_47092]; exact h_step_hyp_19094
  have hle₁ : max b₁ b ≤ max b₂ (max b₁ b) := le_max_right _ _
  have hle : b ≤ max b₂ (max b₁ b) := (le_max_right _ _).trans hle₁
  have hmem : ∀ i, y (max b₂ (max b₁ b)) i ∈ (O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω) := by
    intro i
    have := S.polynomial_rings_mem_lem_114 h_step_hyp_5090.1 h.val_fld_2856 (max b₁ b) h_step_hyp_38278.2.1
      (max b₂ (max b₁ b) - max b₁ b).toNat i
    have e : max b₁ b + ((max b₂ (max b₁ b) - max b₁ b).toNat : ℤ) = max b₂ (max b₁ b) := by omega
    rwa [e] at this
  obtain ⟨D₄, h_step_hyp_13614⟩ := mvpoly_poly_ideal_prop_lem_6 _ h_step_hyp_5090.1 hmem
  have h_step_hyp_13858 : S.push^[(max b₂ (max b₁ b) - max b₁ b).toNat] D₄ = D₁ := by
    have := S.polynomial_rings_prop_of_ideal_lem h_step_hyp_13614 (max b₂ (max b₁ b) - max b₁ b).toNat
    rw [S.polynomial_rings_eq_lem_1656 h.val_fld_2856 hle₁] at this
    exact polynomial_rings_eq_of_mvpoly_poly_lem_100 this h_step_hyp_38278
  have h_step_hyp_41842 : S.push^[(max b₂ (max b₁ b) - b).toNat] D₄ = D := by
    have := S.polynomial_rings_prop_of_ideal_lem h_step_hyp_13614 (max b₂ (max b₁ b) - b).toNat
    rw [S.polynomial_rings_eq_lem_1656 h.val_fld_2856 hle] at this
    exact polynomial_rings_eq_of_mvpoly_poly_lem_100 this h_step_hyp_5090
  have h_le_hyp_4276 : S.I ≤ D₄ := fun P hP => (h_step_hyp_13614.2.2 P).2 (by
    have : aeval (y (max b₂ (max b₁ b))) P = 0 := RingHom.mem_ker.1 ((h.val_fld_2856.1 _).ge hP)
    simp [this])
  have h_step_hyp_6542 : S.ArtinGaloisNs28 D₄ :=
    (S.polynomial_rings_iff_of_ideal_prime_lem_2 (prime_prop_of_mvpoly_poly_lem_10 h_step_hyp_13614) h_le_hyp_4276 _).1 (h_step_hyp_41842 ▸ hD)
  have h_eq_hyp_2902 := S.polynomial_rings_prop_of_ideal_lem_46 h_step_hyp_30692 _ h_step_hyp_13858
  have hx := (hex (max b₂ (max b₁ b)) _ D₄ D₃ h_step_hyp_6542 h_step_hyp_13614 h_step_hyp_10344
    (fun j c hc => h_eq_hyp_2902 j c (Set.mem_union_left _ hc))
    (fun j c hc => h_step_hyp_6330 j c (Set.mem_union_left _ hc))).1
  have core_arithmetic_eq_lem_15176 := S.polynomial_rings_prop_of_abs_lem_20 hS (l := (max b₂ (max b₁ b) - b).toNat) (h.val_fld_2856.1 _) hD
    (by rw [S.polynomial_rings_eq_lem_1656 h.val_fld_2856 hle]; exact h_step_hyp_5090) hf
  rw [S.polynomial_rings_eq_lem_1656 h.val_fld_2856 hle] at core_arithmetic_eq_lem_15176
  have hB₂ : IsValExistsPred116 ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (S.polynomialRingsDef_528 (y' b))
      (S.polynomialRingsDef_528 (y b)) := by
    intro x hx'
    have hx'' : x ∈ S.polynomialRingsDef_528 (y' (max b₂ (max b₁ b))) := by
      have := S.abs_le_lem_618 (y := y' (max b₂ (max b₁ b))) (max b₂ (max b₁ b) - b).toNat
      rw [S.polynomial_rings_eq_lem_1656 h.val_fld_5460 hle] at this
      exact this hx'
    obtain ⟨x₁, hx₁, e₁⟩ := hx x hx''
    obtain ⟨x₂, hx₂, e₂⟩ := core_arithmetic_eq_lem_15176 x₁ hx₁
    exact ⟨x₂, hx₂, e₁.trans e₂⟩
  have hB : IsValExistsPred116 O (S.polynomialRingsDef_528 (y' b)) (S.polynomialRingsDef_528 (y b)) := by
    intro x hx'
    obtain ⟨x₂, hx₂, e⟩ := hB₂ x hx'
    refine ⟨x₂, hx₂, ?_⟩
    rw [val_iff_lem_390, val_iff_lem_390] at e
    have f1 := polynomial_rings_mem_lem_58 τ₂ h_step_hyp_23846 x hx'
    have f2 := polynomial_rings_mem_lem_58 τ₂ h_step_hyp_47092 x₂ hx₂
    have linear_recurrence_eq_lem_228 := polynomial_rings_mem_lem_58 τ₁ h_step_hyp_3608 x hx'
    have linear_recurrence_eq_lem_836 := polynomial_rings_mem_lem_58 τ₁ h_step_hyp_50350 x₂ hx₂
    simp only [RingHom.coe_coe] at e
    rwa [f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836] at e
  obtain ⟨M, hM, hG, hp, hw⟩ := S.galois_finrank_exists_lem_2 hS (b - min a b).toNat (z := y (min a b)) (h.val_fld_2856.1 _).ge
  have h₁ : S.polynomialRingsDef_528 (y (min a b)) ≤ S.polynomialRingsDef_528 (y b) := by
    have := S.abs_le_lem_618 (y := y b) (b - min a b).toNat
    rwa [artin_galois_eq_lem_3756] at this
  have h₂ : S.polynomialRingsDef_528 (y (min a b)) ≤ S.polynomialRingsDef_528 (y' b) := by
    have := S.abs_le_lem_618 (y := y' b) (b - min a b).toNat
    rwa [h_step_hyp_2294] at this
  have h₁' : S.polynomialRingsDef_528 (y b) ≤ M := hw _ (h.val_fld_2856.1 b).ge artin_galois_eq_lem_3756
  have h₂' : S.polynomialRingsDef_528 (y' b) ≤ M := hw _ (h.val_fld_5460.1 b).ge h_step_hyp_2294
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : Place k (S.polynomialRingsDef_528 (y (min a b))),
      O.comap (algebraMap (S.polynomialRingsDef_528 (y (min a b))) Ω) = valDef_28 v :=
    polynomial_rings_eq_of_ideal_lem_8 S hO (h.val_fld_2856.1 _) ((S.polynomial_rings_iff_of_ideal_prime_lem_2 hD.1 hD.2.1 _).2 hD) hcc
  have := hG
  exact artin_galois_prop_of_galois_finrank_lem O hO (S.polynomialRingsDef_528 (y (min a b))) (S.polynomialRingsDef_528 (y b)) (S.polynomialRingsDef_528 (y' b)) M h₁ h₂ h₁' h₂' hp v core_arithmetic_eq_lem_15176 hB
omit hS in
theorem polynomial_rings_mem_of_mvpoly_poly_lem_268 {ι : Type} {z : ι → Ω} {O : ValuationSubring Ω} (hO : Over k O)
    (hz : ∀ i, z i ∈ O) (P : MvPolynomial ι k) : aeval z P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact hO c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz i)

omit hS in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1162 {ι : Type} {z : ι → Ω} {O : ValuationSubring Ω}
    {E E' : Ideal (MvPolynomial ι k)} (h : IsMvpolyPolyPropPred34 O z E) (h' : IsMvpolyPolyPropPred34 O z E') : E = E' :=
  Ideal.ext fun P => (h.2.2 P).trans (h'.2.2 P).symm

omit hS in
theorem polynomial_rings_prop_of_ideal_lem_22 {z : S.ι → Ω} {O : ValuationSubring Ω} {E : Ideal S.R} (h : IsMvpolyPolyPropPred34 O z E) :
    IsMvpolyPolyPropPred34 O (S.matrix_linear_exists_lem_20 z) (S.push E) := by
  refine ⟨h.1, fun i => polynomial_rings_mem_of_mvpoly_poly_lem_268 h.1 h.2.1 (S.F i), fun P => ?_⟩
  show P ∈ E.comap (bind₁ S.F) ↔ _
  rw [Ideal.mem_comap, h.2.2, MvPolynomial.aeval_bind₁]
  rfl

omit hS in
theorem prime_le_of_ideal_lem {z : S.ι → Ω} {O : ValuationSubring Ω} {E : Ideal S.R} (hz : S.GeneralPosition z)
    (h : IsMvpolyPolyPropPred34 O z E) : E.IsPrime ∧ S.I ≤ E := by
  have hz' : polyIdealPrimeDef k z = S.I := hz
  refine ⟨⟨fun hE => ?_, fun {P Q} hPQ => ?_⟩, fun P hP => ?_⟩
  · have h1 : (1 : S.R) ∈ E := by rw [hE]; exact Submodule.mem_top
    have := (h.2.2 1).1 h1
    simp at this
  · rw [h.2.2, map_mul, map_mul] at hPQ
    rw [h.2.2, h.2.2]
    have hP := (O.valuation_le_one_iff _).2 (polynomial_rings_mem_of_mvpoly_poly_lem_268 h.1 h.2.1 P)
    have hQ := (O.valuation_le_one_iff _).2 (polynomial_rings_mem_of_mvpoly_poly_lem_268 h.1 h.2.1 Q)
    by_contra hn
    push_neg at hn
    rw [le_antisymm hP hn.1, le_antisymm hQ hn.2, one_mul] at hPQ
    exact lt_irrefl _ hPQ
  · have hP' : P ∈ polyIdealPrimeDef k z := by rw [hz']; exact hP
    have h0 : aeval z P = 0 := RingHom.mem_ker.1 hP'
    rw [h.2.2, h0, map_zero]
    exact zero_lt_one

omit hS in
theorem polynomial_rings_eq_lem_6046 {y : ℤ → S.ι → Ω} (hy : S.IsIdealEqPred10 y) (j : ℕ) (b : ℤ) :
    S.matrix_linear_exists_lem_20^[j] (y b) = y (b - j) := by
  induction j generalizing b with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    have := hy.2 (b - ((j + 1 : ℕ) : ℤ))
    rwa [show b - ((j + 1 : ℕ) : ℤ) + 1 = b - j by push_cast; ring] at this

omit hS in
theorem polynomial_rings_eq_lem_808 {y y' : ℤ → S.ι → Ω} (hy : S.IsIdealEqPred10 y) (hy' : S.IsIdealEqPred10 y') {a : ℤ}
    (ha : y a = y' a) {c : ℤ} (hc : c ≤ a) : y c = y' c := by
  have h1 := S.polynomial_rings_eq_lem_6046 hy (a - c).toNat a
  have h2 := S.polynomial_rings_eq_lem_6046 hy' (a - c).toNat a
  have e : a - ((a - c).toNat : ℤ) = c := by omega
  rw [ha, h2, e] at h1
  exact h1.symm

omit hS in
theorem ideal_iff_lem_82 {y : ℤ → S.ι → Ω} (hy : S.IsIdealEqPred10 y) {O : ValuationSubring Ω} (j : ℕ) :
    ∀ (b : ℤ) (E : Ideal S.R), IsMvpolyPolyPropPred34 O (y b) E →
      IsMvpolyPolyPropPred34 O (y (b - j)) (S.push^[j] E) ∧ (S.ArtinGaloisNs28 (S.push^[j] E) ↔ S.ArtinGaloisNs28 E) := by
  induction j with
  | zero => intro b E h; simpa using h
  | succ j ih =>
    intro b E h
    have hb : S.matrix_linear_exists_lem_20 (y b) = y (b - 1) := by
      have := hy.2 (b - 1)
      rwa [sub_add_cancel] at this
    have h1 : IsMvpolyPolyPropPred34 O (y (b - 1)) (S.push E) := by rw [← hb]; exact S.polynomial_rings_prop_of_ideal_lem_22 h
    obtain ⟨h2, h3⟩ := ih (b - 1) (S.push E) h1
    have hp := S.prime_le_of_ideal_lem (hy.1 b) h
    rw [Function.iterate_succ_apply]
    refine ⟨?_, h3.trans (S.polynomial_rings_iff_of_ideal_prime_lem hp.1 hp.2)⟩
    rwa [show b - ((j + 1 : ℕ) : ℤ) = b - 1 - j by push_cast; ring]

theorem PolynomialRingsNs34.symm {y y' : ℤ → S.ι → Ω} (h : S.PolynomialRingsNs34 y y') : S.PolynomialRingsNs34 y' y := by
  obtain ⟨a, ha⟩ := h.meet
  obtain ⟨C, hC, hx⟩ := h.exact
  refine ⟨h.val_fld_5460, h.val_fld_2856, ⟨a, ha.symm⟩, ⟨C, hC, ?_⟩⟩
  intro b O D D' hD hc hc' hf hf'
  have hD' : S.ArtinGaloisNs28 D' := by
    obtain ⟨c1, d1⟩ := S.ideal_iff_lem_82 h.val_fld_5460 (b - a).toNat b D hc
    obtain ⟨c2, d2⟩ := S.ideal_iff_lem_82 h.val_fld_2856 (b - a).toNat b D' hc'
    have he : y (b - ((b - a).toNat : ℤ)) = y' (b - ((b - a).toNat : ℤ)) :=
      S.polynomial_rings_eq_lem_808 h.val_fld_2856 h.val_fld_5460 ha (by omega)
    rw [he] at c2
    rw [← d2, polynomial_rings_eq_of_mvpoly_poly_lem_1162 c2 c1, d1]
    exact hD
  exact (hx b O D' D hD' hc' hc hf' hf).symm
omit [IsAlgClosed k] hS in
theorem polynomial_rings_mem_of_mvpoly_poly_lem_14 {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) (P : MvPolynomial ι k) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

omit [IsAlgClosed k] hS in
theorem mvpoly_poly_ideal_prop_lem_12 {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) : ∃ D : Ideal (MvPolynomial ι k), IsMvpolyPolyPropPred34 O y D := by
  refine ⟨{ carrier := {P | O.valuation (aeval y P) < 1}
            add_mem' := fun {a b} ha hb => ?_
            zero_mem' := by simp
            smul_mem' := fun c P hP => ?_ }, hO, hy, fun P => Iff.rfl⟩
  · change O.valuation (aeval y a) < 1 at ha
    change O.valuation (aeval y b) < 1 at hb
    show O.valuation (aeval y (a + b)) < 1
    rw [map_add]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha hb)
  · change O.valuation (aeval y P) < 1 at hP
    show O.valuation (aeval y (c • P)) < 1
    rw [smul_eq_mul, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2
      (polynomial_rings_mem_of_mvpoly_poly_lem_14 hO hy c))) hP

omit [IsAlgClosed k] hS in
theorem prime_prop_of_mvpoly_poly_lem_4 {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D : Ideal (MvPolynomial ι k)} (h : IsMvpolyPolyPropPred34 O y D) : D.IsPrime := by
  obtain ⟨hO, hy, hD⟩ := h
  have hle : ∀ P, O.valuation (aeval y P) ≤ 1 := fun P =>
    (O.valuation_le_one_iff _).2 (polynomial_rings_mem_of_mvpoly_poly_lem_14 hO hy P)
  refine ⟨fun htop => ?_, fun {P Q} hPQ => ?_⟩
  · have h1 : (1 : MvPolynomial ι k) ∈ D := by rw [htop]; exact Submodule.mem_top
    have := (hD 1).1 h1
    simp at this
  · rw [hD, hD]
    rw [hD, map_mul, map_mul] at hPQ
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    have h1 := le_antisymm (hle P) hc.1
    have h2 := le_antisymm (hle Q) hc.2
    rw [h1, h2, one_mul] at hPQ
    exact lt_irrefl _ hPQ

omit [IsAlgClosed k] hS in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_436 {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D D' : Ideal (MvPolynomial ι k)} (h : IsMvpolyPolyPropPred34 O y D) (h' : IsMvpolyPolyPropPred34 O y D') : D = D' := by
  ext P
  rw [h.2.2, h'.2.2]

omit [IsAlgClosed k] hS in
theorem polynomial_rings_le_of_ideal_lem {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : IsMvpolyPolyPropPred34 O y D)
    (hy : S.ArtinGaloisNs2186 y) : S.I ≤ D := by
  intro P hP
  have h0 : aeval y P = 0 := RingHom.mem_ker.1 (hy hP)
  rw [h.2.2, h0]
  simp

omit [IsAlgClosed k] hS in
theorem polynomial_rings_prop_of_ideal_lem_16 {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : IsMvpolyPolyPropPred34 O y D)
    (l : ℕ) : IsMvpolyPolyPropPred34 O (S.matrix_linear_exists_lem_20^[l] y) (S.push^[l] D) := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    obtain ⟨hO, hy, hD⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨hO, fun i => polynomial_rings_mem_of_mvpoly_poly_lem_14 hO hy (S.F i), fun P => ?_⟩
    rw [ArtinGaloisNs1976.push, Ideal.mem_comap, hD, aeval_bind₁]
    rfl

omit [IsAlgClosed k] hS in
theorem polynomial_rings_eq_lem_1024 {y : ℤ → S.ι → Ω} (hy : S.IsIdealEqPred10 y) (c : ℤ) (j : ℕ) :
    S.matrix_linear_exists_lem_20^[j] (y (c + j)) = y c := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, show c + ((j + 1 : ℕ) : ℤ) = c + j + 1 by push_cast; ring,
      hy.2]
    exact ih

omit [IsAlgClosed k] hS in
theorem polynomial_rings_eq_lem_6554 {y y' : ℤ → S.ι → Ω} (hy : S.IsIdealEqPred10 y) (hy' : S.IsIdealEqPred10 y') {a : ℤ}
    (h : y a = y' a) {m : ℤ} (hm : m ≤ a) : y m = y' m := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, a = m + j := ⟨(a - m).toNat, by omega⟩
  rw [← polynomial_rings_eq_lem_1024 S hy m j, ← polynomial_rings_eq_lem_1024 S hy' m j, h]

omit [IsAlgClosed k] hS in
theorem mvpoly_poly_abs_le_lem_14 (y : S.ι → Ω) (l : ℕ) : S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20^[l] y) ≤ S.polynomialRingsDef_528 y := by
  induction l generalizing y with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans (ih _) ?_
    rw [ArtinGaloisNs1976.polynomialRingsDef_528, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    refine IntermediateField.algebra_adjoin_le_adjoin k _ ?_
    rw [← MvPolynomial.aeval_range]
    exact (AlgHom.mem_range _).2 ⟨S.F i, rfl⟩

omit [IsAlgClosed k] hS in
theorem polynomial_rings_eq_lem_3122 {τ : Ω ≃ₐ[k] Ω} {y : S.ι → Ω} (h : ∀ i, τ (y i) = y i) {x : Ω}
    (hx : x ∈ S.polynomialRingsDef_528 y) : τ x = x := by
  unfold ArtinGaloisNs1976.polynomialRingsDef_528 at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | algebraMap c => exact τ.commutes c
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | inv a _ ha => rw [map_inv₀, ha]
  | mul a b _ _ ha hb => rw [map_mul, ha, hb]

omit [IsAlgClosed k] hS in
theorem val_iff_lem_40 (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (x z : Ω) :
    (O.comap (τ : Ω →+* Ω)).valuation x ≤ (O.comap (τ : Ω →+* Ω)).valuation z ↔
      O.valuation (τ x) ≤ O.valuation (τ z) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨τ a, ValuationSubring.mem_comap.1 a.2⟩, by rw [← ha, map_mul]⟩
  · rintro ⟨a, ha⟩
    refine ⟨⟨τ.symm a, ValuationSubring.mem_comap.2 (by simp)⟩, τ.injective ?_⟩
    rw [map_mul, AlgEquiv.apply_symm_apply, ha]

omit [IsAlgClosed k] hS in
theorem val_iff_lem_452 (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (x z : Ω) :
    (O.comap (τ : Ω →+* Ω)).valuation x = (O.comap (τ : Ω →+* Ω)).valuation z ↔
      O.valuation (τ x) = O.valuation (τ z) := by
  rw [le_antisymm_iff, le_antisymm_iff, val_iff_lem_40, val_iff_lem_40]

omit [IsAlgClosed k] hS in
theorem val_iff_lem_84 (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (x : Ω) :
    (O.comap (τ : Ω →+* Ω)).valuation x < 1 ↔ O.valuation (τ x) < 1 := by
  have := val_iff_lem_40 O τ 1 x
  simp only [map_one] at this
  rw [← not_le, ← not_le, this]

omit [IsAlgClosed k] hS in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_260 {ι : Type} {O : ValuationSubring Ω} {τ : Ω ≃ₐ[k] Ω} {z : ι → Ω}
    {E : Ideal (MvPolynomial ι k)} (h : IsMvpolyPolyPropPred34 O (τ ∘ z) E) :
    IsMvpolyPolyPropPred34 (O.comap (τ : Ω →+* Ω)) z E := by
  obtain ⟨hO, hz, hE⟩ := h
  have key : ∀ P : MvPolynomial ι k, aeval (τ ∘ z) P = τ (aeval z P) := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  refine ⟨fun c => ValuationSubring.mem_comap.2 ?_, fun i => ValuationSubring.mem_comap.2 ?_,
    fun P => ?_⟩
  · simpa using hO c
  · simpa using hz i
  · rw [hE, key, val_iff_lem_84]

omit hS in
theorem polynomial_rings_mem_lem_84 {y : ℤ → S.ι → Ω} (hy : S.IsIdealEqPred10 y) {O : ValuationSubring Ω} (hO : Over k O)
    {c : ℤ} (hc : ∀ i, y c i ∈ O) (j : ℕ) : ∀ i, y (c + j) i ∈ O := by
  induction j with
  | zero => simpa using hc
  | succ j ih =>
    intro i
    have hon : S.ArtinGaloisNs2186 (y (c + (j + 1 : ℕ))) := (hy.1 _).ge
    have happ : S.matrix_linear_exists_lem_20 (y (c + (j + 1 : ℕ))) = y (c + j) := by
      rw [show c + ((j + 1 : ℕ) : ℤ) = c + j + 1 by push_cast; ring]
      exact hy.2 _
    have hint := S.polynomial_rings_eq_lem_5718 hon i
    have hle : ∀ b ∈ Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20 (y (c + (j + 1 : ℕ))))), b ∈ O := by
      intro b hb
      rw [← MvPolynomial.aeval_range] at hb
      obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hb
      exact polynomial_rings_mem_of_mvpoly_poly_lem_14 hO (by rw [happ]; exact ih) P
    let φ : Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20 (y (c + (j + 1 : ℕ))))) →+* O :=
      { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    have h2 := IsIntegral.map_of_comp_eq φ (RingHom.id Ω) (RingHom.ext fun _ => rfl) hint
    obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
    have hx' : (x : Ω) = y (c + ((j + 1 : ℕ) : ℤ)) i := hx
    rw [← hx']
    exact x.2

omit hS in
theorem polynomial_rings_prop_of_ideal_lem_38 {y : ℤ → S.ι → Ω} (hy : S.IsIdealEqPred10 y) {O : ValuationSubring Ω} (c : ℤ) (j : ℕ)
    {E : Ideal S.R} (hE : IsMvpolyPolyPropPred34 O (y (c + j)) E) (hD : S.ArtinGaloisNs28 (S.push^[j] E)) : S.ArtinGaloisNs28 E := by
  induction j generalizing E with
  | zero => simpa using hD
  | succ j ih =>
    have h1 : IsMvpolyPolyPropPred34 O (y (c + j)) (S.push E) := by
      have := polynomial_rings_prop_of_ideal_lem_16 S hE 1
      simp only [Function.iterate_one] at this
      rwa [show c + ((j + 1 : ℕ) : ℤ) = c + j + 1 by push_cast; ring, hy.2] at this
    rw [Function.iterate_succ_apply] at hD
    exact (S.polynomial_rings_iff_of_ideal_prime_lem (prime_prop_of_mvpoly_poly_lem_4 hE) (polynomial_rings_le_of_ideal_lem S hE (hy.1 _).ge)).1 (ih h1 hD)

omit [IsAlgClosed k] hS in
theorem polynomial_rings_prop_of_ideal_lem_42 {C : Set (Ideal S.R)} {E : Ideal S.R} (l : ℕ) (h : S.WittSubspaceNs64 C (S.push^[l] E)) :
    S.WittSubspaceNs64 C E := by
  intro j c hc he
  apply h (l + j) c hc
  rw [Function.iterate_add_apply, he]

theorem polynomial_rings_not_of_ideal_lem {D : Ideal S.R} (hD : S.ArtinGaloisNs28 D) (he : ¬ S.MatrixLinearNs2246 D) (j : ℕ) :
    S.ArtinGaloisNs28 (S.push^[j] D) ∧ ¬ S.MatrixLinearNs2246 (S.push^[j] D) := by
  induction j with
  | zero => simpa using ⟨hD, he⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(S.polynomial_rings_iff_of_ideal_prime_lem ih.1.1 ih.1.2.1).2 ih.1, ?_⟩
    rw [S.polynomial_rings_iff_of_ideal_lem_4 hS ih.1]
    exact ih.2

omit [IsAlgClosed k] hS in
theorem polynomial_rings_prop_lem_1678 {O : ValuationSubring Ω} {A B C : Set Ω} (h1 : IsValExistsPred116 O A B)
    (h2 : IsValExistsPred116 O B C) : IsValExistsPred116 O A C := by
  intro x hx
  obtain ⟨b, hb, e⟩ := h1 x hx
  obtain ⟨c, hc, e'⟩ := h2 b hb
  exact ⟨c, hc, e.trans e'⟩

omit [IsAlgClosed k] hS in
theorem polynomial_rings_prop_lem_1300 {O : ValuationSubring Ω} {τ : Ω ≃ₐ[k] Ω} {A A' B B' : Set Ω} (hA : A ⊆ A')
    (h1 : IsValExistsPred116 (O.comap (τ : Ω →+* Ω)) A' B') (h2 : IsValExistsPred116 (O.comap (τ : Ω →+* Ω)) B' B)
    (hfA : ∀ x ∈ A, τ x = x) (hfB : ∀ x ∈ B, τ x = x) : IsValExistsPred116 O A B := by
  intro x hx
  obtain ⟨c, hc, e⟩ := h1 x (hA hx)
  obtain ⟨c', hc', e'⟩ := h2 c hc
  refine ⟨c', hc', ?_⟩
  have := (val_iff_lem_452 O τ x c').1 (e.trans e')
  rwa [hfA x hx, hfB c' hc'] at this

theorem PolynomialRingsNs34.trans [IsAlgClosed Ω] {y y' y'' : ℤ → S.ι → Ω} (h : S.PolynomialRingsNs34 y y') (h' : S.PolynomialRingsNs34 y' y'') :
    S.PolynomialRingsNs34 y y'' := by
  classical
  obtain ⟨hy, hy', ⟨a, ha⟩, C, hC, hE⟩ := h
  obtain ⟨-, h_step_hyp_26576, ⟨a', ha'⟩, C', hC', h_exp_le_hyp_114⟩ := h'
  have hKf : (S.push '' {c | S.ArtinGaloisNs28 c ∧ S.CoreArithmeticPointsNs c}).Finite := (S.abs_eq_lem_828 hS).image _
  refine ⟨hy, h_step_hyp_26576, ⟨min a a', ?_⟩, C ∪ C' ∪ S.push '' {c | S.ArtinGaloisNs28 c ∧ S.CoreArithmeticPointsNs c},
    (hC.union hC').union hKf, ?_⟩
  · rw [polynomial_rings_eq_lem_6554 S hy hy' ha (min_le_left _ _), polynomial_rings_eq_lem_6554 S hy' h_step_hyp_26576 ha' (min_le_right _ _)]
  intro b O D D'' hD hc prop_fld_290 hf hf''
  have hfr : ∀ {E : Ideal S.R}, S.WittSubspaceNs64 (C ∪ C' ∪ S.push '' {c | S.ArtinGaloisNs28 c ∧ S.CoreArithmeticPointsNs c}) E →
      S.WittSubspaceNs64 (C ∪ C') E ∧ S.WittSubspaceNs64 (S.push '' {c | S.ArtinGaloisNs28 c ∧ S.CoreArithmeticPointsNs c}) E :=
    fun hE => ⟨fun j c hc => hE j c (Or.inl hc), fun j c hc => hE j c (Or.inr hc)⟩
  obtain ⟨m, matrix_linear_mem_lem_2736, h_le_hyp_3608, hmb⟩ : ∃ m, m ≤ a ∧ m ≤ a' ∧ m ≤ b :=
    ⟨min (min a a') b, by omega, by omega, by omega⟩
  have hm : y m = y' m := polynomial_rings_eq_lem_6554 S hy hy' ha matrix_linear_mem_lem_2736
  obtain ⟨ideal_zmod_eventually_lem, rfl⟩ : ∃ j : ℕ, b = m + j := ⟨(b - m).toNat, by omega⟩
  have abs_eq_lem_1044 : IsMvpolyPolyPropPred34 O (y m) (S.push^[ideal_zmod_eventually_lem] D) := by
    have := polynomial_rings_prop_of_ideal_lem_16 S hc ideal_zmod_eventually_lem
    rwa [polynomial_rings_eq_lem_1024 S hy] at this
  obtain ⟨h_eq_hyp_8532, hXm⟩ := polynomial_rings_not_of_ideal_lem S hS hD (S.polynomial_rings_not_of_ideal_abs_lem hS hD (hfr hf).2) ideal_zmod_eventually_lem
  have h_step_hyp_56182 : IsMvpolyPolyPropPred34 O (y' m) (S.push^[ideal_zmod_eventually_lem] D) := by rw [← hm]; exact abs_eq_lem_1044
  let L : Finset Ω := Finset.univ.image (y (m + ideal_zmod_eventually_lem)) ∪ Finset.univ.image (y'' (m + ideal_zmod_eventually_lem))
  obtain ⟨b₀, hb₀⟩ := S.mvpoly_poly_eq_zero_lem_158 hS hy' m O h_eq_hyp_8532 h_step_hyp_56182 hXm L (C ∪ C') (hC.union hC')
  obtain ⟨l, hl⟩ : ∃ l : ℕ, max b₀ (m + ideal_zmod_eventually_lem) = m + ideal_zmod_eventually_lem + l :=
    ⟨(max b₀ (m + ideal_zmod_eventually_lem) - (m + ideal_zmod_eventually_lem)).toNat, by omega⟩
  obtain ⟨τ, E', hL, h_step_hyp_49116, h_step_hyp_47684, h_finrank_hyp_58⟩ := hb₀ (m + ideal_zmod_eventually_lem + l) (by omega)
  have hfix : ∀ i, τ (y (m + ideal_zmod_eventually_lem) i) = y (m + ideal_zmod_eventually_lem) i := fun i => hL _ (by simp [L])
  have h_step_hyp_56730 : ∀ i, τ (y'' (m + ideal_zmod_eventually_lem) i) = y'' (m + ideal_zmod_eventually_lem) i := fun i => hL _ (by simp [L])
  have h_step_hyp_37896 : Over k (O.comap (τ : Ω →+* Ω)) := fun c =>
    ValuationSubring.mem_comap.2 (by simpa using hc.1 c)
  have core_arithmetic_prop_lem_2620 : ∀ i, y (m + ideal_zmod_eventually_lem) i ∈ O.comap (τ : Ω →+* Ω) := fun i =>
    ValuationSubring.mem_comap.2 (by simpa [hfix i] using hc.2.1 i)
  have h_step_hyp_46358 : ∀ i, y'' (m + ideal_zmod_eventually_lem) i ∈ O.comap (τ : Ω →+* Ω) := fun i =>
    ValuationSubring.mem_comap.2 (by simpa [h_step_hyp_56730 i] using prop_fld_290.2.1 i)
  obtain ⟨E, h_step_hyp_39136⟩ := mvpoly_poly_ideal_prop_lem_12 h_step_hyp_37896 (polynomial_rings_mem_lem_84 S hy h_step_hyp_37896 core_arithmetic_prop_lem_2620 l)
  obtain ⟨E'', h_step_hyp_21666⟩ := mvpoly_poly_ideal_prop_lem_12 h_step_hyp_37896 (polynomial_rings_mem_lem_84 S h_step_hyp_26576 h_step_hyp_37896 h_step_hyp_46358 l)
  have h_step_hyp_18090 : IsMvpolyPolyPropPred34 (O.comap (τ : Ω →+* Ω)) (y' (m + ideal_zmod_eventually_lem + l)) E' := polynomial_rings_prop_of_mvpoly_poly_lem_260 h_step_hyp_47684
  have h_step_hyp_2352 : IsMvpolyPolyPropPred34 (O.comap (τ : Ω →+* Ω)) (y (m + ideal_zmod_eventually_lem)) D :=
    polynomial_rings_prop_of_mvpoly_poly_lem_260 (by rwa [show (τ ∘ y (m + ideal_zmod_eventually_lem)) = y (m + ideal_zmod_eventually_lem) from funext hfix])
  have h_step_hyp_11248 : IsMvpolyPolyPropPred34 (O.comap (τ : Ω →+* Ω)) (y'' (m + ideal_zmod_eventually_lem)) D'' :=
    polynomial_rings_prop_of_mvpoly_poly_lem_260 (by rwa [show (τ ∘ y'' (m + ideal_zmod_eventually_lem)) = y'' (m + ideal_zmod_eventually_lem) from funext h_step_hyp_56730])
  have h_step_hyp_20402 : IsMvpolyPolyPropPred34 (O.comap (τ : Ω →+* Ω)) (y' m) (S.push^[ideal_zmod_eventually_lem] D) :=
    polynomial_rings_prop_of_mvpoly_poly_lem_260 (by rwa [show (τ ∘ y' m) = y' m from funext h_step_hyp_49116])
  have h_step_hyp_49208 : S.push^[l] E = D := by
    have := polynomial_rings_prop_of_ideal_lem_16 S h_step_hyp_39136 l
    rw [polynomial_rings_eq_lem_1024 S hy] at this
    exact polynomial_rings_eq_of_mvpoly_poly_lem_436 this h_step_hyp_2352
  have h_step_hyp_55828 : S.push^[l] E'' = D'' := by
    have := polynomial_rings_prop_of_ideal_lem_16 S h_step_hyp_21666 l
    rw [polynomial_rings_eq_lem_1024 S h_step_hyp_26576] at this
    exact polynomial_rings_eq_of_mvpoly_poly_lem_436 this h_step_hyp_11248
  have h_step_hyp_24042 : m + ideal_zmod_eventually_lem + l = m + ((ideal_zmod_eventually_lem + l : ℕ) : ℤ) := by push_cast; ring
  have h_step_hyp_26532 : IsMvpolyPolyPropPred34 (O.comap (τ : Ω →+* Ω)) (y' (m + ((ideal_zmod_eventually_lem + l : ℕ) : ℤ))) E' := by
    rw [← h_step_hyp_24042]; exact h_step_hyp_18090
  have h_step_hyp_1814 : S.push^[ideal_zmod_eventually_lem + l] E' = S.push^[ideal_zmod_eventually_lem] D := by
    have := polynomial_rings_prop_of_ideal_lem_16 S h_step_hyp_26532 (ideal_zmod_eventually_lem + l)
    rw [polynomial_rings_eq_lem_1024 S hy'] at this
    exact polynomial_rings_eq_of_mvpoly_poly_lem_436 this h_step_hyp_20402
  have hDE : S.ArtinGaloisNs28 E := polynomial_rings_prop_of_ideal_lem_38 S hy (m + ideal_zmod_eventually_lem) l h_step_hyp_39136 (by rw [h_step_hyp_49208]; exact hD)
  have h_step_hyp_21034 : S.ArtinGaloisNs28 E' := polynomial_rings_prop_of_ideal_lem_38 S hy' m (ideal_zmod_eventually_lem + l) h_step_hyp_26532 (by rw [h_step_hyp_1814]; exact h_eq_hyp_8532)
  have hfE := hfr (polynomial_rings_prop_of_ideal_lem_42 S l (by rw [h_step_hyp_49208]; exact hf))
  have h_eq_hyp_5736 := hfr (polynomial_rings_prop_of_ideal_lem_42 S l (by rw [h_step_hyp_55828]; exact hf''))
  obtain ⟨e1, e2⟩ := hE (m + ideal_zmod_eventually_lem + l) _ E E' hDE h_step_hyp_39136 h_step_hyp_18090
    (fun j c hc => hfE.1 j c (Or.inl hc)) (fun j c hc => h_finrank_hyp_58 j c (Or.inl hc))
  obtain ⟨matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := h_exp_le_hyp_114 (m + ideal_zmod_eventually_lem + l) _ E' E'' h_step_hyp_21034 h_step_hyp_18090 h_step_hyp_21666
    (fun j c hc => h_finrank_hyp_58 j c (Or.inr hc)) (fun j c hc => h_eq_hyp_5736.1 j c (Or.inr hc))
  have hd := S.polynomial_rings_prop_of_abs_lem_20 hS (l := l) (hy.1 (m + ideal_zmod_eventually_lem + l)) hD
    (by rw [polynomial_rings_eq_lem_1024 S hy]; exact h_step_hyp_2352) (hfr hf).2
  have hm' : y' m = y'' m := polynomial_rings_eq_lem_6554 S hy' h_step_hyp_26576 ha' h_le_hyp_3608
  have h_step_hyp_56974 : S.push^[ideal_zmod_eventually_lem] D'' = S.push^[ideal_zmod_eventually_lem] D := by
    have := polynomial_rings_prop_of_ideal_lem_16 S prop_fld_290 ideal_zmod_eventually_lem
    rw [polynomial_rings_eq_lem_1024 S h_step_hyp_26576, ← hm', ← hm] at this
    exact polynomial_rings_eq_of_mvpoly_poly_lem_436 this abs_eq_lem_1044
  have h_step_hyp_27502 : S.ArtinGaloisNs28 D'' := polynomial_rings_prop_of_ideal_lem_38 S h_step_hyp_26576 m ideal_zmod_eventually_lem prop_fld_290 (by rw [h_step_hyp_56974]; exact h_eq_hyp_8532)
  have h_eq_hyp_8226 := S.polynomial_rings_prop_of_abs_lem_20 hS (l := l) (h_step_hyp_26576.1 (m + ideal_zmod_eventually_lem + l)) h_step_hyp_27502
    (by rw [polynomial_rings_eq_lem_1024 S h_step_hyp_26576]; exact h_step_hyp_11248) (hfr hf'').2
  rw [polynomial_rings_eq_lem_1024 S hy] at hd
  rw [polynomial_rings_eq_lem_1024 S h_step_hyp_26576] at h_eq_hyp_8226
  refine ⟨polynomial_rings_prop_lem_1300 (fun x hx => ?_) (polynomial_rings_prop_lem_1678 matrix_linear_eq_lem_9940 e1) hd
      (fun x hx => polynomial_rings_eq_lem_3122 S h_step_hyp_56730 hx) (fun x hx => polynomial_rings_eq_lem_3122 S hfix hx),
    polynomial_rings_prop_lem_1300 (fun x hx => ?_) (polynomial_rings_prop_lem_1678 e2 matrix_linear_eq_lem_662) h_eq_hyp_8226
      (fun x hx => polynomial_rings_eq_lem_3122 S hfix hx) (fun x hx => polynomial_rings_eq_lem_3122 S h_step_hyp_56730 hx)⟩
  · have h1 := mvpoly_poly_abs_le_lem_14 S (y'' (m + ideal_zmod_eventually_lem + l)) l
    rw [polynomial_rings_eq_lem_1024 S h_step_hyp_26576] at h1
    exact h1 hx
  · have h1 := mvpoly_poly_abs_le_lem_14 S (y (m + ideal_zmod_eventually_lem + l)) l
    rw [polynomial_rings_eq_lem_1024 S hy] at h1
    exact h1 hx
omit [IsAlgClosed k] hS in
theorem polynomial_rings_iff_of_mvpoly_poly_lem_12 {L L' J : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : polyIdealPrimeDef k u = polyIdealPrimeDef k w) (P : MvPolynomial J k) :
    aeval u P = 0 ↔ aeval w P = 0 := by
  have h1 : P ∈ polyIdealPrimeDef k u ↔ P ∈ polyIdealPrimeDef k w := by rw [hq]
  simpa [polyIdealPrimeDef, RingHom.mem_ker] using h1

omit [IsAlgClosed k] hS in
theorem val_iff_lem_314 {L : Type} [Field L] (V : ValuationSubring L) (a b : L) :
    V.valuation a = V.valuation b ↔ (a = 0 ↔ b = 0) ∧ a / b ∈ V ∧ b / a ∈ V := by
  rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
  · simp
  · constructor
    · intro h; exact absurd h.symm ((Valuation.ne_zero_iff _).2 hb)
    · rintro ⟨h, -⟩; exact absurd (h.1 rfl) hb
  · constructor
    · intro h; exact absurd h ((Valuation.ne_zero_iff _).2 ha)
    · rintro ⟨h, -⟩; exact absurd (h.2 rfl) ha
  · have pa : 0 < V.valuation a := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha)
    have pb : 0 < V.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
    rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_div₀, map_div₀,
      div_le_one₀ pb, div_le_one₀ pa, le_antisymm_iff]
    simp [ha, hb]

omit [IsAlgClosed k] hS in
theorem val_iff_lem_420 {L : Type} [Field L] (V : ValuationSubring L) (a : L) :
    V.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ V := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have pa : 0 < V.valuation a := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha)
    rw [← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ pa]
    simp [ha]

omit [IsAlgClosed k] hS in
theorem mvpoly_poly_iff_lem_58 {L L' J : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    (u : J → L') (w : J → L) (hq : polyIdealPrimeDef k u = polyIdealPrimeDef k w) (O : ValuationSubring L') :
    ∃ O₁ : ValuationSubring L, ∀ P Q : MvPolynomial J k,
      (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁) := by
  classical
  have : (polyIdealPrimeDef k u).IsPrime := RingHom.ker_isPrime _
  let det_eq_lem_344 : (MvPolynomial J k ⧸ polyIdealPrimeDef k u) →+* L' :=
    Ideal.Quotient.lift (polyIdealPrimeDef k u) (aeval u : MvPolynomial J k →ₐ[k] L').toRingHom
      (fun a ha => (RingHom.mem_ker).1 ha)
  let convexMeasureDef_860 : (MvPolynomial J k ⧸ polyIdealPrimeDef k u) →+* L :=
    Ideal.Quotient.lift (polyIdealPrimeDef k u) (aeval w : MvPolynomial J k →ₐ[k] L).toRingHom
      (fun a ha => (RingHom.mem_ker).1 (show a ∈ polyIdealPrimeDef k w from hq ▸ ha))
  have hgu : Function.Injective det_eq_lem_344 := by
    refine (injective_iff_map_eq_zero det_eq_lem_344).2 fun a ha => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((RingHom.mem_ker).2 ha)
  have h_step_hyp_46626 : Function.Injective convexMeasureDef_860 := by
    refine (injective_iff_map_eq_zero convexMeasureDef_860).2 fun a ha => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hq ▸ (RingHom.mem_ker).2 ha)
  let K := FractionRing (MvPolynomial J k ⧸ polyIdealPrimeDef k u)
  let matrixLinearDef_580 : K →+* L' := IsFractionRing.lift hgu
  let IsProdLePred14 : K →+* L := IsFractionRing.lift h_step_hyp_46626
  have hu : ∀ P : MvPolynomial J k,
      matrixLinearDef_580 (algebraMap _ K (Ideal.Quotient.mk (polyIdealPrimeDef k u) P)) = aeval u P := fun P => by
    show IsFractionRing.lift hgu _ = _
    rw [IsFractionRing.lift_algebraMap]; rfl
  have hw : ∀ P : MvPolynomial J k,
      IsProdLePred14 (algebraMap _ K (Ideal.Quotient.mk (polyIdealPrimeDef k u) P)) = aeval w P := fun P => by
    show IsFractionRing.lift h_step_hyp_46626 _ = _
    rw [IsFractionRing.lift_algebraMap]; rfl
  let R := O.comap matrixLinearDef_580
  obtain ⟨O₁, h_step_hyp_29690, hloc⟩ := IsLocalRing.exists_factor_valuationRing (IsProdLePred14.comp (algebraMap R K))
  have key : ∀ x : K, x ∈ R ↔ IsProdLePred14 x ∈ O₁ := by
    intro x
    refine ⟨fun hx => h_step_hyp_29690 ⟨x, hx⟩, fun hx => ?_⟩
    by_contra hxR
    have hx0 : x ≠ 0 := fun h => hxR (h ▸ R.zero_mem)
    have hi : x⁻¹ ∈ R := (R.mem_or_inv_mem x).resolve_left hxR
    have hunit : IsUnit (⟨x⁻¹, hi⟩ : R) := by
      refine hloc.map_nonunit _ (isUnit_iff_exists_inv.2 ⟨⟨IsProdLePred14 x, hx⟩, Subtype.ext ?_⟩)
      show IsProdLePred14 x⁻¹ * IsProdLePred14 x = 1
      rw [map_inv₀, inv_mul_cancel₀ ((map_ne_zero IsProdLePred14).2 hx0)]
    obtain ⟨s, hs⟩ := isUnit_iff_exists_inv.1 hunit
    have hs' : x⁻¹ * (s : K) = 1 := congrArg Subtype.val hs
    have hsx : (s : K) = x := by
      calc (s : K) = x * (x⁻¹ * s) := by rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
        _ = x := by rw [hs', mul_one]
    exact hxR (hsx ▸ s.2)
  refine ⟨O₁, fun P Q => ?_⟩
  rw [← hu P, ← hu Q, ← hw P, ← hw Q, ← map_div₀ matrixLinearDef_580, ← map_div₀ IsProdLePred14, ← key]
  exact ValuationSubring.mem_comap.symm

omit [IsAlgClosed k] hS in
theorem val_iff_of_mvpoly_poly_lem_6 {L L' J : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : polyIdealPrimeDef k u = polyIdealPrimeDef k w) {O : ValuationSubring L'}
    {O₁ : ValuationSubring L}
    (T : ∀ P Q : MvPolynomial J k, (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁))
    (P Q P' Q' : MvPolynomial J k) :
    O.valuation (aeval u P / aeval u Q) = O.valuation (aeval u P' / aeval u Q') ↔
      O₁.valuation (aeval w P / aeval w Q) = O₁.valuation (aeval w P' / aeval w Q') := by
  have IsConvexMeasureExistsPred82 := polynomial_rings_iff_of_mvpoly_poly_lem_12 hq
  have e1 := T (P * Q') (Q * P')
  have e2 := T (P' * Q) (Q' * P)
  simp only [map_mul] at e1 e2
  rw [val_iff_lem_314, val_iff_lem_314]
  simp only [div_div_div_eq]
  rw [e1, e2, div_eq_zero_iff, div_eq_zero_iff, div_eq_zero_iff, div_eq_zero_iff, IsConvexMeasureExistsPred82, IsConvexMeasureExistsPred82, IsConvexMeasureExistsPred82, IsConvexMeasureExistsPred82]

omit [IsAlgClosed k] hS in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_866 {L L' J σ : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : polyIdealPrimeDef k u = polyIdealPrimeDef k w) {O : ValuationSubring L'}
    {O₁ : ValuationSubring L}
    (T : ∀ P Q : MvPolynomial J k, (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁))
    (f : σ → J) (D : Ideal (MvPolynomial σ k)) (hc : IsMvpolyPolyPropPred34 O (u ∘ f) D) : IsMvpolyPolyPropPred34 O₁ (w ∘ f) D := by
  have IsConvexMeasureExistsPred82 := polynomial_rings_iff_of_mvpoly_poly_lem_12 hq
  have hle : ∀ P : MvPolynomial J k, aeval u P ∈ O ↔ aeval w P ∈ O₁ := fun P => by simpa using T P 1
  have hlt : ∀ P : MvPolynomial J k,
      O.valuation (aeval u P) < 1 ↔ O₁.valuation (aeval w P) < 1 := fun P => by
    have h1 : (aeval u P)⁻¹ ∈ O ↔ (aeval w P)⁻¹ ∈ O₁ := by simpa using T 1 P
    rw [val_iff_lem_420, val_iff_lem_420, IsConvexMeasureExistsPred82 P, h1]
  unfold IsMvpolyPolyPropPred34 Over at hc ⊢
  refine ⟨fun a => ?_, fun i => ?_, fun P => ?_⟩
  · simpa using (hle (C a)).1 (by simpa using hc.1 a)
  · simpa using (hle (X (f i))).1 (by simpa using hc.2.1 i)
  · rw [hc.2.2 P, ← aeval_rename, ← aeval_rename]
    exact hlt _

omit [IsAlgClosed k] hS in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_550 {L L' J σ τ : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : polyIdealPrimeDef k u = polyIdealPrimeDef k w) {O : ValuationSubring L'}
    {O₁ : ValuationSubring L}
    (T : ∀ P Q : MvPolynomial J k, (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁))
    (f : σ → J) (g : τ → J)
    (h : IsValExistsPred116 O₁ (adjoin k (Set.range (w ∘ f)) : IntermediateField k L)
      (adjoin k (Set.range (w ∘ g)) : IntermediateField k L)) :
    IsValExistsPred116 O (adjoin k (Set.range (u ∘ f)) : IntermediateField k L')
      (adjoin k (Set.range (u ∘ g)) : IntermediateField k L') := by
  intro a ha
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff k _ a).1 ha
  obtain ⟨b, hb, core_arithmetic_eq_lem_15176⟩ := h (aeval w (rename f P) / aeval w (rename f Q))
    ((IntermediateField.mem_adjoin_range_iff k _ _).2 ⟨P, Q, by simp [aeval_rename]⟩)
  obtain ⟨P', Q', rfl⟩ := (IntermediateField.mem_adjoin_range_iff k _ b).1 hb
  refine ⟨aeval (u ∘ g) P' / aeval (u ∘ g) Q',
    (IntermediateField.mem_adjoin_range_iff k _ _).2 ⟨P', Q', rfl⟩, ?_⟩
  have := (val_iff_of_mvpoly_poly_lem_6 hq T (rename f P) (rename f Q) (rename g P') (rename g Q')).2
    (by simpa [aeval_rename] using core_arithmetic_eq_lem_15176)
  simpa [aeval_rename] using this

theorem PolynomialRingsNs34.polynomial_rings_prop_lem_1618 {Ω' : Type} [Field Ω'] [Algebra k Ω'] {y y' : ℤ → S.ι → Ω} {z z' : ℤ → S.ι → Ω'} (h : S.PolynomialRingsNs34 y y')
    (hz : S.IsIdealEqPred10 z) (hz' : S.IsIdealEqPred10 z') (c : ℤ)
    (hi : ∀ b, polyIdealPrimeDef k (Sum.elim (z b) (z' b)) = polyIdealPrimeDef k (Sum.elim (y (b + c)) (y' (b + c)))) : S.PolynomialRingsNs34 z z' := by
  obtain ⟨C, hC, hE⟩ := h.exact
  refine ⟨hz, hz', ?_, C, hC, ?_⟩
  · obtain ⟨a, ha⟩ := h.meet
    refine ⟨a - c, funext fun i => ?_⟩
    have hmem : (X (Sum.inl i) - X (Sum.inr i) : MvPolynomial (S.ι ⊕ S.ι) k) ∈
        polyIdealPrimeDef k (Sum.elim (z (a - c)) (z' (a - c))) := by
      rw [hi, sub_add_cancel]
      simp [polyIdealPrimeDef, RingHom.mem_ker, ha]
    simpa [polyIdealPrimeDef, RingHom.mem_ker, sub_eq_zero] using hmem
  · intro b O D D' hD hc hc' hf hf'
    obtain ⟨O₁, T⟩ := mvpoly_poly_iff_lem_58 (Sum.elim (z b) (z' b))
      (Sum.elim (y (b + c)) (y' (b + c))) (hi b) O
    have h₁ := polynomial_rings_prop_of_mvpoly_poly_lem_866 (hi b) T Sum.inl D hc
    have h₂ := polynomial_rings_prop_of_mvpoly_poly_lem_866 (hi b) T Sum.inr D' hc'
    obtain ⟨e₁, e₂⟩ := hE (b + c) O₁ D D' hD h₁ h₂ hf hf'
    exact ⟨polynomial_rings_prop_of_mvpoly_poly_lem_550 (hi b) T Sum.inr Sum.inl e₁, polynomial_rings_prop_of_mvpoly_poly_lem_550 (hi b) T Sum.inl Sum.inr e₂⟩

end
end ArtinGaloisNs3042.ArtinGaloisNs1976

namespace ArtinGaloisNs3042.WittSubspaceNs1120
variable {k : Type} [Field k] [IsAlgClosed k] (S : WittSubspaceNs1120 k) {D : Ideal S.R}
theorem mvpoly_poly_prop_lem_146 {σ : Type} {d : ℕ} (F : σ → MvPolynomial σ k)
    (hF : ∀ i, (F i).IsHomogeneous d) {P : MvPolynomial σ k} {m : ℕ} (hP : P.IsHomogeneous m) :
    (MvPolynomial.bind₁ F P).IsHomogeneous (d * m) :=
  hP.eval₂ (algebraMap k (MvPolynomial σ k)) F
    (fun r => by rw [MvPolynomial.algebraMap_eq]; exact MvPolynomial.isHomogeneous_C _ r) hF

theorem mvpoly_poly_eq_lem_2548 {σ : Type} {d : ℕ} (hd : 0 < d) (F : σ → MvPolynomial σ k)
    (hF : ∀ i, (F i).IsHomogeneous d) (P : MvPolynomial σ k) (m : ℕ) :
    MvPolynomial.homogeneousComponent (d * m) (MvPolynomial.bind₁ F P) =
      MvPolynomial.bind₁ F (MvPolynomial.homogeneousComponent m P) := by
  classical
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
  simp only [map_sum]
  have h : ∀ i ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.homogeneousComponent (d * m)
          (MvPolynomial.bind₁ F (MvPolynomial.homogeneousComponent i P)) =
        if m = i then MvPolynomial.bind₁ F (MvPolynomial.homogeneousComponent i P) else 0 := by
    intro i _
    rw [MvPolynomial.homogeneousComponent_of_mem ((MvPolynomial.mem_homogeneousSubmodule _ _).2
      (mvpoly_poly_prop_lem_146 F hF (MvPolynomial.homogeneousComponent_isHomogeneous i P)))]
    by_cases hmi : m = i
    · simp [hmi]
    · have coeff_ne_zero_of_val_lem : d * m ≠ d * i := fun h => hmi (Nat.eq_of_mul_eq_mul_left hd h)
      simp [hmi, coeff_ne_zero_of_val_lem]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    rw [Finset.mem_range, not_lt] at hm
    omega

theorem mvpoly_poly_ideal_le_lem_24 {σ : Type} (A : Ideal (MvPolynomial σ k)) (hA : A.IsPrime) :
    ∃ E : Ideal (MvPolynomial σ k), E.IsPrime ∧ E ≤ A ∧ Hom E ∧
      ∀ (P : MvPolynomial σ k) (m : ℕ), P.IsHomogeneous m → P ∈ A → P ∈ E := by
  classical
  let _ := MvPolynomial.gradedAlgebra (σ := σ) (R := k)
  refine ⟨(A.homogeneousCore (MvPolynomial.homogeneousSubmodule σ k)).toIdeal,
    hA.homogeneousCore, A.toIdeal_homogeneousCore_le _, ?_, ?_⟩
  · intro P hP m
    have h1 := (A.homogeneousCore (MvPolynomial.homogeneousSubmodule σ k)).isHomogeneous m hP
    have h2 : (DirectSum.decompose (MvPolynomial.homogeneousSubmodule σ k) P m :
        MvPolynomial σ k) = MvPolynomial.homogeneousComponent m P :=
      MvPolynomial.decomposition.decompose'_apply P m
    rwa [h2] at h1
  · intro P m hP h_step_hyp_15192
    exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem
      ⟨m, (MvPolynomial.mem_homogeneousSubmodule _ _).2 hP⟩ h_step_hyp_15192

theorem mvpoly_poly_sum_exists_lem_10 (P : S.R) : ∃ (N : ℕ) (a : ℕ → S.R),
    P ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a j) * P ^ j ∈ S.I := by
  obtain ⟨Ω, _, _, y, hy, -⟩ := S.toArtinGaloisNs1976.prod_eq_zero_of_coeff_lem
  have h_mem_hyp_1824 : S.ArtinGaloisNs2186 y := hy.ge
  have hint := S.toArtinGaloisNs1976.polynomial_rings_eq_lem_5718 h_mem_hyp_1824
  have hx : IsIntegral (Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20 y))) (MvPolynomial.aeval y P) := by
    have hle : Algebra.adjoin k (Set.range y) ≤
        (integralClosure (Algebra.adjoin k (Set.range (S.matrix_linear_exists_lem_20 y))) Ω).restrictScalars k :=
      Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hint i)
    have hmem : MvPolynomial.aeval y P ∈ Algebra.adjoin k (Set.range y) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨P, rfl⟩
    exact hle hmem
  obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := hx
  have hc : ∀ j, ∃ a : S.R,
      MvPolynomial.aeval y (MvPolynomial.bind₁ S.F a) = ((p.coeff j : _) : Ω) := by
    intro j
    have hj : ((p.coeff j : _) : Ω) ∈ (MvPolynomial.aeval (R := k) (S.matrix_linear_exists_lem_20 y)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff j).2
    obtain ⟨a, ha⟩ := hj
    exact ⟨a, by rw [MvPolynomial.aeval_bind₁]; exact ha⟩
  choose a ha using hc
  refine ⟨p.natDegree, a, ?_⟩
  rw [← hy]
  show _ ∈ RingHom.ker _
  rw [RingHom.mem_ker]
  simp only [map_add, map_sum, map_mul, map_pow, ha]
  rw [matrix_linear_eq_lem_7668.as_sum] at hp
  simpa [Polynomial.eval₂_finsetSum] using hp

theorem polynomial_rings_le_of_mvpoly_poly_lem_48 {E : Ideal S.R} (hE : E.IsPrime) (hI : S.I ≤ E) (h_le_hyp_2940 : E ≤ D)
    (hc : ∀ P, MvPolynomial.bind₁ S.F P ∈ D → MvPolynomial.bind₁ S.F P ∈ E) : D ≤ E := by
  intro x hx
  by_contra hxE
  obtain ⟨N, a, hN⟩ := mvpoly_poly_sum_exists_lem_10 S x
  have key : ∀ (N : ℕ) (a : ℕ → S.R),
      x ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a j) * x ^ j ∈ E → False := by
    intro N
    induction N with
    | zero =>
      intro a h
      simp only [pow_zero, Finset.range_zero, Finset.sum_empty, add_zero] at h
      exact hE.ne_top ((Ideal.eq_top_iff_one _).2 h)
    | succ N ih =>
      intro a h
      have hsplit : x ^ (N + 1) + ∑ j ∈ Finset.range (N + 1),
          MvPolynomial.bind₁ S.F (a j) * x ^ j =
          x * (x ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ j) +
            MvPolynomial.bind₁ S.F (a 0) := by
        rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
        have e : ∀ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ (j + 1) =
            x * (MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ j) := fun j _ => by ring
        rw [Finset.sum_congr rfl e]
        ring
      rw [hsplit] at h
      have h_mvpoly_poly_hyp_170 : MvPolynomial.bind₁ S.F (a 0) ∈ D := by
        have h1 := D.sub_mem (h_le_hyp_2940 h) (D.mul_mem_right
          (x ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ j) hx)
        simpa using h1
      have h1 := E.sub_mem h (hc _ h_mvpoly_poly_hyp_170)
      simp only [add_sub_cancel_right] at h1
      rcases hE.mem_or_mem h1 with h2 | h2
      · exact hxE h2
      · exact ih (fun j => a (j + 1)) h2
  exact key N a (hI hN)

theorem polynomial_rings_iff_of_prime_lem (h : D.IsPrime) (h' : S.I ≤ D) : Hom (S.push D) ↔ Hom D := by
  have hd : 0 < S.d := by have := S.two_le; omega
  constructor
  · intro hQ
    obtain ⟨E, hE, h_le_hyp_2940, h_step_hyp_5138, h_mem_hyp_2436⟩ := mvpoly_poly_ideal_le_lem_24 D h
    have hsum : ∀ P : S.R, (∀ m, MvPolynomial.homogeneousComponent m P ∈ E) → P ∈ E :=
      fun P hP => by
        rw [← MvPolynomial.sum_homogeneousComponent P]
        exact E.sum_mem fun m _ => hP m
    have hIE : S.I ≤ E := fun P hP => hsum P fun m =>
      h_mem_hyp_2436 _ m (MvPolynomial.homogeneousComponent_isHomogeneous m P) (h' (S.hom P hP m))
    have hc : ∀ P, MvPolynomial.bind₁ S.F P ∈ D → MvPolynomial.bind₁ S.F P ∈ E := by
      intro P hP
      have hPQ : P ∈ S.push D := hP
      rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
      exact E.sum_mem fun m _ => h_mem_hyp_2436 _ (S.d * m)
        (mvpoly_poly_prop_lem_146 S.F S.artin_galois_eq_lem_1890 (MvPolynomial.homogeneousComponent_isHomogeneous m P))
        (hQ P hPQ m)
    have hDE := polynomial_rings_le_of_mvpoly_poly_lem_48 S hE hIE h_le_hyp_2940 hc
    intro P hP m
    exact h_le_hyp_2940 (h_step_hyp_5138 P (hDE hP) m)
  · intro hD P hP m
    show MvPolynomial.bind₁ S.F (MvPolynomial.homogeneousComponent m P) ∈ D
    rw [← mvpoly_poly_eq_lem_2548 hd S.F S.artin_galois_eq_lem_1890]
    exact hD _ hP _
theorem polynomial_rings_lt_of_ideal_prime_lem_4 {κ A : Type} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A]
    [Algebra.FiniteType κ A] (P : Ideal A) [P.IsPrime] (hP : P ≠ ⊥) :
    Algebra.trdeg κ (A ⧸ P) < Algebra.trdeg κ A := by
  classical
  have hft : Algebra.FiniteType κ (A ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ κ P) (Ideal.Quotient.mkₐ_surjective κ P)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ (A ⧸ P)
  have hfin : Algebra.trdeg κ (A ⧸ P) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have hcard : Cardinal.mk s = Algebra.trdeg κ (A ⧸ P) := by
    simpa using hs.lift_cardinalMk_eq_trdeg
  have hsfin : s.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hcard ▸ hfin)
  have : Finite s := hsfin.to_subtype
  have hx : ∀ a : s, ∃ b : A, Ideal.Quotient.mk P b = a := fun a => Ideal.Quotient.mk_surjective _
  choose x hx using hx
  have hcomp : (Ideal.Quotient.mkₐ κ P) ∘ x = ((↑) : s → A ⧸ P) := funext fun a => hx a
  have hind : AlgebraicIndependent κ x :=
    AlgebraicIndependent.of_comp (Ideal.Quotient.mkₐ κ P) (by rw [hcomp]; exact hs.1)
  by_contra hle
  rw [not_lt] at hle
  have hb : IsTranscendenceBasis κ x :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (hle.trans hcard.ge)
  have := hb.isAlgebraic
  obtain ⟨p, hpP, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  have coeff_ne_zero_of_val_lem : P.under (Algebra.adjoin κ (Set.range x)) ≠ ⊥ :=
    Ideal.under_ne_bot_of_algebraic_mem hp0 hpP (Algebra.IsAlgebraic.isAlgebraic p)
  obtain ⟨b, h_le_hyp_8214, polynomial_rings_eq_lem_496⟩ := Submodule.exists_mem_ne_zero_of_ne_bot coeff_ne_zero_of_val_lem
  have h_mvpoly_poly_mem_hyp_4 : (b : A) ∈ (MvPolynomial.aeval (R := κ) x).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact b.2
  obtain ⟨f, hf⟩ := h_mvpoly_poly_mem_hyp_4
  change MvPolynomial.aeval x f = (b : A) at hf
  have artin_galois_eq_lem_782 : MvPolynomial.aeval ((Ideal.Quotient.mkₐ κ P) ∘ x) f = 0 := by
    rw [show ((Ideal.Quotient.mkₐ κ P) ∘ x) = fun i => Ideal.Quotient.mkₐ κ P (x i) from rfl,
      ← MvPolynomial.comp_aeval_apply, hf]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h_le_hyp_8214
  rw [hcomp] at artin_galois_eq_lem_782
  have core_arithmetic_eq_zero_lem_46 : f = 0 := hs.1 (by rw [artin_galois_eq_lem_782, map_zero])
  apply polynomial_rings_eq_lem_496
  apply Subtype.ext
  simp [← hf, core_arithmetic_eq_zero_lem_46]

theorem mvpoly_poly_lt_lem_4 {κ σ : Type} [Field κ] [Finite σ] {P Q : Ideal (MvPolynomial σ κ)}
    [P.IsPrime] [Q.IsPrime] (h : P < Q) :
    Algebra.trdeg κ (MvPolynomial σ κ ⧸ Q) < Algebra.trdeg κ (MvPolynomial σ κ ⧸ P) := by
  classical
  have hft : Algebra.FiniteType κ (MvPolynomial σ κ ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ κ P) (Ideal.Quotient.mkₐ_surjective κ P)
  have hprime : (Q.map (Ideal.Quotient.mkₐ κ P)).IsPrime :=
    Ideal.map_isPrime_of_surjective (Ideal.Quotient.mkₐ_surjective κ P)
      (by show RingHom.ker (Ideal.Quotient.mk P) ≤ Q; rw [Ideal.mk_ker]; exact h.le)
  obtain ⟨q, h_step_hyp_4534, h_ideal_hyp_104⟩ := SetLike.exists_of_lt h
  have hbot : Q.map (Ideal.Quotient.mkₐ κ P) ≠ ⊥ := by
    intro hq
    have : Ideal.Quotient.mkₐ κ P q ∈ Q.map (Ideal.Quotient.mkₐ κ P) := Ideal.mem_map_of_mem _ h_step_hyp_4534
    rw [hq, Ideal.mem_bot, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at this
    exact h_ideal_hyp_104 this
  have := polynomial_rings_lt_of_ideal_prime_lem_4 (κ := κ) (Q.map (Ideal.Quotient.mkₐ κ P)) hbot
  rwa [(DoubleQuot.quotQuotEquivQuotOfLEₐ κ h.le).trdeg_eq] at this


theorem polynomial_rings_eq_lem_1332 (h : S.ArtinGaloisNs28 D) {g : S.R} {m : ℕ} (hg : g.IsHomogeneous m) (hI : g ∉ S.I) (hD : g ∈ D) : Hom D := by
  classical
  let _ := MvPolynomial.gradedAlgebra (σ := S.ι) (R := k)
  obtain ⟨h_step_hyp_15138, hID, h_step_hyp_24056⟩ := h
  have h_exists_hyp_268 : ∀ (r : S.R) (i : ℕ),
      (DirectSum.decompose (MvPolynomial.homogeneousSubmodule S.ι k) r i : S.R) =
        MvPolynomial.homogeneousComponent i r :=
    fun r i => MvPolynomial.decomposition.decompose'_apply r i
  have h_step_hyp_3804 : S.I.IsHomogeneous (MvPolynomial.homogeneousSubmodule S.ι k) := by
    intro i r hr
    rw [h_exists_hyp_268]
    exact S.hom r hr i
  set C := (D.homogeneousCore (MvPolynomial.homogeneousSubmodule S.ι k)).toIdeal with h_step_hyp_33144
  have h_mvpoly_poly_ne_zero_hyp_6 : C.IsPrime := h_step_hyp_15138.homogeneousCore
  have h_le_hyp_2146 : S.I ≤ C := by
    have := Ideal.homogeneousCore_mono (MvPolynomial.homogeneousSubmodule S.ι k) hID
    rw [← h_step_hyp_3804.toIdeal_homogeneousCore_eq_self]
    exact this
  have h_poly_hyp_80 : g ∈ C :=
    Ideal.mem_homogeneousCore_of_homogeneous_of_mem
      ⟨m, (MvPolynomial.mem_homogeneousSubmodule m g).mpr hg⟩ hD
  have hCD : C ≤ D := Ideal.toIdeal_homogeneousCore_le _ D
  have h_step_hyp_50554 : C = D := by
    by_contra coeff_ne_zero_of_val_lem
    have h_lt_hyp_516 : C < D := lt_of_le_of_ne hCD coeff_ne_zero_of_val_lem
    have h_eq_hyp_4868 : S.I < C := lt_of_le_of_ne h_le_hyp_2146 (fun he => hI (he ▸ h_poly_hyp_80))
    have := S.prime
    have h1 := mvpoly_poly_lt_lem_4 h_lt_hyp_516
    have h2 := mvpoly_poly_lt_lem_4 h_eq_hyp_4868
    obtain ⟨K, _, _, _, z, hz⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem (k := k) S.prime
    have h_mem_hyp_1824 : S.ArtinGaloisNs2186 z := hz.ge
    have hgen := (S.toArtinGaloisNs1976.prime_iff_lem_2 h_mem_hyp_1824).mp hz
    rw [ArtinGaloisNs3042.D.card_exists_lem_116, hz] at hgen
    rw [hgen] at h2
    obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.mp (h2.trans Cardinal.natCast_lt_aleph0)
    obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.mp (h1.trans (hb ▸ Cardinal.natCast_lt_aleph0))
    rw [ha, hb] at h1
    rw [hb] at h2
    rw [ha] at h_step_hyp_24056
    have e1 : a < b := by exact_mod_cast h1
    have e2 : b < S.n := by exact_mod_cast h2
    have matrix_linear_eq_lem_9940 : a + 1 = S.n := by exact_mod_cast h_step_hyp_24056
    omega
  intro P hP i
  have := ((Ideal.IsHomogeneous.iff_eq _ D).mpr h_step_hyp_50554) i hP
  rwa [h_exists_hyp_268] at this
open MvPolynomial in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1052 {K ι : Type} [Field K] (a : K) {Q : MvPolynomial ι K} {m : ℕ}
    (hQ : Q.IsHomogeneous m) : bind₁ (fun i => C a * X i) Q = C (a ^ m) * Q := by
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have IsPolyCoeffNatDegLePred6 : s.degree = m := by
    have := hQ (mem_support_iff.mp hs)
    rw [Finsupp.degree_eq_weight_one]
    exact this
  rw [bind₁_monomial, monomial_eq, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rw [← Finsupp.degree_apply, IsPolyCoeffNatDegLePred6, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    mul_comm (Q.coeff s)]

open MvPolynomial in
theorem tot_deg_sum_mem_of_mvpoly_poly_lem {K ι : Type} [Field K] (a : K) (P : MvPolynomial ι K) :
    bind₁ (fun i => C a * X i) P =
      ∑ j ∈ Finset.range (P.totalDegree + 1), C (a ^ j) * homogeneousComponent j P := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    polynomial_rings_eq_of_mvpoly_poly_lem_1052 a (homogeneousComponent_isHomogeneous j P)

open MvPolynomial in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_292 {K ι : Type} [Field K] (a b : K) (P : MvPolynomial ι K) :
    bind₁ (fun i => C a * X i) (bind₁ (fun i => C b * X i) P) =
      bind₁ (fun i => C (a * b) * X i) P := by
  rw [bind₁_bind₁]
  refine congrArg (fun f => bind₁ f P) (funext fun i => ?_)
  simp only [map_mul, bind₁_C_right, bind₁_X_right]
  ring

open MvPolynomial in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1098 {K ι : Type} [Field K] (P : MvPolynomial ι K) :
    bind₁ (fun i => C (1 : K) * X i) P = P := by
  simp only [map_one, one_mul]
  exact congrArg (fun f : MvPolynomial ι K →ₐ[K] MvPolynomial ι K => f P) bind₁_X_left

open MvPolynomial in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1176 {K ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (a : K) (y : ι → Ω)
    (P : MvPolynomial ι K) :
    aeval y (bind₁ (fun i => C a * X i) P) = aeval (fun i => algebraMap K Ω a * y i) P := by
  rw [aeval_bind₁]
  refine congrArg (fun f => aeval f P) (funext fun i => ?_)
  simp

omit [IsAlgClosed k] in
open MvPolynomial in
theorem polynomial_rings_mem_lem_254 (S : WittSubspaceNs1120 k) (a : k) {P : S.R} (hP : P ∈ S.I) :
    bind₁ (fun i => C a * X i) P ∈ S.I := by
  rw [tot_deg_sum_mem_of_mvpoly_poly_lem]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (S.hom P hP j)

omit [IsAlgClosed k] in
open MvPolynomial in
theorem polynomial_rings_eq_lem_580 (S : WittSubspaceNs1120 k) {a : k} (ha : a ≠ 0) :
    S.I.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R) = S.I := by
  ext P
  rw [Ideal.mem_comap]
  refine ⟨fun h => ?_, polynomial_rings_mem_lem_254 S a⟩
  have := polynomial_rings_mem_lem_254 S a⁻¹ h
  rwa [polynomial_rings_eq_of_mvpoly_poly_lem_292, inv_mul_cancel₀ ha, polynomial_rings_eq_of_mvpoly_poly_lem_1098] at this

open MvPolynomial in
theorem mvpoly_poly_eq_lem_1272 {K ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (a : K) (y : ι → Ω) :
    polyIdealPrimeDef K (fun i => algebraMap K Ω a * y i) =
      (polyIdealPrimeDef K y).comap (bind₁ (fun i => C a * X i) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K) := by
  ext P
  simp only [polyIdealPrimeDef, RingHom.mem_ker, Ideal.mem_comap, polynomial_rings_eq_of_mvpoly_poly_lem_1176]

omit [IsAlgClosed k] in
theorem polynomial_rings_eq_lem_2326 (S : WittSubspaceNs1120 k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k) {w : S.ι → Ω}
    (h : S.ArtinGaloisNs2186 w) : S.ArtinGaloisNs2186 (fun i => algebraMap k Ω a * w i) := by
  intro P hP
  show P ∈ polyIdealPrimeDef k (fun i => algebraMap k Ω a * w i)
  rw [mvpoly_poly_eq_lem_1272, Ideal.mem_comap]
  exact h (polynomial_rings_mem_lem_254 S a hP)

omit [IsAlgClosed k] in
open MvPolynomial in
theorem polynomial_rings_eq_lem_426 (S : WittSubspaceNs1120 k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k) (w : S.ι → Ω) :
    S.matrix_linear_exists_lem_20 (fun i => algebraMap k Ω a * w i) = fun i => algebraMap k Ω (a ^ S.d) * S.matrix_linear_exists_lem_20 w i := by
  funext i
  simp only [ArtinGaloisNs1976.matrix_linear_exists_lem_20]
  rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1176, polynomial_rings_eq_of_mvpoly_poly_lem_1052 a (S.artin_galois_eq_lem_1890 i), map_mul, aeval_C]

omit [IsAlgClosed k] in
theorem polynomial_rings_eq_lem_1252 (S : WittSubspaceNs1120 k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k) (l : ℕ) (w : S.ι → Ω) :
    S.matrix_linear_exists_lem_20^[l] (fun i => algebraMap k Ω a * w i) =
      fun i => algebraMap k Ω (a ^ (S.d ^ l)) * S.matrix_linear_exists_lem_20^[l] w i := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, polynomial_rings_eq_lem_426, ← pow_mul,
      pow_succ]

omit [IsAlgClosed k] in
theorem polynomial_rings_subset_lem_48 (S : WittSubspaceNs1120 k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k)
    (O : ValuationSubring Ω) (hO : Over k O) (l : ℕ) (y : S.ι → Ω) :
    (fun w i => algebraMap k Ω a * w i) '' S.sum_ne_zero_of_abs_lem O l y ⊆
      S.sum_ne_zero_of_abs_lem O l (fun i => algebraMap k Ω a * y i) := by
  rintro _ ⟨w, ⟨hw, happ, core_arithmetic_eq_lem_15176⟩, rfl⟩
  refine ⟨polynomial_rings_eq_lem_2326 S a hw, ?_, fun i => ?_⟩
  · rw [polynomial_rings_eq_lem_1252, polynomial_rings_eq_lem_1252, happ]
  · have hva : O.valuation (algebraMap k Ω a) ≤ 1 := (O.valuation_le_one_iff _).mpr (hO a)
    rw [← mul_sub, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hva) (core_arithmetic_eq_lem_15176 i)

omit [IsAlgClosed k] in
open MvPolynomial in
theorem polynomial_rings_prop_of_ideal_lem_14 (S : WittSubspaceNs1120 k) {a : k} (ha : a ≠ 0) {l e : ℕ} {D : Ideal S.R}
    (h : S.Loc l (D.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R)) e) : S.Loc l D e := by
  intro Ω _ _ _ y O hy hc
  have ha' : algebraMap k Ω a ≠ 0 := (map_ne_zero _).mpr ha
  have hy' : S.GeneralPosition (fun i => algebraMap k Ω a * y i) := by
    show polyIdealPrimeDef k _ = S.I
    rw [mvpoly_poly_eq_lem_1272, show polyIdealPrimeDef k y = S.I from hy, polynomial_rings_eq_lem_580 S ha]
  have hc' : IsMvpolyPolyPropPred34 O (fun i => algebraMap k Ω a * y i)
      (D.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R)) :=
    ⟨hc.1, fun i => O.mul_mem _ _ (hc.1 a) (hc.2.1 i), fun P => by
      rw [Ideal.mem_comap, hc.2.2, polynomial_rings_eq_of_mvpoly_poly_lem_1176]⟩
  have h_step_hyp_16948 : (fun i => algebraMap k Ω a⁻¹ * (algebraMap k Ω a * y i)) = y := by
    funext i
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  have h_closed_hyp_32 : S.sum_ne_zero_of_abs_lem O l (fun i => algebraMap k Ω a * y i) =
      (fun w i => algebraMap k Ω a * w i) '' S.sum_ne_zero_of_abs_lem O l y := by
    refine Set.Subset.antisymm (fun w' hw' => ?_) (polynomial_rings_subset_lem_48 S a O hc.1 l y)
    have := polynomial_rings_subset_lem_48 S a⁻¹ O hc.1 l _ ⟨w', hw', rfl⟩
    rw [h_step_hyp_16948] at this
    refine ⟨_, this, ?_⟩
    funext i
    show algebraMap k Ω a * (algebraMap k Ω a⁻¹ * w' i) = w' i
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
  have hinj : Function.Injective (fun (w : S.ι → Ω) i => algebraMap k Ω a * w i) := by
    intro w w' hww
    funext i
    exact mul_left_cancel₀ ha' (congrFun hww i)
  rw [← h Ω _ O hy' hc', h_closed_hyp_32, Set.ncard_image_of_injective _ hinj]

omit [IsAlgClosed k] in
open MvPolynomial in
theorem polynomial_rings_eq_of_ideal_lem_4 (S : WittSubspaceNs1120 k) {a : k} (ha : a ≠ 0) {D : Ideal S.R} (h : S.ArtinGaloisNs28 D) :
    S.ArtinGaloisNs28 (D.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R)) := by
  have := h.1
  set σ : S.R →ₐ[k] S.R := bind₁ (fun i => C a * X i)
  set τ : S.R →ₐ[k] S.R := bind₁ (fun i => C a⁻¹ * X i)
  have hσ : Function.Surjective σ := fun P => ⟨τ P, by
    simp only [σ, τ]; rw [polynomial_rings_eq_of_mvpoly_poly_lem_292, mul_inv_cancel₀ ha, polynomial_rings_eq_of_mvpoly_poly_lem_1098]⟩
  have hτ : Function.Surjective τ := fun P => ⟨σ P, by
    simp only [σ, τ]; rw [polynomial_rings_eq_of_mvpoly_poly_lem_292, inv_mul_cancel₀ ha, polynomial_rings_eq_of_mvpoly_poly_lem_1098]⟩
  have hle : D ≤ (D.comap σ).comap τ := fun P hP => by
    simp only [Ideal.mem_comap, σ, τ]
    rwa [polynomial_rings_eq_of_mvpoly_poly_lem_292, mul_inv_cancel₀ ha, polynomial_rings_eq_of_mvpoly_poly_lem_1098]
  have surj : ∀ {I : Ideal S.R} (J : Ideal S.R) (f : S.R →ₐ[k] S.R) (hf : Function.Surjective f)
      (H : I ≤ J.comap f), Function.Surjective (Ideal.quotientMapₐ J f H) := by
    intro I J f hf H x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, rfl⟩ := hf b
    exact ⟨Ideal.Quotient.mk I c, rfl⟩
  refine ⟨Ideal.comap_isPrime _ _,
    fun P hP => Ideal.mem_comap.mpr (h.2.1 (polynomial_rings_mem_lem_254 S a hP)), ?_⟩
  rw [← h.2.2]
  congr 1
  exact le_antisymm (trdeg_le_of_surjective _ (surj _ τ hτ hle))
    (trdeg_le_of_surjective _ (surj D σ hσ le_rfl))

theorem polynomial_rings_eq_lem_5230 {K β : Type} [Field K] [IsAlgClosed K] (T : Set β) (hT : T.Finite)
    (act : K → β → β) (hmul : ∀ a b x, act a (act b x) = act (a * b) x) (matrix_linear_le_lem_796 : ∀ x, act 1 x = x)
    (x : β) (hx : ∀ a, a ≠ 0 → act a x ∈ T) (a : K) (ha : a ≠ 0) : act a x = x := by
  classical
  set N := hT.toFinset.card
  have convex_measure_exists_lem_240 : ∀ μ : K, μ ≠ 0 → ∀ i j, i < j → j ≤ N → act (μ ^ i) x = act (μ ^ j) x →
      act (μ ^ N.factorial) x = x := by
    intro μ hμ i j hij hj he
    have hp : act (μ ^ (j - i)) x = x := by
      have h1 := congrArg (act (μ⁻¹ ^ i)) he
      rw [hmul, hmul, ← mul_pow, inv_mul_cancel₀ hμ, one_pow, matrix_linear_le_lem_796] at h1
      have e : μ ^ (j - i) = μ⁻¹ ^ i * μ ^ j := by rw [pow_sub₀ _ hμ hij.le, inv_pow, mul_comm]
      rw [e]
      exact h1.symm
    obtain ⟨q, hq⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hij) (le_trans (Nat.sub_le j i) hj)
    rw [hq]
    clear hq
    induction q with
    | zero => simp [matrix_linear_le_lem_796]
    | succ q ih => rw [Nat.mul_succ, pow_add, ← hmul, hp, ih]
  have key : ∀ μ : K, μ ≠ 0 → act (μ ^ N.factorial) x = x := by
    intro μ hμ
    obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (N + 1)) (t := hT.toFinset) (by simp [N]) (f := fun j => act (μ ^ j) x)
      (fun j _ => by simpa using hx _ (pow_ne_zero j hμ))
    rw [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact convex_measure_exists_lem_240 μ hμ i j hlt (by omega) he
    · exact convex_measure_exists_lem_240 μ hμ j i hlt (by omega) he.symm
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq a (Nat.factorial_pos N)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact ha (by rw [← hμ, zero_pow (Nat.factorial_pos N).ne'])
  rw [← hμ]
  exact key μ hμ0
theorem mvpoly_poly_ne_zero_lem_88 (hS : S.ArtinGaloisNs2378) (h : S.ArtinGaloisNs28 D) (hc : S.CoreArithmeticPointsNs D) : Hom D := by
  classical
  have hfix : ∀ a : k, a ≠ 0 →
      D.comap (MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) :
        S.R →ₐ[k] S.R) = D :=
    polynomial_rings_eq_lem_5230 _ (S.abs_eq_lem_828 hS)
      (fun a D' => D'.comap (MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) :
        S.R →ₐ[k] S.R))
      (fun a b D' => by
        ext P
        simp only [Ideal.mem_comap]
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_292, mul_comm])
      (fun D' => by
        ext P
        simp only [Ideal.mem_comap]
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_1098])
      D (fun a ha => ⟨polynomial_rings_eq_of_ideal_lem_4 S ha h, fun hl => hc (polynomial_rings_prop_of_ideal_lem_14 S ha hl)⟩)
  intro P hP m
  have := h.1
  let Q : Polynomial (S.R ⧸ D) := ∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.monomial j (Ideal.Quotient.mk D (MvPolynomial.homogeneousComponent j P))
  let h_step_hyp_63156 : k →+* S.R ⧸ D := (Ideal.Quotient.mk D).comp MvPolynomial.C
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ a : k, a ≠ 0 → Q.IsRoot (h_step_hyp_63156 a) := by
    intro a ha
    have h1 : MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) P ∈ D := by
      have : P ∈ D.comap (MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) :
        S.R →ₐ[k] S.R) := (hfix a ha).symm ▸ hP
      exact Ideal.mem_comap.mp this
    rw [tot_deg_sum_mem_of_mvpoly_poly_lem] at h1
    have h2 := Ideal.Quotient.eq_zero_iff_mem.mpr h1
    rw [Polynomial.IsRoot, Polynomial.eval_finsetSum, ← h2, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_monomial, map_mul, map_pow, h_step_hyp_63156, RingHom.comp_apply]
    ring
  have hinf : Set.Infinite {x | Q.IsRoot x} := by
    have h0 : ({0}ᶜ : Set k).Infinite := (Set.finite_singleton 0).infinite_compl
    refine Set.Infinite.mono ?_ (h0.image h_step_hyp_63156.injective.injOn)
    rintro _ ⟨a, ha, rfl⟩
    exact witt_subspace_prop_of_mvpoly_poly_lem_138 a ha
  have hQ : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q hinf
  by_cases hm : m ≤ P.totalDegree
  · have h3 := congrArg (fun q : Polynomial (S.R ⧸ D) => q.coeff m) hQ
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero,
      Finset.sum_ite_eq', Finset.mem_range] at h3
    split_ifs at h3 with hlt
    · exact Ideal.Quotient.eq_zero_iff_mem.mp h3
    · omega
  · rw [MvPolynomial.homogeneousComponent_eq_zero m P (by omega)]
    exact D.zero_mem
open MvPolynomial in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_258 {ι : Type} {P : MvPolynomial ι k} {m : ℕ} (hP : P.IsHomogeneous m)
    (c : k) : bind₁ (fun i => C c * X i) P = C (c ^ m) * P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum, Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [bind₁_monomial]
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ s.support, s i = m := by
    have := hP (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [Finset.prod_congr rfl (fun i _ => mul_pow (C c) (X i) (s i)), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6, monomial_eq, Finsupp.prod, ← map_pow]
  ring

open MvPolynomial in
theorem tot_deg_sum_mem_of_mvpoly_poly_lem_6 {ι : Type} (P : MvPolynomial ι k) (c : k) :
    bind₁ (fun i => C c * X i) P =
      ∑ j ∈ Finset.range (P.totalDegree + 1), C (c ^ j) * homogeneousComponent j P := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    polynomial_rings_eq_of_mvpoly_poly_lem_258 (homogeneousComponent_isHomogeneous j P) c

open MvPolynomial in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_396 {ι : Type} (J : Ideal (MvPolynomial ι k)) (U : Set k)
    (hU : U.Infinite) (h : ∀ c ∈ U, ∀ P ∈ J, bind₁ (fun i => C c * X i) P ∈ J) : Hom J := by
  intro P hP m
  by_cases hm : m < P.totalDegree + 1
  swap
  · rw [homogeneousComponent_eq_zero _ _ (by omega)]
    exact J.zero_mem
  by_contra hn
  let q := (Ideal.Quotient.mkₐ k J).toLinearMap
  have hq : q (homogeneousComponent m P) ≠ 0 := by
    simpa [q, Ideal.Quotient.eq_zero_iff_mem] using hn
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k (MvPolynomial ι k ⧸ J),
      f (q (homogeneousComponent m P)) ≠ 0 := by
    by_contra H
    push Not at H
    exact hq ((Module.forall_dual_apply_eq_zero_iff k _).mp H)
  let Q : Polynomial k := ∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (f (q (homogeneousComponent j P))) * Polynomial.X ^ j
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine hU.mono fun c hc => ?_
    have h1 := h c hc P hP
    rw [tot_deg_sum_mem_of_mvpoly_poly_lem_6] at h1
    have h2 : f (q (∑ j ∈ Finset.range (P.totalDegree + 1),
        C (c ^ j) * homogeneousComponent j P)) = 0 := by
      have : q (∑ j ∈ Finset.range (P.totalDegree + 1),
          C (c ^ j) * homogeneousComponent j P) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr h1
      rw [this, map_zero]
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot, Q, Polynomial.eval_finset_sum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h2, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul', map_smul, map_smul, smul_eq_mul, mul_comm]
  have hc := congrArg (fun R => Polynomial.coeff R m) hQ
  simp only [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_ite_eq] at hc
  simp only [Finset.mem_range, hm, if_true] at hc
  exact hf hc

open MvPolynomial in
theorem polynomial_rings_mem_lem_554 (c : k) {P : S.R} (hP : P ∈ S.I) :
    bind₁ (fun i => C c * X i) P ∈ S.I := by
  rw [tot_deg_sum_mem_of_mvpoly_poly_lem_6]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (S.hom P hP j)

open MvPolynomial in
theorem polynomial_rings_eq_lem_588 (c : k) :
    (bind₁ (fun i => C c * X i) : S.R →ₐ[k] S.R).comp (bind₁ S.F) =
      (bind₁ S.F).comp (bind₁ (fun i => C (c ^ S.d) * X i)) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, bind₁_X_right, map_mul, algHom_C, algebraMap_eq]
  exact polynomial_rings_eq_of_mvpoly_poly_lem_258 (S.artin_galois_eq_lem_1890 i) c

open MvPolynomial in
theorem polynomial_rings_eq_of_ideal_lem_16 (c : k) (J : Ideal S.R) :
    S.push (J.comap (bind₁ fun i => C c * X i)) =
      (S.push J).comap (bind₁ fun i => C (c ^ S.d) * X i) := by
  ext P
  simp only [ArtinGaloisNs1976.push, Ideal.mem_comap]
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, polynomial_rings_eq_lem_588]

open MvPolynomial in
theorem polynomial_rings_eq_of_ideal_lem_14 (c : k) (J : Ideal S.R) (j : ℕ) :
    S.push^[j] (J.comap (bind₁ fun i => C c * X i)) =
      (S.push^[j] J).comap (bind₁ fun i => C (c ^ S.d ^ j) * X i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, polynomial_rings_eq_of_ideal_lem_16,
      ← pow_mul, ← pow_succ]

theorem prime_le_of_ideal_lem_2 {J : Ideal S.R} (matrix_eq_zero_lem_168 : J.IsPrime) (hI : S.I ≤ J) :
    (S.push J).IsPrime ∧ S.I ≤ S.push J := by
  refine ⟨Ideal.IsPrime.comap _, fun P hP => ?_⟩
  exact hI (S.maps P hP)

theorem prime_le_of_ideal_lem_14 {J : Ideal S.R} (matrix_eq_zero_lem_168 : J.IsPrime) (hI : S.I ≤ J) (j : ℕ) :
    (S.push^[j] J).IsPrime ∧ S.I ≤ S.push^[j] J := by
  induction j with
  | zero => exact ⟨matrix_eq_zero_lem_168, hI⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact @prime_le_of_ideal_lem_2 _ _ _ S _ ih.1 ih.2

theorem polynomial_rings_iff_of_ideal_prime_lem_6 {J : Ideal S.R} (matrix_eq_zero_lem_168 : J.IsPrime) (hI : S.I ≤ J) (j : ℕ) :
    S.ArtinGaloisNs28 (S.push^[j] J) ↔ S.ArtinGaloisNs28 J := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', S.toArtinGaloisNs1976.polynomial_rings_iff_of_ideal_prime_lem (prime_le_of_ideal_lem_14 S matrix_eq_zero_lem_168 hI j).1
      (prime_le_of_ideal_lem_14 S matrix_eq_zero_lem_168 hI j).2, ih]

theorem finrank_lt_lem_122 {Ω : Type} [Field Ω] [Algebra k Ω] {y : S.ι → Ω} (hy : S.ArtinGaloisNs2186 y) :
    0 < (IntermediateField.adjoin k (Set.range fun i => y (.inl i))).relfinrank (S.polynomialRingsDef_528 y) := by
  set A := IntermediateField.adjoin k (Set.range fun i => y (.inl i))
  have hAB : A ≤ S.polynomialRingsDef_528 y := IntermediateField.adjoin.mono _ _ _ (by
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩)
  have hmem : ∀ a, y (.inl a) ∈ A := fun a => IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  let φ : MvPolynomial (Fin S.n) k →+* A :=
    (MvPolynomial.aeval fun a => (⟨y (.inl a), hmem a⟩ : A)).toRingHom
  have hint : ∀ x ∈ Set.range y, IsIntegral A x := by
    rintro _ ⟨i, rfl⟩
    rcases i with a | j
    · exact (isIntegral_algebraMap (x := (⟨y (.inl a), hmem a⟩ : A)))
    · obtain ⟨χ, h_step_hyp_57550, hχ⟩ := S.integral j
      refine ⟨χ.map φ, h_step_hyp_57550.map φ, ?_⟩
      have h0 := hy hχ
      simp only [polyIdealPrimeDef, RingHom.mem_ker] at h0
      rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h0
      have hφ : ((MvPolynomial.aeval y : MvPolynomial S.ι k →ₐ[k] Ω) :
          MvPolynomial S.ι k →+* Ω).comp
          (MvPolynomial.rename Sum.inl).toRingHom = (algebraMap A Ω).comp φ := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp [φ]
        · intro a
          simp [φ]
      rw [hφ] at h0
      rw [Polynomial.eval₂_map]
      simpa using h0
  have hfin : FiniteDimensional A (IntermediateField.adjoin A (Set.range y)) :=
    IntermediateField.finiteDimensional_adjoin hint
  have hle : IntermediateField.extendScalars hAB ≤ IntermediateField.adjoin A (Set.range y) := by
    rw [IntermediateField.extendScalars_le_iff]
    exact IntermediateField.adjoin_le_iff.mpr fun x hx =>
      IntermediateField.subset_adjoin A (Set.range y) hx
  have : FiniteDimensional A (IntermediateField.extendScalars hAB) :=
    Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion_injective hle)
  rw [IntermediateField.relfinrank_eq_finrank_of_le hAB]
  exact Module.finrank_pos

theorem polynomial_rings_ne_zero_lem_40 (hS : S.ArtinGaloisNs2378) : (S.d : k) ≠ 0 := by
  intro h0
  obtain ⟨Ω, _, _, y, hy, -⟩ := S.toArtinGaloisNs1976.prod_eq_zero_of_coeff_lem
  have hpd : ringChar k ∣ S.d := (CharP.cast_eq_zero_iff k (ringChar k) _).mp h0
  have hd := S.two_le
  have hp0 : ringChar k ≠ 0 := fun hp => by
    rw [hp, zero_dvd_iff] at hpd
    omega
  have hpr : (ringChar k).Prime := (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right hp0
  have ht := hS (ringChar k) hpr (ringChar.Nat.cast_ringChar) Ω y hy
  have hpos := finrank_lt_lem_122 S (le_of_eq hy.symm)
  have hn := S.pos
  have h1 : ringChar k ≤ S.d ^ S.n :=
    le_trans (Nat.le_of_dvd (by omega) hpd) (Nat.le_self_pow (by omega) _)
  nlinarith

theorem ncard_le_lem_86 (N : ℕ) (hN : (N : k) ≠ 0) (U : Set k) (hU : U.Finite)
    (h : ∀ c : k, c ^ N = 1 → c ∈ U) : N ≤ U.ncard := by
  have hsep : (Polynomial.X ^ N - Polynomial.C (1 : k)).Separable :=
    Polynomial.separable_X_pow_sub_C 1 hN one_ne_zero
  have hcard := Polynomial.card_rootSet_eq_natDegree (K := k) hsep (IsAlgClosed.splits _)
  rw [Polynomial.natDegree_X_pow_sub_C] at hcard
  have hsub : (Polynomial.X ^ N - Polynomial.C (1 : k)).rootSet k ⊆ U := by
    intro c hc
    rw [Polynomial.mem_rootSet] at hc
    apply h
    simpa [sub_eq_zero] using hc.2
  have := Set.ncard_le_ncard hsub hU
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hcard] at this
  exact this

theorem polynomial_rings_eq_lem_5300 (hS : S.ArtinGaloisNs2378) (h : S.ArtinGaloisNs28 D) (hc : S.MatrixLinearNs2246 D) : Hom D := by
  obtain ⟨π, hπ, hu⟩ := (S.toArtinGaloisNs1976.polynomial_rings_iff_of_ideal_lem h).mp hc
  have hfix : S.push^[π] D = D := (hu D h).mpr rfl
  have huniq : ∀ m, ∀ X, S.ArtinGaloisNs28 X → S.push^[π * m] X = D → X = D := by
    intro m
    induction m with
    | zero => intro X _ hX; simpa using hX
    | succ m ih =>
      intro X hX hXD
      have hY : S.ArtinGaloisNs28 (S.push^[π * m] X) :=
        (polynomial_rings_iff_of_ideal_prime_lem_6 S hX.1 hX.2.1 _).mpr hX
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply] at hXD
      exact ih X hX ((hu _ hY).mp hXD)
  have hdk := polynomial_rings_ne_zero_lem_40 S hS
  let U : Set k := {c | ∃ m, c ^ S.d ^ (π * m) = 1}
  apply polynomial_rings_prop_of_mvpoly_poly_lem_396 D U
  · intro hfin
    have hd := S.two_le
    have hle := ncard_le_lem_86 (S.d ^ (π * (U.ncard + 1))) (by exact_mod_cast pow_ne_zero _ hdk) U
      hfin (fun c hc => ⟨_, hc⟩)
    have h2 : U.ncard + 1 ≤ S.d ^ (π * (U.ncard + 1)) :=
      le_trans (Nat.lt_two_pow_self).le
        (le_trans (Nat.pow_le_pow_left hd _)
          (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left _ hπ)))
    omega
  · rintro c ⟨m, hm⟩ P hP
    have hX : (D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i)) = D := by
      have hpr :
          (D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i)).IsPrime :=
        Ideal.IsPrime.comap _ (hK := h.1)
      have hI : S.I ≤ D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i) :=
        fun Q hQ => h.2.1 (polynomial_rings_mem_lem_554 S c hQ)
      have h_step_hyp_31246 : S.push^[π * m]
          (D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i)) = D := by
        rw [polynomial_rings_eq_of_ideal_lem_14, hm, Function.iterate_mul, Function.iterate_fixed hfix]
        ext Q
        simp
      refine huniq m _ ?_ h_step_hyp_31246
      exact (polynomial_rings_iff_of_ideal_prime_lem_6 S hpr hI _).mp (h_step_hyp_31246 ▸ h)
    rw [← hX] at hP
    exact hP
theorem mvpoly_poly_eq_lem_2166 {ι K : Type} [Field K] [Algebra k K] {P : MvPolynomial ι k} {m : ℕ}
    (hP : P.IsHomogeneous m) (c : K) (y : ι → K) :
    MvPolynomial.aeval (c • y) P = c ^ m * MvPolynomial.aeval y P := by
  classical
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hP.degree_eq_sum_deg_support hd, ← Finset.prod_pow_eq_pow_sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  ring

theorem polynomial_rings_prop_lem_1234 {K : Type} [Field K] [Algebra k K] {y : S.ι → K} (h : S.ArtinGaloisNs2186 y) (c : K) :
    S.ArtinGaloisNs2186 (c • y) := by
  classical
  intro P hP
  rw [ArtinGaloisNs3042.polyIdealPrimeDef, RingHom.mem_ker, ← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mvpoly_poly_eq_lem_2166 (MvPolynomial.homogeneousComponent_isHomogeneous i P)]
  have h2 := h (S.hom P hP i)
  rw [ArtinGaloisNs3042.polyIdealPrimeDef, RingHom.mem_ker] at h2
  rw [h2, mul_zero]

theorem val_le_lem_84 {ι Ω : Type} [Fintype ι] [Field Ω] (O : ValuationSubring Ω) (y : ι → Ω)
    (i : ι) : O.valuation (y i) ≤ ArtinGaloisNs3042.valDef_34 O y :=
  Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ i)

theorem mvpoly_poly_val_le_lem_2 {ι Ω : Type} [Fintype ι] [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hO : ArtinGaloisNs3042.Over k O) {P : MvPolynomial ι k} {m : ℕ} (hP : P.IsHomogeneous m) (y : ι → Ω) :
    O.valuation (MvPolynomial.aeval y P) ≤ ArtinGaloisNs3042.valDef_34 O y ^ m := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_le _ fun d hd => ?_
  rw [map_mul, map_prod, hP.degree_eq_sum_deg_support hd, ← Finset.prod_pow_eq_pow_sum]
  have h1 : O.valuation (algebraMap k Ω (P.coeff d)) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr (hO _)
  have h2 : ∏ i ∈ d.support, O.valuation (y i ^ d i) ≤ ∏ i ∈ d.support, ArtinGaloisNs3042.valDef_34 O y ^ d i :=
    Finset.prod_le_prod fun i _ => by
      rw [map_pow]; exact pow_le_pow_left' (val_le_lem_84 O y i) _
  calc _ ≤ 1 * ∏ i ∈ d.support, ArtinGaloisNs3042.valDef_34 O y ^ d i := mul_le_mul' h1 h2
    _ = _ := one_mul _

theorem polynomial_rings_eq_zero_lem_384 {K : Type} [Field K] [Algebra k K] {w : S.ι → K} (h : S.ArtinGaloisNs2186 w)
    (h0 : ∀ i, w (.inl i) = 0) : w = 0 := by
  classical
  funext i
  rcases i with i | j
  · exact h0 i
  show w (.inr j) = 0
  by_contra hj
  obtain ⟨χ, hχ, h_mem_hyp_1272⟩ := S.integral j
  have matrix_linear_eq_lem_7668 : (χ.map ((algebraMap k K).comp MvPolynomial.constantCoeff)).Monic := hχ.map _
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ c : K,
      (χ.map ((algebraMap k K).comp MvPolynomial.constantCoeff)).IsRoot (c * w (.inr j)) := by
    intro c
    have hc := polynomial_rings_prop_lem_1234 S h c h_mem_hyp_1272
    rw [ArtinGaloisNs3042.polyIdealPrimeDef, RingHom.mem_ker] at hc
    have hcomp : ((MvPolynomial.aeval (c • w)).toRingHom.comp
        (MvPolynomial.rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom) =
        (algebraMap k K).comp MvPolynomial.constantCoeff := by
      refine RingHom.ext fun P => ?_
      have hz : (c • w) ∘ Sum.inl = (0 : Fin S.n → K) := funext fun i => by simp [h0]
      simp [MvPolynomial.aeval_rename, hz]
    have key := Polynomial.hom_eval₂ χ
      (MvPolynomial.rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
      (MvPolynomial.aeval (c • w)).toRingHom (MvPolynomial.X (Sum.inr j))
    rw [hcomp] at key
    have e1 : (MvPolynomial.aeval (c • w)).toRingHom (χ.eval₂
        (MvPolynomial.rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
        (MvPolynomial.X (Sum.inr j))) = 0 := hc
    have e2 : (MvPolynomial.aeval (R := k) (c • w)).toRingHom (MvPolynomial.X (Sum.inr j)) =
        c * w (.inr j) := by simp
    rw [e1, e2] at key
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    exact key.symm
  haveI : Infinite K := Infinite.of_injective (algebraMap k K) (algebraMap k K).injective
  have hinj : Function.Injective fun c : K => c * w (.inr j) :=
    fun a b hab => mul_right_cancel₀ hj hab
  exact (Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨c, rfl⟩; exact witt_subspace_prop_of_mvpoly_poly_lem_138 c)
    (Polynomial.finite_setOfPred_isRoot matrix_linear_eq_lem_7668.ne_zero)

theorem polynomial_rings_exists_lem_672 {K : Type} [Field K] [Algebra k K] {w : S.ι → K} (h : S.ArtinGaloisNs2186 w) (hw : w ≠ 0) :
    ∃ i, S.matrix_linear_exists_lem_20 w (.inl i) ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, w (.inl i) ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hw (polynomial_rings_eq_zero_lem_384 S h hc)
  by_contra hc
  push_neg at hc
  let O' : ValuationSubring (RatFunc K) := (RatFunc.inftyValuation K).valuationSubring
  have hC : ∀ a : K, a ≠ 0 → RatFunc.inftyValuation K (algebraMap K (RatFunc K) a) = 1 :=
    fun a ha => by rw [RatFunc.algebraMap_eq_C]; exact RatFunc.inftyValuation.C K ha
  have h_eq_hyp_4800 : ArtinGaloisNs3042.Over k O' := fun c => by
    rw [Valuation.mem_valuationSubring_iff, IsScalarTower.algebraMap_apply k K (RatFunc K)]
    by_cases hc0 : c = 0
    · simp [hc0]
    · exact (hC _ ((map_ne_zero (algebraMap k K)).mpr hc0)).le
  let w' : S.ι → RatFunc K := (RatFunc.X : RatFunc K) • fun i => algebraMap K (RatFunc K) (w i)
  have hw' : S.ArtinGaloisNs2186 w' := by
    refine polynomial_rings_prop_lem_1234 S ?_ _
    intro P hP
    have := h hP
    rw [ArtinGaloisNs3042.polyIdealPrimeDef, RingHom.mem_ker] at this ⊢
    rw [show (fun i => algebraMap K (RatFunc K) (w i)) = algebraMap K (RatFunc K) ∘ w from rfl,
      MvPolynomial.aeval_algebraMap_apply, this, map_zero]
  have h_step_hyp_59630 := S.pole (RatFunc K) w' O' h_eq_hyp_4800 hw'
  have hl : ArtinGaloisNs3042.valDef_34 O' (fun i => MvPolynomial.aeval w' (S.F (.inl i))) ≤ 1 := by
    refine Finset.sup_le fun i _ => ?_
    show O'.valuation (MvPolynomial.aeval ((RatFunc.X : RatFunc K) •
      fun i => algebraMap K (RatFunc K) (w i)) (S.F (.inl i))) ≤ 1
    rw [mvpoly_poly_eq_lem_2166 (S.artin_galois_eq_lem_1890 _),
      show (fun i => algebraMap K (RatFunc K) (w i)) = algebraMap K (RatFunc K) ∘ w from rfl,
      MvPolynomial.aeval_algebraMap_apply]
    have : MvPolynomial.aeval w (S.F (.inl i)) = 0 := hc i
    rw [this, map_zero, mul_zero, map_zero]
    exact zero_le'
  have hr : 1 < O'.valuation (w' (.inl i₀)) := by
    rw [← not_le, O'.valuation_le_one_iff, Valuation.mem_valuationSubring_iff]
    simp only [w', Pi.smul_apply, smul_eq_mul, map_mul, RatFunc.inftyValuation.X, hC _ hi₀, mul_one]
    simp
  have hr' : 1 < ArtinGaloisNs3042.valDef_34 O' fun i => w' (.inl i) :=
    hr.trans_le (val_le_lem_84 O' (fun i => w' (.inl i)) i₀)
  rw [max_eq_left hl, max_eq_right hr'.le] at h_step_hyp_59630
  exact (one_lt_pow' hr' (by have := S.two_le; omega)).ne h_step_hyp_59630

theorem mvpoly_poly_val_iff_lem_8 {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hO : ArtinGaloisNs3042.Over k O) (z : ι → Ω) (hz : ∀ i, z i ∈ O) :
    ∃ (κ : Type) (_ : Field κ) (_ : Algebra k κ) (w : ι → κ), ∀ P : MvPolynomial ι k,
      MvPolynomial.aeval w P = 0 ↔ O.valuation (MvPolynomial.aeval z P) < 1 := by
  let φ : k →+* O := (algebraMap k Ω).codRestrict O hO
  let r : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  letI : Algebra k (IsLocalRing.ResidueField O) := (r.comp φ).toAlgebra
  let z' : ι → O := fun i => ⟨z i, hz i⟩
  refine ⟨IsLocalRing.ResidueField O, inferInstance, this, fun i => r (z' i), fun P => ?_⟩
  have e1 : MvPolynomial.aeval (fun i => r (z' i)) P = r (MvPolynomial.eval₂ φ z' P) := by
    rw [MvPolynomial.eval₂_comp_left]; rfl
  have e2 : ((MvPolynomial.eval₂ φ z' P : O) : Ω) = MvPolynomial.aeval z P := by
    rw [MvPolynomial.aeval_def]
    exact MvPolynomial.eval₂_comp_left O.subtype φ z' P
  rw [e1, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff, e2]

theorem polynomial_rings_iff_lem_470 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (ha : a ≠ 0) :
    (a⁻¹ * b ≤ 1 ↔ b ≤ a) ∧ (1 ≤ a⁻¹ * b ↔ a ≤ b) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · calc b = a * (a⁻¹ * b) := by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      _ ≤ a * 1 := mul_le_mul' le_rfl h
      _ = a := mul_one a
  · calc a⁻¹ * b ≤ a⁻¹ * a := mul_le_mul' le_rfl h
      _ = 1 := inv_mul_cancel₀ ha
  · calc a = a * 1 := (mul_one a).symm
      _ ≤ a * (a⁻¹ * b) := mul_le_mul' le_rfl h
      _ = b := by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  · calc 1 = a⁻¹ * a := (inv_mul_cancel₀ ha).symm
      _ ≤ a⁻¹ * b := mul_le_mul' le_rfl h

theorem polynomial_rings_eq_lem_2744 {Ω : Type} [Field Ω] [Algebra k Ω] {y : S.ι → Ω} (h : S.ArtinGaloisNs2186 y) (O : ValuationSubring Ω) (hO : Over k O) :
    valDef_34 O (S.matrix_linear_exists_lem_20 y) = valDef_34 O y ^ S.d ∧ valDef_34 O (fun i => y (.inl i)) = valDef_34 O y := by
  classical
  haveI : Nonempty S.ι := ⟨.inl ⟨0, S.pos⟩⟩
  have hsup : ∀ z : S.ι → Ω, ∃ i, O.valuation (z i) = ArtinGaloisNs3042.valDef_34 O z := fun z => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => O.valuation (z i))
    exact ⟨i, hi.symm⟩
  obtain ⟨i, hi⟩ := hsup y
  have hnorm : y i ≠ 0 → ∃ (κ : Type) (_ : Field κ) (_ : Algebra k κ) (w : S.ι → κ), S.ArtinGaloisNs2186 w ∧
      (∀ j, w j = 0 ↔ O.valuation (y j) < O.valuation (y i)) ∧ ∀ j,
        (S.matrix_linear_exists_lem_20 w j = 0 ↔ O.valuation (S.matrix_linear_exists_lem_20 y j) < O.valuation (y i) ^ S.d) := by
    intro hyi
    have core_arithmetic_eq_lem_15176 : O.valuation (y i) ≠ 0 := by simpa using hyi
    have zmodDef_48 : ∀ j, O.valuation (((y i)⁻¹ • y) j) = (O.valuation (y i))⁻¹ * O.valuation (y j) :=
      fun j => by simp
    have hz : ∀ j, ((y i)⁻¹ • y) j ∈ O := fun j => by
      rw [← O.valuation_le_one_iff, zmodDef_48, (polynomial_rings_iff_lem_470 core_arithmetic_eq_lem_15176).1]
      exact hi ▸ val_le_lem_84 O y j
    obtain ⟨κ, _, _, w, hw⟩ := mvpoly_poly_val_iff_lem_8 O hO _ hz
    have h_mem_hyp_1824 : S.ArtinGaloisNs2186 w := fun P hP => by
      have h1 := polynomial_rings_prop_lem_1234 S h (y i)⁻¹ hP
      rw [ArtinGaloisNs3042.polyIdealPrimeDef, RingHom.mem_ker] at h1 ⊢
      rw [hw, h1, map_zero]
      exact zero_lt_one
    refine ⟨κ, inferInstance, inferInstance, w, h_mem_hyp_1824, fun j => ?_, fun j => ?_⟩
    · have := hw (MvPolynomial.X j)
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, zmodDef_48] at this
      rw [this, ← not_le, ← not_le, (polynomial_rings_iff_lem_470 core_arithmetic_eq_lem_15176).2]
    · have := hw (S.F j)
      have hs : MvPolynomial.aeval ((y i)⁻¹ • y) (S.F j) = (y i)⁻¹ ^ S.d * S.matrix_linear_exists_lem_20 y j :=
        mvpoly_poly_eq_lem_2166 (S.artin_galois_eq_lem_1890 j) _ _
      have hv' : O.valuation (y i) ^ S.d ≠ 0 := pow_ne_zero _ core_arithmetic_eq_lem_15176
      rw [hs, map_mul, map_pow, map_inv₀, inv_pow] at this
      exact this.trans (by rw [← not_le, ← not_le, (polynomial_rings_iff_lem_470 hv').2])
  have h2 : ArtinGaloisNs3042.valDef_34 O (fun i => y (.inl i)) = ArtinGaloisNs3042.valDef_34 O y := by
    refine le_antisymm (Finset.sup_le fun j _ => val_le_lem_84 O y (.inl j)) ?_
    rw [← hi]
    by_contra hlt
    push_neg at hlt
    have hyi : y i ≠ 0 := fun h0 => by simp [h0] at hlt
    obtain ⟨κ, _, _, w, h_mem_hyp_1824, hw, -⟩ := hnorm hyi
    have h0 : w = 0 := polynomial_rings_eq_zero_lem_384 S h_mem_hyp_1824 fun j =>
      (hw _).mpr ((val_le_lem_84 O (fun i => y (.inl i)) j).trans_lt hlt)
    exact lt_irrefl _ ((hw i).mp (by rw [h0]; rfl))
  refine ⟨le_antisymm (Finset.sup_le fun j _ => mvpoly_poly_val_le_lem_2 O hO (S.artin_galois_eq_lem_1890 j) y) ?_, h2⟩
  rw [← hi]
  by_cases hyi : y i = 0
  · rw [hyi, map_zero, zero_pow (by have := S.two_le; omega)]
    exact zero_le'
  obtain ⟨κ, _, _, w, h_mem_hyp_1824, hw, hF⟩ := hnorm hyi
  have hw0 : w ≠ 0 := fun h0 => lt_irrefl _ ((hw i).mp (by rw [h0]; rfl))
  obtain ⟨j, hj⟩ := polynomial_rings_exists_lem_672 S h_mem_hyp_1824 hw0
  exact (not_lt.mp fun hlt => hj ((hF _).mpr hlt)).trans (val_le_lem_84 O _ _)
end ArtinGaloisNs3042.WittSubspaceNs1120
