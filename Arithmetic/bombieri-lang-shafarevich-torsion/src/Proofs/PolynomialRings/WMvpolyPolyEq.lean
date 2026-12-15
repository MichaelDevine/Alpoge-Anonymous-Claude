import Proofs.ArtinGalois.WCoreArithmeticNs632
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.W
open MvPolynomial IntermediateField PolynomialRingsNs ArtinGaloisNs2890.PolynomialRingsNs1370
open ArtinGaloisNs3042 (linear_recurrence_le_lem mvpoly_poly_eq_lem_4 polyIdealPrimeDef)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]
variable {x : Fin 3 → Ω} {f : ArtinGaloisNs82 κ 2} {q : MatrixLinearNs2040 Ω 2} {u : Ω} {φ : Ω →ₐ[κ] Ω}

theorem mvpoly_poly_eq_lem_1232 {M : Type} [Field M] (j : M →+* Ω) (n : ℕ) (P : MatrixLinearNs2040 M 2) :
    homogeneousComponent n (MvPolynomial.map j P) = MvPolynomial.map j (homogeneousComponent n P) :=
  MvPolynomial.ext _ _ fun α => by simp [coeff_homogeneousComponent, coeff_map, apply_ite j]
theorem mvpoly_poly_eq_zero_lem_208 {s : Set Ω} {t : Ω} (ht : t ∉ core_arithmetic_eq_lem_154 κ s) {y : Fin 3 → Ω} (hy : ∀ i, y i ∈ s) (P : MatrixLinearNs2040 (adjoin κ s) 2)
    (h : aeval (t • y) P = 0) (n : ℕ) : eval y (homogeneousComponent n (MvPolynomial.map (algebraMap _ Ω) P)) = 0 := by
  rw [mvpoly_poly_eq_lem_1232]
  exact (map_eval (algebraMap (adjoin κ s) Ω) (fun i => ⟨y i, subset_adjoin _ _ (hy i)⟩) _).symm.trans
    ((congrArg _ (core_arithmetic_eq_lem_304 (mt matrix_linear_iff_lem_780.2 ht) (fun i => ⟨y i, subset_adjoin _ _ (hy i)⟩) P h n)).trans (map_zero _))
theorem PolynomialRingsNs1390.propIndicator (h : PolynomialRingsNs1390 κ x) {t : Ω} (ht : t ∉ core_arithmetic_eq_lem_154 κ (Set.range x)) : AlgebraicIndependent κ (t • x) :=
  algebraicIndependent_iff.2 fun P e => P.sum_homogeneousComponent.symm.trans (Finset.sum_eq_zero fun n _ => by_contra fun c =>
    h _ (PolynomialRingsNs232.tot_deg_eq_lem_24 (homogeneousComponent_isHomogeneous n P) c).1 (by
      have := mvpoly_poly_eq_zero_lem_208 ht (fun i => ⟨i, rfl⟩) (MvPolynomial.map (algebraMap κ _) P) ((aeval_map_algebraMap _ _ _).trans e) n
      rwa [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq, mvpoly_poly_eq_lem_1232, eval_map] at this))
variable [IsAlgClosed κ] [CharZero κ] [IsAlgClosed Ω]
theorem polynomial_rings_exists_lem_322 (h : AbelianHeightsNs16 f x φ u) : ∃ q, CoreArithmeticNs632 f x φ q u := by
  have logSuppCoeffDef := PolynomialRingsNs1390.polynomial_rings_ne_zero_lem_320 h.lift.ind
  obtain ⟨A, a1, a2⟩ : ∃ A : MatrixLinearNs2040 κ⟮u⟯ 2, PolynomialRingsNs232 A ∧ aeval x A = 0 := by
    by_contra! c
    have n := logSuppCoeffDef.matrix_linear_ne_zero_of_matrix_lem_2 0
    have up : ∀ a b : Ω, a ∈ core_arithmetic_eq_lem_154 κ {b, u} → a ∈ core_arithmetic_eq_lem_154 κ⟮u⟯ {b} := fun a b e => by
      rw [matrix_linear_iff_lem_780, Set.pair_comm, ← adjoin_simple_adjoin_simple] at e
      exact matrix_linear_iff_lem_780.2 e
    have m := abs_le_lem_2022 (matrix_linear_subset_lem_42 n) (matrix_linear_iff_lem_780.2 h.alg)
    by_cases k : x 1 / x 0 ∈ core_arithmetic_eq_lem_154 κ {u}
    · exact PolynomialRingsNs1390.polynomial_rings_subset_lem_6 c (x 2 / x 0) ((matrix_linear_subset_lem_42 n).trans (abs_le_lem_2022 (Set.pair_subset
        (up _ _ (abs_le_lem_2022 (Set.singleton_subset_iff.2 (polynomial_rings_iff_lem_288 _ (.inr rfl))) k)) (polynomial_rings_iff_lem_288 _ rfl))))
    · exact PolynomialRingsNs1390.polynomial_rings_subset_lem_6 c (x 1 / x 0) ((matrix_linear_subset_lem_42 n).trans (abs_le_lem_2022 (Set.pair_subset (polynomial_rings_iff_lem_288 _ rfl) (up _ _ (IsCoreArithmeticEqPred2 (mt polynomial_rings_iff_lem_366.1 h.matrixLinearDef_916) k
        (Set.insert_subset (polynomial_rings_iff_lem_288 _ (.inr rfl)) (Set.pair_subset (polynomial_rings_iff_lem_288 _ (.inl rfl)) m)))))))
  have coreArithmeticDef_1330 := (abelian_heights_eq_lem_336 (algebraMap _ Ω) a1).1
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := prime_exists_of_mvpoly_poly_lem x _ coreArithmeticDef_1330.1 ((aeval_map_algebraMap Ω x A).trans a2)
  have matrixMatrixDef_222 := coreArithmeticDef_1330.polynomial_rings_eq_lem_88 core_arithmetic_exists_lem_182
  have one : coeff_eq_lem_6 q ⊆ core_arithmetic_eq_lem_154 κ {u} := (computable_abs_exists_lem coreArithmeticDef_1330.1 fun σ _ k => (_root_.map_dvd (witt_subspace_eq_lem_6 σ) core_arithmetic_exists_lem_182).trans (dvd_of_eq (by
    rw [MvPolynomial.map_map]
    exact congrArg (MvPolynomial.map · A) (RingHom.ext fun a => k _ (matrix_linear_subset_lem_32 a.2))))).trans (abs_le_lem_2022 subset_rfl)
  have sum_le_lem_864 := (abelian_heights_eq_lem_336 (φ : Ω →+* Ω) matrixMatrixDef_222).1
  have ap : φ ∘ x = f.matrix_linear_exists_lem_20 x := funext h.lift.app
  exact ⟨q, h.lift.ind, ap, bij_eq_lem_26 h.lift, witt_subspace_eq_lem_336, matrixMatrixDef_222, matrix_linear_ne_zero_lem_334, one, fun c _ => matrix_linear_iff_lem_780.2 (h.lift.alg c),
    prime_exists_lem_40 witt_subspace_eq_lem_336 matrixMatrixDef_222 ((complexAnalyticDef_134 Ω f).tot_deg_ne_zero_lem_4 sum_le_lem_864).1 (polynomial_rings_eq_lem_2306 matrixMatrixDef_222.1 one) ((polynomial_rings_eq_lem_2306 sum_le_lem_864.1 (by
      rintro _ ⟨α, β, rfl⟩
      exact coeff_mem_lem_224 φ q α β ▸ abs_le_lem_2022 (Set.singleton_subset_iff.2 (matrix_linear_iff_lem_780.2 h.keep)) (polynomial_rings_mem_lem_292 φ (one ⟨α, β, rfl⟩)))).up f) matrix_linear_ne_zero_lem_334
      ((polynomial_rings_eq_of_mvpoly_poly_lem_64 f x _).trans (by rw [← ap, polynomial_rings_eq_lem_376, show eval x q = 0 from matrix_linear_ne_zero_lem_334, map_zero])) fun k => logSuppCoeffDef.polynomial_rings_subset_lem_6 u (k.trans (abs_le_lem_2022 subset_rfl))⟩

omit [IsAlgClosed κ] in
theorem polynomial_rings_iff_lem_520 (w : CoreArithmeticNs632 f x φ q u) (hu : u ∈ core_arithmetic_eq_lem_154 κ (linear_recurrence_le_lem x)) (core_arithmetic_eq_lem_19620 : Transcendental κ u) (y : Fin 3 → κ) :
    Base x u y ↔ eval (algebraMap κ Ω ∘ y) q = 0 := by
  have logSuppCoeffDef := PolynomialRingsNs1390.polynomial_rings_ne_zero_lem_320 w.ind
  refine ⟨fun h => by_contra fun n => ?_, fun h P e => ?_⟩
  · obtain ⟨O, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := ArtinGaloisNs3042.D.matrix_linear_eq_lem_3254 (k := κ) (fun o : Option (Fin 3) => o.elim u x)
      (P := polyIdealPrimeDef κ fun o : Option (Fin 3) => o.elim u fun i => algebraMap κ Ω (y i)) (RingHom.ker_isPrime _) h
    have ev : ∀ (z : Option (Fin 3) → Ω) (p : Polynomial κ), aeval z (Polynomial.aeval (X none) p) = Polynomial.aeval (z none) p :=
      fun z p => by rw [← Polynomial.aeval_algHom_apply, aeval_X]
    have m1 : ∀ a ∈ κ⟮u⟯, a ∈ O := fun a ha => by
      obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff κ a).1 ha
      have i : Polynomial.aeval u r ∈ O := by
        rw [Polynomial.aeval_eq_sum_range]
        exact sum_mem fun i _ => Algebra.smul_def (r.coeff i) (u ^ i) ▸ mul_mem (matrix_linear_le_lem_2040 _) (pow_mem (polynomial_rings_le_lem_1078 none) i)
      by_cases z : Polynomial.aeval u s = 0
      · rw [z, div_zero]; exact zero_mem _
      have := not_lt.1 (mt (core_arithmetic_le_lem_1400 (Polynomial.aeval (X none) s)).2 fun c => z ((ev _ s).symm.trans c))
      rw [ev] at this
      exact div_eq_mul_inv (Polynomial.aeval u r) _ ▸ mul_mem i ((O.valuation_le_one_iff _).1 (by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ this))
    have log_sum_prod_exists_lem : ∀ a, IsAlgebraic κ⟮u⟯ a → a ∈ O := fun a ha =>
      (ArtinGaloisNs3042.D.artin_galois_mem_lem_652 κ⟮u⟯.toSubalgebra a).1 ha.isIntegral O m1
    obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 w.form.1
    have e : ∀ z, eval z q / q.coeff β = ∑ α ∈ q.support, q.coeff α / q.coeff β * ∏ i, z i ^ α i := fun z => by
      rw [eval_eq', Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => mul_div_right_comm _ _ _
    have a1 : IsAlgebraic κ⟮u⟯ (eval (algebraMap κ Ω ∘ y) q / q.coeff β) := by
      rw [e]
      exact (algebraicClosure κ⟮u⟯ Ω).sum_mem (fun α _ => mul_mem (matrix_linear_iff_lem_780.1 (w.one ⟨α, β, rfl⟩)).isIntegral (prod_mem fun i _ =>
        pow_mem (isIntegral_algebraMap (x := algebraMap κ κ⟮u⟯ (y i))) _)) |>.isAlgebraic
    have a2 : O.valuation (eval (algebraMap κ Ω ∘ y) q / q.coeff β - eval x q / q.coeff β) < 1 := by
      rw [e, e, ← Finset.sum_sub_distrib]
      refine O.valuation.map_sum_lt one_ne_zero fun α _ => ?_
      rw [← mul_sub, map_mul]
      refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (log_sum_prod_exists_lem _ (matrix_linear_iff_lem_780.1 (w.one ⟨α, β, rfl⟩))))).trans_lt ?_
      have k := (core_arithmetic_le_lem_1400 (C (∏ i, y i ^ α i) - ∏ i, X (some i) ^ α i)).1 (by simp [polyIdealPrimeDef, RingHom.mem_ker])
      simp only [map_sub, map_prod, map_pow, aeval_C, aeval_X] at k
      exact k
    rw [w.on, zero_div, sub_zero] at a2
    have a3 := (O.valuation_le_one_iff _).2 (log_sum_prod_exists_lem _ a1.inv)
    rw [map_inv₀] at a3
    exact a2.not_ge ((inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 (div_ne_zero n hβ)))).1 a3)
  obtain ⟨S, hS⟩ : ∃ S : ∀ (M : Type) [Field M] [Algebra κ M], M → MatrixLinearNs2040 M 2, ∀ (M : Type) [Field M] [Algebra κ M] (a : M),
    S M a = aeval (fun o : Option (Fin 3) => o.elim (C a) X) P := ⟨_, fun _ _ _ _ => rfl⟩
  have s1 : ∀ (M : Type) [Field M] [Algebra κ M] (j : M →ₐ[κ] Ω) a, MvPolynomial.map (j : M →+* Ω) (S M a) = S Ω (j a) :=
    fun M _ _ j a => by
      rw [hS, hS]
      exact (comp_aeval_apply _ (mapAlgHom j) P).trans (congrArg (aeval · P) (funext fun o => by cases o <;> simp))
  have s2 : ∀ z, eval z (S Ω u) = aeval (fun o : Option (Fin 3) => o.elim u z) P := fun z => by
    rw [hS]
    exact (comp_aeval_apply _ ((aeval z).restrictScalars κ) P).trans (congrArg (aeval · P) (funext fun o => by cases o <;> simp))
  have witt_subspace_eq_lem_2272 := s1 _ (adjoin κ (insert u (linear_recurrence_le_lem x))).val ⟨u, subset_adjoin _ _ (.inl rfl)⟩
  have n := logSuppCoeffDef.matrix_linear_ne_zero_of_matrix_lem_2 0
  have witt_subspace_eq_lem_3180 := mvpoly_poly_eq_zero_lem_208 (s := insert u (linear_recurrence_le_lem x)) (fun k => polynomial_rings_eq_lem_1326 w.ind (abs_le_lem_2022 (Set.insert_subset hu (polynomial_rings_iff_lem_288 _)) k)) (y := (x 0)⁻¹ • x)
    (fun i => .inr ⟨i, 0, (div_eq_inv_mul _ _).symm⟩) (S _ ⟨u, subset_adjoin _ _ (.inl rfl)⟩) (by
      rw [smul_inv_smul₀ n, aeval_def, ← eval_map]; exact (congrArg _ witt_subspace_eq_lem_2272).trans ((s2 x).trans e))
  refine (s2 _).symm.trans ?_
  rw [← (S Ω u).sum_homogeneousComponent, map_sum]
  refine Finset.sum_eq_zero fun m _ => by_contra fun c => c (matrixLinearDef_10 (prime_exists_lem_40 (s := core_arithmetic_eq_lem_154 κ {u}) w.prime w.form (PolynomialRingsNs232.tot_deg_eq_lem_24
    (homogeneousComponent_isHomogeneous m _) fun z => c (by rw [z, map_zero])).1 (polynomial_rings_eq_lem_2306 w.form.1 w.one)
    (fun σ k => ⟨1, one_ne_zero, by rw [← mvpoly_poly_eq_lem_1232, s1, k u (polynomial_rings_iff_lem_288 _ rfl), map_one, one_mul]⟩)
    ((matrix_linear_eq_lem_5798 w.form.2 _ _).trans (mul_eq_zero_of_right _ w.on)) ((congrArg (fun G => eval _ (homogeneousComponent m G)) witt_subspace_eq_lem_2272).symm.trans (witt_subspace_eq_lem_3180 m))
    fun k => (logSuppCoeffDef.smul (inv_ne_zero n)).polynomial_rings_subset_lem_6 u (k.trans (abs_le_lem_2022 subset_rfl))) h)

theorem polynomial_rings_eq_lem_1596 : IsArtinGaloisEqPred84 := fun coreArithmeticDef_926 _ _ _ _ _ _ _ _ _ _ _ _ _ _ h y e => (polynomial_rings_exists_lem_322 h).elim fun _ w =>
  (polynomial_rings_iff_lem_520 w (matrix_linear_iff_lem_780.2 h.alg) h.matrixLinearDef_916 y).2 (w.abs_le_of_sum_lem coreArithmeticDef_926 y ((polynomial_rings_iff_lem_520 w (matrix_linear_iff_lem_780.2 h.alg) h.matrixLinearDef_916 _).1 e))
theorem polynomial_rings_exists_lem_368 : IsArtinGaloisEqPred1458 := fun coreArithmeticDef_926 den _ _ _ _ _ _ _ _ _ _ d _ _ _ _ l h => (polynomial_rings_exists_lem_322 h).elim fun _ w => w.ideal_mem_of_mvpoly_poly_lem coreArithmeticDef_926 den d l

theorem polynomial_rings_prop_lem_1170 (coreArithmeticDef_926 : PrimeBijStruct) (den : ArtinGaloisNs2840.MvpolyPolyStruct118) (d2 : 2 ≤ f.d) {b : ℕ} (matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ s : Set Ω, s.Finite → ∃ t, t ∉ core_arithmetic_eq_lem_154 κ s) (m : IsSumExistsPred2 f b q)
    (c : ¬ coeff_eq_lem_6 q ⊆ core_arithmetic_eq_lem_154 κ ∅) : IsClosedSchemeExistsPred f := by
  obtain ⟨t, ht⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 _ (coeff_mem_lem_38 q)
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := poly_eq_lem_2 m.1 m.2.1 ht
  obtain ⟨s, hs⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 _ (Set.finite_range y)
  have ind := (prime_eq_zero_lem_12 m.1 m.2.1 c core_arithmetic_le_lem_1694 y2).propIndicator hs
  have e : eval (s • y) q = 0 := (matrix_linear_eq_lem_5798 m.2.1.2 _ _).trans (mul_eq_zero_of_right _ core_arithmetic_le_lem_1694)
  generalize s • y = x at ind e
  obtain ⟨σ, hσ⟩ := ArtinGaloisNs3042.D.polynomial_rings_eq_lem_90 (k := κ) (y := x) (y' := f.matrix_linear_exists_lem_20 x) (Ideal.ext fun P => by
    simp only [polyIdealPrimeDef, RingHom.mem_ker, ← f.matrix_linear_eq_lem_7390, map_eq_zero_iff _ ind, map_eq_zero_iff _ f.inj_eq_lem_200])
  obtain ⟨l, convexMeasureDef_642, hl⟩ := polynomial_rings_exists_of_bij_lem coreArithmeticDef_926 d2 b ind (φ := σ.toAlgHom) hσ σ.bijective
  obtain ⟨u, -, -, hu⟩ := polynomial_rings_exists_lem_654 d2 ind m e
  refine CoreArithmeticNs632.ideal_mem_of_mvpoly_poly_lem coreArithmeticDef_926 den d2 convexMeasureDef_642 ⟨ind, ?_, prime_bij_exists_lem σ.bijective l, m.1, m.2.1, e, hu, (polynomial_rings_subset_lem_2 d2 (.polynomial_rings_ne_zero_lem_320 ind) m e).trans (abs_le_lem_2022 ?_), hl q m e⟩
  · rw [ArtinGaloisNs82.abs_eq_lem_822]
    clear hl convexMeasureDef_642
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', ← ih, ← core_arithmetic_eq_lem_4674, ← hσ, pow_succ]; rfl
  · rintro _ ⟨i, j, rfl⟩
    exact matrix_linear_subset_lem_32 (div_mem (subset_adjoin _ _ ⟨i, rfl⟩) (subset_adjoin _ _ ⟨j, rfl⟩))

omit [IsAlgClosed κ] [CharZero κ] in
theorem polynomial_rings_exists_lem_656 : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra κ Ω) (j : (ℕ → κ) →ₐ[κ] Ω),
    (∀ a, j a = 0 → ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), a k = 0) ∧ ∀ s : Set Ω, s.Finite → ∃ t, t ∉ core_arithmetic_eq_lem_154 κ s := by
  let F := Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) κ
  let Ω := AlgebraicClosure (FractionRing (MvPolynomial ℕ F))
  let j := (algebraMap F Ω).comp (Filter.Germ.coeRingHom (Filter.hyperfilter ℕ : Filter ℕ))
  letI : Algebra κ Ω := (j.comp (algebraMap κ (ℕ → κ))).toAlgebra
  refine ⟨Ω, _, inferInstance, _, ⟨j, fun _ => rfl⟩, fun a h => Filter.Germ.coe_eq.1 ((map_eq_zero (algebraMap F Ω)).1 h),
    fun s hs => by_contra fun c => ?_⟩
  have inj : Function.Injective (algebraMap (MvPolynomial ℕ F) Ω) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial ℕ F) (FractionRing (MvPolynomial ℕ F)) Ω]
    exact (algebraMap (FractionRing (MvPolynomial ℕ F)) Ω).injective.comp (IsFractionRing.injective (MvPolynomial ℕ F) _)
  have ind : AlgebraicIndependent κ fun n : ℕ => algebraMap (MvPolynomial ℕ F) Ω (X n) := algebraicIndependent_iff.2 fun P e =>
    MvPolynomial.map_injective ((Filter.Germ.coeRingHom (Filter.hyperfilter ℕ : Filter ℕ)).comp (algebraMap κ (ℕ → κ))) (RingHom.injective _)
      (inj (by
        rw [map_zero, map_zero, ← e]
        clear e
        induction P using MvPolynomial.induction_on with
        | C a => rw [map_C, aeval_C]; exact (IsScalarTower.algebraMap_apply F (MvPolynomial ℕ F) Ω _).symm
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]))
  exact Set.infinite_range_of_injective ind.injective (hs.finite_of_encard_le ((Matroid.Indep.encard_le_eRk_of_subset
    (M := AlgebraicIndependent.matroid κ Ω) ind.to_subtype_range fun t _ => not_not.1 (not_exists.1 c t)).trans
    ((Matroid.eRk_closure_eq _ _).trans_le (Matroid.eRk_le_encard _ _))))
omit [IsAlgClosed κ] [CharZero κ] in
theorem coeff_eq_lem_8 {m : ℕ} (p : ℕ → MatrixLinearNs2040 κ 2) (h : ∀ k, (p k).IsHomogeneous m) :
    ∃ P : MatrixLinearNs2040 (ℕ → κ) 2, P.IsHomogeneous m ∧ ∀ α k, P.coeff α k = (p k).coeff α := by
  classical
  have d : ∀ α : Fin 3 →₀ ℕ, α ∈ Finset.finsuppAntidiag Finset.univ m ↔ α.degree = m := fun α => by simp [Finsupp.degree_eq_sum]
  refine ⟨∑ α ∈ Finset.finsuppAntidiag Finset.univ m, monomial α fun k => (p k).coeff α,
    .sum _ _ _ fun α a => isHomogeneous_monomial _ ((d α).1 a), fun α k => ?_⟩
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', d]
  split_ifs with e
  exacts [rfl, ((h k).coeff_eq_zero e).symm]

theorem convex_measure_mem_lem_12 (coreArithmeticDef_926 : PrimeBijStruct) (den : ArtinGaloisNs2840.MvpolyPolyStruct118) : IsArtinGaloisEqPred1398 := by
  intro κ _ _ _ f d2 b E m
  obtain ⟨Ω, _, _, _, j, ideal_zmod_eventually_lem, matrix_linear_mem_of_mvpoly_poly_lem_134⟩ := polynomial_rings_exists_lem_656 (κ := κ)
  have us : ∀ (g : ArtinGaloisNs82 κ 2) r, up κ g r = g.pull r := fun g r => congrArg (bind₁ · r) (funext fun i => MvPolynomial.map_id _)
  choose P p1 p2 core_arithmetic_ne_zero_lem_70 using fun n => (coreArithmeticDef_926.1 κ 2 (f.pow n)).1 E m.1
  have dg : ∀ n, (P n).totalDegree ≤ b := fun n => (m.2.2 n).elim fun r h =>
    (totalDegree_le_of_dvd_of_isDomain ((core_arithmetic_ne_zero_lem_70 n r).1 (us _ r ▸ h.2.2)) h.1.1).trans h.2.1
  obtain ⟨e, he⟩ := Finite.exists_infinite_fiber fun n => (⟨_, Nat.lt_succ_of_le (dg n)⟩ : Fin (b + 1))
  obtain ⟨i, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ : ∃ i : ℕ → ℕ, i.Injective ∧ ∀ k, (P (i k)).totalDegree = e := ⟨fun k => (@Infinite.natEmbedding _ he k).1,
    Subtype.val_injective.comp (@Infinite.natEmbedding _ he).injective, fun k => congrArg Fin.val (@Infinite.natEmbedding _ he k).2⟩
  have nz : ∀ {n : ℕ} {p : ℕ → MatrixLinearNs2040 κ 2} {Q : MatrixLinearNs2040 (ℕ → κ) 2}, (∀ k, p k ≠ 0) → Q.IsHomogeneous n → (∀ α k, Q.coeff α k = (p k).coeff α) →
      PolynomialRingsNs232 (MvPolynomial.map (j : _ →+* Ω) Q) ∧ (MvPolynomial.map (j : _ →+* Ω) Q).totalDegree = n := fun {n p Q} a c d =>
    PolynomialRingsNs232.tot_deg_eq_lem_24 (c.map _) fun z => by
      obtain ⟨k, hk⟩ := ((Filter.eventually_all_finset Q.support).2 fun α _ =>
        ideal_zmod_eventually_lem (Q.coeff α) ((coeff_map _ _ _).symm.trans (congrArg (·.coeff α) z))).exists
      exact a k (MvPolynomial.ext _ _ fun α => (d α k).symm.trans ((em _).elim (hk α) fun c => congrFun (notMem_support_iff.1 c) k))
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := coeff_eq_lem_8 (fun k => P (i k)) fun k => core_arithmetic_le_lem_2850 k ▸ (p2 _ m.2.1).2
  have mvpolyPolyProdDef_12 := (nz (fun k => (p1 _).ne_zero) witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182).1
  have val_iff_lem_160 : ∀ s, ∃ r, PolynomialRingsNs232 r ∧ r.totalDegree ≤ b ∧ MvPolynomial.map (j : _ →+* Ω) Q ∣ up Ω (f.pow s) r := fun s => by
    have h1 : ∀ k, (P (i k + s) * X 0 ^ (b - (P (i k + s)).totalDegree)).IsHomogeneous b := fun k => by
      simpa only [Nat.add_sub_cancel' (dg _)] using (p2 (i k + s) m.2.1).2.mul (isHomogeneous_X_pow 0 (b - (P (i k + s)).totalDegree))
    have h2 := fun k => mul_ne_zero (p1 (i k + s)).ne_zero (pow_ne_zero (b - (P (i k + s)).totalDegree) (X_ne_zero 0))
    choose c hc using fun k => (core_arithmetic_ne_zero_lem_70 (i k) ((f.pow s).pull (P (i k + s) * X 0 ^ (b - (P (i k + s)).totalDegree)))).1 (by
      rw [← ArtinGaloisNs82.matrix_linear_eq_lem_8762, ← ArtinGaloisNs82.abs_eq_lem_24]; exact (core_arithmetic_ne_zero_lem_70 _ _).2 (dvd_mul_right _ _))
    obtain ⟨R, r1, r2⟩ := coeff_eq_lem_8 _ h1
    obtain ⟨D, -, d1⟩ := coeff_eq_lem_8 (m := (f.pow s).d * b - e) c fun k => by
      obtain ⟨a, a'⟩ := PolynomialRingsNs232.tot_deg_eq_lem_24 (h1 k) (h2 k)
      obtain ⟨g, g'⟩ := (f.pow s).tot_deg_ne_zero_lem_4 a
      have g1 := g.polynomial_rings_eq_lem_88 (Dvd.intro_left _ (hc k).symm)
      rw [hc, a', totalDegree_mul_of_isDomain (p1 _).ne_zero g1.1, core_arithmetic_le_lem_2850] at g'
      exact (Nat.eq_sub_of_add_eq' g') ▸ g1.2
    refine ⟨_, (nz h2 r1 r2).1, (nz h2 r1 r2).2.le, MvPolynomial.map (j : _ →+* Ω) D, ?_⟩
    have k : ∀ {p : ℕ → MatrixLinearNs2040 κ 2} {Q : MatrixLinearNs2040 (ℕ → κ) 2}, (∀ α k, Q.coeff α k = (p k).coeff α) → ∀ k,
        MvPolynomial.map (Pi.evalRingHom (fun _ => κ) k) Q = p k := fun h k => MvPolynomial.ext _ _ fun α => (coeff_map _ _ _).trans (h α k)
    rw [← map_mul, show Q * D = bind₁ (fun l => MvPolynomial.map (algebraMap κ _) ((f.pow s).F l)) R from
      MvPolynomial.ext _ _ fun α => funext fun n => (coeff_map (Pi.evalRingHom (fun _ => κ) n) _ α).symm.trans (.trans (by
        rw [map_mul, k core_arithmetic_exists_lem_182, k d1, ← hc, map_bind₁, k r2, ← us]
        simp only [MvPolynomial.map_map]; rfl) (coeff_map (Pi.evalRingHom (fun _ => κ) n) _ α)), map_bind₁]
    simp only [up, MvPolynomial.map_map, AlgHom.comp_algebraMap]
  refine or_iff_not_imp_right.2 fun nm => ?_
  have ind : ∀ G : MatrixLinearNs2040 Ω 2, G ∣ MvPolynomial.map (j : _ →+* Ω) Q → ∃ A : MatrixLinearNs2040 κ 2,
      Associated (MvPolynomial.map (algebraMap κ Ω) A) G := fun G => by
    induction G using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact fun _ => ⟨0, by rw [map_zero]⟩
    | h₂ G h => exact fun _ => ⟨1, map_one (MvPolynomial.map (algebraMap κ Ω)) ▸ (associated_one_iff_isUnit.2 h).symm⟩
    | h₃ G p _ hp ih =>
      intro d
      have d' := (dvd_mul_right p G).trans d
      obtain ⟨A, -, a⟩ := const (κ := κ) (mvpolyPolyProdDef_12.polynomial_rings_eq_lem_88 d') (not_not.1 (mt (polynomial_rings_prop_lem_1170 coreArithmeticDef_926 den d2 matrix_linear_mem_of_mvpoly_poly_lem_134 ⟨hp, mvpolyPolyProdDef_12.polynomial_rings_eq_lem_88 d', fun s =>
        (val_iff_lem_160 s).imp fun _ h => ⟨h.1, h.2.1, d'.trans h.2.2⟩⟩) nm))
      obtain ⟨A', a'⟩ := ih ((dvd_mul_left G p).trans d)
      exact ⟨A * A', map_mul (MvPolynomial.map (algebraMap κ Ω)) A A' ▸ a.mul_mul a'⟩
  obtain ⟨A, v, core_arithmetic_eq_lem_15176⟩ := ind _ dvd_rfl
  obtain ⟨c, -, hc⟩ := isUnit_iff_eq_C_of_isReduced.1 v.isUnit
  have PolynomialRingsNs498 : A ≠ 0 := fun z => mvpolyPolyProdDef_12.1 (by rw [← core_arithmetic_eq_lem_15176, z, map_zero, zero_mul])
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 PolynomialRingsNs498
  have co : ∀ α, j (Q.coeff α) = c * algebraMap κ Ω (A.coeff α) := fun α => by
    rw [← coeff_map, ← coeff_C_mul, ← hc, mul_comm, core_arithmetic_eq_lem_15176, coeff_map]; rfl
  have ev : ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), ∀ α, A.coeff β * Q.coeff α k = Q.coeff β k * A.coeff α := by
    classical
    refine ((Filter.eventually_all_finset (Q.support ∪ A.support)).2 fun α _ => ideal_zmod_eventually_lem (A.coeff β • Q.coeff α - A.coeff α • Q.coeff β)
      (by rw [map_sub, map_smul, map_smul, co, co, Algebra.smul_def, Algebra.smul_def]; ring)).mono fun k h α => ?_
    by_cases e : α ∈ Q.support ∪ A.support
    · exact (sub_eq_zero.1 (h α e)).trans (mul_comm _ _)
    · simp only [Finset.mem_union, not_or, notMem_support_iff] at e
      simp [e.1, e.2]
  refine MvpolyPolyStruct26 coreArithmeticDef_926 m.1 m.2.1 PolynomialRingsNs498 (Set.Infinite.image core_arithmetic_le_lem_4728.injOn fun c => Filter.notMem_hyperfilter_of_finite c ev) ?_
  rintro _ ⟨k, hk, rfl⟩
  have e1 : P (i k) * C (A.coeff β) = C ((P (i k)).coeff β) * A := MvPolynomial.ext _ _ fun α => by
    rw [mul_comm, coeff_C_mul, coeff_C_mul, ← core_arithmetic_exists_lem_182, ← core_arithmetic_exists_lem_182]; exact hk α
  exact (core_arithmetic_ne_zero_lem_70 _ _).2 (((p1 _).dvd_or_dvd (Dvd.intro _ e1)).resolve_left fun d => (p1 _).not_unit (isUnit_of_dvd_unit d (IsUnit.map C
    (Ne.isUnit fun z => mul_ne_zero (p1 _).ne_zero (C_ne_zero.2 hβ) (by rw [e1, z, map_zero, zero_mul])))))

end
end ArtinGaloisNs2890.W
