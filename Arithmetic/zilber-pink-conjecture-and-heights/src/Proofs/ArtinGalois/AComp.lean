import Proofs.PolynomialRings.AMvpolyPolyCoeff

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.CombinatoricsGraphNs948.A
open Polynomial IntermediateField Module
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem comp {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (L L₀ : IntermediateField F Ω) [FiniteDimensional F L]
    [FiniteDimensional F L₀] : ∃ T : IntermediateField F Ω, FiniteDimensional F T ∧ finrank F T ≤ finrank F L ^ finrank F L₀ ∧
      ∀ (τ : Ω →ₐ[F] Ω) (m : Multiset Ω), (∀ a ∈ m, a ∈ L) → (∀ j, (m.map fun a => X - C a).prod.coeff j ∈ L₀) →
        ∀ a ∈ m, τ a ∈ T := by
  classical
  have ex : ∀ ψ : L₀ →ₐ[F] Ω, ∃ ρ : Ω →ₐ[F] Ω, ∀ τ : Ω →ₐ[F] Ω, τ.comp L₀.val = ψ → ρ.comp L₀.val = ψ := fun ψ =>
    (em (∃ τ : Ω →ₐ[F] Ω, τ.comp L₀.val = ψ)).elim (fun ⟨τ, h⟩ => ⟨τ, fun _ _ => h⟩) fun h => ⟨1, fun τ e => absurd ⟨τ, e⟩ h⟩
  choose ρ hρ using ex
  have k : ∀ s : Finset (L₀ →ₐ[F] Ω), ∃ T : IntermediateField F Ω, FiniteDimensional F T ∧ finrank F T ≤ finrank F L ^ s.card ∧
      ∀ ψ ∈ s, L.map (ρ ψ) ≤ T := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨⊥, inferInstance, by simp, by simp⟩
    | insert ψ s n ih =>
      obtain ⟨T, _, t1, t2⟩ := ih
      haveI := (L.equivMap (ρ ψ)).toLinearEquiv.finiteDimensional
      refine ⟨T ⊔ L.map (ρ ψ), inferInstance, (finrank_sup_le _ _).trans ?_,
        Finset.forall_mem_insert _ _ _ |>.2 ⟨le_sup_right, fun ψ h => (t2 ψ h).trans le_sup_left⟩⟩
      rw [Finset.card_insert_of_notMem n, pow_succ, ← (L.equivMap (ρ ψ)).toLinearEquiv.finrank_eq]
      exact Nat.mul_le_mul_right _ t1
  obtain ⟨T, t0, t1, t2⟩ := k Finset.univ
  refine ⟨T, t0, t1.trans (Nat.pow_le_pow_right finrank_pos (Nat.card_eq_fintype_card.ge.trans (card_algHom_le_finrank F L₀ Ω))),
    fun τ m a b c hc => ?_⟩
  have e : (m.map fun a => X - C a).prod.map τ.toRingHom = (m.map fun a => X - C a).prod.map (ρ (τ.comp L₀.val)).toRingHom :=
    Polynomial.ext fun j => by rw [coeff_map, coeff_map]; exact (AlgHom.congr_fun (hρ _ τ rfl) ⟨_, b j⟩).symm
  have := congrArg (eval (τ c)) e
  simp only [Polynomial.map_multiset_prod, eval_multiset_prod, Multiset.map_map, Function.comp, Polynomial.map_sub, map_X, map_C,
    eval_sub, eval_X, eval_C] at this
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 (this.symm.trans
    (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨c, hc, sub_self _⟩))))
  exact t2 _ (Finset.mem_univ _) ⟨u, a u u1, (sub_eq_zero.1 core_arithmetic_eq_lem_20322).symm⟩
theorem artin_galois_lt_lem_314 {A E : Type} (F : Type) [CommRing A] [Field F] [Field E] [Algebra A F] [IsFractionRing A F] [Algebra A E] [Algebra F E]
    [IsScalarTower A F E] [Algebra.IsSeparable F E] (d : Derivation ℤ A A) :
    ∃ D : Derivation ℤ E E, ∀ a, D (algebraMap A E a) = algebraMap A E (d a) := by
  haveI : Algebra.FormallyEtale A F := .of_isLocalization (nonZeroDivisors A)
  haveI : Algebra.FormallyEtale F E := .of_isSeparable F E
  haveI : Algebra.FormallyEtale A E := .comp A F E
  refine ⟨((KaehlerDifferential.isBaseChange_of_formallyEtale ℤ A E).lift
    ((Algebra.linearMap A E).compDer d).liftKaehlerDifferential).compDer (KaehlerDifferential.D ℤ E), fun a => ?_⟩
  exact (congrArg _ (KaehlerDifferential.map_D ℤ ℤ A E a).symm).trans ((IsBaseChange.lift_eq _ _ _).trans
    (Derivation.liftKaehlerDifferential_comp_D _ a))
theorem sum_exists_lem_6 {A E : Type} [CommRing A] [IsDomain A] [CharZero A] [CommRing E] [Algebra A E] [FaithfulSMul A E] {u : E}
    (h : IsAlgebraic A u) : ∃ Q : A[X], aeval u Q = 0 ∧ aeval u Q.derivative ≠ 0 := by
  obtain ⟨P, p0, e⟩ := h
  by_contra! c
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    have n0 : P.natDegree ≠ 0 := fun z => by
      rw [eq_C_of_natDegree_eq_zero z] at e p0
      exact p0 (by rw [(FaithfulSMul.algebraMap_eq_zero_iff A E).1 ((aeval_C _ _).symm.trans e), map_zero])
    exact ih _ (hn ▸ natDegree_derivative_lt n0) _ (mt natDegree_eq_zero_of_derivative_eq_zero n0) (c P e) rfl
theorem mvpoly_poly_eq_lem_4 {Z R E Ω : Type} [CommRing Z] [CommRing R] [CommRing E] [CommRing Ω] {f : Z →+* R} {g : Z →+* E} {a : R →+* Ω}
    {b : E →+* Ω} (i : Function.Injective b) (e : ∀ z, a (f z) = b (g z)) {r : R} {u : E} (h : a r = b u)
    (k : f.IsIntegralElem r) : g.IsIntegralElem u := k.imp fun p k => ⟨k.1, i (by
  rw [hom_eval₂, ← h, ← show a.comp f = b.comp g from RingHom.ext e, ← hom_eval₂, k.2, map_zero, map_zero])⟩
theorem galois_mem_lem_4 {A₀ A : Type} [CommRing A₀] [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra A₀ A] [IsDomain A₀]
    [FaithfulSMul A₀ A] (cl : ∀ a : A, IsIntegral A₀ a → a ∈ Set.range (algebraMap A₀ A)) {R : Type} (Ω F F₀ : Type) [CommRing R]
    [Algebra A R] [Algebra A₀ R] [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] [Algebra A Ω] [Algebra A₀ Ω] [IsScalarTower A R Ω]
    [IsScalarTower A₀ R Ω] [IsScalarTower A₀ A Ω] [FaithfulSMul A Ω] [Field F] [CharZero F] [Algebra A F] [IsFractionRing A F]
    [Algebra F Ω] [IsScalarTower A F Ω] [Algebra.IsAlgebraic F Ω] [Field F₀] [CharZero F₀] [Algebra A₀ F₀] [IsFractionRing A₀ F₀]
    [Algebra F₀ Ω] [IsScalarTower A₀ F₀ Ω] {Δ ν m : ℕ} (R₀ : Subalgebra A R) (φ : Fin m → R)
    (h : ∀ b ∈ (⊤ : Subalgebra A R), ∃ P : A[X], P ≠ 0 ∧ P.natDegree ≤ ν ∧ aeval b P = 0)
    (h₀ : ∀ b ∈ R₀, ∃ P : A[X], P ≠ 0 ∧ P.natDegree ≤ Δ ∧ aeval b P = 0) (i : ∀ a, IsIntegral A₀ (φ a))
    (c : ∀ a, ∃ s : Multiset R, φ a ∈ s ∧ ∀ j, (s.map fun a => X - C a).prod.coeff j ∈ R₀) : ∃ E : IntermediateField F₀ Ω,
      FiniteDimensional F₀ E ∧ IsGalois F₀ E ∧ finrank F₀ E ≤ ν ^ Δ ∧ ∀ a, algebraMap R Ω (φ a) ∈ E := by
  have rk := fun (T : Subalgebra A R) n (h : ∀ b ∈ T, ∃ P : A[X], P ≠ 0 ∧ P.natDegree ≤ n ∧ aeval b P = 0) =>
    finrank_le_of_nat_deg_lem_4 (F := F) (T.map (IsScalarTower.toAlgHom A R Ω)) (n := n) (by
      rintro _ ⟨b, hb, rfl⟩
      exact (h b hb).imp fun P p => ⟨p.1, p.2.1, (aeval_algebraMap_apply Ω b P).trans (by rw [p.2.2, map_zero])⟩)
  obtain ⟨⟨f1, r1⟩, linear_recurrence_eq_lem_96, abelianHeightsDef_526⟩ := And.intro (rk _ _ h) (rk _ _ h₀)
  obtain ⟨T, _, t1, t2⟩ := @comp _ _ _ _ _ _ _ f1 linear_recurrence_eq_lem_96
  choose Q q0 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using fun a => witt_subspace_eq_lem_6 cl ((i a).algebraMap (B := Ω))
  have g : ((∏ a, Q a).map (algebraMap A₀ F₀)).Monic := (monic_prod_of_monic _ _ fun a _ => core_arithmetic_exists_lem_182 a).map _
  have IsMvpolyPolyCoeffNeZeroPred : ∀ b, b ∈ ((∏ a, Q a).map (algebraMap A₀ F₀)).rootSet Ω ↔ ∃ a, aeval b (Q a) = 0 := fun b => by
    rw [mem_rootSet_of_ne g.ne_zero, aeval_map_algebraMap, map_prod, Finset.prod_eq_zero_iff]; simp
  obtain ⟨e1, e2⟩ := low (F₀ := F₀) cl T _ fun b hb => ((IsMvpolyPolyCoeffNeZeroPred b).1 hb).elim fun a e => ⟨by
    have j : IsIntegral A (algebraMap R Ω (φ a)) := (i a).algebraMap.tower_top
    obtain ⟨τ, rfl⟩ := (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := F) Ω (algebraMap R Ω (φ a))).ge
      ((mem_rootSet_of_ne (minpoly.ne_zero j.tower_top)).2 (by
        rw [minpoly.isIntegrallyClosed_eq_field_fractions' F j, aeval_map_algebraMap, ← q0, aeval_map_algebraMap, e] :
          aeval b _ = 0))
    obtain ⟨s, s1, s2⟩ := c a
    refine t2 τ (s.map (algebraMap R Ω)) (fun _ h => (Multiset.mem_map.1 h).elim fun r h => subset_adjoin _ _ ⟨r, trivial, h.2⟩)
      (fun j => subset_adjoin _ _ ⟨_, s2 j, (coeff_map _ j).symm.trans ?_⟩) _ (Multiset.mem_map_of_mem _ s1)
    simp [Polynomial.map_multiset_prod], Q a, core_arithmetic_exists_lem_182 a, e⟩
  haveI := adjoin_rootSet_isSplittingField (IsAlgClosed.splits (((∏ a, Q a).map (algebraMap A₀ F₀)).map (algebraMap F₀ Ω)))
  exact ⟨_, e1, { to_normal := .of_isSplittingField ((∏ a, Q a).map (algebraMap A₀ F₀)) }, e2.trans (t1.trans
    ((Nat.pow_le_pow_left r1 _).trans (Nat.pow_le_pow_right (finrank_pos.trans_le r1) abelianHeightsDef_526))),
    fun a => subset_adjoin _ _ ((IsMvpolyPolyCoeffNeZeroPred _).2 ⟨a, matrix_linear_ne_zero_lem_334 a⟩)⟩

open MvPolynomial (pderiv) in
theorem polynomial_rings_eq_lem_7418 : IsArtinGaloisEqPred864 := fun _ _ core_arithmetic_eq_lem_15124 e => ⟨0, fun R _ _ V x δ 𝔇 d h Δ ν m φ κ ⟨rk, R₀, x0, finrankSubmoduleDef_2, val_lt_lem_128⟩ hφ =>
  prime_val_lt_lem_2 h PolynomialRingsNs2 fun Ω F F₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e₁ e₀ => by
  obtain ⟨E, _, _, le, mem⟩ := galois_mem_lem_4 (mvpoly_poly_mem_lem_44 (σ := Fin (e + 1)) PolynomialRingsNs2 matrix_linear_le_lem_1766) Ω F F₀ (Δ := Δ) (ν := ν) ⟨R₀.toSubsemiring, fun p =>
    (Algebra.adjoin_le_iff.2 (Set.range_subset_iff.2 x0)) ((Algebra.adjoin_range_eq_range_aeval ℂ x).ge ⟨p, (RingHom.congr_fun e₁ p).symm⟩)⟩
    φ (fun b _ => by simpa only [aeval_def, e₁] using finrank_submodule_eq_lem_8 (T := ⊤) rk (b := b) trivial)
    (fun b hb => by simpa only [aeval_def, e₁] using finrank_submodule_eq_lem_8 finrankSubmoduleDef_2 hb)
    (fun a => show RingHom.IsIntegralElem _ _ from e₀ ▸ polynomial_rings_le_lem_1484 mvpoly_poly_le_lem_218 (hφ a).2) fun a => val_lt_lem_128 _ _ (hφ a).1
  refine ⟨_, finrank_pos, le, ?_⟩
  rintro _ _ ⟨a, μ, rfl, rfl⟩ l
  choose D hD using fun i => artin_galois_lt_lem_314 (E := E) F₀ ((pderiv i : Derivation PolynomialRingsNs2 _ (MvPolynomial (Fin (e + 1)) PolynomialRingsNs2)).restrictScalars ℤ)
  obtain ⟨j, hj⟩ : ∃ j, j = algebraMap (MvPolynomial (Fin (e + 1)) PolynomialRingsNs2) E := ⟨_, rfl⟩
  have hj' : ∀ p, j p = algebraMap F₀ E (algebraMap _ F₀ p) := fun p => hj ▸ IsScalarTower.algebraMap_apply _ F₀ E p
  have mvpolyPolyAbsDef_78 : ∀ p, algebraMap R Ω (matrixDetDef_42 x PolynomialRingsNs2 p) = E.val.toRingHom (j p) := fun p => by
    rw [← e₀, ← IsScalarTower.algebraMap_apply, hj', IsScalarTower.algebraMap_apply _ F₀ Ω]; rfl
  have mm : ∀ p : MvPolynomial (Fin (e + 1)) MvpolyPolyStruct30, matrixDetDef_42 x MvpolyPolyStruct30 p = matrixDetDef_42 x PolynomialRingsNs2 (.map (Subring.inclusion mvpoly_poly_le_lem_218) p) := fun p => by
    rw [mvpoly_poly_eq_lem_1352, mvpoly_poly_eq_lem_1352, MvPolynomial.map_map]; rfl
  have IsPolynomialRingsIffPred36 : ∀ p, algebraMap R Ω (matrixDetDef_42 x MvpolyPolyStruct30 p) = E.val.toRingHom (j.comp (MvPolynomial.map (Subring.inclusion mvpoly_poly_le_lem_218)) p) :=
    fun p => by rw [mm, mvpolyPolyAbsDef_78]; rfl
  obtain ⟨p₀, hp₀⟩ := mvpoly_poly_coeff_exists_lem_6 h MvpolyPolyStruct30 le_rfl
  obtain ⟨p, hp'⟩ : ∃ p, p = MvPolynomial.map (Subring.inclusion mvpoly_poly_le_lem_218) p₀ := ⟨_, rfl⟩
  have hp : MvPolynomial.map PolynomialRingsNs2.subtype p = 𝔇 := by rw [hp', MvPolynomial.map_map]; exact hp₀
  have sum_eq_lem_1946 : ∀ i c, δ i (matrixDetDef_42 x PolynomialRingsNs2 c) = matrixDetDef_42 x PolynomialRingsNs2 p * matrixDetDef_42 x PolynomialRingsNs2 (pderiv i c) := fun i c => by
    rw [mvpoly_poly_eq_lem_1352, mvpoly_poly_eq_lem_1352, mvpoly_poly_eq_lem_1352, deriv_eq_lem_508 h, hp, MvPolynomial.pderiv_map]
  haveI : FaithfulSMul (MvPolynomial (Fin (e + 1)) PolynomialRingsNs2) E := .trans _ F₀ _
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F₀ E).injective
  have al : ∀ u : E, ∃ Q : Polynomial _, Q.eval₂ j u = 0 ∧ Q.derivative.eval₂ j u ≠ 0 := fun u =>
    hj ▸ sum_exists_lem_6 ((IsFractionRing.isAlgebraic_iff _ F₀ E).2 (IsAlgebraic.of_finite F₀ u))
  replace hD : ∀ i c, D i (j c) = j (pderiv i c) := hj ▸ hD
  have ia := FaithfulSMul.algebraMap_injective R Ω
  obtain ⟨u, hu⟩ : ∃ u, algebraMap R Ω (φ a) = E.val.toRingHom u := ⟨⟨_, mem a⟩, rfl⟩
  generalize E.val.toRingHom = b at mvpolyPolyAbsDef_78 IsPolynomialRingsIffPred36 hu
  generalize algebraMap R Ω = ι at mvpolyPolyAbsDef_78 IsPolynomialRingsIffPred36 hu ia
  have rel : ∀ i r u, ι r = b u → ι (δ i r) = b (j p * D i u) := fun i r u k => by
    obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := al u
    have ch : ∀ P : Polynomial _, ι (δ i (P.eval₂ (matrixDetDef_42 x PolynomialRingsNs2) r)) - b (j p * D i (P.eval₂ j u)) =
        b (P.derivative.eval₂ j u) * (ι (δ i r) - b (j p * D i u)) := fun P => by
      induction P using Polynomial.induction_on' with
      | add P Q hP hQ => simp only [eval₂_add, map_add, mul_add, add_mul, ← hP, ← hQ]; ring
      | monomial n c =>
        simp only [derivative_monomial, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow, sum_eq_lem_1946, hD, smul_eq_mul,
          nsmul_eq_mul, map_add, map_mul, map_pow, map_natCast, mvpolyPolyAbsDef_78, k]
        ring
    have z : Q.eval₂ (matrixDetDef_42 x PolynomialRingsNs2) r = 0 := ia (by
      rw [hom_eval₂, k, show ι.comp _ = b.comp j from RingHom.ext mvpolyPolyAbsDef_78, ← hom_eval₂, witt_subspace_eq_lem_336, map_zero, map_zero])
    exact sub_eq_zero.1 ((mul_eq_zero.1 ((ch Q).symm.trans (by simp [z, witt_subspace_eq_lem_336]))).resolve_left ((_root_.map_ne_zero b).2 core_arithmetic_exists_lem_182))
  have g1 : MvPolynomial.aeval x (MvPolynomial.monomial μ (1 : ℂ)) = matrixDetDef_42 x MvpolyPolyStruct30 (.monomial μ 1) := by simp [mvpoly_poly_eq_lem_1352]
  have submoduleZmodDef_2 : MatrixLinearNs2282 x MvpolyPolyStruct30 (matrixDetDef_42 x MvpolyPolyStruct30 (.monomial μ 1) * φ a) := RingHom.IsIntegralElem.mul _ (RingHom.isIntegralElem_map _) (hφ a).2
  obtain ⟨f, hf⟩ : ∃ f, ι (matrixDetDef_42 x MvpolyPolyStruct30 (.monomial μ 1) * φ a) = b f := ⟨_, by rw [map_mul, IsPolynomialRingsIffPred36, hu, ← map_mul]⟩
  rw [g1]
  generalize matrixDetDef_42 x MvpolyPolyStruct30 (.monomial μ 1) * φ a = g at submoduleZmodDef_2 hf
  have normSumDef_16 : ι (CombinatoricsGraphNs300 x δ 𝔇 l g) = b (j p ^ l.length * l.foldr (D ·) f) ∧ MatrixLinearNs2282 x PolynomialRingsNs2 (CombinatoricsGraphNs300 x δ 𝔇 l g) := by
    induction l with
    | nil => exact ⟨by simpa [CombinatoricsGraphNs300] using hf, polynomial_rings_le_lem_1484 mvpoly_poly_le_lem_218 submoduleZmodDef_2⟩
    | cons i l ih =>
      rw [deriv_eq_lem_408, show (l.length : R) * MvPolynomial.aeval x (pderiv i 𝔇) = matrixDetDef_42 x PolynomialRingsNs2 (l.length * pderiv i p) by
        rw [map_mul, map_natCast, mvpoly_poly_eq_lem_1352, ← hp, MvPolynomial.pderiv_map]]
      refine ⟨?_, RingHom.IsIntegralElem.sub _ (polynomial_rings_eq_lem_6304 h i ih.2) (.mul _ (RingHom.isIntegralElem_map _) ih.2)⟩
      rw [map_sub, map_mul, rel i _ _ ih.1, ih.1, mvpolyPolyAbsDef_78, ← map_mul, ← map_sub, List.foldr_cons, List.length_cons]
      simp only [Derivation.leibniz, Derivation.leibniz_pow, hD, map_mul j, map_natCast, smul_eq_mul, nsmul_eq_mul]
      congr 1
      cases l.length <;> simp <;> ring
  have linear_recurrence_eq_lem_96 : (linear_recurrence_eq_zero_of_submodule_matrix_lem_2 l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _)
  obtain ⟨c, c1, c2⟩ : ∃ c : PolynomialRingsNs2, c.1 = finrank F₀ E ^ (2 * l.length) / linear_recurrence_eq_zero_of_submodule_matrix_lem_2 l ∧ linear_recurrence_eq_zero_of_submodule_matrix_lem_2 l * c = finrank F₀ E ^ (2 * l.length) :=
    ⟨⟨_, MatrixLinearNs2372.F.AlgebraicNumbers.div_mem (pow_mem (_root_.natCast_mem _ _) _) (_root_.natCast_mem _ _)⟩, rfl,
      Subtype.ext (by simpa using mul_div_cancel₀ _ linear_recurrence_eq_lem_96)⟩
  have o : polynomial_rings_le_of_nat_deg_lem x δ 𝔇 (finrank F₀ E) l g = matrixDetDef_42 x PolynomialRingsNs2 (.C c) * CombinatoricsGraphNs300 x δ 𝔇 l g := by rw [polynomial_rings_le_of_nat_deg_lem, ← c1, Algebra.smul_def]; simp [matrixDetDef_42]
  have hy : ι (matrixDetDef_42 x PolynomialRingsNs2 (.C c) * CombinatoricsGraphNs300 x δ 𝔇 l g) = b (j (.C c) * (j p ^ l.length * l.foldr (D ·) f)) := by
    rw [map_mul, mvpolyPolyAbsDef_78, normSumDef_16.1, ← map_mul]
  rw [o]
  refine mvpoly_poly_eq_lem_4 ia (fun z => (IsPolynomialRingsIffPred36 z).symm) hy.symm (core_arithmetic_eq_lem_15124 _ F₀ E j _ D hj' (fun _ => rfl) hD f _ l (p₀ ^ l.length)
    (mvpoly_poly_eq_lem_4 b.injective IsPolynomialRingsIffPred36 hf submoduleZmodDef_2) ?_ (mvpoly_poly_eq_lem_4 b.injective mvpolyPolyAbsDef_78 hy (.mul _ (RingHom.isIntegralElem_map _) normSumDef_16.2)))
  have := congrArg (j.comp MvPolynomial.C) c2
  simp only [map_mul, map_pow, map_natCast, RingHom.comp_apply] at this
  rw [map_pow, map_pow, ← hp', ← this]; ring⟩

theorem core_arithmetic_eq_lem_12410 : IsArtinGaloisEqPred988 := fun _ fin abs_ne_zero_of_mvpoly_poly_lem_22 polynomial_rings_eq_lem_7418 e => by
  obtain ⟨⟨_, fin⟩, ⟨c, abs_ne_zero_of_mvpoly_poly_lem_22⟩, _, polynomial_rings_eq_lem_7418⟩ := And.intro (fin e) (And.intro (abs_ne_zero_of_mvpoly_poly_lem_22 e) (polynomial_rings_eq_lem_7418 e))
  refine ⟨c + 3, fun R _ _ V x δ 𝔇 d h Δ ν Y cl hz le => ?_⟩
  obtain ⟨f1, m, φ, κ, f2, linear_recurrence_eq_lem_228⟩ := fin R V x δ 𝔇 d h ν cl.1
  choose C₀ hC using fun a => polynomial_rings_exists_lem_242 h (f2 a).1 (polynomial_rings_le_lem_1484 mvpoly_poly_le_lem_218 (f2 a).2)
  have convexMeasureDef_642 := Real.log_natCast_nonneg ν
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have h_ne_zero_hyp_52 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  obtain ⟨C₁, b⟩ := (Set.finite_range C₀).bddAbove
  obtain ⟨C, K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := abs_ne_zero_of_mvpoly_poly_lem_22 R V x δ 𝔇 d h m φ κ Y C₁ (fun a => ⟨fun τ χ t => (hC a τ χ t).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 (b ⟨a, rfl⟩)) (by positivity)), fun i => linear_recurrence_eq_lem_228 _ _ ((h.deriv_sum_eq_of_coeff_lem i).1 _ _ (f2 a).1)
      (f1 i _ (polynomial_rings_le_lem_1484 mvpoly_poly_le_lem_218 (f2 a).2))⟩) hz (by linarith)
  obtain ⟨n, n0, n1, polynomial_rings_not_lem_24⟩ := polynomial_rings_eq_lem_7418 R V x δ 𝔇 d h Δ ν m φ κ cl f2
  refine ⟨m, φ, κ, n, C, K, ⟨n0, linear_recurrence_eq_lem_486, fun a => (f2 a).2⟩, fun k => ⟨fun r a i => AddSubmonoid.closure_mono
    (by exact fun _ ⟨c, _, u⟩ => ⟨c, trivial, u⟩) (linear_recurrence_eq_lem_228 k r a i), fun g hg => ⟨⟨abs_mem_lem_98 h (fun a => (f2 a).1) hg, fun l =>
      ⟨polynomial_rings_not_lem_24 k g hg l, fun τ χ t => ?_⟩⟩, fun l => (linear_recurrence_eq_lem_500 k g hg l).1⟩⟩⟩
  have y2 : 2 ≤ Y := by linarith
  have core_arithmetic_le_lem_1694 : 1 ≤ Y ^ c := one_le_pow₀ (by linarith)
  have ln : Real.log n ≤ Y ^ 2 / 4 := (Real.log_le_log (Nat.cast_pos.2 n0) (Nat.cast_le.2 n1)).trans (by
    rw [Nat.cast_pow, Real.log_pow]; nlinarith [sq_nonneg (Δ - Real.log ν)])
  have h_val_hyp_172 : Y ^ c + Y ^ 2 / 2 ≤ Y ^ (c + 3) := by
    rw [pow_add]; nlinarith [mul_le_mul_of_nonneg_left (show 1 + Y ^ 2 / 2 ≤ Y ^ 3 by nlinarith) (zero_le_one.trans core_arithmetic_le_lem_1694), sq_nonneg Y]
  rw [show polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n l g = (n : R) ^ (2 * l.length) * polynomial_rings_le_of_nat_deg_lem x δ 𝔇 1 l g by
    rw [polynomial_rings_le_of_nat_deg_lem, polynomial_rings_le_of_nat_deg_lem, ← map_natCast (algebraMap ℂ R), ← map_pow, ← Algebra.smul_def, smul_smul, Nat.cast_one, one_pow, mul_one_div],
    map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, ← Real.exp_log (Nat.cast_pos.2 n0), ← Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left ((linear_recurrence_eq_lem_500 k g hg l).2 τ χ t) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left ln l.length.cast_nonneg, mul_le_mul_of_nonneg_left h_val_hyp_172 l.length.cast_nonneg,
    mul_le_mul_of_nonneg_left h_val_hyp_172 k.cast_nonneg, mul_nonneg k.cast_nonneg (sq_nonneg Y)]

end PureShimura.CombinatoricsGraphNs948.A
