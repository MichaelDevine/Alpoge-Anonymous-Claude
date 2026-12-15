import Proofs.ArtinGalois.HMatrixLinearExists
import Proofs.PolynomialRings.PolynomialRingsNs1260MvpolyPoly766
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticEq
import Proofs.PolynomialRings.PolynomialRingsEqPart7

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.PolynomialRingsNs2178
open MvPolynomial MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220 MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs1260
open MatrixLinearNs2372.CurveReduction hiding PolynomialRingsNs1260 mvpolyPolyDef_766 mvpoly_poly_mem_lem_118 polynomial_rings_mem_of_mvpoly_poly_lem_4
variable {σ τ L : Type} [Field L] [CharZero L] {T : σ → L}

theorem mvpoly_poly_abs_exists_lem_4 (f : MvPolynomial τ ℤ) : ∃ Y, PolynomialRingsNs8 f Y := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨a.natAbs, (MatrixLinearNs1270.C a).mono (Nat.zero_le _) (by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast Nat.lt_two_pow_self.le)⟩
  | add f g a b =>
    obtain ⟨x, a⟩ := a
    obtain ⟨y, b⟩ := b
    exact ⟨x + y + 1, ((polynomial_rings_eq_lem_1320 a (Nat.le_add_right x y)).add (polynomial_rings_eq_lem_1320 b (Nat.le_add_left y x))).mono (Nat.le_succ _)
      (by rw [pow_succ]; linarith)⟩
  | mul_X f i a => exact a.elim fun x a => ⟨_, polynomial_rings_eq_lem_1784 a (mvpoly_poly_eq_lem_2430 i)⟩
theorem polynomial_rings_eq_lem_1980 {p : Polynomial (MvPolynomial τ ℤ)} {Y Y' : ℕ} (h : IsCoeffNatDegMvpolyLePred p Y) (l : Y ≤ Y') : IsCoeffNatDegMvpolyLePred p Y' :=
  ⟨h.1, h.2.1.trans l, fun k => polynomial_rings_eq_lem_1320 (h.2.2 k) l⟩
theorem poly_supp_coeff_exists_lem {ι : Type} [Fintype ι] {a : ι → L} (h : ∀ i, a i ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T) : ∃ p Y, IsCoeffNatDegMvpolyLePred p Y ∧ ∀ i, p.eval₂ (mvpolyPolyDef_146 T) (a i) = 0 := by
  choose q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using fun i => poly_coeff_iff_lem_4.1 (h i)
  choose Y hY using fun k => mvpoly_poly_abs_exists_lem_4 ((∏ i, q i).coeff k)
  refine ⟨∏ i, q i, (∏ i, q i).natDegree + (∏ i, q i).support.sup Y, ⟨Polynomial.monic_prod_of_monic _ _ fun i _ => witt_subspace_eq_lem_336 i,
    Nat.le_add_right _ _, fun k => ?_⟩, fun i => ?_⟩
  · by_cases e : k ∈ (∏ i, q i).support
    · exact polynomial_rings_eq_lem_1320 (hY k) ((Finset.le_sup e).trans (Nat.le_add_left _ _))
    · rw [Polynomial.notMem_support_iff.1 e]
      simpa using mvpoly_poly_eq_lem_1600 (τ := σ) (Nat.zero_le _)
  · rw [Polynomial.eval₂_finset_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (core_arithmetic_exists_lem_182 i)
theorem mvpolyPolyMatrixDef_10 (f : MvPolynomial σ ℚ) : ∃ M : ℕ, 0 < M ∧ ∃ g : MvPolynomial σ ℤ, map (Int.castRingHom ℚ) g = M * f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨a.den, a.pos, C a.num, by rw [map_C, ← map_natCast (C : ℚ →+* _), ← map_mul, Rat.den_mul_eq_num]; rfl⟩
  | add f g a b =>
    obtain ⟨x, x0, u, a⟩ := a
    obtain ⟨y, sumDef_200, w, b⟩ := b
    exact ⟨x * y, mul_pos x0 sumDef_200, y * u + x * w, by simp only [map_add, map_mul, map_natCast, a, b]; push_cast; ring⟩
  | mul_X f i a => exact a.imp fun M a => a.imp_right fun ⟨g, a⟩ => ⟨g * X i, by rw [map_mul, a, map_X, mul_assoc]⟩
theorem polynomial_rings_eq_of_mvpoly_poly_lem_782 (g : MvPolynomial σ ℤ) : mvpolyPolyDef_766 T (map (Int.castRingHom ℚ) g) = aeval T g :=
  RingHom.congr_fun (ringHom_ext' (f := (mvpolyPolyDef_766 T).comp (map (Int.castRingHom ℚ))) (g := mvpolyPolyDef_146 T) (RingHom.ext_int _ _)
    fun i => by simp [mvpolyPolyDef_146]) g
theorem polynomial_rings_lt_lem_270 {ι : Type} (s : Finset ι) (A : Subring L) {a : ι → L} (h : ∀ i, ∃ M : ℕ, 0 < M ∧ M * a i ∈ A) :
    ∃ M : ℕ, 0 < M ∧ ∀ i ∈ s, M * a i ∈ A := by
  choose M M0 h using h
  refine ⟨∏ i ∈ s, M i, Finset.prod_pos fun i _ => M0 i, fun i hi => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem M hi
  rw [e, Nat.cast_mul, mul_right_comm]
  exact mul_mem (h i) (natCast_mem _ c)
theorem polynomial_rings_exists_of_mvpoly_poly_lem_56 (f : MvPolynomial σ ℚ) : ∃ M : ℕ, 0 < M ∧ M * mvpolyPolyDef_766 T f ∈ (mvpolyPolyDef_146 T).range :=
  (mvpolyPolyMatrixDef_10 f).imp fun M h => h.imp_right fun ⟨g, e⟩ => ⟨g, ((polynomial_rings_eq_of_mvpoly_poly_lem_782 g).symm.trans (by rw [e, map_mul, map_natCast]))⟩
theorem polynomial_rings_lt_lem_218 {a : L} (h : a ∈ mvpolyPolyDef_588 T) : ∃ M : ℕ, 0 < M ∧ M * a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T := by
  obtain ⟨p, hp, e⟩ := mvpoly_poly_iff_lem_10.1 h
  obtain ⟨M, M0, hM⟩ := polynomial_rings_lt_lem_270 (Finset.range p.natDegree) _ fun k => polynomial_rings_exists_of_mvpoly_poly_lem_56 (T := T) (p.coeff k)
  refine ⟨M, M0, artin_galois_mem_of_poly_coeff_lem_12 (p := (p.map (mvpolyPolyDef_766 T)).scaleRoots M) ((Polynomial.monic_scaleRoots_iff _).2 (hp.map _)) (fun k => ?_)
    (by rw [Polynomial.scaleRoots_eval_mul, Polynomial.eval_map, e, mul_zero])⟩
  rw [Polynomial.coeff_scaleRoots, hp.natDegree_map, Polynomial.coeff_map]
  rcases lt_trichotomy k p.natDegree with l | rfl | l
  · obtain ⟨g, hg⟩ := hM k (Finset.mem_range.2 l)
    rw [← Nat.sub_add_cancel (Nat.sub_pos_of_lt l), pow_succ, mul_comm, mul_assoc, ← hg]
    exact mul_mem (pow_mem (natCast_mem _ M) _) (artin_galois_mem_of_mvpoly_poly_lem_90 _ (artin_galois_mem_lem_346 T) g)
  · simpa [hp] using one_mem _
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt l, map_zero, zero_mul]; exact zero_mem _
theorem IsCoreArithmeticEqPred10 [Fintype σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {t : σ → F}
    (ht : AlgebraicIndependent ℚ t) : ∃ j : L →+* F, ∀ i, j (T i) = t i := by
  obtain ⟨φ, h⟩ := (CombinatoricsGraphNs720.tensorLiouvilleDef_12 σ L T hT F).1 t
  obtain ⟨j, e⟩ := polynomial_rings_exists_lem_518 hT φ (by rwa [_root_.funext h])
  exact ⟨j, fun i => (e _ (artin_galois_mem_lem_198 T i)).trans (h i)⟩
theorem polynomial_rings_eq_of_poly_lem_24 {a b : ℂ} (ha : IsIntegral ℤ a) (h : Polynomial.aeval b (minpoly ℤ a) = 0) : ∃ s : ℂ ≃+* ℂ, s b = a := by
  have i : IsIntegral ℚ a := ha.tower_top
  have := IntermediateField.adjoin.finiteDimensional i
  have r : Polynomial.aeval b (minpoly ℚ (IntermediateField.adjoin.powerBasis i).gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ha, Polynomial.aeval_map_algebraMap, h]
  obtain ⟨s, hs⟩ := (MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 (IntermediateField.adjoin ℚ {a}).toSubfield
    (Module.finBasis ℚ (IntermediateField.adjoin ℚ {a})).equivFun.injective.countable).1
      ((IntermediateField.adjoin.powerBasis i).lift b r).toRingHom
  exact ⟨s.symm, s.symm_apply_eq.2 ((hs (IntermediateField.adjoin.powerBasis i).gen).trans (PowerBasis.lift_gen _ b r)).symm⟩

structure MatrixLinearNs556 (κ : Type) where
  n : ℕ
  K : Type
  [artin_galois_mem_lem_526 : Field K]
  [submoduleDef_248 : CharZero K]
  [ac : IsAlgClosed K]
  j : K →+* ℂ
  x : Fin n → K
  ξ : κ → K
  M : ℕ
  bas : IsTranscendenceBasis ℚ x
  pos : 0 < M
  int : ∀ i, M * ξ i ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 x
  matrix_linear_eq_of_mvpoly_poly_lem_274 : ∀ i, M * x i ∈ (mvpolyPolyDef_146 ξ).range
attribute [instance] MatrixLinearNs556.artin_galois_mem_lem_526 MatrixLinearNs556.submoduleDef_248 MatrixLinearNs556.ac

theorem polynomial_rings_eq_of_mvpoly_poly_lem_614 {κ : Type} [Fintype κ] (P : Ideal (MvPolynomial κ ℚ)) [P.IsPrime] : ∃ G : MatrixLinearNs556 κ, RingHom.ker (mvpolyPolyDef_766 G.ξ) = P := by
  obtain ⟨n, g, g1, g2⟩ := exists_integral_inj_algHom_of_fg ℚ (MvPolynomial κ ℚ ⧸ P)
  obtain ⟨K, _, _, _, x, hx⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (x : Fin n → K),
      IsTranscendenceBasis ℚ x := by
    obtain ⟨K, _, a, _, x, hx⟩ := PolynomialRingsStruct212 ℚ n
    have := algebraRat.charZero K
    exact ⟨K, _, this, ‹_›, x, by convert hx using 1; exact Subsingleton.elim _ _⟩
  obtain ⟨ψ, hψ⟩ := CombinatoricsGraphNs720.combinatorics_graph_eq_of_inj_lem_4 _ _ K g.toRingHom (mvpolyPolyDef_766 x) g2 g1 hx.1
  have inj := inj_prop_lem_204 g2 ψ (hψ ▸ hx.1)
  obtain ⟨t, ht⟩ := (MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 ⊥ (Cardinal.mk_le_aleph0_iff.1 (Subfield.closure_empty (K := ℂ) ▸
    (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))).2 n
  obtain ⟨j, -⟩ := IsCoreArithmeticEqPred10 hx (ht.restrictScalars (R := ℚ) (algebraMap ℚ _).injective)
  have e : mvpolyPolyDef_766 (fun i => ψ (Ideal.Quotient.mk P (X i))) = ψ.comp (Ideal.Quotient.mk P) := inj_eq_of_mvpoly_poly_lem fun i => polynomial_rings_eq_lem_1112 i
  obtain ⟨M, M0, hM⟩ := polynomial_rings_lt_lem_270 Finset.univ _ fun i => polynomial_rings_lt_lem_218 (T := x) (a := ψ (Ideal.Quotient.mk P (X i)))
    (mvpoly_poly_iff_lem_10.2 (hψ ▸ polynomial_rings_prop_lem_774 ψ (g2 _)))
  obtain ⟨M', MatrixLinearNs328, hM'⟩ := polynomial_rings_lt_lem_270 (a := x) Finset.univ (mvpolyPolyDef_146 fun i => ψ (Ideal.Quotient.mk P (X i))).range fun i => by
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (g (X i))
    have : mvpolyPolyDef_766 (fun i => ψ (Ideal.Quotient.mk P (X i))) f = x i := by
      rw [e, RingHom.comp_apply, hf, ← polynomial_rings_eq_lem_1112 (T := x) i, ← hψ]; rfl
    exact this ▸ polynomial_rings_exists_of_mvpoly_poly_lem_56 f
  refine ⟨⟨n, K, j, x, fun i => ψ (Ideal.Quotient.mk P (X i)), M * M', hx, mul_pos M0 MatrixLinearNs328, fun i => ?_, fun i => ?_⟩, ?_⟩
  · rw [Nat.cast_mul, mul_right_comm]; exact mul_mem (hM i (Finset.mem_univ i)) (natCast_mem _ _)
  · rw [Nat.cast_mul, mul_assoc]; exact mul_mem (natCast_mem _ _) (hM' i (Finset.mem_univ i))
  · show RingHom.ker (mvpolyPolyDef_766 fun i => ψ (Ideal.Quotient.mk P (X i))) = P
    rw [e, RingHom.ker_comp_of_injective _ inj, Ideal.mk_ker]

theorem MatrixLinearNs556.artin_galois_le_lem_2152 {κ : Type} (G : MatrixLinearNs556 κ) (i : κ) : G.ξ i ∈ mvpolyPolyDef_588 G.x := polynomial_rings_mem_lem_74 G.pos (artin_galois_mem_lem_1018 (G.int i))
theorem MatrixLinearNs556.IsConvexMeasureExistsPred2 {κ : Type} (G : MatrixLinearNs556 κ) {s : κ → ℂ} (h : RingHom.ker (mvpolyPolyDef_766 G.ξ) ≤ RingHom.ker (mvpolyPolyDef_766 s)) :
    ∃ p : mvpolyPolyDef_588 G.x →+* ℂ, ∀ i, val p (G.ξ i) = s i := by
  obtain ⟨p, hp⟩ := CombinatoricsGraphNs720.ext _ (mvpolyPolyDef_588 G.x) ℂ ((mvpolyPolyDef_766 G.ξ).codRestrict _ (polynomial_rings_mem_of_mvpoly_poly_lem_4 _ G.artin_galois_le_lem_2152 (mvpoly_poly_mem_lem_24 _))) (mvpolyPolyDef_766 s) (fun a =>
    polynomial_rings_prop_of_inj_lem_30 (i := (mvpolyPolyDef_588 G.x).subtype) Subtype.val_injective ((artin_galois_iff_lem_806 (mvpolyPolyDef_766 G.ξ)).2 fun O hO => by
      have q : ∀ q : ℚ, (q : G.K) ∈ O := fun q => mvpoly_poly_mem_lem_316 (T := G.ξ) q ▸ hO _
      refine artin_galois_mem_lem_256.1 a.2 O (fun i => ?_) q
      obtain ⟨f, hf⟩ := G.matrix_linear_eq_of_mvpoly_poly_lem_274 i
      have := mul_mem (q (G.M : ℚ)⁻¹) (hf ▸ artin_galois_mem_of_mvpoly_poly_lem_90 O (fun i => polynomial_rings_eq_lem_1112 (T := G.ξ) i ▸ hO _) f : (G.M : G.K) * G.x i ∈ O)
      rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 G.pos.ne')] at this))
    fun f hf => h (congrArg Subtype.val hf)
  exact ⟨p, fun i => by
    rw [artin_galois_eq_lem_2930 p (G.artin_galois_le_lem_2152 i), ← polynomial_rings_eq_lem_1112 (T := s) i, ← hp]; exact congrArg p (Subtype.ext (polynomial_rings_eq_lem_1112 i).symm)⟩

theorem matrix_linear_eq_zero_lem_982 (core_arithmetic_eq_lem_22208 : IsPolynomialRingsExistsPred142) {κ : Type} [Fintype κ] {ζ : ℂ} (hζ : IsIntegral ℤ ζ) (o : κ) (𝒮 : Set (κ → ℂ)) (h_mem_hyp_212 : ∀ s ∈ 𝒮, s o = ζ)
    (h : MatrixLinearNs556 κ → MvPolynomial κ ℤ) (h0 : ∀ G, aeval G.ξ (h G) ≠ 0) : ∃ ℒ : Set (MatrixLinearNs556 κ), ℒ.Finite ∧
    (∀ G ∈ ℒ, G.j (G.ξ o) = ζ ∧ ∀ f : MvPolynomial κ ℤ, (∀ s ∈ 𝒮, aeval s f = 0) → aeval G.ξ f = 0) ∧
    ∀ s ∈ 𝒮, ∃ G ∈ ℒ, aeval s (h G) ≠ 0 ∧ ∃ p : mvpolyPolyDef_588 G.x →+* ℂ, ∀ i, val p (G.ξ i) = s i := by
  have key : ∀ P : Ideal (MvPolynomial κ ℚ), ∃ (f : MvPolynomial κ ℤ) (G : MatrixLinearNs556 κ), P.IsPrime → map (Int.castRingHom ℚ) f ∉ P ∧
      ((∀ s ∈ 𝒮, aeval s f = 0) ∨ f = h G ∧ RingHom.ker (mvpolyPolyDef_766 G.ξ) = P ∧ G.j (G.ξ o) = ζ ∧
        ∀ f : MvPolynomial κ ℤ, (∀ s ∈ 𝒮, aeval s f = 0) → aeval G.ξ f = 0) := fun P => by
    by_cases hP : P.IsPrime
    swap
    · exact ⟨0, (polynomial_rings_eq_of_mvpoly_poly_lem_614 ⊥).choose, fun a => (hP a).elim⟩
    obtain ⟨G, rfl⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_614 P
    by_cases! a : ∀ f : MvPolynomial κ ℤ, (∀ s ∈ 𝒮, aeval s f = 0) → aeval G.ξ f = 0
    · obtain ⟨s, hs⟩ := polynomial_rings_eq_of_poly_lem_24 hζ (b := G.j (G.ξ o)) (by
        have := a (Polynomial.aeval (X o) (minpoly ℤ ζ)) fun s b => by
          rw [← Polynomial.aeval_algHom_apply, aeval_X, h_mem_hyp_212 s b, minpoly.aeval]
        rw [← Polynomial.aeval_algHom_apply, aeval_X] at this
        exact (Polynomial.aeval_algHom_apply G.j.toIntAlgHom _ _).trans ((congrArg _ this).trans (map_zero _)))
      let G' : MatrixLinearNs556 κ := {G with j := s.toRingHom.comp G.j}
      exact ⟨h G', G', fun _ => ⟨fun e => h0 G' ((polynomial_rings_eq_of_mvpoly_poly_lem_782 _).symm.trans e), .inr ⟨rfl, rfl, hs, a⟩⟩⟩
    · obtain ⟨f, a, b⟩ := a
      exact ⟨f, G, fun _ => ⟨fun e => b ((polynomial_rings_eq_of_mvpoly_poly_lem_782 _).symm.trans e), .inl a⟩⟩
  choose f G key using key
  obtain ⟨t, t1, t2⟩ := core_arithmetic_eq_lem_22208 _ (fun P => map (Int.castRingHom ℚ) (f P)) fun P a => (key P a).1
  refine ⟨G '' {P ∈ t | ¬ ∀ s ∈ 𝒮, aeval s (f P) = 0}, (t.finite_toSet.sep _).image _, ?_, fun s a => ?_⟩
  · rintro _ ⟨P, ⟨a, b⟩, rfl⟩
    exact ((key P (t1 P a)).2.resolve_left b).2.2
  obtain ⟨P, b, c, d⟩ := t2 _ (RingHom.ker_isPrime (mvpolyPolyDef_766 s))
  replace d : aeval s (f P) ≠ 0 := fun e => d ((polynomial_rings_eq_of_mvpoly_poly_lem_782 _).trans e)
  obtain ⟨e1, e2, -⟩ := (key P (t1 P b)).2.resolve_left fun e => d (e s a)
  exact ⟨_, ⟨P, ⟨b, fun e => d (e s a)⟩, rfl⟩, e1 ▸ d, (G P).IsConvexMeasureExistsPred2 (e2.trans_le c)⟩

variable [Fintype σ] [IsAlgClosed L]
theorem finrank_card_le_lem_12 (hT : IsTranscendenceBasis ℚ T) {ι : Type} [Fintype ι] {x : ι → L} {R : Finset L}
    (h : ∀ (g : L ≃ₐ[CoreArithmeticNs98 T] L) i, g (x i) ∈ R) :
    Module.finrank (CoreArithmeticNs98 T) (IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range x)) ≤ R.card ^ Fintype.card ι := by
  classical
  have := hT.isAlgebraic_field
  have := polynomial_rings_finite_lem_2 (K := CoreArithmeticNs98 T) x
  rw [← AlgHom.card (CoreArithmeticNs98 T) _ L, ← Fintype.card_coe R, ← Fintype.card_fun]
  refine Fintype.card_le_of_injective (fun φ i => ⟨φ ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩,
    (artin_galois_eq_lem_4124 _ φ).elim fun g e => e _ ▸ h g i⟩) fun φ ψ e => IntermediateField.adjoin_algHom_ext _ ?_
  rintro _ ⟨i, rfl⟩
  exact congrArg Subtype.val (congrFun e i)
theorem card_le_lem_914 (hT : IsTranscendenceBasis ℚ T) {a : L} {R : Finset L} (h : ∀ g : L ≃ₐ[CoreArithmeticNs98 T] L, g a ∈ R) : deg_ne_lem T a ≤ R.card := by
  have := hT.isAlgebraic_field
  have := finrank_card_le_lem_12 hT (x := fun _ : Unit => a) fun g _ => h g
  rwa [Set.range_const, IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral a), Fintype.card_unit, pow_one] at this
theorem abelian_heights_le_lem_94 [Fintype τ] {w : τ → L} {W : Finset L} (h : ∀ (g : L ≃ₐ[CoreArithmeticNs98 T] L) i, g (w i) ∈ W) {p} {Y : ℕ} (hp : IsCoeffNatDegMvpolyLePred p Y) :
    ∃ R : Finset L, R.card ≤ W.card ^ Fintype.card τ * Y ∧ ∀ (g : L ≃ₐ[CoreArithmeticNs98 T] L) a, p.eval₂ (mvpolyPolyDef_146 w) a = 0 → g a ∈ R := by
  classical
  refine ⟨(Fintype.piFinset fun _ : τ => W).biUnion fun w' => (p.map (mvpolyPolyDef_146 w')).roots.toFinset,
    (Finset.card_biUnion_le_card_mul _ _ Y fun w' _ => (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (Polynomial.natDegree_map_le.trans hp.2.1))).trans_eq (by simp), fun g a e => Finset.mem_biUnion.2 ⟨fun i => g (w i),
      Fintype.mem_piFinset.2 (h g), Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hp.1.map _).ne_zero).2 ?_)⟩⟩
  have : mvpolyPolyDef_146 (fun i => g (w i)) = (g : L →+* L).comp (mvpolyPolyDef_146 w) := ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [mvpolyPolyDef_146]
  rw [Polynomial.IsRoot, Polynomial.eval_map, this]
  exact (Polynomial.hom_eval₂ p _ (g : L →+* L) a).symm.trans ((congrArg _ e).trans (map_zero _))
theorem polynomial_rings_prop_lem_168 (hT : IsTranscendenceBasis ℚ T) [Fintype τ] {w : τ → L} {p} {Y ν : ℕ} (hp : IsCoeffNatDegMvpolyLePred p Y) (h_lt_hyp_206 : 0 < ν)
    (hν : ν ≤ 2 ^ Y) (hw : ∀ i, CombinatoricsGraphNs186 T (ν * w i) Y) {a : L} (e : p.eval₂ (mvpolyPolyDef_146 w) a = 0) : CombinatoricsGraphNs186 T (ν ^ Y * a) (IsMvpolyPolyCoeffNeZeroPred Y) := by
  simpa using polynomial_rings_prop_of_mvpoly_poly_lem_1076 ArtinGaloisNs678.submoduleAbsDef_2 CoreArithmeticNs186.core_arithmetic_eq_lem_138 hT (N := 1) rfl hp.2.1 hp.1.coeff_natDegree one_ne_zero hp.2.2 h_lt_hyp_206 hν hw mvpoly_poly_coeff_mem_lem_16 (by simp)
    ((Polynomial.eval_map _ _).trans e)
theorem card_exists_lem_32 (Y : ℕ) : Y ≤ IsMvpolyPolyCoeffNeZeroPred Y := Nat.le_add_left _ _
theorem polynomial_rings_prop_of_card_lem_8 (hT : IsTranscendenceBasis ℚ T) [Fintype τ] {n : ℕ} {t : Fin n → L} {u : τ → L} {p q} {Y ν : ℕ} (hp : IsCoeffNatDegMvpolyLePred p Y)
    (hq : IsCoeffNatDegMvpolyLePred q Y) (h_lt_hyp_206 : 0 < ν) (hν : ν ≤ 2 ^ Y) (ht : ∀ i, CombinatoricsGraphNs186 T (t i) Y ∧ t i ∈ CoreArithmeticNs98 T) (hu : ∀ i, q.eval₂ (mvpolyPolyDef_146 t) (ν * u i) = 0) :
    ∃ R : Finset L, R.card ≤ ((n ^ n * Y) ^ Fintype.card τ * Y) ^ 2 ∧ ∀ a, p.eval₂ (mvpolyPolyDef_146 u) a = 0 → ν ^ IsMvpolyPolyCoeffNeZeroPred Y * a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T ∧
      ∀ b, p.eval₂ (mvpolyPolyDef_146 u) b = 0 → CombinatoricsGraphNs186 T (ν ^ IsMvpolyPolyCoeffNeZeroPred Y * (a - b)) (IsMvpolyPolyCoeffNeZeroPred (IsMvpolyPolyCoeffNeZeroPred Y) + 1) ∧ ∀ g : L ≃ₐ[CoreArithmeticNs98 T] L, g (ν ^ IsMvpolyPolyCoeffNeZeroPred Y * (a - b)) ∈ R := by
  classical
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38⟩ := abelian_heights_le_lem_94 (T := T) (w := t) (W := Finset.univ.image t) (fun g i =>
    Finset.mem_image.2 ⟨i, Finset.mem_univ i, (g.commutes ⟨_, (ht i).2⟩).symm⟩) hq
  obtain ⟨R, r1, r2⟩ := abelian_heights_le_lem_94 (T := T) (w := u) (W := W.image (· / ν)) (fun g i => Finset.mem_image.2 ⟨_, complexAnalyticDef_38 g _ (hu i), by
    rw [map_mul, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 h_lt_hyp_206.ne')]⟩) hp
  have z : ∀ a, p.eval₂ (mvpolyPolyDef_146 u) a = 0 → CombinatoricsGraphNs186 T (ν ^ IsMvpolyPolyCoeffNeZeroPred Y * a) (IsMvpolyPolyCoeffNeZeroPred (IsMvpolyPolyCoeffNeZeroPred Y)) := fun a => polynomial_rings_prop_lem_168 hT (polynomial_rings_eq_lem_1980 hp (card_exists_lem_32 Y)) h_lt_hyp_206
    (polynomial_rings_le_lem_1166 hν (card_exists_lem_32 Y)) fun i => by
      simpa using polynomial_rings_prop_lem_168 hT hq one_pos Nat.one_le_two_pow (fun i => by simpa using (ht i).1) (hu i)
  refine ⟨(R ×ˢ R).image fun x => ν ^ IsMvpolyPolyCoeffNeZeroPred Y * (x.1 - x.2), Finset.card_image_le.trans ?_, fun a e => ⟨(z a e).1, fun b e' =>
    ⟨mul_sub (ν ^ IsMvpolyPolyCoeffNeZeroPred Y : L) a b ▸ ((z a e).core_arithmetic_prop_lem_12 (z b e')).mono (Nat.le_succ _) (by rw [pow_succ]; linarith), fun g =>
      Finset.mem_image.2 ⟨(g a, g b), Finset.mem_product.2 ⟨r2 g a e, r2 g b e'⟩, by simp⟩⟩⟩⟩
  rw [Finset.card_product, ← sq]
  refine Nat.pow_le_pow_left (r1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Finset.card_image_le.trans (abelianHeightsDef_260.trans
    (Nat.mul_le_mul_right _ ?_))) _))) _
  rw [Fintype.card_fin]
  exact Nat.pow_le_pow_left (Finset.card_image_le.trans (by simp)) _

end PureShimura.H.PolynomialRingsNs2178
