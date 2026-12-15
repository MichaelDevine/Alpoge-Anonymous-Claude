import Proofs.PolynomialRings.EComplexAnalyticEq
import Proofs.PolynomialRings.PolynomialRingsNs1260CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.E
open Matrix Complex MvPolynomial PureShimura.PolynomialRingsNs280 Filter Topology
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 CoreArithmeticNs1650 MatrixLinearNs1270 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated)
open MatrixLinearNs2372.ComplexAnalyticNs108 (PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 convex_measure_eq_lem_4730 mvpolyPolyDef_574 mvpolyPolyMvpolyDef_4 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28 ArtinGaloisClosureNs tensor_liouville_le_lem_2 mvpoly_poly_coeff_ne_zero_lem mvpoly_poly_le_lem_312)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)
open MatrixLinearNs2372.ComplexAnalyticNs108 MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs1260 Metric
open MatrixLinearNs2372.CurveReduction (IsMatrixExistsPred210 artin_galois_mem_lem_198 artin_galois_eq_lem_2930 artin_galois_eq_lem_5568 inj_eq_lem_172)

theorem artin_galois_eq_lem_10032 {R A κ : Type} [CommRing R] [CommRing A] (j : R →+* A) {x : κ → A} (hx : ∀ k, j.IsIntegralElem (x k))
    {p : Polynomial (MvPolynomial κ ℤ)} (hp : p.Monic) {a : A} (e : p.eval₂ (aeval x).toRingHom a = 0) :
    j.IsIntegralElem a := by
  letI := j.toAlgebra
  refine isIntegral_trans (A := integralClosure R A) a ⟨p.map (aeval fun k => ⟨x k, hx k⟩).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map, ← e]
  exact congrArg (p.eval₂ · a) (ringHom_ext' (RingHom.ext_int _ _) fun c => by simp)

theorem artin_galois_eq_lem_4852 (val_fld_1272 : MatrixLinearNs2372.MvpolyPolyIdealStruct116) (hP1 : MatrixLinearNs2372.F.PolynomialRingsNs244) (hX : AbelianHeightsNs16.IsAnalyticContNormExistsPred) {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {m n m₀ l Y Y' : ℕ} {ζ : ℂ} {I : CoreArithmeticNs30 C m}
    {g : CoreArithmeticNs1034} {Λ : CoreArithmeticNs428 C ζ m₀ l Y'} {R : CoreArithmeticInjNs2 D g} {L : Type} [Field L] [CharZero L] [IsAlgClosed L] {T : Fin (n + 1) → L}
    {ξ : Fin m → L} {J : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (MatrixLinearNs1090 g n m)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} (G : CoreArithmeticNs3620 Λ L)
    (hU : ∀ j a, G.U j a ∈ mvpolyPolyDef_588 T) (polynomial_rings_iff_lem_290 : CoreArithmeticNs1474 I ζ T ξ Y J R 𝒮 Γ) (mvpoly_poly_submodule_exists_lem_6 : ∀ p ∈ 𝒮, ∃ φ : mvpolyPolyDef_588 T →+* ℂ, IsPolynomialRingsPropPred40 I G T ξ R (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) (s : L ≃ₐ[CoreArithmeticNs98 T] L) (hs : ∀ a, IsAlgebraic ℚ a → s a = a) :
    ∃ p ∈ 𝒮, IsPolynomialRingsPropPred40 I G T ξ R (fun a => G.j (s a)) p := by
  classical
  obtain ⟨hT, hξ⟩ := polynomial_rings_iff_lem_290.bas
  let x : Fin m ⊕ Bool × Λ.A → L := Sum.elim ξ fun k => G.U k.1 k.2
  let f : TensorLiouvilleUltraNs g (Fin m) → Fin m ⊕ Bool × Λ.A → ℂ := fun q => Sum.elim q.2 fun k => Λ.U I.c₀ (R.pt k.1 q.1) k.2
  have hx : ∀ k, x k ∈ mvpolyPolyDef_588 T := Sum.forall.2 ⟨hξ, fun k => hU _ _⟩
  let cls : Γ → Bool → Λ.G := fun γ b => Λ.ι (R.ρ b γ)
  have h_mem_hyp_1784 : ∀ γ δ : Γ, cls γ = cls δ → ∀ p ∈ 𝒮, f (IsAbsEqPred26 γ.1 p.2) = f (IsAbsEqPred26 δ.1 p.2) := fun γ δ e p hp =>
    funext (Sum.forall.2 ⟨fun _ => rfl, fun k => congrFun ((polynomial_rings_eq_lem_7112 polynomial_rings_iff_lem_290 hp γ k.1).trans ((congrArg (Λ.absDef_436 ·⁻¹ _)
      (congrFun e k.1)).trans (polynomial_rings_eq_lem_7112 polynomial_rings_iff_lem_290 hp δ k.1).symm)) k.2⟩)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ w : Fin (n + 1) → ℂ, eval w (rename (finSuccEquiv n).symm (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J))) =
      eval (mvpolyPolyDef_574 w) (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J)) := fun w => eval_rename _ _ _
  have h_step_hyp_22396 : ∀ w : Option (Fin n) → ℂ, mvpolyPolyDef_574 (fun i => w (finSuccEquiv n i)) = w := fun w =>
    (polynomial_rings_iff_lem_436.2 fun _ => rfl).symm
  let φ' : mvpolyPolyDef_588 T →+* ℂ := (G.j.comp (s : L →+* L)).comp (mvpolyPolyDef_588 T).subtype
  have core_arithmetic_eq_lem_15176 : ∀ a ∈ mvpolyPolyDef_588 T, val φ' a = G.j (s a) := fun a ha => artin_galois_eq_lem_2930 φ' ha
  obtain ⟨q, hq, e⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_976 val_fld_1272 hP1 x hx G.j (rename (finSuccEquiv n).symm (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J)))
    {a | ∃ q, (mvpolyPolyDef_574 a.1, q) ∈ 𝒮 ∧ a.2 = f q}
    (by
      obtain ⟨p, hp⟩ := polynomial_rings_iff_lem_290.polynomial_rings_iff_lem_290.2.1.nonempty
      exact ⟨(fun i => p.1 (finSuccEquiv n i), f p.2), p.2, by rwa [h_step_hyp_22396], rfl⟩)
    (fun a ⟨q, hq, _⟩ => by rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact (polynomial_rings_iff_lem_290.polynomial_rings_iff_lem_290.1.mem _ hq).1)
    (fun polynomial_rings_lt_lem_158 h0 => by
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12] at h0
      obtain ⟨r, hr, 𝓑, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := polynomial_rings_iff_lem_290.polynomial_rings_iff_lem_290.1.loc _ h0
      refine ⟨r, hr, Set.image2 (fun c t w => f (IsAbsEqPred26 (Function.invFun cls c).1 (t (mvpolyPolyDef_574 w)))) Set.univ 𝓑,
        Set.finite_univ.image2 _ matrix_linear_eq_lem_4104, ?_, ?_⟩
      · rintro _ ⟨c, -, t, ht, rfl⟩
        have hm := fun w hw => (mvpoly_poly_eq_lem_1986 t ht).2 (mvpolyPolyDef_574 w) (polynomial_rings_mem_lem_282 hr hw)
        have hm' := fun w hw => polynomial_rings_iff_lem_290.polynomial_rings_iff_lem_290.1.schemes_curves_eq_lem_248 _ (Function.invFun cls c).2 _ (hm w hw)
        refine ⟨fun k w hw => DifferentiableAt.differentiableWithinAt ?_, fun w hw => ⟨_, hm' w hw, rfl⟩⟩
        have d0 : DifferentiableAt ℂ (mvpolyPolyDef_574 (n := n)) w := differentiableAt_pi.2 fun o => differentiableAt_apply _ _
        have d1 : DifferentiableAt ℂ (fun w => t (mvpolyPolyDef_574 w)) w :=
          ((mvpoly_poly_eq_lem_1986 t ht).1 _ (polynomial_rings_mem_lem_282 hr hw)).differentiableAt.comp w d0
        have d2 : DifferentiableAt ℂ (fun w => IsAbsEqPred26 (Function.invFun cls c).1 (t (mvpolyPolyDef_574 w))) w :=
          (DifferentiableAt.comp (g := complexAnalyticDef_36 (Function.invFun cls c).1) (f := fun w => (t (mvpolyPolyDef_574 w)).1) w
            ((ComplexAnalyticNs6.complex_analytic_mem_lem_50 g _).2 _ (polynomial_rings_mem_lem_94 polynomial_rings_iff_lem_290 (hm w hw))).1.differentiableAt d1.fst).prodMk d1.snd
        rcases k with i | ⟨b, a⟩
        · exact differentiableAt_pi.1 d2.snd i
        · exact DifferentiableAt.comp (g := fun v => Λ.U I.c₀ (R.pt b v) a) w
            (polynomial_rings_eq_lem_4038 hX R (polynomial_rings_mem_lem_94 polynomial_rings_iff_lem_290 (hm' w hw)) Λ ((polynomial_rings_iff_lem_290.matrix_linear_nonempty_lem_12 _ (hm' w hw)).1.2 b).2.1 a).differentiableAt d2.fst
      · rintro a ⟨q, hq, e⟩ ha
        obtain ⟨γ, hγ, t, ht, e'⟩ := polynomial_rings_eq_lem_4406 _ hq (polynomial_rings_mem_lem_282 hr ha)
        refine ⟨_, ⟨cls ⟨γ, hγ⟩, trivial, t, ht, rfl⟩, ?_⟩
        rw [e, show q = IsAbsEqPred26 γ (t (mvpolyPolyDef_574 a.1)) from e']
        exact h_mem_hyp_1784 ⟨γ, hγ⟩ (Function.invFun cls (cls ⟨γ, hγ⟩))
          (Function.invFun_eq (f := cls) ⟨⟨γ, hγ⟩, rfl⟩).symm (mvpolyPolyDef_574 a.1, t (mvpolyPolyDef_574 a.1)) ((mvpoly_poly_eq_lem_1986 t ht).2 _ (polynomial_rings_mem_lem_282 hr ha)))
    (fun a ⟨q, hq, e⟩ => by
      obtain ⟨φ, ⟨u1, core_arithmetic_eq_lem_20322, u4⟩, hφ⟩ := mvpoly_poly_submodule_exists_lem_6 _ hq
      refine ⟨φ, hφ, Prod.ext (funext fun i => ?_) (e.trans (funext ?_))⟩
      · exact (polynomial_rings_iff_lem_436.1 (rfl : mvpolyPolyDef_574 a.1 = mvpolyPolyDef_574 a.1) i).trans (polynomial_rings_iff_lem_436.1 u1 i).symm
      · exact Sum.forall.2 ⟨core_arithmetic_eq_lem_20322, fun k => (u4 _ _).symm⟩)
    φ' (fun b hb => by rw [core_arithmetic_eq_lem_15176 b (polynomial_rings_mem_lem_336 hb), hs b hb])
    (by
      have e1 : (eval (mvpolyPolyDef_574 fun i => val φ' (T i))).comp ((MvPolynomial.map (Int.castRingHom ℂ)).comp
          (rename (_root_.finSuccEquiv n) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] _).toRingHom) = G.j.comp (mvpolyPolyDef_146 T) :=
        ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [mvpolyPolyDef_574, mvpolyPolyDef_146, core_arithmetic_eq_lem_15176 _ (artin_galois_mem_lem_198 T i), artin_galois_eq_lem_5568]
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
      have h_lt_hyp_1466 : J ≠ 0 := fun h_lt_hyp_1466 => polynomial_rings_iff_lem_290.nd.1 (by rw [h_lt_hyp_1466]; exact dvd_zero _)
      refine fun h0 => mul_ne_zero (X_ne_zero (0 : Fin (n + 1))) h_lt_hyp_1466 ?_
      refine inj_eq_lem_172 hT.1 (G.j.injective ?_)
      rw [map_zero, map_zero]
      exact (DFunLike.congr_fun e1 (MvPolynomial.X 0 * J)).symm.trans h0)
  exact ⟨_, hq, congrArg mvpolyPolyDef_574 (funext fun i => core_arithmetic_eq_lem_15176 _ (artin_galois_mem_lem_198 T i)), fun i => (congrFun e (.inl i)).symm.trans (core_arithmetic_eq_lem_15176 _ (hξ i)),
    fun j a => (core_arithmetic_eq_lem_15176 _ (hU j a)).symm.trans (congrFun e (.inr (j, a)))⟩

theorem polynomial_rings_eq_lem_4332 (hC : ComplexAnalyticNs6.IsMvpolyPolyEqZeroPred20) (hX : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (hE : IsMatrixExistsPred210) (val_fld_1272 : MatrixLinearNs2372.MvpolyPolyIdealStruct116) (hP1 : MatrixLinearNs2372.F.PolynomialRingsNs244) : IsPolynomialRingsExistsPred454 := by
  refine fun D C ζ _ m n _ => ⟨0, fun L _ _ _ I T ξ Y J g R 𝒮 Γ m₀ l Y' Λ polynomial_rings_iff_lem_290 p₀ hp₀ hind => ?_⟩
  classical
  obtain ⟨hT, hξ⟩ := polynomial_rings_iff_lem_290.bas
  haveI : Nontrivial (PolynomialRingsNs1260.CombinatoricsGraphNs1064 𝒮) := (polynomialRingsDef_784 ⟨p₀, hp₀⟩).domain_nontrivial
  haveI : NoZeroDivisors (PolynomialRingsNs1260.CombinatoricsGraphNs1064 𝒮) := ⟨fun {a b} e =>
    let ⟨F, hF, IsArtinGaloisLtPred82⟩ := a.2
    let ⟨G, hG, h_le_hyp_10430⟩ := b.2
    (hC _ _ _ _ _ _ polynomial_rings_iff_lem_290.polynomial_rings_iff_lem_290.1 polynomial_rings_iff_lem_290.polynomial_rings_iff_lem_290.2.1.isPreconnected F G fun p k => ⟨hF p k, hG p k, (congrArg₂ (· * ·) (IsArtinGaloisLtPred82 ⟨p, k⟩)
      (h_le_hyp_10430 ⟨p, k⟩)).symm.trans (congrArg (polynomialRingsDef_784 ⟨p, k⟩) e)⟩).imp (fun h => mvpoly_poly_mem_lem_46 fun p => (IsArtinGaloisLtPred82 p).trans (h p p.2))
        fun h => mvpoly_poly_mem_lem_46 fun p => (h_le_hyp_10430 p).trans (h p p.2)⟩
  haveI := NoZeroDivisors.to_isDomain (PolynomialRingsNs1260.CombinatoricsGraphNs1064 𝒮)
  let W : Fin (n + 1) → PolynomialRingsNs1260.CombinatoricsGraphNs1064 𝒮 := fun i => polynomialRingsDef_468 (fun p => p.1 (finSuccEquiv n i)) fun p _ =>
    ((ContinuousLinearMap.proj (finSuccEquiv n i)).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  let core_arithmetic_eq_lem_13294 : MvPolynomial (Fin (n + 1)) ℚ →+* PolynomialRingsNs1260.CombinatoricsGraphNs1064 𝒮 := eval₂Hom ((IsAbelianHeightsLePred24 𝒮).comp (algebraMap ℚ ℂ)) W
  have h_step_hyp_29518 : ∀ p : 𝒮, (polynomialRingsDef_784 p).comp core_arithmetic_eq_lem_13294 = mvpolyPolyDef_766 fun i => p.1.1 (finSuccEquiv n i) := fun p => inj_eq_of_mvpoly_poly_lem fun i => by
    rw [polynomial_rings_eq_lem_1112, RingHom.comp_apply, eval₂Hom_X']; rfl
  have IsPolynomialRingsLtPred158 : ∀ i, core_arithmetic_eq_lem_13294.IsIntegralElem (W i) := fun i => by
    rw [← eval₂Hom_X' ((IsAbelianHeightsLePred24 𝒮).comp (algebraMap ℚ ℂ)) W i]; exact core_arithmetic_eq_lem_13294.isIntegralElem_map
  have iC : ∀ z, IsAlgebraic ℚ z → core_arithmetic_eq_lem_13294.IsIntegralElem (IsAbelianHeightsLePred24 𝒮 z) := fun z hz => by
    obtain ⟨q, hq, e⟩ := hz.isIntegral
    exact ⟨q.map MvPolynomial.C, hq.map _, by
      rw [Polynomial.eval₂_map, RingHom.ext_rat (core_arithmetic_eq_lem_13294.comp MvPolynomial.C) ((IsAbelianHeightsLePred24 𝒮).comp (algebraMap ℚ ℂ)), ← Polynomial.hom_eval₂, e,
        map_zero]⟩
  let matrixDerivDef_4 : Fin m → PolynomialRingsNs1260.CombinatoricsGraphNs1064 𝒮 := fun i => polynomialRingsDef_468 (fun p => p.2.2 i) fun p _ =>
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))).analyticAt p
  have iX : ∀ i, core_arithmetic_eq_lem_13294.IsIntegralElem (matrixDerivDef_4 i) := fun i => by
    obtain ⟨q, hq, e⟩ := mvpoly_poly_iff_lem_10.1 (hξ i)
    refine ⟨q, hq, mvpoly_poly_mem_lem_46 fun p => ?_⟩
    obtain ⟨-, φ, e1, e2⟩ := polynomial_rings_iff_lem_290.matrix_linear_nonempty_lem_12 p p.2
    rw [Polynomial.hom_eval₂, h_step_hyp_29518, map_zero, ← funext (polynomial_rings_iff_lem_436.1 e1), show polynomialRingsDef_784 p (matrixDerivDef_4 i) = val φ (ξ i) from e2 i]
    exact polynomial_rings_eq_zero_of_mvpoly_poly_lem_216 φ (hξ i) e
  let U : Bool → Λ.A → PolynomialRingsNs1260.CombinatoricsGraphNs1064 𝒮 := fun b a => polynomialRingsDef_468 (fun p => Λ.U I.c₀ (R.pt b p.2.1) a) fun p hp =>
    AnalyticAt.comp (g := fun v => Λ.U I.c₀ (R.pt b v) a) (polynomial_rings_eq_lem_4038 hX R (polynomial_rings_mem_lem_94 polynomial_rings_iff_lem_290 hp) Λ ((polynomial_rings_iff_lem_290.matrix_linear_nonempty_lem_12 p hp).1.2 b).2.1 a)
      (analyticAt_fst.comp analyticAt_snd)
  have iU : ∀ b a, core_arithmetic_eq_lem_13294.IsIntegralElem (U b a) := fun b a => by
    obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := Λ.small I.c₀
    refine artin_galois_eq_lem_10032 core_arithmetic_eq_lem_13294 (fun c => iX (I.u b c)) witt_subspace_eq_lem_336.1 (mvpoly_poly_mem_lem_46 fun p => ?_)
    obtain ⟨a1, a2, a3⟩ := (polynomial_rings_iff_lem_290.matrix_linear_nonempty_lem_12 p p.2).1.2 b
    rw [Polynomial.hom_eval₂, map_zero, ← core_arithmetic_exists_lem_182 _ a1 a2 a]
    exact congrArg (q.eval₂ · _) (ringHom_ext' (RingHom.ext_int _ _) fun c =>
      (congrArg (polynomialRingsDef_784 p) (aeval_X (fun c => matrixDerivDef_4 (I.u b c)) c)).trans ((a3 c).trans (aeval_X _ c).symm))
  obtain ⟨h_le_hyp_8720, φ₀, e1, e2⟩ := polynomial_rings_iff_lem_290.matrix_linear_nonempty_lem_12 p₀ hp₀
  have h_inj_hyp_40 : AlgebraicIndependent ℚ fun i => p₀.1 (finSuccEquiv n i) := hind.comp _ (finSuccEquiv n).injective
  obtain ⟨j, hj⟩ := polynomial_rings_exists_lem_518 hT φ₀ (by rw [funext (polynomial_rings_iff_lem_436.1 e1)]; exact h_inj_hyp_40)
  have h_step_hyp_26426 : ∀ i, j (T i) = p₀.1 (finSuccEquiv n i) := fun i => (hj _ (artin_galois_mem_lem_198 T i)).trans (polynomial_rings_iff_lem_436.1 e1 i)
  have h_eq_hyp_3244 : ∀ i, j (ξ i) = p₀.2.2 i := fun i => (hj _ (hξ i)).trans (e2 i).symm
  obtain ⟨h1, h2⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_1058 hE hT.1 core_arithmetic_eq_lem_13294 (polynomialRingsDef_784 ⟨p₀, hp₀⟩) j (by
    rw [h_step_hyp_29518]; exact inj_eq_of_mvpoly_poly_lem fun i => by rw [polynomial_rings_eq_lem_1112, RingHom.comp_apply, polynomial_rings_eq_lem_1112, h_step_hyp_26426])
  choose V v1 v2 using fun b a => h1 _ (iU b a)
  let G : CoreArithmeticNs3620 Λ L := ⟨V, j, (R.pt · p₀.2.1)⟩
  have h3 : ∀ p ∈ 𝒮, ∃ φ : mvpolyPolyDef_588 T →+* ℂ, IsPolynomialRingsPropPred40 I G T ξ R (val φ) p ∧ ∀ a, IsAlgebraic ℚ a → val φ a = G.j a := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := h2 (polynomialRingsDef_784 ⟨p, hp⟩)
    exact ⟨ψ, ⟨polynomial_rings_iff_lem_436.2 fun i => hψ _ (IsPolynomialRingsLtPred158 i) _ (h_step_hyp_26426 i), fun i => (hψ _ (iX i) _ (h_eq_hyp_3244 i)).symm,
      fun b a => hψ _ (iU b a) _ (v2 b a)⟩, fun a ha => hψ _ (iC (j a) (ha.algHom j.toRatAlgHom)) a rfl⟩
  refine ⟨G, ⟨?_, v2⟩, ⟨polynomial_rings_iff_lem_436.2 h_step_hyp_26426, fun i => (h_eq_hyp_3244 i).symm, v2⟩, fun p hp => (h3 p hp).imp fun _ => And.left,
    fun p hp e => ?_, artin_galois_eq_lem_4852 val_fld_1272 hP1 hX G v1 polynomial_rings_iff_lem_290 h3⟩
  · rw [show (fun i => G.j (ξ i)) = p₀.2.2 from funext h_eq_hyp_3244]; exact h_le_hyp_8720
  · obtain ⟨ψ, ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩, ha⟩ := h3 p hp
    obtain ⟨j', hj'⟩ := polynomial_rings_exists_lem_518 hT ψ (by rw [funext (polynomial_rings_iff_lem_436.1 u1), e]; exact h_inj_hyp_40)
    obtain ⟨s, hs⟩ := polynomial_rings_eq_lem_1838 hT j j' fun i => by rw [hj' _ (artin_galois_mem_lem_198 T i), polynomial_rings_iff_lem_436.1 u1 i, e, h_step_hyp_26426]
    have k : ∀ a ∈ mvpolyPolyDef_588 T, j (s a) = val ψ a := fun a h => (hs a).trans (hj' a h)
    exact ⟨s, fun a h => j.injective ((k a (polynomial_rings_mem_lem_336 h)).trans (ha a h)),
      polynomial_rings_iff_lem_436.2 fun i => (k _ (artin_galois_mem_lem_198 T i)).trans (polynomial_rings_iff_lem_436.1 u1 i), fun i => (core_arithmetic_eq_lem_20322 i).trans (k _ (hξ i)).symm,
      fun b a => (k _ (v1 b a)).trans (wittMvpolyPolyDef_84 b a)⟩

end PureShimura.H.E
