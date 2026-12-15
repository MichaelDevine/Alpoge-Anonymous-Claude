import Proofs.PolynomialRings.ArtinGaloisNs678PolynomialRingsLt
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 coreArithmeticDef_2886 IsCardExistsPred94 CoreArithmeticNs1746 AbelianHeightsNs314 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 mvpolyPolyMvpolyDef_4 mvpolyPolyDef_574 IsCardExistsPred20 MatrixLinearNs118 convex_measure_eq_lem_4730 ArtinGaloisClosureNs tensor_liouville_le_lem_2 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28 mvpoly_poly_le_lem_312 witt_subspace_mem_lem_138)
variable {g r M m n : ℕ}
open MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs1260 MvPolynomial

section
variable {G : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (WittSubspaceNs134 G d e)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint G)}
theorem complex_analytic_eq_zero_of_analytic_cont_lem (hC : MatrixLinearNs1428.CardZmodStruct) (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (hc : AnalyticMvpolyPolyStruct h S Γ) (hS : IsConnected S) : IsDomain (CombinatoricsGraphNs1064 S) := by
  obtain ⟨p₀, hp₀⟩ := hS.nonempty
  haveI : Nontrivial (CombinatoricsGraphNs1064 S) := (polynomialRingsDef_784 ⟨p₀, hp₀⟩).domain_nontrivial
  haveI : NoZeroDivisors (CombinatoricsGraphNs1064 S) := ⟨fun {a b} hab => by
    obtain ⟨F, hF, IsArtinGaloisLtPred82⟩ := a.2
    obtain ⟨G', hG, h_le_hyp_10430⟩ := b.2
    refine or_iff_not_imp_left.2 fun ha => mvpoly_poly_mem_lem_46 fun q => (h_le_hyp_10430 q).trans ?_
    obtain ⟨p, hp⟩ : ∃ p : S, F p ≠ 0 := by
      by_contra hn
      push Not at hn
      exact ha (mvpoly_poly_mem_lem_46 fun p => (IsArtinGaloisLtPred82 p).trans (hn p))
    obtain ⟨r, hr, 𝓑, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hc.loc p.1.1 (hc.mem _ p.2).1
    obtain ⟨γ, hγ, s, hs', e⟩ := polynomial_rings_eq_lem_4406 _ p.2 (mem_ball_self hr)
    have c0 : ContinuousAt s p.1.1 := ((mvpoly_poly_eq_lem_1986 s hs').1 _ (mem_ball_self hr)).continuousAt
    have c1 : ContinuousAt (fun w => IsAbsEqPred26 γ (s w)) p.1.1 :=
      (ContinuousAt.comp (g := complexAnalyticDef_36 γ) (f := fun w => (s w).1)
        ((h_step_hyp_16924 G _).2 γ ((hc.mem _ ((mvpoly_poly_eq_lem_1986 s hs').2 _ (mem_ball_self hr))).2 γ hγ)).1.continuousAt c0.fst).prodMk c0.snd
    have c2 : Tendsto (fun w => (w, IsAbsEqPred26 γ (s w))) (𝓝 p.1.1) (𝓝 p.1) := by
      have := continuousAt_id.prodMk c1
      rwa [ContinuousAt, ← e] at this
    refine hC G d _ h S Γ hc hS.isPreconnected G' (fun p hp => (hG p hp).restrictScalars) ⟨_, _, c1, ?_⟩ q q.2
    filter_upwards [ball_mem_nhds _ hr, c2.eventually ((hF _ p.2).continuousAt.eventually_ne hp)] with w h1 h2
    have hm := hc.schemes_curves_eq_lem_248 γ hγ _ ((mvpoly_poly_eq_lem_1986 s hs').2 w h1)
    have := congrArg (polynomialRingsDef_784 ⟨_, hm⟩) hab
    rw [map_mul, map_zero] at this
    exact ⟨hm, (h_le_hyp_10430 ⟨_, hm⟩).symm.trans ((mul_eq_zero.1 this).resolve_left fun h0 => h2 ((IsArtinGaloisLtPred82 ⟨_, hm⟩).symm.trans h0))⟩⟩
  exact NoZeroDivisors.to_isDomain _

theorem polynomial_rings_exists_lem_104 (hC : MatrixLinearNs1428.CardZmodStruct) (hc : AnalyticMvpolyPolyStruct h S Γ) (hS : IsConnected S) {ι : Type} [Countable ι] (F : ι → CombinatoricsGraphNs1064 S)
    (hF : ∀ p : S, ∃ i, polynomialRingsDef_784 p (F i) = 0) : ∃ i, F i = 0 := by
  obtain ⟨p, hp⟩ := hS.nonempty
  obtain ⟨r, hr, 𝓑, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hc.loc p.1 (hc.mem _ hp).1
  obtain ⟨-, -, s, hs, -⟩ := polynomial_rings_eq_lem_4406 _ hp (mem_ball_self hr)
  obtain ⟨s1, s2⟩ := mvpoly_poly_eq_lem_1986 s hs
  choose F' a1 a2 using fun i => (F i).2
  have sub : closedBall p.1 (r / 2) ⊆ ball p.1 r := closedBall_subset_ball (half_lt_self hr)
  have deriv_norm_integral_le_lem_2 := dense_iUnion_interior_of_closed (f := fun o : Option ι => o.elim (ball p.1 (r / 2))ᶜ fun i =>
      closedBall p.1 (r / 2) ∩ (fun w => F' i (w, s w)) ⁻¹' {0}) (by
    rintro (_ | i)
    · exact isOpen_ball.isClosed_compl
    · exact ContinuousOn.preimage_isClosed_of_isClosed (fun w hw => (ContinuousAt.comp (g := F' i)
        (f := fun w => (w, s w)) (a1 i _ (s2 w (sub hw))).continuousAt
        (continuousAt_id.prodMk (s1 w (sub hw)).continuousAt)).continuousWithinAt) isClosed_closedBall isClosed_singleton)
    (Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 (by
      by_cases hw : w ∈ ball p.1 (r / 2)
      · obtain ⟨i, hi⟩ := hF ⟨_, s2 w (sub (ball_subset_closedBall hw))⟩
        exact ⟨some i, ball_subset_closedBall hw, (a2 i _).symm.trans hi⟩
      · exact ⟨none, hw⟩))
  obtain ⟨w, h1, h2⟩ := deriv_norm_integral_le_lem_2.exists_mem_open isOpen_ball (nonempty_ball.2 (half_pos hr) : (ball p.1 (r / 2)).Nonempty)
  obtain ⟨_ | i, h3⟩ := Set.mem_iUnion.1 h1
  · exact (interior_subset h3 h2).elim
  refine ⟨i, mvpoly_poly_mem_lem_46 fun q => (a2 i q).trans (hC G d _ h S Γ hc hS.isPreconnected (F' i)
    (fun p hp => (a1 i p hp).restrictScalars) ⟨w, s, (s1 w (sub (ball_subset_closedBall h2))).continuousAt, ?_⟩ q q.2)⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 h3] with w' h4 using ⟨s2 w' (sub h4.1), h4.2⟩
end

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] {I : MatrixLinearNs1768 g r M m} {c₀ : MatrixLinearNs1568 g M} {T : Fin (n + 1) → 𝕃}
  {ξ : Fin m → 𝕃} {c Y : ℕ} {MatrixLinearNs904 : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint (SchemesCurvesNs400 g r))}
  {ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint (g + r)}
theorem polynomial_rings_prop_lem_488 (val_fld_1272 : MvpolyPolyIdealStruct116) (hP1 : F.PolynomialRingsNs244) (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (artin_galois_le_lem_818 : IsMatrixLinearIffPred48) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (hA : IsArtinGaloisExistsPred200) (lw : Lw g M)
    (hT : IsTranscendenceBasis ℚ T) (hξ : ∀ i, ξ i ∈ mvpolyPolyDef_588 T) (polynomial_rings_iff_lem_290 : CoreArithmeticNs1612 I c₀ T ξ c Y MatrixLinearNs904 𝒮 Γ ρ) (G : CoreArithmeticNs3620 g r 𝕃) {l e : ℕ}
    (hl : 0 < l) (hU : ∀ a, MatrixLinearNs2108 l a → T 0 ^ e * G.U l a ∈ mvpolyPolyDef_588 T ∧ T 0 ^ e * G.U' l a ∈ mvpolyPolyDef_588 T)
    (root : ∀ k, G.j (G.ζ l k) = coreArithmeticDef_2886 (2 * l) k) (mvpoly_poly_submodule_exists_lem_6 : ∀ p ∈ 𝒮, ∃ φ : mvpolyPolyDef_588 T →+* ℂ, CoreArithmeticNs1252 G c₀ e l T ξ (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) (s : 𝕃 ≃ₐ[CoreArithmeticNs98 T] 𝕃) (hs : ∀ a, IsAlgebraic ℚ a → s a = a) :
    ∃ p ∈ 𝒮, CoreArithmeticNs1252 G c₀ e l T ξ (fun a => G.j (s a)) p := by
  classical
  have hM := polynomial_rings_lt_lem_180 lw
  haveI : NeZero (32 * l ^ 2 * M ^ 2) := ⟨by positivity⟩
  let x : Fin m ⊕ Bool × {a : ArtinGaloisFramesNs (g + r) // MatrixLinearNs2108 l a} → 𝕃 := Sum.elim ξ fun k => T 0 ^ e * cond k.1 (G.U' l k.2) (G.U l k.2)
  let f : ℂ → TensorLiouvilleUltraNs (SchemesCurvesNs400 g r) (Fin m) → Fin m ⊕ Bool × {a : ArtinGaloisFramesNs (g + r) // MatrixLinearNs2108 l a} → ℂ := fun w q =>
    Sum.elim q.2 fun k => w ^ e * matrix_linear_le_lem_562 l c₀ (norm_abs_exists_lem_4 k.1 q.1) k.2
  have hx : ∀ k, x k ∈ mvpolyPolyDef_588 T := by
    rintro (i | ⟨_ | _, a⟩)
    exacts [hξ i, (hU a a.2).1, (hU a a.2).2]
  let cls : Γ → Bool → AbelianHeightsNs14 (g + r) (ZMod (32 * l ^ 2 * M ^ 2)) := fun γ b => (ρ b γ).1.map Int.cast
  have h_mem_hyp_1784 : ∀ γ δ : Γ, cls γ = cls δ → ∀ w, ∀ p ∈ 𝒮, f w (IsAbsEqPred26 γ.1 p.2) = f w (IsAbsEqPred26 δ.1 p.2) := by
    intro γ δ e' w p hp
    funext k
    rcases k with i | ⟨b, a⟩
    · simp only [f, Sum.elim_inl, IsAbsEqPred26]
    · have hq := polynomial_rings_iff_lem_290.IsNormLePred22.polynomial_rings_iff_lem_290.schemes_curves_eq_lem_248 δ.1 δ.2 p hp
      have hp' := polynomial_rings_ne_zero_lem_224 polynomial_rings_iff_lem_290 b hq
      obtain ⟨-, -, _, h1⟩ := hA g r M lw c₀ (ρ b (γ * δ⁻¹)) (polynomial_rings_iff_lem_290.st b _).1 (polynomial_rings_mem_lem_370 polynomial_rings_iff_lem_290 b _)
      have h2 := (h1 _ hp'.1 hp'.2.1 l hl).2 (by rw [map_mul, map_inv]; exact polynomial_rings_prop_of_zmod_lem (congrFun e' b))
      have h3 := matrix_eq_lem_114 h_step_hyp_16924 polynomial_rings_iff_lem_290 (γ * δ⁻¹) δ hp
      rw [inv_mul_cancel_right] at h3
      show w ^ e * matrix_linear_le_lem_562 l c₀ (norm_abs_exists_lem_4 b (IsAbsEqPred26 γ.1 p.2).1) a = w ^ e * matrix_linear_le_lem_562 l c₀ (norm_abs_exists_lem_4 b (IsAbsEqPred26 δ.1 p.2).1) a
      rw [h3, polynomial_rings_eq_lem_264 h_step_hyp_16924 artin_galois_le_lem_818 polynomial_rings_iff_lem_290 (γ * δ⁻¹) hq b, h2]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ w : Fin (n + 1) → ℂ, eval w (rename (finSuccEquiv n).symm (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 MatrixLinearNs904))) =
      eval (mvpolyPolyDef_574 w) (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 MatrixLinearNs904)) := fun w => eval_rename _ _ _
  have h_step_hyp_22396 : ∀ w : Option (Fin n) → ℂ, mvpolyPolyDef_574 (fun i => w (finSuccEquiv n i)) = w := fun w =>
    (polynomial_rings_iff_lem_436.2 fun _ => rfl).symm
  let φ' : mvpolyPolyDef_588 T →+* ℂ := (G.j.comp (s : 𝕃 →+* 𝕃)).comp (mvpolyPolyDef_588 T).subtype
  have core_arithmetic_eq_lem_15176 : ∀ a ∈ mvpolyPolyDef_588 T, val φ' a = G.j (s a) := fun a ha => CurveReduction.artin_galois_eq_lem_2930 φ' ha
  obtain ⟨q, hq, e'⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_976 val_fld_1272 hP1 x hx G.j (rename (finSuccEquiv n).symm (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 MatrixLinearNs904)))
    {a | ∃ q, (mvpolyPolyDef_574 a.1, q) ∈ 𝒮 ∧ a.2 = f (a.1 0) q}
    (by
      obtain ⟨p, hp⟩ := polynomial_rings_iff_lem_290.IsNormLePred22.conn.nonempty
      exact ⟨(fun i => p.1 (finSuccEquiv n i), f _ p.2), p.2, by rwa [h_step_hyp_22396], rfl⟩)
    (fun a ⟨q, hq, _⟩ => by rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact (polynomial_rings_iff_lem_290.IsNormLePred22.polynomial_rings_iff_lem_290.mem _ hq).1)
    (fun polynomial_rings_lt_lem_158 h0 => by
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12] at h0
      obtain ⟨r', hr, 𝓑, matrix_linear_eq_lem_4104, h_le_hyp_13800, polynomial_rings_eq_lem_4406⟩ := polynomial_rings_iff_lem_290.IsNormLePred22.polynomial_rings_iff_lem_290.loc _ h0
      refine ⟨r', hr, Set.image2 (fun c t w => f (w 0) (IsAbsEqPred26 (Function.invFun cls c).1 (t (mvpolyPolyDef_574 w)))) Set.univ 𝓑,
        Set.finite_univ.image2 _ matrix_linear_eq_lem_4104, ?_, ?_⟩
      · rintro _ ⟨c, -, t, ht, rfl⟩
        have hm := fun w hw => (h_le_hyp_13800 t ht).2 (mvpolyPolyDef_574 w) (polynomial_rings_mem_lem_282 hr hw)
        have hm' := fun w hw => polynomial_rings_iff_lem_290.IsNormLePred22.polynomial_rings_iff_lem_290.schemes_curves_eq_lem_248 _ (Function.invFun cls c).2 _ (hm w hw)
        refine ⟨fun k w hw => DifferentiableAt.differentiableWithinAt ?_, fun w hw => ⟨_, hm' w hw, rfl⟩⟩
        have d0 : DifferentiableAt ℂ (mvpolyPolyDef_574 (n := n)) w := differentiableAt_pi.2 fun o => differentiableAt_apply _ _
        have d1 : DifferentiableAt ℂ (fun w => t (mvpolyPolyDef_574 w)) w :=
          ((h_le_hyp_13800 t ht).1 _ (polynomial_rings_mem_lem_282 hr hw)).differentiableAt.comp w d0
        have d2 : DifferentiableAt ℂ (fun w => complexAnalyticDef_36 (Function.invFun cls c).1 (t (mvpolyPolyDef_574 w)).1) w :=
          DifferentiableAt.comp (g := complexAnalyticDef_36 (Function.invFun cls c).1) (f := fun w => (t (mvpolyPolyDef_574 w)).1) w
            ((h_step_hyp_16924 _ _).2 _ ((polynomial_rings_iff_lem_290.IsNormLePred22.polynomial_rings_iff_lem_290.mem _ (hm w hw)).2 _ (Function.invFun cls c).2)).1.differentiableAt d1.fst
        rcases k with i | ⟨b, a⟩
        · exact differentiableAt_pi.1 d1.snd i
        · have d3 : DifferentiableAt ℂ (fun w => matrix_linear_le_lem_562 l c₀ (norm_abs_exists_lem_4 b (complexAnalyticDef_36 (Function.invFun cls c).1 (t (mvpolyPolyDef_574 w)).1)) a) w :=
            DifferentiableAt.comp (g := fun v => matrix_linear_le_lem_562 l c₀ (norm_abs_exists_lem_4 b v) a)
              (f := fun w => complexAnalyticDef_36 (Function.invFun cls c).1 (t (mvpolyPolyDef_574 w)).1) w
              (polynomial_rings_eq_lem_2018 mvpoly_poly_eq_lem_1986 b (polynomial_rings_ne_zero_lem_224 polynomial_rings_iff_lem_290 b (hm' w hw)).1 (polynomial_rings_ne_zero_lem_224 polynomial_rings_iff_lem_290 b (hm' w hw)).2.1 l a).differentiableAt d2
          have core_arithmetic_le_lem_3474 : DifferentiableAt ℂ (fun w : Fin (n + 1) → ℂ => w 0 ^ e) w := by fun_prop
          simp only [f, Sum.elim_inr, IsAbsEqPred26]
          exact core_arithmetic_le_lem_3474.fun_mul d3
      · rintro a ⟨q, hq, e⟩ ha
        obtain ⟨γ, hγ, t, ht, e'⟩ := polynomial_rings_eq_lem_4406 _ hq (polynomial_rings_mem_lem_282 hr ha)
        refine ⟨_, ⟨cls ⟨γ, hγ⟩, trivial, t, ht, rfl⟩, ?_⟩
        rw [e, show q = IsAbsEqPred26 γ (t (mvpolyPolyDef_574 a.1)) from e']
        exact h_mem_hyp_1784 ⟨γ, hγ⟩ (Function.invFun cls (cls ⟨γ, hγ⟩))
          (Function.invFun_eq (f := cls) ⟨⟨γ, hγ⟩, rfl⟩).symm _ (mvpolyPolyDef_574 a.1, t (mvpolyPolyDef_574 a.1)) ((h_le_hyp_13800 t ht).2 _ (polynomial_rings_mem_lem_282 hr ha)))
    (fun a ⟨q, hq, e⟩ => by
      obtain ⟨φ, ⟨u1, core_arithmetic_eq_lem_20322, -, u4⟩, hφ⟩ := mvpoly_poly_submodule_exists_lem_6 _ hq
      have e0 : ∀ i, a.1 i = val φ (T i) := fun i => (polynomial_rings_iff_lem_436.1 (rfl : mvpolyPolyDef_574 a.1 = mvpolyPolyDef_574 a.1) i).trans (polynomial_rings_iff_lem_436.1 u1 i).symm
      refine ⟨φ, hφ, Prod.ext (funext e0) (e.trans (funext ?_))⟩
      rw [e0]
      rintro (i | ⟨_ | _, b⟩)
      exacts [core_arithmetic_eq_lem_20322 i, (u4 b b.2).1.symm, (u4 b b.2).2.symm])
    φ' (fun b hb => by rw [core_arithmetic_eq_lem_15176 b (polynomial_rings_mem_lem_336 hb), hs b hb])
    (by
      have e1 : (eval (mvpolyPolyDef_574 fun i => val φ' (T i))).comp ((MvPolynomial.map (Int.castRingHom ℂ)).comp
          (rename (_root_.finSuccEquiv n) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] _).toRingHom) = G.j.comp (mvpolyPolyDef_146 T) :=
        ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [mvpolyPolyDef_574, mvpolyPolyDef_146, core_arithmetic_eq_lem_15176 _ (CurveReduction.artin_galois_mem_lem_198 T i), CurveReduction.artin_galois_eq_lem_5568]
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
      have h_lt_hyp_1466 : MatrixLinearNs904 ≠ 0 := fun h_lt_hyp_1466 => polynomial_rings_iff_lem_290.nd (by rw [h_lt_hyp_1466]; exact dvd_zero _)
      refine fun h0 => mul_ne_zero (X_ne_zero (0 : Fin (n + 1))) h_lt_hyp_1466 ?_
      refine CurveReduction.inj_eq_lem_172 hT.1 (G.j.injective ?_)
      rw [map_zero, map_zero]
      exact (DFunLike.congr_fun e1 (X 0 * MatrixLinearNs904)).symm.trans h0)
  have hz : ∀ k, IsAlgebraic ℚ (G.ζ l k) := fun k => (isAlgebraic_algHom_iff G.j.toRatAlgHom G.j.injective).1 (by
    show IsAlgebraic ℚ (G.j (G.ζ l k))
    rw [root]; exact polynomial_rings_eq_lem_6696 (by omega) k)
  have e0 := core_arithmetic_eq_lem_15176 _ (CurveReduction.artin_galois_mem_lem_198 T 0)
  refine ⟨_, hq, congrArg mvpolyPolyDef_574 (funext fun i => core_arithmetic_eq_lem_15176 _ (CurveReduction.artin_galois_mem_lem_198 T i)), fun i => ?_, fun k => ?_, fun a ha => ⟨?_, ?_⟩⟩
  · exact (congrFun e' (.inl i)).symm.trans (core_arithmetic_eq_lem_15176 _ (hξ i))
  · show G.j (s (G.ζ l k)) = _
    rw [hs _ (hz k), root]
  · exact (core_arithmetic_eq_lem_15176 _ (hU a ha).1).symm.trans ((congrFun e' (.inr (false, ⟨a, ha⟩))).trans (congrArg (· ^ e * _) e0))
  · exact (core_arithmetic_eq_lem_15176 _ (hU a ha).2).symm.trans ((congrFun e' (.inr (true, ⟨a, ha⟩))).trans (congrArg (· ^ e * _) e0))
end

theorem polynomial_rings_prop_lem_1672 (hC : MatrixLinearNs1428.CardZmodStruct) (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (hE : CurveReduction.IsMatrixExistsPred210) (val_fld_1272 : MvpolyPolyIdealStruct116) (hP1 : F.PolynomialRingsNs244) (artin_galois_le_lem_818 : IsMatrixLinearIffPred48) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (hA : IsArtinGaloisExistsPred200)
    (hi : IsValAbsSumExistsPred) : IsArtinGaloisExistsPred150 := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C' t S X₀ Z T ξ ev N c Y MatrixLinearNs904 𝒮 Γ ρ D polynomial_rings_iff_lem_290 p₀ hp₀ hind
  classical
  haveI := complex_analytic_eq_zero_of_analytic_cont_lem hC h_step_hyp_16924 polynomial_rings_iff_lem_290.IsNormLePred22.polynomial_rings_iff_lem_290 polynomial_rings_iff_lem_290.IsNormLePred22.conn
  have hT := D.mod.basis
  have hξ := mvpoly_poly_mem_lem_20 D
  obtain ⟨e₀, he₀⟩ := abs_sum_le_lem_180 hi lw D polynomial_rings_iff_lem_290
  let W : Fin (n + 1) → CombinatoricsGraphNs1064 𝒮 := fun i => polynomialRingsDef_468 (fun p => p.1 (finSuccEquiv n i)) fun p _ =>
    ((ContinuousLinearMap.proj (finSuccEquiv n i)).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  let core_arithmetic_eq_lem_13294 : MvPolynomial (Fin (n + 1)) ℚ →+* CombinatoricsGraphNs1064 𝒮 := eval₂Hom ((IsAbelianHeightsLePred24 𝒮).comp (algebraMap ℚ ℂ)) W
  have h_step_hyp_29518 : ∀ p : 𝒮, (polynomialRingsDef_784 p).comp core_arithmetic_eq_lem_13294 = mvpolyPolyDef_766 fun i => p.1.1 (finSuccEquiv n i) := fun p => inj_eq_of_mvpoly_poly_lem fun i => by
    rw [polynomial_rings_eq_lem_1112, RingHom.comp_apply, eval₂Hom_X']; rfl
  have int : ∀ b : CombinatoricsGraphNs1064 𝒮, (∀ p : 𝒮, polynomialRingsDef_784 p b ∈ mvpolyPolyDef_588 p.1.1) → core_arithmetic_eq_lem_13294.IsIntegralElem b := fun b hb => by
    have c1 : Countable (MvPolynomial (Fin (n + 1)) ℚ) := Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp))
    have c2 : Countable (Polynomial (MvPolynomial (Fin (n + 1)) ℚ)) := Cardinal.mk_le_aleph0_iff.1
      (Polynomial.cardinalMk_le_max.trans (by simp))
    obtain ⟨P, hP⟩ := polynomial_rings_exists_lem_104 hC polynomial_rings_iff_lem_290.IsNormLePred22.polynomial_rings_iff_lem_290 polynomial_rings_iff_lem_290.IsNormLePred22.conn (ι := {P : Polynomial (MvPolynomial (Fin (n + 1)) ℚ) // P.Monic})
      (fun P => P.1.eval₂ core_arithmetic_eq_lem_13294 b) fun p => by
        obtain ⟨P, h1, h2⟩ := mvpoly_poly_iff_lem_10.1 (CurveReduction.artin_galois_mem_lem_256.2 fun O h1 h2 => CurveReduction.artin_galois_mem_lem_256.1 (hb p) O
          (fun o => by simpa using h1 ((finSuccEquiv n).symm o)) h2 : polynomialRingsDef_784 p b ∈ mvpolyPolyDef_588 fun i => p.1.1 (finSuccEquiv n i))
        exact ⟨⟨P, h1⟩, by rw [Polynomial.hom_eval₂, h_step_hyp_29518, h2]⟩
    exact ⟨P.1, P.2, hP⟩
  have IsPolynomialRingsLtPred158 : ∀ i, core_arithmetic_eq_lem_13294.IsIntegralElem (W i) := fun i => int _ fun p => CurveReduction.artin_galois_mem_lem_198 p.1.1 _
  have iC : ∀ z, IsAlgebraic ℚ z → core_arithmetic_eq_lem_13294.IsIntegralElem (IsAbelianHeightsLePred24 𝒮 z) := fun z hz => int _ fun _ => polynomial_rings_mem_lem_336 hz
  let matrixDerivDef_4 : Fin m → CombinatoricsGraphNs1064 𝒮 := fun i => polynomialRingsDef_468 (fun p => p.2.2 i) fun p _ =>
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))).analyticAt p
  have iX : ∀ i, core_arithmetic_eq_lem_13294.IsIntegralElem (matrixDerivDef_4 i) := fun i => int _ fun p => (mvpoly_poly_eq_lem_2044 D polynomial_rings_iff_lem_290 p.2).2.1 i
  let U : Bool → ℕ → ArtinGaloisFramesNs (g + r) → CombinatoricsGraphNs1064 𝒮 := fun b L a => polynomialRingsDef_468 (fun p => matrix_linear_le_lem_562 L c₀ (norm_abs_exists_lem_4 b p.2.1) a) fun p hp =>
    AnalyticAt.comp (g := fun v => matrix_linear_le_lem_562 L c₀ (norm_abs_exists_lem_4 b v) a) (f := fun p : TM g r n m => p.2.1)
      (polynomial_rings_eq_lem_2018 mvpoly_poly_eq_lem_1986 b (polynomial_rings_ne_zero_lem_224 polynomial_rings_iff_lem_290 b hp).1 (polynomial_rings_ne_zero_lem_224 polynomial_rings_iff_lem_290 b hp).2.1 L a) (analyticAt_fst.comp analyticAt_snd)
  have combinatoricsGraphDef_120 : ∀ b L a E (p : 𝒮), polynomialRingsDef_784 p (W 0 ^ E * U b L a) = p.1.1 (finSuccEquiv n 0) ^ E * matrix_linear_le_lem_562 L c₀ (norm_abs_exists_lem_4 b p.1.2.1) a :=
    fun b L a E p => by rw [map_mul, map_pow]; rfl
  have iU : ∀ b (L k E : ℕ) (a : ArtinGaloisFramesNs (g + r)), 0 < L → ∑ i, |a (.inr (Fin.natAdd g i))| ≤ 4 * L * k → e₀ k ≤ E →
      core_arithmetic_eq_lem_13294.IsIntegralElem (W 0 ^ E * U b L a) := fun b L k E a h1 h2 h3 => int _ fun p => by
    rw [combinatoricsGraphDef_120, finSuccEquiv_zero]; exact he₀ p p.2 b L k E a h1 h2 (.inr h3)
  obtain ⟨h_le_hyp_8720, φ₀, e1, e2⟩ := polynomial_rings_iff_lem_290.matrix_linear_nonempty_lem_12 p₀ hp₀
  have h_inj_hyp_40 : AlgebraicIndependent ℚ fun i => p₀.1 (finSuccEquiv n i) := hind.comp _ (finSuccEquiv n).injective
  obtain ⟨j, hj⟩ := polynomial_rings_exists_lem_518 hT φ₀ (by rw [funext (polynomial_rings_iff_lem_436.1 e1)]; exact h_inj_hyp_40)
  have h_step_hyp_26426 : ∀ i, j (T i) = p₀.1 (finSuccEquiv n i) := fun i => (hj _ (CurveReduction.artin_galois_mem_lem_198 T i)).trans (polynomial_rings_iff_lem_436.1 e1 i)
  have h_eq_hyp_3244 : ∀ i, j (ξ i) = p₀.2.2 i := fun i => (hj _ (hξ i)).trans (e2 i).symm
  obtain ⟨h1, h2⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_1058 hE hT.1 core_arithmetic_eq_lem_13294 (polynomialRingsDef_784 ⟨p₀, hp₀⟩) j (by
    rw [h_step_hyp_29518]; exact inj_eq_of_mvpoly_poly_lem fun i => by rw [polynomial_rings_eq_lem_1112, RingHom.comp_apply, polynomial_rings_eq_lem_1112, h_step_hyp_26426])
  have polynomial_rings_lt_lem_158 : p₀.1 (finSuccEquiv n 0) ≠ 0 := by rw [finSuccEquiv_zero]; exact polynomial_rings_ne_zero_lem_406 polynomial_rings_iff_lem_290 hp₀
  have polynomial_rings_le_lem_1728 : ∀ (L : ℕ) k, ∃ z : 𝕃, 0 < L → z ∈ mvpolyPolyDef_588 T ∧ j z = coreArithmeticDef_2886 (2 * L) k := fun L k => by
    by_cases hL : 0 < L
    · obtain ⟨z, hz⟩ := h1 _ (iC _ (polynomial_rings_eq_lem_6696 (by omega : 0 < 2 * L) k))
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => (hL h).elim⟩
  have artin_galois_iff_of_mvpoly_poly_lem_62 : ∀ b (L : ℕ) a, ∃ z : 𝕃, 0 < L → j z = matrix_linear_le_lem_562 L c₀ (norm_abs_exists_lem_4 b p₀.2.1) a := fun b L a => by
    by_cases hL : 0 < L
    · have nn : 0 ≤ ∑ i, |a (.inr (Fin.natAdd g i))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      obtain ⟨z, -, hz⟩ := h1 _ (iU b L (∑ i, |a (.inr (Fin.natAdd g i))|).toNat _ a hL (by
        rw [Int.toNat_of_nonneg nn]; exact le_mul_of_one_le_left nn (by omega)) le_rfl)
      exact ⟨z / T 0 ^ _, fun _ => by rw [map_div₀, hz, combinatoricsGraphDef_120, map_pow, h_step_hyp_26426, mul_div_cancel_left₀ _ (pow_ne_zero _ polynomial_rings_lt_lem_158)]⟩
    · exact ⟨0, fun h => (hL h).elim⟩
  choose IsArtinGaloisMemPred14 matrix_linear_mem_lem_1776 using polynomial_rings_le_lem_1728
  choose V v1 using artin_galois_iff_of_mvpoly_poly_lem_62
  let G : CoreArithmeticNs3620 g r 𝕃 := ⟨IsArtinGaloisMemPred14, V false, V true, j, norm_abs_exists_lem_4 false p₀.2.1, norm_abs_exists_lem_4 true p₀.2.1⟩
  refine ⟨G, e₀ r, ⟨by rw [show (fun i => G.j (ξ i)) = p₀.2.2 from funext h_eq_hyp_3244]; exact h_le_hyp_8720,
    fun L hL => ⟨fun k => (matrix_linear_mem_lem_1776 L k hL.pos).2, fun a => ⟨v1 false L a hL.pos, v1 true L a hL.pos⟩⟩⟩, rfl, rfl,
    polynomial_rings_iff_lem_436.2 h_step_hyp_26426, fun L hL e he => ?_⟩
  have hasDerivDef_10 : ∀ b a, j (T 0 ^ e * V b L a) = polynomialRingsDef_784 ⟨p₀, hp₀⟩ (W 0 ^ e * U b L a) := fun b a => by
    rw [combinatoricsGraphDef_120, map_mul, map_pow, h_step_hyp_26426, v1 b L a hL.pos]
  have idealDef_208 := fun b a (ha : MatrixLinearNs2108 L a) => iU b L r e a hL.pos (abs_sum_le_lem_232 ha) he
  have sumZmodDef_22 : ∀ b a, MatrixLinearNs2108 L a → T 0 ^ e * V b L a ∈ mvpolyPolyDef_588 T := fun b a ha => by
    obtain ⟨z, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := h1 _ (idealDef_208 b a ha)
    rwa [← j.injective (core_arithmetic_exists_lem_182.trans (hasDerivDef_10 b a).symm)]
  have h3 : ∀ p ∈ 𝒮, ∃ φ : mvpolyPolyDef_588 T →+* ℂ, CoreArithmeticNs1252 G c₀ e L T ξ (val φ) p ∧ ∀ a, IsAlgebraic ℚ a → val φ a = G.j a := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := h2 (polynomialRingsDef_784 ⟨p, hp⟩)
    have k : ∀ b a, MatrixLinearNs2108 L a → val ψ (T 0 ^ e * V b L a) = val ψ (T 0) ^ e * matrix_linear_le_lem_562 L c₀ (norm_abs_exists_lem_4 b p.2.1) a := fun b a ha => by
      rw [hψ _ (idealDef_208 b a ha) _ (hasDerivDef_10 b a), combinatoricsGraphDef_120, hψ _ (IsPolynomialRingsLtPred158 0) _ (h_step_hyp_26426 0)]; rfl
    exact ⟨ψ, ⟨polynomial_rings_iff_lem_436.2 fun i => hψ _ (IsPolynomialRingsLtPred158 i) _ (h_step_hyp_26426 i), fun i => (hψ _ (iX i) _ (h_eq_hyp_3244 i)).symm,
      fun k => hψ _ (iC _ (polynomial_rings_eq_lem_6696 (by have := hL.pos; omega) k)) _ (matrix_linear_mem_lem_1776 L k hL.pos).2,
      fun a ha => ⟨k false a ha, k true a ha⟩⟩, fun a ha => hψ _ (iC (j a) (ha.algHom j.toRatAlgHom)) a rfl⟩
  refine ⟨fun p hp => (h3 p hp).imp fun _ h => h.1, fun p hp e' => ?_, polynomial_rings_prop_lem_488 val_fld_1272 hP1 h_step_hyp_16924 artin_galois_le_lem_818 mvpoly_poly_eq_lem_1986 hA lw hT hξ polynomial_rings_iff_lem_290 G hL.pos
    (fun a ha => ⟨sumZmodDef_22 false a ha, sumZmodDef_22 true a ha⟩) (fun k => (matrix_linear_mem_lem_1776 L k hL.pos).2) h3⟩
  obtain ⟨ψ, ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩, ha⟩ := h3 p hp
  obtain ⟨j', hj'⟩ := polynomial_rings_exists_lem_518 hT ψ (by rw [funext (polynomial_rings_iff_lem_436.1 u1), e']; exact h_inj_hyp_40)
  obtain ⟨s, hs⟩ := polynomial_rings_eq_lem_1838 hT j j' fun i => by rw [hj' _ (CurveReduction.artin_galois_mem_lem_198 T i), polynomial_rings_iff_lem_436.1 u1 i, e', h_step_hyp_26426]
  have k : ∀ a ∈ mvpolyPolyDef_588 T, j (s a) = val ψ a := fun a h => (hs a).trans (hj' a h)
  have linear_recurrence_eq_lem_476 := (k _ (CurveReduction.artin_galois_mem_lem_198 T 0)).symm
  exact ⟨s, fun a h => j.injective ((k a (polynomial_rings_mem_lem_336 h)).trans (ha a h)),
    polynomial_rings_iff_lem_436.2 fun i => (k _ (CurveReduction.artin_galois_mem_lem_198 T i)).trans (polynomial_rings_iff_lem_436.1 u1 i), fun i => (core_arithmetic_eq_lem_20322 i).trans (k _ (hξ i)).symm,
    fun i => (k _ (matrix_linear_mem_lem_1776 L i hL.pos).1).trans (wittMvpolyPolyDef_84 i),
    fun a h => ⟨(k _ (sumZmodDef_22 false a h)).trans ((u4 a h).1.trans (congrArg (· ^ e * _) linear_recurrence_eq_lem_476)),
      (k _ (sumZmodDef_22 true a h)).trans ((u4 a h).2.trans (congrArg (· ^ e * _) linear_recurrence_eq_lem_476))⟩⟩
end OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
