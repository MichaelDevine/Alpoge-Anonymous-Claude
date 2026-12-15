import Proofs.PolynomialRings.EIdealAbsExists
import Proofs.PolynomialRings.ESchemesCurvesNs922
import Proofs.ArtinGalois.IArtinGaloisNs678

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.E
open Matrix Complex MvPolynomial PureShimura.PolynomialRingsNs280 Filter Topology
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 CoreArithmeticNs1650 MatrixLinearNs1270 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated)
open MatrixLinearNs2372.ComplexAnalyticNs108 (PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 convex_measure_eq_lem_4730 mvpolyPolyDef_574 mvpolyPolyMvpolyDef_4 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28 ArtinGaloisClosureNs tensor_liouville_le_lem_2 mvpoly_poly_coeff_ne_zero_lem mvpoly_poly_le_lem_312)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)
open MatrixLinearNs2372.ComplexAnalyticNs108.I (PolynomialRingsNs852 PolynomialRingsNs1702 closed_eq_lem_10 artin_galois_mem_lem_56 norm_le_lem_1214 convex_measure_le_lem_1108 artin_galois_exists_of_mvpoly_poly_lem_70 artin_galois_prop_of_mvpoly_poly_lem_46 size mvpoly_poly_eq_lem_1306)
open MatrixLinearNs2372.MatrixLinearNs1428 (ComplexAnalyticNs60 zmodDef_250)
open MatrixLinearNs2372.CurveReduction (IsMatrixExistsPred210 artin_galois_mem_lem_24 artin_galois_eq_zero_lem_8 prod_mem_lem_162 mvpoly_poly_mem_lem_304 artin_galois_eq_zero_lem_6 artin_galois_mem_of_mvpoly_poly_lem_90)

theorem matrix_linear_eq_of_mvpoly_poly_lem {L : Type} [Field L] [CharZero L] [IsAlgClosed L] {m n X Z N : ℕ} {S : Fin m → ℂ} {T : Fin (n + 1) → L}
    {ξ : Fin m → L} {ev : mvpolyPolyDef_588 T →+* ℂ} (coreArithmeticDef_1672 : IsMatrixExistsPred210) (op : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct452) (h : ArtinGaloisNs80 S X Z T ξ ev N) {Q : ComplexAnalyticNs60 (Option (Fin n)) (Fin m)}
    (hQ : ∀ (φ : mvpolyPolyDef_588 T →+* ℂ) k, zmodDef_250 (Q.P k) (mvpolyPolyDef_574 fun i => val φ (T i)) (val φ (ξ k)) = 0) {i} {F : Set ℂ} (hF : F.Finite)
    (hi : ∀ φ : mvpolyPolyDef_588 T →+* ℂ, val φ (ξ i) ∈ F) : PolynomialRingsNs852 Q ({x | x.2 i = S i} ∩ PolynomialRingsNs1702 T ξ) := by
  classical
  have a1 := artin_galois_mem_lem_56 h
  refine ⟨(isClosed_eq (by fun_prop) continuous_const).inter (closed_eq_lem_10 coreArithmeticDef_1672 h), ?_, ?_, fun w₀ =>
    ⟨_, isCompact_closedBall 0 (2 ^ X * (‖w₀‖ + 1) ^ X), mem_of_superset (Metric.closedBall_mem_nhds w₀
      one_pos) ?_⟩⟩
  · rintro p ⟨-, φ, h1, h2⟩ k
    rw [h1, h2, hQ]
  · rintro ⟨w, s⟩ ⟨h0, φ, rfl, h2⟩ W hW
    obtain rfl : s = _ := funext h2
    filter_upwards [((by fun_prop : Continuous fun (w : Option (Fin n) → ℂ) k => w (finSuccEquiv n k)).tendsto'
      _ _ (by simp [mvpolyPolyDef_574])).eventually (op _ _ L T h.basis ξ φ a1 _ (inter_mem hW
        ((continuous_apply i).continuousAt.preimage_mem_nhds ((hF.diff (t := {S i})).isClosed.isOpen_compl.mem_nhds
          fun h => h.2 h0))))]
      with w ⟨ψ, p1, p2, core_arithmetic_ne_zero_lem_70⟩
    exact ⟨_, p2, by_contra fun h => core_arithmetic_ne_zero_lem_70 ⟨hi ψ, h⟩, ψ, funext fun o => by simp [mvpolyPolyDef_574, p1], fun _ => rfl⟩
  · rintro w hw s ⟨-, φ, h1, h2⟩
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
      (congrArg norm (h2 k)).trans_le (norm_le_lem_1214 h φ (le_add_of_nonneg_left (norm_nonneg _))
        (fun l => le_trans ?_ (norm_le_of_mem_closedBall hw)) k))
    simpa [show w = _ from h1, mvpolyPolyDef_574] using norm_le_pi_norm w (finSuccEquiv n l)

theorem polynomial_rings_iff_lem_290 (norm_exists_lem_134 : ComplexAnalyticNs6.IsDiffExistsPred10) (ub : ComplexAnalyticNs6.UniformBounds) (c0 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs100) (matrix_deriv_coeff_eq_lem : ComplexAnalyticNs6.IsInjExistsPred34) (c2 : ComplexAnalyticNs6.MatrixStruct112) (p1 : MatrixLinearNs2372.CurveReduction.PolynomialRingsNs244) (coreArithmeticDef_1672 : IsMatrixExistsPred210) (eqn : IsMvpolyPolyExistsPred210)
    (re : MatrixLinearNs2372.ComplexAnalyticNs108.MvpolyPolyStruct108) (mvpoly_poly_exists_lem_76 : MatrixLinearNs2372.ComplexAnalyticNs108.IsMvpolyPolyCardExistsPred32) (op : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct452) : IsPolynomialRingsExistsPred364 := fun D C ζ hasDerivDef_8 m n _ => by
  classical
  choose 𝓔 CoreArithmeticNs3744 using eqn D C ζ hasDerivDef_8
  obtain ⟨P, PolynomialRingsNs244, BinaryPolynomial⟩ := hasDerivDef_8.1
  obtain ⟨matrixDef_284, R⟩ := re m
  obtain ⟨c, Eq⟩ := mvpoly_poly_exists_lem_76 n m
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((artin_galois_exists_of_mvpoly_poly_lem_70 (P.aeval (.X (none : Option (Fin (C.r 3)))))).and
    (eventually_all.2 fun c₀ => (𝓔 c₀).eventually_all.2 fun f _ => artin_galois_exists_of_mvpoly_poly_lem_70 f))
  obtain ⟨ch, hc⟩ := norm_exists_lem_134 D
  obtain ⟨a₀, ρ, MatrixLinearNs1262, WittSubspaceNs282, polynomial_rings_eq_lem_4404, h₁, h₂⟩ := hc 3
  generalize eK : Fintype.card (Bool → CoreArithmeticNs1920 D.n (ZMod 4))ˣ = K
  refine ⟨n + 2 + (c + 1) + (m + K + (k + 1) * matrixDef_284), fun L _ _ _ I T ξ x S X Z ev N dt IsConvexMeasureExistsPred82 => ?_⟩
  have core_arithmetic_le_lem_5742 := dt.two
  have mvpolyPolyDef_182 : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + K + (k + 1) * matrixDef_284) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := artin_galois_mem_lem_56 dt.mod
  obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self core_arithmetic_le_lem_5742).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : Fin (C.r 3) → Fin m) f h => R _ L S X _ Z T ξ ev N dt.mod (core_arithmetic_le_lem_5742.trans xl) xl
    (pow_mul X _ matrixDef_284 ▸ (mvpolyPolyDef_182 (by omega)).trans IsConvexMeasureExistsPred82) _ (artin_galois_prop_of_mvpoly_poly_lem_46 (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902⟩ := Eq L T dt.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le core_arithmetic_le_lem_5742 fun i => ⟨dt.mod.pos, by simpa using dt.mod.hs i,
      convex_measure_le_lem_1108 dt.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have wittSubspaceDef_1026 : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have h_le_hyp_9824 := fun Y (h : X ^ (c + 1) ≤ Y) => ((MatrixLinearNs1270.X 0).mul core_arithmetic_exists_lem_182).mono (wittSubspaceDef_1026.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := matrix_linear_eq_of_mvpoly_poly_lem coreArithmeticDef_1672 op dt.mod (Q := Q) (fun φ i => polynomial_rings_eq_lem_2634 φ i _ (by
    simp [artin_galois_mem_lem_24 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) (P.rootSet_finite ℂ) fun φ => by
      have e : ∀ s : Fin m → ℂ, aeval s (rename (fun o => Option.elim o I.ζ (I.u true))
          (P.aeval (.X none : MvPolynomial _ ℤ))) = P.aeval (s I.ζ) := fun s => by rw [aeval_rename, ← Polynomial.aeval_algHom_apply, aeval_X]; rfl
      have := congrArg (val φ) (R _ _ core_arithmetic_le_lem_1694 ((e S).trans (dt.loc.1 ▸ BinaryPolynomial)))
      rw [mvpoly_poly_mem_lem_304 φ a1, e, artin_galois_eq_zero_lem_6] at this
      exact PolynomialRingsNs244.mem_rootSet.2 this
  obtain ⟨T₀, t1, A, -, -, t2⟩ := dt.ty.1
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, -⟩ := ub D ch 3 a₀ ρ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂ polynomial_rings_eq_lem_4404 _ _ _ three_pos (IsIdealAbsExistsPred C) T₀ t1 _
    (Finset.subset_insert I.c₀ T₀) _ (Finset.mem_insert_self _ _)
  have n0 : ∀ p ∈ PolynomialRingsNs1702 T ξ, eval p.1 (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J)) ≠ 0 → ∀ j, ∏ c ∈ T₀, p.2 (I.u j c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j
    obtain ⟨G, -, e⟩ := dt.div
    rw [h1, mvpoly_poly_eq_lem_1306, map_mul, aeval_X, e, artin_galois_mem_lem_24 φ (a1 _) (artin_galois_mem_of_mvpoly_poly_lem_90 _ a1 G)] at h
    have := pow_ne_zero A (left_ne_zero_of_mul (left_ne_zero_of_mul h))
    rw [← artin_galois_eq_zero_lem_8 φ (a1 _), ← t2 j, artin_galois_mem_lem_24 φ (a1 _) (prod_mem fun _ _ => a1 _), prod_mem_lem_162 φ _ fun _ _ => a1 _] at this
    simpa only [h2] using right_ne_zero_of_mul this
  have om : ∀ y ∈ D.X, C.θ 3 y I.c₀ ≠ 0 → ∀ u, linear_recurrence_le_lem (C.θ 3) I.c₀ y = u → ∏ c ∈ T₀, u c ≠ 0 → ∏ c ∈ insert I.c₀ T₀, u c ≠ 0 ∧
      ch.cd y ∈ U.Ω ∧ U.x (ch.cd y) = fun o => o.elim (∏ c ∈ insert I.c₀ T₀, u c)⁻¹ u := by
    rintro y h h0 _ rfl e
    have z : ∀ c ∈ insert I.c₀ T₀, C.θ 3 y c ≠ 0 := (Finset.forall_mem_insert _ _ _).2
      ⟨h0, fun c a => left_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 e c a)⟩
    refine ⟨Finset.prod_ne_zero_iff.2 fun c a => div_ne_zero (z c a) h0, core_arithmetic_eq_lem_20322.ge ⟨(ch.bij.2 y h).1, ?_⟩, ?_⟩
    · rw [Set.mem_preimage, (ch.bij.2 y h).2.1]; exact ⟨h, Finset.prod_ne_zero_iff.2 z⟩
    refine (congrFun wittMvpolyPolyDef_84 _).trans ((congrArg _ (ch.bij.2 y h).2.1).trans (funext fun o => o.rec ?_ fun _ => rfl))
    simp only [OptimalSubvarieties.MatrixLinearNs1428.cardProdDef, linear_recurrence_le_lem, Option.elim, Finset.prod_div_distrib, Finset.prod_const, inv_div]
  have p0 : (mvpolyPolyDef_574 fun i => val ev (T i), S) ∈ PolynomialRingsNs1702 T ξ := ⟨ev, rfl, fun i => (dt.mod.mvpoly_poly_eq_lem_994 i).symm⟩
  have p1' : eval (mvpolyPolyDef_574 fun i => val ev (T i)) (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J)) ≠ 0 := fun h => witt_subspace_eq_lem_336 (by
    rw [(mul_eq_zero.1 (dt.mod.indep _ (h_le_hyp_9824 Z ((mvpolyPolyDef_182 (by omega)).trans IsConvexMeasureExistsPred82)) ((mvpoly_poly_eq_lem_1306 _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  let φ : D.core_arithmetic_eq_of_matrix_lem_476 3 →* CoreArithmeticNs1920 D.n (ZMod 4) :=
    ((Int.castRingHom (ZMod 4)).mapMatrix.toMonoidHom.comp (Units.coeHom _)).comp (D.core_arithmetic_eq_of_matrix_lem_476 3).subtype
  obtain ⟨𝒮, Γ, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_28 c0 matrix_deriv_coeff_eq_lem c2 b U u1 u4 (φ.compLeft Bool).toHomUnits matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208
    (fun s j o => o.elim (∏ c ∈ insert I.c₀ T₀, s (I.u j c))⁻¹ fun c => s (I.u j c)) (fun p hp h j => by
      have matrix_linear_eq_lem_6810 : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      obtain ⟨y, h1, h2, h3⟩ := (CoreArithmeticNs3744 I.c₀ (fun c => p.2 (I.u j c)) ⟨T₀, t1, n0 p hp.2 h j⟩).1 fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (I.u j) f (y2 _ f hf) (by
          rw [aeval_rename, ← (CoreArithmeticNs3744 I.c₀ _ ⟨T₀, t1, n0 _ p0 p1' j⟩).2 ⟨_, (dt.loc.2 j).1, (dt.loc.2 j).2.1,
            (funext (dt.loc.2 j).2.2).symm⟩ f hf, ← dt.loc.1]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [mvpoly_poly_mem_lem_304 φ a1, ← funext h2, artin_galois_eq_zero_lem_6, aeval_rename] at this
        rw [← this, ← dt.loc.1, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)
      have := om y h1 h2 _ h3 (n0 p hp.2 h j)
      exact ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => matrix_linear_eq_lem_6810 _).fun_inv this.1) fun c => matrix_linear_eq_lem_6810 _,
        _, this.2⟩) (p := (_, fun q => ch.cd (x q.1) q.2, S)) p1' ⟨rfl, p0⟩ fun j => (om _ (dt.loc.2 j).1 (dt.loc.2 j).2.1 _
          (funext (dt.loc.2 j).2.2).symm (n0 _ p0 p1' j)).2
  refine ⟨cont_measurable_norm_eq_lem ⟨_, _, _, _, a₀, ρ, MatrixLinearNs1262, WittSubspaceNs282, _, ch.op.1, h₁, h₂⟩, ⟨fun j v => ch.pt (v.curry j),
    Pi.evalMonoidHom _, fun j v h => ⟨(ch.bij.1 _ (h j)).1, fun γ => (congrArg ch.pt
    ((polynomial_rings_eq_lem_1886 γ h j).trans ((ComplexAnalyticNs6.complex_analytic_eq_lem_334 _ (h j)).trans (polynomial_rings_eq_lem_4404.1 _ _).1))).trans (ch.bij.2 _ (polynomial_rings_ne_zero_lem_158 _ (ch.bij.1 _ (h j)).1)).2.1⟩,
    fun j v h => ((ch.B.mulVecLin.toContinuousLinearMap.analyticAt _).comp (polynomial_rings_eq_lem_2964 j v)).congr (((ComplexAnalyticNs6.CoreArithmeticNs1034.op _).eventually_mem
      h).mono fun w k => (congrArg _ (ch.bij.1 _ (k j)).2.symm).trans (ch.bij.2 _ (ch.bij.1 _ (k j)).1).2.2)⟩, J, 𝒮, Γ,
    ⟨⟨dt.mod.basis, a1⟩, ⟨witt_subspace_eq_lem_336, size p1 (artin_galois_prop_of_mvpoly_poly_lem_46 (h_le_hyp_9824 _ le_rfl) _) (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self core_arithmetic_le_lem_5742).le) (mvpolyPolyDef_182 (Nat.le_add_right _ _))), (p1 _ J _ _ core_arithmetic_exists_lem_182).1.trans
        (mvpolyPolyDef_182 (by omega))⟩, ⟨coreArithmeticDef_2204, artin_galois_eq_lem_10278, fun w => (artin_galois_eq_lem_1364 w).imp fun _ => And.imp_left fun l => le_trans l (Nat.cast_le.2 ?_), fun γ h j a b => ?_⟩,
      fun p h => ⟨⟨(artin_galois_eq_lem_4184 p h).1.1.trans dt.loc.1, fun j => ?_⟩, (artin_galois_eq_lem_4184 p h).1.2⟩, core_arithmetic_eq_lem_8902⟩, _, g2, rfl,
    funext fun j => (ch.bij.2 _ (dt.loc.2 j).1).2.1, rfl⟩
  · rw [Fintype.card_fin, eK]
    exact (Nat.mul_le_mul_left _ (Nat.lt_pow_self core_arithmetic_le_lem_5742).le).trans ((pow_add X m K).ge.trans (mvpolyPolyDef_182 (by omega)))
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 (congrFun₂ ((map_sub (Int.castRingHom (ZMod 4)).mapMatrix _ 1).trans
      (sub_eq_zero.2 ((congrFun (congrArg Units.val (g1 h)) j).trans (map_one _).symm))) a b)
  have := (core_arithmetic_eq_lem_20322.le ((artin_galois_eq_lem_4184 p h).2 j).1).2
  exact ⟨this.1, Finset.prod_ne_zero_iff.1 this.2 _ (Finset.mem_insert_self _ _), fun c =>
    congrFun (((artin_galois_eq_lem_4184 p h).2 j).2.symm.trans (congrFun wittMvpolyPolyDef_84 _)) (some c)⟩

end PureShimura.H.E
