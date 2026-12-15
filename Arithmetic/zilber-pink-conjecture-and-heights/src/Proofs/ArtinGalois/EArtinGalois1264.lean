import Proofs.CombinatoricsGraph.HAbsLe1170
import Proofs.ArtinGalois.EMatrixLinearEq
import Proofs.ArtinGalois.EArtinGaloisEq
import Proofs.ArtinGalois.EConvexMeasure464
import Proofs.CombinatoricsGraph.CoreArithmeticInjNsCombinatoricsGraphEq

set_option autoImplicit false
set_option linter.all false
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
attribute [local irreducible] PureShimuraBounds.A
def artinGaloisDef_1264 {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (ζ : ℂ) (m n : ℕ) := PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : IsPolynomialRingsExistsPred364 ∧ IsArtinGaloisMemPred14 C ζ ∧ PolynomialRingsNs2324 C => h.1 D C ζ h.2.1 m n h.2.2
def mvpolyPolyDef_774 {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (ζ : ℂ) (m n : ℕ) := PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : IsPolynomialRingsExistsPred442 ∧ IsArtinGaloisMemPred14 C ζ ∧ PolynomialRingsNs2324 C => h.1 D C ζ h.2.1 m n h.2.2
theorem mvpoly_poly_prop_of_coeff_lem {σ : Type} (i : σ) {P : Polynomial ℤ} {R : ℕ} (d : P.natDegree ≤ R) (c : ∀ i, |P.coeff i| ≤ R) :
    MatrixLinearNs1270 (P.aeval (X i : MvPolynomial σ ℤ)) (2 * R) (2 ^ (2 * R)) := fun t ρ r h => by
  rw [← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le d)]
  refine (norm_sum_le_of_le _ (n := fun _ => R * ρ ^ (2 * R)) fun j m => ?_).trans ?_
  · rw [zsmul_eq_mul, norm_mul, norm_pow, Complex.norm_intCast]
    exact mul_le_mul (by exact_mod_cast c j) ((pow_le_pow_left₀ (norm_nonneg _) (h i) j).trans
      (pow_le_pow_right₀ r (by have := Finset.mem_range.1 m; omega))) (by positivity) (by positivity)
  · have := @Nat.lt_two_pow_self R
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      exact_mod_cast (show (R + 1) * R ≤ 2 ^ (2 * R) by rw [two_mul, pow_add]; exact Nat.mul_le_mul this this.le)) (by positivity)
theorem matrix_card_zmod_le_lem_2 (n : ℕ) : Nat.card (Bool → CoreArithmeticNs1920 n (ZMod 4))ˣ ≤ ((4 ^ n) ^ n) ^ 2 :=
  (Nat.card_le_card_of_injective _ Units.val_injective).trans_eq (by
    rw [Nat.card_fun, Nat.card_congr Matrix.of.symm, Nat.card_fun, Nat.card_fun]; simp)
theorem combinatorics_graph_prop_lem_432 {submoduleAbsDef_18 : ℕ} (norm_exists_lem_134 : ComplexAnalyticNs6.IsDiffExistsPred10) (ub : ComplexAnalyticNs6.UniformBounds) (c0 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs100) (matrix_deriv_coeff_eq_lem : ComplexAnalyticNs6.IsInjExistsPred34) (c2 : ComplexAnalyticNs6.MatrixStruct112) (p1 : MatrixLinearNs2372.CurveReduction.PolynomialRingsNs244) (coreArithmeticDef_1672 : IsMatrixExistsPred210)
    (re : MatrixLinearNs2372.ComplexAnalyticNs108.IsMvpolyPolyExistsPred238) (mvpoly_poly_exists_lem_76 : MatrixLinearNs2372.ComplexAnalyticNs108.IsMvpolyPolyCardExistsPred38) (op : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct452) {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {ζ : ℂ} (submoduleDef_248 : PureShimuraBounds.H.MatrixLinearNs942 submoduleAbsDef_18 C ζ) (m n : ℕ) (mvpoly_poly_eq_lem_1986 : m ≤ submoduleAbsDef_18) (polynomial_rings_eq_lem_4406 : n ≤ submoduleAbsDef_18) :
    ∃ c ≤ PureShimuraBounds.A 14 submoduleAbsDef_18, artinGaloisDef_1264 C ζ m n c := by
  classical
  have abs_lt_lem_418 := submoduleDef_248.mvpoly_poly_tot_deg_le_lem_236.matrix_linear_mem_of_mvpoly_poly_lem_134
  have hasDerivDef_8 := submoduleDef_248.hasDerivDef_8
  have q0 : submoduleAbsDef_18 ≤ submoduleAbsDef_18 := le_rfl
  have artinGaloisDef_94 := submoduleDef_248.mvpoly_poly_tot_deg_le_lem_236.sz.1
  choose 𝓔 PolynomialRingsNs1206 CoreArithmeticNs3744 using submoduleDef_248.eqn
  obtain ⟨P, PolynomialRingsNs244, MatrixLinearNs1610, CoreArithmeticNs3006, BinaryPolynomial⟩ := submoduleDef_248.submoduleDef_248.2.2.1
  obtain ⟨matrixDef_284, matrixDef_730, R⟩ := PureShimuraBounds.H.abelianHeightsDef_230 (re m submoduleAbsDef_18 abs_lt_lem_418 mvpoly_poly_eq_lem_1986)
  obtain ⟨c, qc, Eq⟩ := PureShimuraBounds.H.abelianHeightsDef_230 (mvpoly_poly_exists_lem_76 n m submoduleAbsDef_18 abs_lt_lem_418 polynomial_rings_eq_lem_4406 mvpoly_poly_eq_lem_1986)
  obtain ⟨k, core_arithmetic_eq_lem_20068, hk⟩ : ∃ k ≤ PureShimuraBounds.A 1 submoduleAbsDef_18, ∀ b ≥ k, MatrixLinearNs1270 (P.aeval (.X none : MvPolynomial (Option (Fin (C.r 3))) ℤ)) b (2 ^ b) ∧
      ∀ c₀, ∀ f ∈ 𝓔 c₀, MatrixLinearNs1270 f b (2 ^ b) := ⟨2 * submoduleAbsDef_18, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418,
    fun b h => ⟨CoreArithmeticNs1418.polynomial_rings_eq_lem_1320 (mvpoly_poly_prop_of_coeff_lem _ MatrixLinearNs1610 CoreArithmeticNs3006) h, fun c₀ f m => CoreArithmeticNs1418.polynomial_rings_eq_lem_1320 (PolynomialRingsNs1206 c₀ f m) (by omega)⟩⟩
  obtain ⟨ch, hc⟩ := norm_exists_lem_134 D
  obtain ⟨a₀, ρ, MatrixLinearNs1262, WittSubspaceNs282, polynomial_rings_eq_lem_4404, h₁, h₂⟩ := hc 3
  generalize eK : Fintype.card (Bool → CoreArithmeticNs1920 D.n (ZMod 4))ˣ = K
  have h_step_hyp_31210 : K ≤ PureShimuraBounds.A 3 submoduleAbsDef_18 := (eK ▸ Nat.card_eq_fintype_card.ge.trans (matrix_card_zmod_le_lem_2 D.n)).trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  refine ⟨n + 2 + (c + 1) + (m + K + (k + 1) * matrixDef_284), by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418,
    fun L _ _ _ I T ξ x S X Z ev N dt IsConvexMeasureExistsPred82 => ?_⟩
  clear h_step_hyp_31210 core_arithmetic_eq_lem_20068 qc matrixDef_730 artinGaloisDef_94 q0 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 MatrixLinearNs1610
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
      exact Polynomial.mem_rootSet.2 ⟨PolynomialRingsNs244, this⟩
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
namespace PureShimura.H.E
open Matrix Complex MvPolynomial PureShimura.PolynomialRingsNs280 Filter Topology
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 CoreArithmeticNs1650 MatrixLinearNs1270 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated)
open MatrixLinearNs2372.ComplexAnalyticNs108 (PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 convex_measure_eq_lem_4730 mvpolyPolyDef_574 mvpolyPolyMvpolyDef_4 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28 ArtinGaloisClosureNs tensor_liouville_le_lem_2 mvpoly_poly_coeff_ne_zero_lem mvpoly_poly_le_lem_312)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)
open MatrixLinearNs2372.ComplexAnalyticNs108.R (artin_galois_le_lem_928 convex_measure_le_lem_1108 polynomial_rings_eq_zero_of_mvpoly_poly_lem_216)
attribute [local irreducible] PureShimuraBounds.A
theorem combinatorics_graph_eq_lem_5360 {submoduleAbsDef_18 : ℕ} (p1 : MatrixLinearNs2372.CurveReduction.PolynomialRingsNs244) (h3 : MatrixLinearNs2372.CurveReduction.MatrixLinearNs1458) (f2 : MatrixLinearNs790.MatrixLinearNs1124) {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {ζ : ℂ} (submoduleDef_248 : PureShimuraBounds.H.MatrixLinearNs942 submoduleAbsDef_18 C ζ) (m n : ℕ) (mvpoly_poly_eq_lem_1986 : m ≤ submoduleAbsDef_18) :
    ∃ c ≤ PureShimuraBounds.A 14 submoduleAbsDef_18, mvpolyPolyDef_774 C ζ m n c := by
  have abs_lt_lem_418 := submoduleDef_248.mvpoly_poly_tot_deg_le_lem_236.matrix_linear_mem_of_mvpoly_poly_lem_134
  have hasDerivDef_8 := submoduleDef_248.hasDerivDef_8
  obtain ⟨ce, polynomial_rings_eq_lem_5644, norm_le_lem_740⟩ := submoduleDef_248.norm_le_lem_740
  obtain ⟨c, qc, hC⟩ : ∃ c : ℝ, ⌈|c| * (C.r 3 + 1)⌉₊ ≤ PureShimuraBounds.A 2 submoduleAbsDef_18 ∧ PureShimuraBounds.H.coreArithmeticDef_1442 C c := by
    obtain ⟨b, q, h⟩ := submoduleDef_248.artin_galois_le_lem_818
    have : C.r 3 ≤ submoduleAbsDef_18 := le_self_add.trans submoduleDef_248.submoduleDef_248.2.1
    refine ⟨b, (Nat.ceil_le.2 (show _ ≤ ((b * (C.r 3 + 1) : ℕ) : ℝ) by rw [Nat.abs_cast]; norm_cast)).trans ?_, h⟩
    exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
  obtain ⟨e, qq, he⟩ := MatrixLinearNs2372.ComplexAnalyticNs108.R.combinatorics_graph_le_lem_1752 m ce (|c| * (C.r 3 + 1))
  refine ⟨e, by
    rw [qq]
    exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418,
    fun L _ _ _ I T ξ S X Z ev N Y J g R 𝒮 Γ CoreArithmeticNs2062 hX hY ConvexMeasureNs1758 W hW p hp ⟨q, a, q0, witt_subspace_eq_lem_336, ha⟩ => ?_⟩
  clear qq qc polynomial_rings_eq_lem_5644 mvpoly_poly_eq_lem_1986
  obtain ⟨⟨hz, hr⟩, φ, f1, h_log_le_hyp_206⟩ := ConvexMeasureNs1758.matrix_linear_nonempty_lem_12 p hp
  obtain ⟨hτ, h0, hr⟩ := hr false
  beta_reduce at hτ h0 hr
  generalize R.pt false p.2.1 = x at *
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, mvpoly_poly_le_lem_312]
  have core_arithmetic_eq_lem_15176 : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [MatrixLinearNs2372.CurveReduction.artin_galois_mem_lem_24 φ (natCast_mem _ N) (ConvexMeasureNs1758.bas.2 i), MatrixLinearNs2372.CurveReduction.sum_mem_lem, h_log_le_hyp_206]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := h3 _ L T CoreArithmeticNs2062.basis _ (CoreArithmeticNs2062.hs i).1
      have polynomial_rings_le_lem_1056 := polynomial_rings_eq_zero_of_mvpoly_poly_lem_216 φ (CoreArithmeticNs2062.hs i).artin_galois_le_lem_2152 (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, core_arithmetic_eq_lem_15176] at polynomial_rings_le_lem_1056
      have := MatrixLinearNs2372.CoreArithmeticNs4000.nat_deg_le_of_mvpoly_poly_lem_30 a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (polynomial_rings_le_lem_1128 _ _ (one_le_pow₀ one_le_two) (CoreArithmeticNs2062.hs i) k)).1) _ polynomial_rings_le_lem_1056
      exact ⟨this.1, this.2.trans (a2 ▸ convex_measure_le_lem_1108 CoreArithmeticNs2062 i)⟩
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := MatrixLinearNs2372.CoreArithmeticNs4000.discr_finrank_log_eventually_lem _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast CoreArithmeticNs2062.pos.ne')
  have linear_recurrence_eq_lem_844 : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (linear_recurrence_eq_lem_320 i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have core_arithmetic_prop_lem_2620 : C.ArtinGaloisNs846 k x := ⟨hτ, linear_recurrence_eq_lem_486, IntermediateField.adjoin_simple_le_iff.2 (hz ▸ linear_recurrence_eq_lem_844 _) hasDerivDef_8.2, fun c c₁ => by
    have := div_mem (linear_recurrence_eq_lem_844 (I.u false c)) (linear_recurrence_eq_lem_844 (I.u false c₁))
    rwa [hr c, hr c₁, linear_recurrence_le_lem, linear_recurrence_le_lem, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : C.PolynomialRingsNs56 k x (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / C.θ 3 x I.c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← linear_recurrence_le_lem, ← hr c, mul_assoc]
    refine ⟨linear_recurrence_eq_lem_320 _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have schemesCurvesDef_666 : ∀ x ∈ mvpolyPolyDef_588 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [MatrixLinearNs2372.CurveReduction.artin_galois_eq_lem_2930 _ hx, MatrixLinearNs2372.CurveReduction.artin_galois_eq_lem_2930 _ hx]; rfl
    have mvpoly_poly_eq_lem_1986 := (CoreArithmeticNs2062.hs (I.u false c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [schemesCurvesDef_666 _ (MatrixLinearNs2372.CurveReduction.artin_galois_mem_lem_198 T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [schemesCurvesDef_666 _ (CoreArithmeticNs2062.hs _).artin_galois_le_lem_2152, core_arithmetic_eq_lem_15176] at mvpoly_poly_eq_lem_1986
    have polynomial_rings_eq_lem_4406 : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (mvpoly_poly_eq_lem_1986.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := he X Y _ W hX hY hW (by simpa using linear_recurrence_eq_lem_500)
  refine ⟨(norm_le_lem_740 _ k _ core_arithmetic_prop_lem_2620 ho).imp fun _ => And.imp_right (·.trans n1), ?_⟩
  obtain ⟨val_fld_3528, s, s0, hs⟩ := ho
  generalize X + 2 * (X * W) = η at *
  obtain ⟨T₀, t1, t2⟩ := (IsIdealAbsExistsPred C).model.polynomial_rings_prop_of_mvpoly_poly_lem_412 x hτ
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  refine (hC x hτ (C.r 3 * ((Module.finrank ℚ k + 1) * η)) (by positivity) (le_trans ?_ ((Finset.prod_le_prod₀
    (f := fun _ => Real.exp (-((Module.finrank ℚ k + 1) * η))) (fun _ _ => by positivity) fun i b => ?_).trans
      (norm_prod_le_lem_20 t1 x s0)))).imp fun γ => And.imp_right fun b => b.trans (le_trans ?_ (polynomial_rings_not_lem_24.trans
        (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])))
  · rw [Finset.prod_const, ← Real.exp_nat_mul, mul_neg]
    gcongr
    exact card_finset_fin_le T₀
  · rw [add_one_mul, neg_add', Real.exp_sub]
    exact div_le_div₀ (norm_nonneg _) (f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 i b)) val_fld_3528 (hs i).2.1
      (hs i).2.2) (norm_pos_iff.2 (smul_ne_zero s0 ((IsIdealAbsExistsPred C).model.ne x hτ)))
      ((pi_norm_le_iff_of_nonneg (Real.exp_pos η).le).2 fun i => (hs i).2.2 (.refl ℂ))
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self c) (by linarith [(C.r 3).cast_nonneg (α := ℝ)]) (by positivity) (abs_nonneg c)
end PureShimura.H.E
namespace PureShimura.H.E
open Matrix Complex MvPolynomial PureShimura.PolynomialRingsNs280 Filter Topology
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 CoreArithmeticNs1650 MatrixLinearNs1270 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated)
open MatrixLinearNs2372.ComplexAnalyticNs108 (PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 convex_measure_eq_lem_4730 mvpolyPolyDef_574 mvpolyPolyMvpolyDef_4 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28 ArtinGaloisClosureNs tensor_liouville_le_lem_2 mvpoly_poly_coeff_ne_zero_lem mvpoly_poly_le_lem_312 polynomial_rings_exists_lem_2 poly_exp_le_lem)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)
attribute [local irreducible] PureShimuraBounds.A
set_option maxHeartbeats 800000 in
theorem artin_galois_prop_lem_1980 : PureShimuraBounds.H.IsArtinGaloisEqPred1822 := by
  intro norm_exists_lem_134 ub c0 matrix_deriv_coeff_eq_lem val_fld_4870 val_fld_6038 p1 h3 coreArithmeticDef_1672 f2 re mvpoly_poly_exists_lem_76 op h_step_hyp_53324 h_step_hyp_1770 h_step_hyp_63408 val_fld_2644 h_step_hyp_36030 h_step_hyp_21178 h_step_hyp_45604 h_step_hyp_13296 h_eq_hyp_1224 h_le_hyp_10746 h_step_hyp_54846 D C ζ submoduleAbsDef_18 m n submoduleDef_248 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  classical
  have abs_lt_lem_418 := submoduleDef_248.mvpoly_poly_tot_deg_le_lem_236.matrix_linear_mem_of_mvpoly_poly_lem_134
  have hasDerivDef_8 := submoduleDef_248.hasDerivDef_8
  have norm_le_lem_740 : PolynomialRingsNs2324 C := submoduleDef_248.norm_le_lem_740.imp fun _ h => h.2
  obtain ⟨c1, witt_subspace_eq_lem_336, h_step_hyp_38036⟩ := combinatorics_graph_prop_lem_432 norm_exists_lem_134 ub c0 matrix_deriv_coeff_eq_lem val_fld_4870 p1 coreArithmeticDef_1672 re mvpoly_poly_exists_lem_76 op submoduleDef_248 m n mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  obtain ⟨c2, core_arithmetic_exists_lem_182, h_step_hyp_20708⟩ := combinatorics_graph_eq_lem_5360 p1 h3 f2 submoduleDef_248 m n mvpoly_poly_eq_lem_1986
  obtain ⟨matrix_linear_eq_lem_12938, matrix_linear_ne_zero_lem_334, h_step_hyp_54846⟩ := PureShimuraBounds.ArtinGaloisNs2270.IsMatrixLinearLePred (i := 214) (h_step_hyp_54846 D _ c2 (Fin n) (submoduleDef_248.mvpoly_poly_tot_deg_le_lem_236.up (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)) core_arithmetic_exists_lem_182)
  obtain ⟨_, h_step_hyp_53324⟩ := h_step_hyp_53324 D C ζ hasDerivDef_8 m n norm_le_lem_740
  obtain ⟨_, h_step_hyp_1770⟩ := h_step_hyp_1770 D C ζ hasDerivDef_8 m n norm_le_lem_740
  obtain ⟨_, h_step_hyp_63408⟩ := h_step_hyp_63408 D C ζ hasDerivDef_8 m n norm_le_lem_740
  obtain ⟨_, val_fld_2644⟩ := val_fld_2644 D C ζ hasDerivDef_8 m n norm_le_lem_740
  obtain ⟨_, h_step_hyp_36030⟩ := h_step_hyp_36030 D C ζ hasDerivDef_8 m n norm_le_lem_740
  refine ⟨(c1 + 1) * matrix_linear_eq_lem_12938 + 1 + (c1 + 1) + matrix_linear_eq_lem_12938, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, ?_⟩
  clear witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 norm_exists_lem_134 ub c0 matrix_deriv_coeff_eq_lem val_fld_4870 p1 h3 coreArithmeticDef_1672 f2 re mvpoly_poly_exists_lem_76 op
  intro L _ _ _ I x S X Z T ξ ev N U N₀ v K hD IsConvexMeasureExistsPred82 matrix_det_le_of_cont_lem core_arithmetic_eq_lem_15176 hN
  have PolynomialRingsNs1210 := hD.two
  have tensorPower : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨g, R, MatrixLinearNs904, 𝒮, Γ, hC, s, hs, s1, rfl, witt_subspace_eq_lem_3180⟩ := h_step_hyp_38036 L I T ξ x S X Z ev N hD ((tensorPower (by omega)).trans IsConvexMeasureExistsPred82)
  replace hC := polynomial_rings_le_lem_140 hC (tensorPower (Nat.le_add_right c1 1))
  have h_le_hyp_7826 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, convex_measure_exists_lem_240, M, hP, hG⟩ := h_step_hyp_54846 g R (Fin m) (X ^ (c1 + 1) : ℕ) (mvpolyPolyMvpolyDef_4 MatrixLinearNs904) 𝒮 Γ (by exact_mod_cast PolynomialRingsNs1210.trans h_le_hyp_7826)
    hC.nd.2.1 ⟨rename (finSuccEquiv n) MatrixLinearNs904, by simp [mvpolyPolyMvpolyDef_4]⟩ hC.polynomial_rings_iff_lem_290.1 hC.polynomial_rings_iff_lem_290.2.1 hC.polynomial_rings_iff_lem_290.2.2.2 hC.polynomial_rings_iff_lem_290.2.2.1
    (h_step_hyp_20708 L I T ξ S X Z ev N _ MatrixLinearNs904 g R 𝒮 Γ hD.mod PolynomialRingsNs1210 h_le_hyp_7826 hC)
  have hL := val_fld_2644 L I T ξ X _ MatrixLinearNs904 g R 𝒮 Γ r y k β convex_measure_exists_lem_240 M hD.ty hC hP
  have hκ : ∀ i, ∃ κ, (∃ s, 0 < s ∧ IsTendstoExistsPred4 (fun u => (β i u).2 I.z) s) → I.t → IsPolynomialRingsExistsPred118 I R (β i) κ := fun i => by
    by_cases h : (∃ s, 0 < s ∧ IsTendstoExistsPred4 (fun u => (β i u).2 I.z) s) ∧ I.t
    · exact (((hL i).2 h.1).1 h.2).imp fun _ a _ _ => a
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  obtain ⟨hb, tot_deg_exists_of_mvpoly_poly_lem_8⟩ := hC.bas
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := mvpoly_poly_le_lem_312 (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, MatrixLinearNs2372.CurveReduction.artin_galois_mem_lem_24 ev (tot_deg_exists_of_mvpoly_poly_lem_8 _) (MatrixLinearNs2372.CurveReduction.artin_galois_mem_of_mvpoly_poly_lem_90 _ tot_deg_exists_of_mvpoly_poly_lem_8 Q), hD.mod.mvpoly_poly_eq_lem_994, e, zero_mul]
    exact (hC.polynomial_rings_iff_lem_290.1.mem s hs).1 (by simp [mvpolyPolyMvpolyDef_446, mvpolyPolyMvpolyDef_4, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.mvpoly_poly_eq_lem_994, e, MatrixLinearNs2372.CurveReduction.artin_galois_eq_zero_lem_6])
  have hN' : (N₀ : ℝ) ≤ Real.exp (X ^ (c1 + 1) : ℕ) := by
    have a : (N₀ : ℝ) ≤ 2 ^ (X ^ (c1 + 1)) := by exact_mod_cast hN.trans (Nat.pow_le_pow_right (by norm_num) h_le_hyp_7826)
    rw [← mul_one ((X ^ (c1 + 1) : ℕ) : ℝ), Real.exp_nat_mul]
    exact a.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  rcases hG s hs U N₀ v K κ matrix_det_le_of_cont_lem core_arithmetic_eq_lem_15176 hN' with polynomial_rings_eq_of_mvpoly_poly_lem_560 | ⟨CoreArithmeticNs1070, h_step_hyp_13798, h_step_hyp_52570, hl⟩
  · left
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_560
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨MatrixLinearNs904, CoreArithmeticNs1070, hC.nd.1, hC.nd.2.2.trans (tensorPower (by omega)), h_step_hyp_13798, (MatrixLinearNs2372.ComplexAnalyticNs108.artin_galois_le_of_exp_lem PolynomialRingsNs1210 h_step_hyp_52570).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun m₀ l Y Λ lp idealNormIdealDiscrDef_2 WittSubspaceNs1126 => ?_⟩
  have hF : ∀ i v', (∃ s, 0 < s ∧ IsTendstoExistsPred4 (fun u => (β i u).2 I.z) s) →
      ArtinGaloisClosureNs K matrix_linear_eq_lem_12938 fun γ : Γ => lam R l (matrix_linear_exists_lem_470 l v) v' (κ i) (M i) γ I.t := by
    intro i v' h
    cases t : I.t
    · exact (hl l lp idealNormIdealDiscrDef_2 i v').2 (((hL i).2 h).2 (by simp [t]))
    refine (hl l lp idealNormIdealDiscrDef_2 i v').1 ((hκ i h t).imp fun _ => And.right) fun e => S0 ?_
    obtain ⟨c, a⟩ := (hD.ty.2.1 t).1
    rw [← hD.mod.mvpoly_poly_eq_lem_994, a, MatrixLinearNs2372.CurveReduction.artin_galois_mem_lem_14 ev (tot_deg_exists_of_mvpoly_poly_lem_8 _) (tot_deg_exists_of_mvpoly_poly_lem_8 _), hD.mod.mvpoly_poly_eq_lem_994, hD.mod.mvpoly_poly_eq_lem_994, (hD.loc.2 _).2.2, (hD.loc.2 _).2.2]
    exact sub_eq_zero.2 (congrFun ((congrArg _ e).trans (core_arithmetic_eq_lem_21138 _ (hD.loc.2 false).1 (hD.loc.2 false).2.1).2).symm c)
  obtain ⟨u₀, tensor_liouville_eq_lem_620, IsMatrixLinearEqPred1310, hO, h_eq_hyp_2228⟩ := h_step_hyp_13296 n r y hP.pos hP.ind
  have uH := h_eq_hyp_2228.1
  obtain ⟨q₀, hq₀⟩ := val_fld_6038 _ _ _ _ 𝒮 Γ hC.polynomial_rings_iff_lem_290.1 hC.polynomial_rings_iff_lem_290.2.1.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, ideal_prime_val_lt_lem, hφ, hσ, val_fld_3884⟩ := h_step_hyp_1770 L I T ξ _ MatrixLinearNs904 g R 𝒮 Γ m₀ l Y Λ hC _ hq₀ tensor_liouville_eq_lem_620
  obtain ⟨matrix_linear_ne_zero_of_mvpoly_poly_lem_16, e1⟩ := hφ s hs
  have eT : (fun j => val matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (T j)) = fun j => val ev (T j) := funext fun j =>
    (mvpoly_poly_le_lem_312 (fun j => val matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (T j)) j).symm.trans (by rw [← e1.1, s1, mvpoly_poly_le_lem_312])
  haveI := (h_step_hyp_53324 L I T ξ S X Z ev N m₀ l Y Λ G hD.mod PolynomialRingsNs1210 ok).2.1
  have matrix_linear_eventually_lem_124 : MatrixLinearNs2372.CurveReduction.Over (mvpolyPolyDef_146 T) (MvPolynomial.X 0) (IsMatrixLinearEqPred1310.comap G.j) := fun x => by
    have e : G.j (mvpolyPolyDef_146 T x) = mvpolyPolyDef_146 (fun i => convex_measure_eq_lem_4730 r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (mvpolyPolyDef_146 T) = mvpolyPolyDef_146 fun i => convex_measure_eq_lem_4730 r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun ideal_prime_val_lt_lem.1 (finSuccEquiv n i)
        rw [mvpoly_poly_le_lem_312] at this
        simpa [mvpolyPolyDef_146] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(norm_lt_of_prime_lem (Λ := Λ) (m := m) G.j IsMatrixLinearEqPred1310).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (convex_measure_eq_lem_4730 r y u₀, IsAbsEqPred26 γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.polynomial_rings_iff_lem_290.1.schemes_curves_eq_lem_248 _ γ.2 _ ((hP.matrix_linear_le_of_matrix_lem_2 i).2 u₀ uH)
  choose σ σa h_step_hyp_22800 using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), IsAbsEqPred26 (x * a).1 (β i u₀) = IsAbsEqPred26 x.1 (IsAbsEqPred26 a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((ComplexAnalyticNs6.complex_analytic_mem_lem_50 g _).2 a.1 (polynomial_rings_mem_lem_94 hC ((hP.matrix_linear_le_of_matrix_lem_2 i).2 u₀ uH))).2.2.2 x.1).2 rfl
  have eqv : ∀ i i' (a b x : Γ), tensor_liouville_le_lem_2 (G.K T ξ) (σ i a) = tensor_liouville_le_lem_2 (G.K T ξ) (σ i' b) →
      tensor_liouville_le_lem_2 (G.K T ξ) (σ i (x * a)) = tensor_liouville_le_lem_2 (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [artin_galois_iff_lem_296 G T ξ (h_step_hyp_22800 _ _) (h_step_hyp_22800 _ _)] at e ⊢
    rw [mul, mul]
    exact ⟨e.1, fun j => (polynomial_rings_eq_lem_7112 hC (mem i a) x j).trans ((congrArg _ (e.2 j)).trans (polynomial_rings_eq_lem_7112 hC (mem i' b) x j).symm)⟩
  let H := (Pi.monoidHom fun j => (Λ.ι.comp (R.ρ j)).comp Γ.subtype).ker
  have h_step_hyp_61650 : ∀ i (a : Γ), ∀ h ∈ H, tensor_liouville_le_lem_2 (G.K T ξ) (σ i (h * a)) = tensor_liouville_le_lem_2 (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [artin_galois_iff_lem_296 G T ξ (h_step_hyp_22800 _ _) (h_step_hyp_22800 _ _)]
    rw [mul]
    exact ⟨rfl, fun j => (polynomial_rings_eq_lem_7112 hC (mem i a) h j).trans (by rw [show Λ.ι (R.ρ j h) = 1 from congrFun hh j]; rfl)⟩
  obtain ⟨I₀, hI⟩ := polynomial_rings_exists_lem_2 fun ι : G.K T ξ →ₐ[CoreArithmeticNs98 T] L =>
    ∃ σ : L ≃ₐ[CoreArithmeticNs98 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = tensor_liouville_le_lem_2 _ σ
  have hI' : (⋃ i, Set.range fun γ => tensor_liouville_le_lem_2 (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := val_fld_3884 s' h1
      obtain rfl : convex_measure_eq_lem_4730 r y u₀ = w := ideal_prime_val_lt_lem.1.trans (by simpa only [MatrixLinearNs2372.CurveReduction.artin_galois_eq_lem_5568] using up.1.symm)
      obtain ⟨β', mvpoly_poly_eq_lem_1986, rfl⟩ := hP.monoAbsDef u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' mvpoly_poly_eq_lem_1986
      exact ⟨i, ⟨γ, hγ⟩, (artin_galois_iff_lem_296 G T ξ (h_step_hyp_22800 _ _) up).2 (by rw [e u₀ uH]; exact ⟨rfl, fun _ => rfl⟩)⟩
  obtain ⟨PolynomialRingsNs1186, MatrixLinearNs1124⟩ := h_step_hyp_21178 n L T hb (G.K T ξ) _ I₀ matrix_linear_eventually_lem_124 hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (h_step_hyp_22800 i 1).2.1 I.z
    rw [this]; simpa using x0
  have measurable_tendsto_eq_fld : ∀ i, IsMatrixLinearEqPred1310.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ IsTendstoExistsPred4 (fun u => (β i u).2 I.z) s := fun i h => by
    have polynomial_rings_eq_lem_3548 := (hL i).1
    obtain ⟨s, -, h2⟩ := h_step_hyp_45604 _ r y _ polynomial_rings_eq_lem_3548 ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (h_eq_hyp_2228.2.2 _ _ _ _ (poly_exp_le_lem r y).1 polynomial_rings_eq_lem_3548 (poly_exp_le_lem r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have core_arithmetic_eq_lem_12530 := fun i (γ : Γ) v' (h : IsMatrixLinearEqPred1310.valuation ((β i u₀).2 I.z) < 1) =>
    h_step_hyp_36030 L I T ξ _ MatrixLinearNs904 g R 𝒮 Γ r y (β i) (convex_measure_exists_lem_240 i) (M i) γ (κ i) u₀ IsMatrixLinearEqPred1310 m₀ l Y Λ (matrix_linear_exists_lem_470 l v) v' hC (hP.matrix_linear_le_of_matrix_lem_2 i) h_eq_hyp_2228 lp
      (hP.convex_measure_exists_lem_240 i).2.2 (hP.threeSiteGhzOrWittVar i false) (hκ i (measurable_tendsto_eq_fld i h))
  refine ⟨G, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, IsMatrixLinearEqPred1310.comap G.j, { hD with mod := { hD.mod with
      mvpoly_poly_eq_lem_994 := fun i => by rw [← e1.2.1 i, witt_subspace_eq_lem_3180]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, e1.2.2,
    h_step_hyp_63408 L I T ξ _ S X Z ev N _ MatrixLinearNs904 g R 𝒮 Γ m₀ l Y Λ G hD hC WittSubspaceNs1126 ok, matrix_linear_eventually_lem_124, fun IsMatrixLinearExistsPred212 s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := PolynomialRingsNs1186 (tensor_liouville_le_lem_2 _ s')
    have e : CoreArithmeticNs226 G T ξ (IsMatrixLinearEqPred1310.comap G.j) (tensor_liouville_le_lem_2 _ s') = CoreArithmeticNs226 G T ξ (IsMatrixLinearEqPred1310.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := val_iff_lem_148 I G T ξ (IsMatrixLinearEqPred1310.comap G.j) s' 1 1
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := val_iff_lem_468 G T ξ IsMatrixLinearEqPred1310 (h_step_hyp_22800 i γ) 1 1
    rw [e] at a
    exact ((core_arithmetic_eq_lem_12530 i γ 1 (b.1.1 (a.1.2 h))).1 IsMatrixLinearExistsPred212).imp fun g c => (a.2.1 g).1 ((b.2.1 g).2 c)
  · obtain ⟨B, hB⟩ := polynomial_rings_exists_lem_2 fun ι : G.K T ξ →ₐ[CoreArithmeticNs98 T] L =>
      (CoreArithmeticNs226 G T ξ (IsMatrixLinearEqPred1310.comap G.j) ι).valuation (convexMeasureDef_464 G T ξ I.z) < 1 ∧
        CoreArithmeticNs170 Λ (matrix_linear_exists_lem_470 l v) v' (convexMeasureDef_464 G T ξ) (absDef_14 G T ξ) (CoreArithmeticNs226 G T ξ (IsMatrixLinearEqPred1310.comap G.j) ι) I.t
    have sat : IsSaturated (IsMatrixLinearEqPred1310.comap G.j) B := fun ι h ι' h2 => by
      have e : CoreArithmeticNs226 G T ξ (IsMatrixLinearEqPred1310.comap G.j) ι = CoreArithmeticNs226 G T ξ (IsMatrixLinearEqPred1310.comap G.j) ι' := ValuationSubring.ext _ _ h2
      rw [hB] at h ⊢
      rwa [← e]
    refine ⟨B, ?_, sat, fun s' h1 h2 => ?_⟩
    · have u := h_le_hyp_10746 _ k K matrix_linear_eq_lem_12938 (fun i => Set.range fun γ => tensor_liouville_le_lem_2 (G.K T ξ) (σ i γ)) B (fun i i' => ?_) fun i => ?_
      · rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
        have f := MatrixLinearNs1124 B sat
        have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
        refine le_trans (Nat.le_of_mul_le_mul_right ?_ pos) (Nat.mul_le_mul_right _ (by omega : matrix_linear_eq_lem_12938 ≤ _))
        calc B.card * K * I₀.card = B.card * I₀.card * K := by ring
          _ = (B ∩ I₀).card * K * Module.finrank (CoreArithmeticNs98 T) (G.K T ξ) := by rw [f]; ring
          _ ≤ matrix_linear_eq_lem_12938 * I₀.card * Module.finrank (CoreArithmeticNs98 T) (G.K T ξ) := Nat.mul_le_mul_right _ u
          _ = _ := by ring
      · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
        rintro ⟨_, ⟨a, rfl⟩, b, e⟩
        ext ι
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
      · by_cases h : IsMatrixLinearEqPred1310.valuation ((β i u₀).2 I.z) < 1
        · exact h_eq_hyp_1224 Γ _ (fun γ => tensor_liouville_le_lem_2 (G.K T ξ) (σ i γ)) (fun γ => lam R l (matrix_linear_exists_lem_470 l v) v' (κ i) (M i) γ I.t) B K matrix_linear_eq_lem_12938 H (eqv i i)
            (h_step_hyp_61650 i) (fun a ha => (core_arithmetic_eq_lem_12530 i a v' h).2
            ((val_iff_lem_468 G T ξ IsMatrixLinearEqPred1310 (h_step_hyp_22800 i a) (matrix_linear_exists_lem_470 l v) v').2.2.1 ((hB _).1 ha).2)) (hF i v' (measurable_tendsto_eq_fld i h))
        · have : ((B : Set _) ∩ Set.range fun γ => tensor_liouville_le_lem_2 (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((val_iff_lem_468 G T ξ IsMatrixLinearEqPred1310 (h_step_hyp_22800 i a) (matrix_linear_exists_lem_470 l v) v').1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := val_iff_lem_148 I G T ξ (IsMatrixLinearEqPred1310.comap G.j) s' (matrix_linear_exists_lem_470 l v) v'
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩
end PureShimura.H.E
