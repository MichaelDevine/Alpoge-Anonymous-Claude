import Proofs.PolynomialRings.CoreArithmeticNs2466MatrixLinearNs68
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs3984IdealEq218
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticMem
import Proofs.CoreArithmetic.CoreArithmeticNs2466CoreArithmeticExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2466
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402 PolynomialRingsNs280 MvPowerSeries
open Lie (MatrixLinearNs34)
open Ideal (mem_span_singleton)
def IsPolynomialRingsExistsPred220 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 23)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {_ _ p _} e _ => ∀ N, IsMatrixLinearEqPred1472 e (4 * N + 1) fun {L a U _} I =>
  (∀ ψ, CoreArithmeticNs3762.Lift a ψ → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ ((e.Φ a ψ).map I.x))) ∧ ∀ n ∈ AbelianHeightsNs22 p e.H e.μ e.artinGaloisDef_1360 N, ∀ a' ∈ e.𝒜 L, ∀ κ (z : U.S →+* e.W) x' g θ,
    MatrixLinearNs34 e.H.L g → IsCoreArithmeticExistsPred412 N a' κ (z.comp I.x) x' (g * n * I.e.map z) → U.WittSubspaceNs304 z θ → ∃ y, ∃ k : CoreArithmeticNs1920 e.s.N (CoreArithmeticNs1734.MatrixLinearNs1250 e.s.m e.W), constantCoeff.comp y = x' ∧ k.map constantCoeff = g ∧
      MatrixLinearNs34 e.H.L k ∧ CoreArithmeticNs3732 e.H e.μ (k * n.map C * I.e.map θ) ∧ CoreArithmeticNs2402 a a' (θ.comp I.x) y (k * n.map C * I.e.map θ)
theorem polynomial_rings_prop_lem_360 (w : IsNcardAbsExistsPred22) (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) (witt_subspace_eq_lem_2366 : IsCoreArithmeticExistsPred304) (h : IsCoreArithmeticMemPred54) (coreArithmeticDef_926 : IsCoreArithmeticExistsPred110) (fb : IsIdealExistsPred2) (cm : IsCoreArithmeticEqPred1174) (lw : IsCoreArithmeticExistsPred396) (core_arithmetic_eq_lem_9548 : IsIdealExistsPred24) (nb : IsCoreArithmeticEqZeroPred48) (ty : IsIdealExistsPred38)
    (nat : IsIdealEqPred) (artinGaloisDef_1108 : IsIdealExistsPred10) (IsMvpolyPolyCoeffNeZeroPred : IsPolynomialRingsExistsPred264) : IsPolynomialRingsExistsPred220 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up ( core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 witt_subspace_eq_lem_2366) <| core_arithmetic_eq_lem_10648 h <| core_arithmetic_eq_lem_10648 coreArithmeticDef_926 <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 fb)) <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 cm)) <|
    core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 lw)) <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 core_arithmetic_eq_lem_9548)) <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 nb)) <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 (CoreArithmeticNs3984.ideal_eq_lem_218 ty nat artinGaloisDef_1108))) <| core_arithmetic_eq_lem_10648 IsMvpolyPolyCoeffNeZeroPred <|
    core_arithmetic_eq_of_prime_lem_110 fun D C p _ e _ h3 _ ⟨E₀, IsMvpolyPolyCoeffNeZeroPred⟩ _ K _ nb _ core_arithmetic_eq_lem_9548 _ lw _ cm _ fb _ coreArithmeticDef_926 _ h _ witt_subspace_eq_lem_2366 N M c a m U φ I l _ => by
  obtain ⟨-, tensorPower, -, h_le_hyp_12734, -⟩ := w.2 p e.toLoc
  have ok := ((coreArithmeticDef_926 _ a m).2 _ l).1
  obtain ⟨⟨⟨u, artinGaloisDef_260⟩, -⟩, matrix_det_deriv_eq_lem_18, core_arithmetic_le_lem_3670, G, abs_lt_lem_386, g2⟩ := I.fr
  refine ⟨fun ψ k => ?_, fun n hn a' m' κ z x' g θ complex_analytic_eq_lem_432 ⟨α, y, o, t⟩ ⟨x1, core_arithmetic_le_lem_5742, _⟩ => ?_⟩
  · obtain ⟨v, v1, -, v2⟩ := I.ok.2.2
    exact h _ a m _ _ _ G ψ U.pad I.ok.1.pad.2 k ⟨φ, l, abs_lt_lem_386⟩ (schemes_curves_eq_of_abs_lem_8 (core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658) U.pad.1
      ((fb _ _ _ ok _ _ _ U.pad I.ok.1.pad.2).2 G abs_lt_lem_386).1 (schemes_curves_exists_lem_158 u matrix_det_deriv_eq_lem_18 (v2 ▸ matrix_linear_le_lem_816 (schemes_curves_eq_lem_3642 _) fun i j q => by_contra fun r =>
        q.ne (sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (v1.2 i j r).2))) g2))
  subst core_arithmetic_le_lem_5742
  obtain ⟨⟨φ', l'⟩, k'⟩ := coreArithmeticDef_926 _ a' m'
  have h_eq_hyp_5822 := (k' _ l').1
  obtain ⟨⟨ψ, pl, -⟩, mvpoly_poly_le_of_submodule_lem, pd, -⟩ := mvpolyPolyIdealDef_138 p e.s.m e.W e.artinGaloisDef_1360 combinatorics_graph_prop_lem_2 tensorPower h_le_hyp_12734
  replace mvpoly_poly_le_of_submodule_lem := mvpoly_poly_le_of_submodule_lem ψ pl
  have cc := core_arithmetic_eq_lem_1262 mvpolyPolyIdealDef_138 combinatorics_graph_prop_lem_2 pl
  obtain ⟨⟨Gc, gc, -⟩, -⟩ := fb _ _ _ I.ok.1 _ ψ θ pd mvpoly_poly_le_of_submodule_lem
  obtain ⟨⟨PolynomialRingsNs2238, ga, -⟩, -⟩ := fb _ _ _ ok _ ψ (θ.comp I.x) pd mvpoly_poly_le_of_submodule_lem
  obtain ⟨⟨G₀, matrixLinearDef_936, -⟩, -⟩ := fb _ _ _ h_eq_hyp_5822 _ e.artinGaloisDef_1360 x' tensorPower h_le_hyp_12734
  have c1 := cm _ _ _ I.ok.1 _ _ _ _ ⊤ I.x I.e⁻¹ G ok (fun i => schemes_curves_eq_lem_1126 u (core_arithmetic_le_lem_3670 _)) abs_lt_lem_386 (matrix_eq_lem_2564 u g2) ψ θ Gc PolynomialRingsNs2238 pd mvpoly_poly_le_of_submodule_lem gc ga
  have ae := polynomial_rings_prop_lem_392 (polynomial_rings_exists_lem_10 ⟨u, artinGaloisDef_260⟩) θ
  rw [sum_iff_lem_76 (core_arithmetic_le_lem_1128 u)] at c1
  replace c1 := matrix_eq_lem_2564 (linear_recurrence_eq_lem_872 ae).1.1 c1
  rw [nonsing_inv_nonsing_inv _ (det_eq_of_matrix_lem_126 ae)] at c1
  obtain ⟨G', wn, c2⟩ := (lw _ _ _ ok _ rfl _ U (core_arithmetic_eq_lem_20546 w _) h_le_hyp_12734 _ I _ ψ θ Gc pd mvpoly_poly_le_of_submodule_lem gc).2 N (Nat.lt_succ_self _) n hn
  rw [x1] at c2
  replace c2 := matrix_eq_lem_252 c1 c2
  obtain ⟨un, fn⟩ := witt_subspace_eq_lem_2366.2.2 N n hn
  have matrix_linear_exists_of_matrix_lem_28 := schemes_curves_eq_lem_1120 un (core_arithmetic_eq_lem_7518 (polynomial_rings_prop_lem_392 ae constantCoeff))
  obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, e2, -, matrix_linear_eq_lem_9940, ⟨a1, a2, a3⟩, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := IsMatrixLinearMemPred30 IsMvpolyPolyCoeffNeZeroPred c m m' o t
  obtain rfl : constantCoeff.comp (θ.comp I.x) = x₀ := RingHom.ext fun f => inj_eq_lem_368 _ (DFunLike.congr_fun e1 f)
  obtain rfl : x' = x₁ := RingHom.ext fun f => inj_eq_lem_368 _ (DFunLike.congr_fun e2 f)
  replace matrix_linear_eq_lem_9940 : g * (n * (I.e.map θ).map constantCoeff) = _ := (mul_assoc _ _ _).symm.trans (Matrix.map_injective (inj_eq_lem_368 e.toLoc) matrix_linear_eq_lem_9940)
  have matrix_linear_eq_lem_12938 := matrix_eq_lem_252 (matrix_eq_lem_252 (a3 _ ⟨_, l, matrix_linear_eq_lem_7702 ga cc⟩) (matrix_eq_lem_2006 (N := N) (ν := ν) hr)) (matrix_eq_lem_2564 mvpoly_poly_eq_lem_1986.1 (polynomial_rings_eq_lem_3516 _ ⟨_, l', matrixLinearDef_936⟩))
  have fg : CoreArithmeticNs3732 e.H e.μ g := linear_recurrence_eq_of_det_lem_2 (matrix_linear_le_lem_816 fn (IsCoreArithmeticEqPred1214 (IsCoreArithmeticEqPred1214 matrix_det_deriv_eq_lem_18 θ) _)) (det_eq_lem_190 tensorPower.1 matrix_linear_exists_of_matrix_lem_28) (by
    obtain ⟨r, rfl⟩ := abs_exists_lem_176 hr.1
    rw [matrix_linear_eq_lem_9940]; exact matrix_linear_le_lem_816 (det_eq_lem polynomial_rings_eq_lem_4406 (core_arithmetic_le_lem_1128 mvpoly_poly_eq_lem_1986.1)) (matrix_linear_le_lem_816 (matrix_linear_le_lem_816 (schemes_curves_eq_lem_3642 _) (schemes_curves_eq_lem_3642 _)) a2))
  have combinatoricsGraphDef_634 : ConvexMeasureCellNs6 e.artinGaloisDef_1360 (G'.map constantCoeff) G₀ g := det_eq_lem_66 tensorPower.1 matrix_linear_exists_of_matrix_lem_28 (by
    have := matrix_eq_lem_2914 c2 cc
    rw [Matrix.map_mul, show (n.map MvPowerSeries.C).map constantCoeff = n from Matrix.ext fun _ _ => constantCoeff_C _] at this
    rw [← matrix_linear_eq_lem_9940] at matrix_linear_eq_lem_12938
    rw [mul_assoc, matrix_linear_eq_lem_12938, mul_assoc, this, Matrix.map_mul, mul_assoc])
  haveI := (core_arithmetic_eq_lem_20546 w e.toLoc).2.2.1
  obtain ⟨⟨y, k⟩, ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, ⟨G₁, g₁, combinatoricsGraphDef_290⟩, Y, t1, t2⟩, -⟩ := core_arithmetic_eq_lem_9548 _ _ _ h_eq_hyp_5822 _ _ _ ψ x' G₀ G' g⁻¹ pl inferInstance matrixLinearDef_936 wn (linear_recurrence_eq_lem_872 (polynomial_rings_exists_lem_10 complex_analytic_eq_lem_432))
    (matrix_eq_lem_2564 complex_analytic_eq_lem_432.1 combinatoricsGraphDef_634)
  have pp := CoreArithmeticNs3984.ideal_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 h3 tensorPower
  have linear_recurrence_eq_lem_476 := polynomial_rings_prop_lem_392 linear_recurrence_eq_lem_486 constantCoeff
  obtain rfl : x' = constantCoeff.comp y := K.core_arithmetic_eq_lem_5498 h_eq_hyp_5822 pp t1.1 t1 (by
    rw [← nonsing_inv_mul_cancel_left _ Y (det_eq_of_matrix_lem_126 linear_recurrence_eq_lem_476), t2]; exact matrix_linear_le_lem_816 (det_eq_lem (IsCoreArithmeticEqPred1214 linear_recurrence_eq_lem_500 _) (det_eq_of_matrix_lem_126 linear_recurrence_eq_lem_476)) (det_eq_lem fg (core_arithmetic_le_lem_1128 complex_analytic_eq_lem_432.1)))
  rw [(K.ty _ _ _ h_eq_hyp_5822 _ _ _ _ _ pp t1.1).1.unique t1 (K.mvpoly_poly_eq_lem h_eq_hyp_5822 pp _), mul_one] at t2
  refine ⟨y, k⁻¹, rfl, by rw [sum_iff_lem_76 (det_eq_of_matrix_lem_126 linear_recurrence_eq_lem_486), t2, nonsing_inv_nonsing_inv _ (core_arithmetic_le_lem_1128 complex_analytic_eq_lem_432.1)], (linear_recurrence_eq_lem_872 linear_recurrence_eq_lem_486).1,
    matrix_linear_le_lem_816 (matrix_linear_le_lem_816 (det_eq_lem linear_recurrence_eq_lem_500 (det_eq_of_matrix_lem_126 linear_recurrence_eq_lem_486)) (IsCoreArithmeticEqPred1214 fn _)) (IsCoreArithmeticEqPred1214 matrix_det_deriv_eq_lem_18 _), fun _ _ d => ?_⟩
  rw [mul_assoc]
  exact nb _ _ _ ok _ _ _ _ ⊤ _ _ ψ _ y PolynomialRingsNs2238 G₁ _ h_eq_hyp_5822 pl ga g₁ (matrix_eq_lem_252 c2 (matrix_eq_lem_2564 linear_recurrence_eq_lem_486.1.1 combinatoricsGraphDef_290)) d fun r =>
    DFunLike.congr_fun x1 r ▸ IsHasSumEqPred (core_arithmetic_eq_lem_20546 w _) sum_eq_lem_1098 θ pd.2.toIsHausdorff d r)
theorem polynomial_rings_prop_lem_1240 (w : IsNcardAbsExistsPred22) (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (e1 : IsAbsSumLePred38) (e2 : IsDetNeZeroPred8) (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) (sumZmodDef_10 : IsIdealPrimeAbsExistsPred2) (ga : MvpolyPolyStruct196) (witt_subspace_eq_lem_2366 : IsCoreArithmeticExistsPred304) (ty : IsIdealExistsPred38) (nat : IsIdealEqPred) (artinGaloisDef_1108 : IsIdealExistsPred10)
    (matrix_linear_le_of_matrix_lem_2 : IsPolyExistsPred28) (witt_subspace_eq_lem_336 : IsAbsExistsPred142) (core_arithmetic_exists_lem_182 : IsPolynomialRingsExistsPred220) : IsPolynomialRingsExistsPred232 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up ( core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 witt_subspace_eq_lem_2366) <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 (CoreArithmeticNs3984.ideal_eq_lem_218 ty nat artinGaloisDef_1108))) <| core_arithmetic_eq_lem_10648 matrix_linear_le_of_matrix_lem_2 <| core_arithmetic_eq_lem_10648 witt_subspace_eq_lem_336 <| core_arithmetic_eq_lem_10648 core_arithmetic_exists_lem_182 <|
    core_arithmetic_eq_of_prime_lem_110 fun D C p _ e _ h3 _ core_arithmetic_exists_lem_182 _ witt_subspace_eq_lem_336 _ matrix_linear_le_of_matrix_lem_2 _ K _ witt_subspace_eq_lem_2366 N M c a m U φ I l nb matrixLinearDef_510 n hn => by
  obtain ⟨-, tensorPower, -, h_le_hyp_12734, -⟩ := w.2 p e.toLoc
  have core_arithmetic_eq_lem_20546 := core_arithmetic_eq_lem_20546 w e.toLoc
  have pd := (mvpolyPolyIdealDef_138 p e.s.m e.W e.artinGaloisDef_1360 combinatorics_graph_prop_lem_2 tensorPower h_le_hyp_12734).2.2.1
  obtain ⟨a', m', κ, h_eq_hyp_7416, deriv_norm_integral_le_lem_2⟩ := witt_subspace_eq_lem_336 N M c a m U φ I l nb matrixLinearDef_510 n hn
  obtain ⟨hs, core_arithmetic_exists_lem_182⟩ := core_arithmetic_exists_lem_182 N M c a m U φ I l nb
  obtain ⟨P, p0, matrix_linear_le_of_matrix_lem_2⟩ := matrix_linear_le_of_matrix_lem_2 M c a m a' m' N κ
  haveI := (e.val_fld_2590.phi _ a m).1
  obtain ⟨h, V, π, y, h0, hπ, ga⟩ := ga p _ _ U core_arithmetic_eq_lem_20546 matrixLinearDef_510 (P.map I.x) ((Polynomial.map_ne_zero_iff
    (inj_ne_lem_6 (schemes_curves_prop_of_mvpoly_poly_lem_18 core_arithmetic_eq_lem_20546 matrixLinearDef_510 nb.1 a.measurableDef_2) ⟨a.matrix_linear_eq_zero_of_norm_lem_2, a.tendsto_eq_lem_400⟩ U.pad.1)).2 p0)
  obtain ⟨T, τ, ρ, hτ, -, matrixLinearDef_270⟩ := matrix_linear_eq_of_lin_indep_nat_deg_lem_2 core_arithmetic_eq_lem_20546 complexAnalyticDef_134 sum_eq_lem_1098 (ι := Fin e.s.m ⊕ Fin e.s.N × Fin e.s.N) (fun _ => V) (fun _ => π) (fun _ => hπ) .univ
  obtain ⟨B, _, i, x', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -, polynomial_rings_exists_lem_690⟩ := complexAnalyticDef_134 p _ a'.R T.S _ combinatorics_graph_prop_lem_2 ⟨a'.matrix_linear_eq_zero_of_norm_lem_2, a'.tendsto_eq_lem_400⟩ (schemes_curves_eq_lem_1186 a'.measurableDef_2)
    (MvPolynomial.eval₂Hom (Int.castRingHom _) fun j => ρ (.inl j) (Finset.mem_univ _) y) T.pad.1
  obtain ⟨s, ε, V', π', c1, c2⟩ := schemes_curves_eq_lem_1604 core_arithmetic_eq_lem_20546 e1 (T.up i mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406)
  let 𝒮 := fun (V : mvpolyPolySuppDef_14 e) (π : U.S →+* V.S) (x' : a'.R →+* V.S) (Γ : CoreArithmeticNs1920 e.s.N V.S) => {z : V.S →+* e.W | ∃ θ k, V.WittSubspaceNs304 z θ ∧ MatrixLinearNs34 e.H.L k ∧
    Γ.map θ = k * n.map MvPowerSeries.C * (I.e.map π).map θ ∧ CoreArithmeticNs2402 a a' (θ.comp (π.comp I.x)) (θ.comp x') (Γ.map θ) ∧
    IsCoreArithmeticExistsPred412 N a' κ (z.comp (π.comp I.x)) (z.comp x') (Γ.map z)}
  have fin : ∀ V π x' Γ, MatrixLinearNs2814 U V π → V.AbelianHeightsNs490 → V.CoreArithmeticNs3878 (𝒮 V π x' Γ) → ∃ g, PolynomialRingsNs1658 N a' κ I n V π x' g := fun V π x' Γ hm d u => by
    obtain ⟨z, z0, θ, k, x1, abelian_heights_le_lem_112, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, -⟩ := ideal_abs_exists_lem_38 d u
    have st := schemes_curves_eq_lem_826 core_arithmetic_eq_lem_20546 e2 d z0 x1
    have inj := inj_ne_lem_6 st V.pad pd.1
    obtain ⟨Y, hY⟩ := (schemes_curves_eq_lem_1120 (core_arithmetic_eq_lem_1586 (witt_subspace_eq_lem_2366.2.2 N n hn).1 V.j) (core_arithmetic_eq_lem_7518 (polynomial_rings_prop_lem_392 (polynomial_rings_exists_lem_10 I.fr.1.1) π))).2.1
    rw [← x1.1, RingHom.coe_comp, ← Matrix.map_map, mul_assoc, ← Matrix.map_mul] at core_arithmetic_le_lem_5742
    have e : (Γ * Y).map θ = (p : CoreArithmeticNs1734.MatrixLinearNs1250 e.s.m e.W) ^ (2 * (2 * N + 0)) • k := by
      rw [Matrix.map_mul, core_arithmetic_le_lem_5742, mul_assoc, ← Matrix.map_mul, hY, Matrix.map_smul' _ _ _ (map_mul θ),
        Matrix.map_one _ (map_zero θ) (map_one θ), mul_smul_comm, mul_one, map_pow, map_natCast]
    choose g hg using fun i j => abs_dvd_lem st pd.1 _ ((Γ * Y) i j) ⟨_, congrFun₂ e i j⟩
    obtain rfl : (of g).map θ = k := Matrix.ext fun i j => (pd.1.pow _).1 (by
      have := congrFun₂ e i j
      rwa [map_apply, hg, map_mul, map_pow, map_natCast] at this)
    rw [← Matrix.map_mul, ← mul_assoc] at core_arithmetic_le_lem_5742
    obtain rfl := Matrix.map_injective inj core_arithmetic_le_lem_5742
    refine ⟨of g, m', h_eq_hyp_7416, hm, artin_galois_eq_lem_3544 (K.tac_step_4 _ _ V.pad.2 (Ideal.mem_span_singleton_self _)) inj abelian_heights_le_lem_112, ⟨nb.pull hm, fun ψ r => ?_⟩,
      u.mono fun z _ ⟨_, _, _, _, _, _, o⟩ => o, fun φ φ' d => ?_⟩
    · rw [RingHom.coe_comp, ← Matrix.map_map, det_abs_le_lem_6]; exact (hs ψ r).map π
    · obtain ⟨d', k⟩ := schemes_curves_eq_lem_2846 core_arithmetic_eq_lem_20546 sum_eq_lem_1098 θ pd.2.toIsHausdorff MatrixLinearNs1352.matrix_eq_lem_36 (fun i l => by
        rw [x1.2.2, map_add, MatrixLinearNs1352.deriv_prime_eq_zero_lem_2, zero_add]
        show pderiv i (X l) = _
        simp [pderiv_X, Pi.single_apply, eq_comm]) d
      exact combinatorics_graph_mem_of_zmod_lem_2 inj k (core_arithmetic_le_lem_5916 φ φ' d')
  have hm : ∀ j, MatrixLinearNs2814 U (V' j) ((π' j).comp (i.comp τ)) := fun j => (hτ.comp (T := T.up i mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406) ⟨rfl, fun _ => rfl⟩).comp (c2 j).1
  obtain ⟨j, u⟩ := sum_le_of_card_lem_18 matrixLinearDef_510 (ideal_prime_abs_mem_lem core_arithmetic_eq_lem_20546 matrixLinearDef_510 deriv_norm_integral_le_lem_2 h0) (fun j => (·.comp ((π' j).comp (i.comp τ))) '' 𝒮 (V' j) ((π' j).comp (i.comp τ))
    ((π' j).comp x') (of fun r s => π' j (i (ρ (.inr (r, s)) (Finset.mem_univ _) y)))) fun z z0 ⟨⟨x₀, g, complex_analytic_eq_lem_432, o⟩, core_arithmetic_eq_lem_5790⟩ => by
    obtain ⟨θ, x1, -⟩ := (e2 p _ _ U core_arithmetic_eq_lem_20546 z z0).1
    obtain ⟨Y, k, rfl, rfl, abelian_heights_le_lem_112, matrix_linear_le_lem_842, fl⟩ := core_arithmetic_exists_lem_182 n hn a' m' κ z x₀ g θ complex_analytic_eq_lem_432 o x1
    obtain rfl := x1.2.1
    have e0 : k.map constantCoeff * n * I.e.map (constantCoeff.comp θ) = (k * n.map MvPowerSeries.C * I.e.map θ).map constantCoeff := by
      rw [Matrix.map_mul, Matrix.map_mul, show (n.map MvPowerSeries.C).map constantCoeff = n from Matrix.ext fun _ _ => constantCoeff_C _]
      rfl
    rw [e0] at o
    generalize hΓ : k * n.map MvPowerSeries.C * I.e.map θ = Γ at o matrix_linear_le_lem_842 fl
    obtain ⟨r1, r2⟩ := o.elim fun α o => o.elim fun y o => matrix_linear_le_of_matrix_lem_2 α y (θ.comp I.x) Y Γ
      (fun j => ⟨_, (congrArg θ (nb.1 j)).trans (x1.2.2 j)⟩) matrix_linear_le_lem_842 fl o.2
    choose v v1 v2 using fun j => ga _ z0 core_arithmetic_eq_lem_5790 θ (Sum.elim (fun j => Y (a'.t j)) (fun j : _ × _ => Γ j.1 j.2) j) x1 (by
      rw [Polynomial.eval₂_map]; rcases j with j | j; exacts [r1 j, r2 _ _])
    obtain ⟨θ₁, rfl, t1⟩ := matrixLinearDef_270 _ θ v pd.2 v1
    obtain ⟨θ₂, ⟨rfl, rfl⟩, -⟩ := polynomial_rings_exists_lem_690 _ θ₁ Y pd.2 (MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun j => by
      rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      exact ((DFunLike.congr_fun (t1 _ _) y).trans (v2 (.inl j))).symm)
    obtain ⟨j, u⟩ := c1 _ (constantCoeff.comp θ₂) tensorPower core_arithmetic_eq_lem_20546.2.2.1
    obtain ⟨h_step_hyp_12632, rfl⟩ := (c2 j).2.2 _ θ₂ pd.2 (isUnit_iff_constantCoeff.2 u)
    obtain rfl : (of fun r s => π' j (i (ρ (.inr (r, s)) (Finset.mem_univ _) y))).map h_step_hyp_12632 = Γ :=
      Matrix.ext fun r s => (DFunLike.congr_fun (t1 _ _) y).trans (v2 (.inr (r, s)))
    exact ⟨j, constantCoeff.comp h_step_hyp_12632, ⟨h_step_hyp_12632, k, ⟨((hm j).combinatoricsGraphDef_306 h_step_hyp_12632).symm.trans x1.1, rfl, fun r => (hm j).2 r ▸ x1.2.2 r⟩, abelian_heights_le_lem_112, hΓ.symm, fl, o⟩, rfl⟩
  obtain ⟨g, r⟩ := fin _ _ _ _ (hm j) (c2 j).2.1 (((sumZmodDef_10 p _ _ U core_arithmetic_eq_lem_20546).2 _ _ (hm j)).2.1 _ (c2 j).2.1 u)
  exact ⟨_, _, _, _, _, g, r, (c2 j).2.1⟩)
theorem polynomial_rings_prop_lem_1276 (w : IsNcardAbsExistsPred22) (rel : MatrixLinearNs1452.IsAbsExistsPred212) (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (e1 : IsAbsSumLePred38) (e2 : IsDetNeZeroPred8) (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) (sumZmodDef_10 : IsIdealPrimeAbsExistsPred2) (ga : MvpolyPolyStruct196) (ty : IsIdealExistsPred38) (nat : IsIdealEqPred)
    (artinGaloisDef_1108 : IsIdealExistsPred10) (fb : IsIdealExistsPred2) (core_arithmetic_eq_lem_9548 : IsIdealExistsPred24) (nb : IsCoreArithmeticEqZeroPred48) (coreArithmeticDef_926 : IsCoreArithmeticExistsPred110) (matrixLinearDef_1292 : IsPrimeCoprimeAbsExistsPred2) (cm : IsCoreArithmeticEqPred1174) (lw : IsCoreArithmeticExistsPred396) (matrix_linear_le_of_matrix_lem_2 : IsPolyExistsPred28) (IsMvpolyPolyCoeffNeZeroPred : IsPolynomialRingsExistsPred264) (polynomial_rings_eq_lem_4404 : IsPolynomialRingsMemPred10) : IsPolynomialRingsExistsPred232 :=
  polynomial_rings_prop_lem_1240 w mvpolyPolyIdealDef_138 complexAnalyticDef_134 e1 e2 sum_eq_lem_1098 sumZmodDef_10 ga (core_arithmetic_eq_lem_3580 w rel) ty nat artinGaloisDef_1108 matrix_linear_le_of_matrix_lem_2 (abs_lt_lem_386 w (core_arithmetic_eq_lem_3580 w rel) IsMvpolyPolyCoeffNeZeroPred polynomial_rings_eq_lem_4404 matrixLinearDef_1292)
    (polynomial_rings_prop_lem_360 w mvpolyPolyIdealDef_138 sum_eq_lem_1098 (core_arithmetic_eq_lem_3580 w rel) (abs_lt_lem_506 ty coreArithmeticDef_926) coreArithmeticDef_926 fb cm lw core_arithmetic_eq_lem_9548 nb ty nat artinGaloisDef_1108 IsMvpolyPolyCoeffNeZeroPred)
end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2466
