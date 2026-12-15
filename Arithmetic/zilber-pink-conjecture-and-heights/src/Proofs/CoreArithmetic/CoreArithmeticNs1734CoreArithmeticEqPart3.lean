import Proofs.ArtinGalois.CoreArithmeticNs1734MatrixMem252
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs16CoreArithmeticEqPart2
import Proofs.ArtinGalois.CoreArithmeticNs3352SubmoduleExistsPred66
import Proofs.ArtinGalois.CoreArithmeticNs1734ArtinGaloisMem
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280
open PolynomialRingsNs1684 (ArtinGaloisNs2550 ConvexMeasureSitesNs Eqv matrixMatrixDef_106 CoreArithmeticNs3878 val_iff_lem_160)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [hp : Fact p.Prime] {e : ConvexMeasureNs1330 D C p}
variable {Y c₀ Λ} {P : ArtinGaloisNs1088 e} {b γ ϱ N f h₁ Q Z Δ} {𝔱 : MatrixLinearNs1520 D.n} {r₀ c c' : ℕ}
omit hp in
theorem core_arithmetic_eq_lem_11154 {ζ ζ' : ℂ} (h : IsAlgebraic ℚ ζ) (h' : IsAlgebraic ℚ ζ') :
    PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 ζ).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 ζ')) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (z : ℂ) => IsAlgebraic ℚ z ∧ ∀ σ : ℂ ≃+* ℂ, σ z = z → σ ζ = ζ ∧ σ ζ' = ζ' :=
  PureShimuraBounds.CoreArithmeticNs3352.mvpoly_poly_coeff_ne_zero_lem 9 (artin_galois_eq_lem_634 h h') fun R b s => (PureShimuraBounds.CoreArithmeticNs3352.CoreArithmeticNs16.core_arithmetic_eq_lem_24560 R _ _ b s.1 s.2).imp fun _ k => ⟨k.1, PureShimuraBounds.CoreArithmeticNs3352.MatrixLinearNs2610.bij_iff_lem k.1, k.2⟩
omit hp in
theorem core_arithmetic_eq_lem_18406 : IsArtinGaloisEqPred1840 := by
  rintro S ⟨env, rec, root, core_arithmetic_prop_lem_288, grp, -, sum_eq_lem_2258, base, rat, core_arithmetic_eq_lem_19560, core_arithmetic_le_lem_1400, tor, pass, polynomial_rings_eq_lem_4332, theta, matrix_linear_eq_of_det_lem, den, ord, -, -⟩ hb cen D IsCoreArithmeticExistsPred526 r₀ hr h2
  obtain ⟨g, c1, ζ, matrix_linear_mem_lem_1776, env⟩ := env D IsCoreArithmeticExistsPred526
  obtain ⟨matrixDef_284, ζ', hR, matrix_linear_ne_zero_lem_38, rec⟩ := rec D IsCoreArithmeticExistsPred526
  obtain ⟨convexMeasureDef_830, hT, root⟩ := root D (3 * r₀) (by omega)
  obtain ⟨z, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := core_arithmetic_eq_lem_11154 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  obtain ⟨abelianHeightsDef_244, hY, core_arithmetic_prop_lem_288⟩ := core_arithmetic_prop_lem_288 D _ g IsCoreArithmeticExistsPred526
  obtain ⟨c2, -, grp⟩ := grp D _ g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12938, -, sum_eq_lem_2258⟩ := sum_eq_lem_2258 D _ g IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_634, -, base⟩ := base D _ g IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_290, -, rat⟩ := rat D _ g IsCoreArithmeticExistsPred526
  obtain ⟨polynomial_rings_prop_lem_1164, -, core_arithmetic_eq_lem_19560⟩ := core_arithmetic_eq_lem_19560 D _ g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_prop_lem_1382, -, core_arithmetic_le_lem_1400⟩ := core_arithmetic_le_lem_1400 D _ g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_prop_lem_1058, -, tor⟩ := tor g.toPolynomialRingsNs1658
  obtain ⟨mvpoly_poly_eq_lem_1628, hP, pass⟩ := pass D _ g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12148, -, polynomial_rings_eq_lem_4332⟩ := polynomial_rings_eq_lem_4332 D _ g IsCoreArithmeticExistsPred526
  obtain ⟨h_mem_hyp_3274, -, ord⟩ := ord D _ g IsCoreArithmeticExistsPred526
  obtain ⟨core_arithmetic_eq_lem_17624, -, hb⟩ := hb D _ g IsCoreArithmeticExistsPred526
  obtain ⟨_, theta⟩ := theta D
  obtain ⟨cont_deriv_norm_eq_lem_4, den⟩ := den D
  have h0 : 0 < convexMeasureDef_830 * (mvpoly_poly_eq_lem_1628 * matrixDef_284) := by positivity
  obtain ⟨mvpoly_poly_coeff_le_lem_92, -, cen⟩ := cen r₀ _ hr.out.pos h0 D _ g IsCoreArithmeticExistsPred526
  refine ⟨_, c1 + matrixDef_284 + abelianHeightsDef_244 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + polynomial_rings_prop_lem_1164 + matrix_linear_prop_lem_1382 + matrix_linear_prop_lem_1058 + mvpoly_poly_eq_lem_1628 + matrix_linear_eq_lem_12148 + h_mem_hyp_3274 + core_arithmetic_eq_lem_17624 + mvpoly_poly_coeff_le_lem_92 + r₀, z, h0, matrix_linear_mem_lem_616,
    fun p v y u cp matrix_linear_le_lem_2338 cg hc hz good mk => ?_⟩
  haveI := Fact.mk v.hp.1
  obtain ⟨e, rfl, eg⟩ := env p v (by omega) cp (polynomialRingsDef_754 _ hz).1
  have G : ArtinGaloisNs1534 e := fun a h => ⟨((sum_eq_lem_2258 p e eg (by omega)).2 a ((grp p e eg (by omega)).2.1 h)).1,
    (((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2 a h).2⟩
  have R : CoreArithmeticNs286 e (3 * r₀) matrixDef_284 convexMeasureDef_830 := ⟨fun x 𝔱 f u => rec p e.v x 𝔱 f u (by omega) (polynomialRingsDef_754 _ hz).2, root p⟩
  obtain ⟨Y, core_arithmetic_prop_lem_288⟩ := core_arithmetic_prop_lem_288 p e eg (by omega)
  obtain ⟨E, b, γ, IsSubmoduleAbsExistsPred58, bs⟩ := base p e eg (by omega) y u good mk
  obtain ⟨η, h_norm_le_hyp_56, h_norm_le_hyp_86, h_le_hyp_8664, val_fld_1200⟩ := (core_arithmetic_le_lem_1400 p e eg (by omega) ⟨⟨r₀, hr.out⟩, (by omega : r₀ ≠ p)⟩ _ b γ u h2 bs mk IsSubmoduleAbsExistsPred58 matrix_linear_le_lem_2338 cg).1
  obtain ⟨j, sj⟩ := (rat p e eg (by omega) _ b γ bs).2.2 η h_norm_le_hyp_56 h_norm_le_hyp_86
  obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, m, hm, -, pp⟩ := ((rat p e eg (by omega) _ b γ bs).2.1 η j sj).2 h_le_hyp_8664
  have wn := bs.2.2.2.2.2
  have matrixLinearDef_1370 := core_arithmetic_eq_lem_19560 p e eg (by omega) _ b γ bs
  obtain ⟨ϱ, t1, t2, matrix_linear_le_lem_2088⟩ := tor p e.toLoc (congrArg CoreArithmeticNs3436.toPolynomialRingsNs1658 eg) (by omega) b {j ^ m} (artin_galois_mem_lem_520 wn).1 matrixLinearDef_1370.1 bs.2.2.1 (by
    simp only [Finset.mem_singleton, forall_eq]
    exact ⟨pow_mem mvpolyPolyDef_950 m, matrixLinearDef_1370.2 _ _ pp, (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) core_arithmetic_eq_lem_9840), Commute.pow_left prop_fld_68 m, trivial,
      pp.2.2⟩)
  obtain ⟨B, hB⟩ := convex_measure_eq_lem_7126 (p := p) e.v.ν ϱ
  obtain ⟨f, h₁, Q, Z, Δ, mvpolyPolyIdealDef_138⟩ := pass p e eg (by omega) _ Y core_arithmetic_prop_lem_288 ⊤ _ b γ ϱ B bs (artin_galois_mem_lem_520 wn).2 t1 t2 hB
  obtain ⟨c, x, h, a1, a2⟩ := mvpolyPolyIdealDef_138.unit
  obtain ⟨𝔱, -, -, mt, -, -, -, -, -, -, -, ta, -⟩ := polynomial_rings_eq_lem_4332 p e eg (by omega) Z c x h _ _ _ a1 a2 pp.1.1 pp.1.2.1
    (mvpolyPolyIdealDef_138.fix _ _ pp (matrix_linear_le_lem_2088 _ (Finset.mem_singleton_self _))) (val_fld_1200.pow hm)
  have ta := ta γ (matrix_mem_lem_252 bs.2.2.2.1) pp.2.1.symm
  obtain ⟨a, ha⟩ := hb p e eg (by omega) (2 * (mvpoly_poly_eq_lem_1628 * (B + 1)))
  obtain ⟨x, hx, w, w', E', -, lw, mv, st⟩ := ord p e eg (by omega) _ _ Y ⊤ 0 ⊤ _ b γ ϱ _ f h₁ Q Z Δ a hY hP core_arithmetic_prop_lem_288 (polynomial_rings_eq_lem_6746 bs).1
    (polynomial_rings_eq_lem_6746 bs).2 bs wn mvpolyPolyIdealDef_138 ha
  obtain ⟨α, β, -, -, -, -, -, -, matrix_linear_eq_lem_8308, core_arithmetic_le_lem_5312, mt', h_step_hyp_12992, δ, d1, d2, d3, core_arithmetic_le_lem_3474⟩ := mvpolyPolyIdealDef_138.core_arithmetic_eq_lem_18274 R G (by omega) hR bs.2.2.2.1 mt ta mv (mvpoly_poly_eq_lem_1628 * matrixDef_284)
  obtain ⟨t, ht, sp⟩ := (matrix_linear_eq_of_det_lem D _ x mt').2
  obtain ⟨θ, N, -, h_le_hyp_7984, -, h_step_hyp_47404⟩ := theta x hx.1 t (∑ i, (t i).natAbs) (fun i => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.single_le_sum (f := fun i => (t i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) (matrix_linear_eq_lem_8956 mt'.1.2.2 ((mt'.2 _).1 ht))
  have h_step_hyp_20378 := h_step_hyp_47404 1 one_pos
  rw [pow_one] at h_step_hyp_20378
  have i0 : LinearRecurrenceNs20 D _ θ := ⟨h_le_hyp_7984.2.1, (artin_galois_eq_lem_7850 h_le_hyp_7984).2.1, fun z hz => (h_step_hyp_20378.2 z).2 ((mt'.2 z).1 hz _ ht)⟩
  have h_exists_hyp_290 := sp.trans (Nat.add_le_add_right (Nat.sub_le_sub_right (convex_measure_le_lem_1108 h_step_hyp_20378.1) 1) _)
  have deriv_norm_integral_le_lem_2 := fun δ N' i => den _ x θ δ N N' mt' i0 i (artin_galois_eq_lem_7850 h_le_hyp_7984) h_exists_hyp_290
  have abs_exists_lem_148 := linear_recurrence_prop_of_prime_lem_4 (E := (abelianHeightsDef_244 * mvpoly_poly_eq_lem_1628 * (a + 1) * p ^ (mvpoly_poly_eq_lem_1628 * (B + 1) + 1)) ^ h_mem_hyp_3274 + N + (N + 2) ^ cont_deriv_norm_eq_lem_4 * p ^ (convexMeasureDef_830 * (mvpoly_poly_eq_lem_1628 * matrixDef_284)) +
      ((N + 2) ^ cont_deriv_norm_eq_lem_4 + (convexMeasureDef_830 * (mvpoly_poly_eq_lem_1628 * matrixDef_284) + 1) * (f * matrixDef_284)))
    ⟨by omega, dvd_mul_right _ _, Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three e.v.hp.1).2 (by omega))
      ((Nat.coprime_primes hr.out e.v.hp.1).2 (by omega))⟩ IsSubmoduleAbsExistsPred58 lw (G.core_arithmetic_eq_lem_90 (matrix_mem_lem_252 bs.2.2.2.1)).1
    (fun q => (core_arithmetic_mem_lem_518 bs.2.2.2.1 q).2) matrix_linear_eq_lem_8308 core_arithmetic_le_lem_5312 mt' ((h_step_hyp_12992 γ).1 ta) i0 (artin_galois_eq_lem_7850 h_le_hyp_7984) (deriv_norm_integral_le_lem_2 θ 1 i0).2.1 ⟨(deriv_norm_integral_le_lem_2 θ 1 i0).1, h_exists_hyp_290⟩
    (fun δ N' i => (deriv_norm_integral_le_lem_2 δ N' i).2.2) d1 d2 (Nat.mul_pos mvpolyPolyIdealDef_138.frob.1 hR) d3 core_arithmetic_le_lem_3474
    (fun M l => ⟨(st M l).1.1, (st M l).2 _ (by omega)⟩) (by omega) (by omega) (by omega)
  have le : p ^ mvpoly_poly_coeff_le_lem_92 ≤ p ^ (c1 + matrixDef_284 + abelianHeightsDef_244 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + polynomial_rings_prop_lem_1164 + matrix_linear_prop_lem_1382 + matrix_linear_prop_lem_1058 + mvpoly_poly_eq_lem_1628 + matrix_linear_eq_lem_12148 + h_mem_hyp_3274 + core_arithmetic_eq_lem_17624 + mvpoly_poly_coeff_le_lem_92 + r₀) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := cen p e eg (by omega) _ b γ u _ _ x w _ θ δ bs mk IsSubmoduleAbsExistsPred58 abs_exists_lem_148
  refine ⟨_, _, x, w, _, θ, δ, abs_exists_lem_148, ?_, fun schemesCurvesDef_654 => ?_, trivial⟩
  · rw [mul_comm convexMeasureDef_830]
    exact ((mul_dvd_mul_right mvpolyPolyIdealDef_138.frob.2.2.1 matrixDef_284).trans (artin_galois_le_lem_1790 hR)).trans ((dvd_mul_right _ _).trans (artin_galois_le_lem_1790 hT))
  · obtain ⟨η, a, b, c, ⟨N, d, d'⟩, N', f, f'⟩ := linear_recurrence_eq_lem_486 schemesCurvesDef_654
    exact ⟨η, a, b, c, ⟨N, d.trans le, d'⟩, N', f.trans le, f'⟩
end PureShimura.CoreArithmeticNs1734
