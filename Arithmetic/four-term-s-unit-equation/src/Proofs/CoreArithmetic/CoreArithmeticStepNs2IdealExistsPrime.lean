import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticStep

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780.CoreArithmeticStepNs2
open Arithmetic2.CoreArithmeticNs2070

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [CoreArithmeticTypeclass2 K t]
local notation "T" => coeff_abs_eq_zero_lem K t
variable {C : CoreArithmeticNs104 K t} {μ π a δ s w b c r n Q : coreArithmeticDef_1030 K t} (N : CoreArithmeticStepNs2 C μ π a δ s w b c r n Q)
include N

theorem ideal_exists_of_prime_lem {j₀ : coreArithmeticDef_1030 K t} (c₀ : ArtinGaloisNs2926 j₀) (h₀ : polynomial_rings_eq_lem_2 (C.p - j₀ * C.x * C.z) ≤ polynomial_rings_eq_lem_2 (μ ^ 2)) : ∃ e k l g L : coreArithmeticDef_1030 K t,
    ArtinGaloisNs2926 e ∧ ArtinGaloisNs2926 k ∧ ArtinGaloisNs2926 l ∧
    s ^ 2 + T + π ^ 2 * s - (e * Q + k * T ^ 2 + l * 1) = g ∧ polynomial_rings_eq_lem_2 L ≤ max (polynomial_rings_eq_lem_2 (μ ^ 2)) (polynomial_rings_eq_lem_2 ((π ^ 2) ^ 2 * μ)) ∧
    polynomial_rings_eq_lem_2 (g ^ 2) ≤ polynomial_rings_eq_lem_2 L ∧ polynomial_rings_eq_lem_2 (e ^ 2 + μ) ≤ polynomial_rings_eq_lem_2 L ∧ polynomial_rings_eq_lem_2 (μ * π ^ 2 + e ^ 3) ≤ polynomial_rings_eq_lem_2 L := by
  have := N.subsetLogPrice; have := N.matrixLinearDef_1292; have := N.val_fld_2010; have := N.mvpolyPolyDef_574; have := N.cc; have := N.IsCoreArithmeticLtPred24; have := N.val_fld_852; have matrixDetDef_12 := N.matrixDetDef_12
  have := N.ga; have := N.val_fld_3610; have := C.convexMeasureDef_464; have := C.submoduleZmodDef_2; have := C.gp
  have hμ := N.hμ
  have hE : polynomial_rings_eq_lem_2 (s ^ 2 + T + π ^ 2 * s) < 1 := (congrArg polynomial_rings_eq_lem_2 (by ring)).trans_lt (schemes_curves_le_lem_88 (schemes_curves_le_lem_88 N.hs
    ((schemes_curves_le_lem_272 2 T).trans_lt (by rw [C.polynomial_rings_not_lem_24]; norm_num))) ((schemes_curves_le_lem_272 π (π * s)).trans_lt N.hπ))
  obtain ⟨e, k, l, ce, coreArithmeticDef_926, cl, ne, matrix_eq_lem_630, matrixLinearDef_216, ho⟩ := C.core_arithmetic_exists_lem_1134 (k := 2) (f' := T ^ 2) (f'' := 1) (g := s ^ 2 + T + π ^ 2 * s) matrixDetDef_12
    (by gg) (by gg) (fun R v x hx y hy z hz h => by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at h
      obtain ⟨h1, h2, h3⟩ := PolynomialRingsNs712.core_arithmetic_eq_zero_lem_700 (R.core_arithmetic_mem_lem_348 v) (N.matrixLinearDef_666 R v) (pow_mem hx 2) (pow_mem hy 2) (pow_mem hz 2) (by
        c2 (R.G v).two, (x * R.ρ v Q + y * R.T v ^ 2 + z) * h + x ^ 2 * N.core_arithmetic_le_lem_4244 R v)
      exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2,
        pow_eq_zero_iff two_ne_zero |>.1 h3⟩) (by gg)
  replace ne := ne.trans_lt hE
  replace matrix_eq_lem_630 := matrix_eq_lem_630.trans_lt hE
  replace matrixLinearDef_216 := matrixLinearDef_216.trans_lt hE
  obtain ⟨g, hg⟩ : ∃ g, s ^ 2 + T + π ^ 2 * s - (e * Q + k * T ^ 2 + l * 1) = g := ⟨_, rfl⟩
  have mvpolyPolyDef_250 : SchemesCurvesNs400 2 g := by rw [← hg]; gg
  have matrix_linear_eq_lem_8260 : polynomial_rings_eq_lem_2 g < 1 := hg ▸ schemes_curves_lt_lem_68 hE (schemes_curves_le_lem_88 (schemes_curves_le_lem_88 ((schemes_curves_le_lem_272 _ _).trans_lt ne) ((schemes_curves_le_lem_272 _ _).trans_lt matrix_eq_lem_630))
    ((schemes_curves_le_lem_272 _ _).trans_lt matrixLinearDef_216))
  have sp : ∀ {x : coreArithmeticDef_1030 K t} (m : ℕ), polynomial_rings_eq_lem_2 x < 1 → polynomial_rings_eq_lem_2 (x ^ (m + 1)) < 1 := fun m h =>
    (congrArg polynomial_rings_eq_lem_2 (pow_succ _ m)).trans_lt ((schemes_curves_le_lem_254 _ _).trans_lt h)
  obtain ⟨L1, -, e1⟩ := abs_le_lem_806 (g ^ 2) (e ^ 2 + μ)
  obtain ⟨L2, -, e2⟩ := abs_le_lem_806 (k ^ 2 + l ^ 2 + (w + c) ^ 4 + μ * (k + l)) (μ * π ^ 2 + e ^ 3)
  obtain ⟨L, artinGaloisDef_1328, eL⟩ := abs_le_lem_806 L1 L2
  rw [e1, e2] at eL
  have mvpoly_poly_eq_lem_1986 := ((le_max_left _ _).trans (le_max_left _ _)).trans eL.ge
  have polynomial_rings_eq_lem_4406 := ((le_max_right _ _).trans (le_max_left _ _)).trans eL.ge
  have polynomial_rings_eq_lem_3516 := ((le_max_left _ _).trans (le_max_right _ _)).trans eL.ge
  have polynomial_rings_exists_lem_690 := ((le_max_right _ _).trans (le_max_right _ _)).trans eL.ge
  refine ⟨e, k, l, g, L, ce, coreArithmeticDef_926, cl, hg, le_of_not_gt fun hL => ?_, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_exists_lem_690⟩
  have idealDef_218 : polynomial_rings_eq_lem_2 L < 1 := eL.trans_lt (max_lt (max_lt (sp 1 matrix_linear_eq_lem_8260) (schemes_curves_le_lem_88 (sp 1 ne) hμ)) (max_lt
    (schemes_curves_le_lem_88 (schemes_curves_le_lem_88 (schemes_curves_le_lem_88 (sp 1 matrix_eq_lem_630) (sp 1 matrixLinearDef_216)) (sp 3 N.small)) ((schemes_curves_le_lem_272 _ _).trans_lt hμ))
    (schemes_curves_le_lem_88 ((schemes_curves_le_lem_272 _ _).trans_lt hμ) (sp 2 ne))))
  obtain ⟨y, ideal_norm_ideal_iff_lem, rfl⟩ := artinGaloisDef_1328.matrix_linear_exists_of_poly_lem two_pos
  have hn := N.hn.trans_lt hL
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := max_lt_iff.1 hL
  have p0 := (sum_exists_lem_68 _).trans_lt m1
  have sumDef_200 := artin_galois_ne_zero_lem_640 p0
  have ny : polynomial_rings_eq_lem_2 y < 1 := (core_arithmetic_ne_zero_lem_14 (g := 1) (by rwa [one_pow, schemes_curves_eq_zero_lem_50])).trans_eq schemes_curves_eq_zero_lem_50
  obtain ⟨G, rfl, -, h_step_hyp_22126⟩ := ideal_norm_ideal_iff_lem.discr_finrank_dvd_lem (core_arithmetic_le_lem_2528 two_ne_zero mvpoly_poly_eq_lem_1986)
  replace mvpolyPolyDef_250 := h_step_hyp_22126 2 mvpolyPolyDef_250
  obtain ⟨i, h4, ci, -⟩ := artinGaloisDef_1328.discr_finrank_dvd_lem polynomial_rings_eq_lem_4406
  obtain ⟨j, h5, val_lt_lem_128, -⟩ := artinGaloisDef_1328.discr_finrank_dvd_lem polynomial_rings_eq_lem_3516
  obtain ⟨x, hx, artinGaloisDef_132, -⟩ := artinGaloisDef_1328.discr_finrank_dvd_lem polynomial_rings_exists_lem_690
  replace ci := ci (by cn)
  replace val_lt_lem_128 := val_lt_lem_128 (by cn)
  replace artinGaloisDef_132 := artinGaloisDef_132 (by cn)
  obtain ⟨S, hS⟩ : ∃ S, S = i * T ^ 4 * (1 + T) ^ 2 + j * T ^ 5 + x * s * T ^ 3 * (1 + T) ^ 3 + (1 + T) ^ 4 * G ^ 2 * T :=
    ⟨_, rfl⟩
  obtain ⟨y₀, y₁, g₀, g₁, hW, he⟩ : ∃ y₀ y₁, SchemesCurvesNs400 3 y₀ ∧ SchemesCurvesNs400 3 y₁ ∧
      polynomial_rings_eq_lem_2 (Q ^ 4 * C.p - y ^ 2 * (j₀ * S) - T ^ 7 * y₀ - y₁) < polynomial_rings_eq_lem_2 (y ^ 2) ∧ polynomial_rings_eq_lem_2 (e ^ 4) < polynomial_rings_eq_lem_2 (y ^ 2) := by
    obtain ⟨B, _, ψ, hψ⟩ := core_arithmetic_mem_lem_4 (K := K) (t := t) p0
    have f := fun {z : coreArithmeticDef_1030 K t} (h : polynomial_rings_eq_lem_2 z < 1) => (hψ _).2 (artinGaloisDef_1328.core_arithmetic_le_lem_36 sumDef_200 h)
    have g1 := f N.hπ
    have g2 := f ne
    have coreArithmeticDef_2204 := f matrix_eq_lem_630
    have artin_galois_eq_lem_10278 := f matrixLinearDef_216
    have artin_galois_eq_lem_1364 := f N.small
    have artin_galois_eq_lem_4184 := f ny
    have matrix_linear_eq_lem_266 := (hψ _).2 (core_arithmetic_ne_zero_lem_184 (core_arithmetic_ne_zero_lem_14 m1) le_rfl)
    have matrix_linear_eq_lem_11610 := (hψ _).2 m1
    have finrank_eq_lem_10 := (hψ _).2 (core_arithmetic_ne_zero_lem_184 (core_arithmetic_ne_zero_lem_14 m1) (core_arithmetic_ne_zero_lem_14 hn).le)
    have prop_fld_1818 := (hψ _).2 hn
    have matrix_linear_eq_zero_lem_256 := (hψ _).2 log_sum_prod_exists_lem
    have val_fld_5336 := (hψ _).2 (h₀.trans_lt m1)
    have a0 := congrArg ψ N.two
    have a1 := congrArg ψ N.hQ
    have a2 := congrArg ψ hg
    have a3 := congrArg ψ N.hr
    have polynomial_rings_le_lem_1128 := congrArg ψ h4
    have polynomial_rings_le_lem_1056 := congrArg ψ h5
    have polynomial_rings_exists_lem_148 := congrArg ψ hx
    have a7 := congrArg ψ N.ha
    have core_arithmetic_le_lem_6554 := congrArg ψ N.hd
    have artin_galois_le_lem_2288 := congrArg ψ (congrArg₂ (· * ·) N.hx N.hz)
    refine ⟨j₀ * (1 + π ^ 4 * (s ^ 2 + π ^ 2 * r ^ 2 + (w + c) ^ 2) + k ^ 2 * T * (C.x * C.z) +
      e ^ 2 * ((w + c) ^ 2 + s ^ 2) + μ * π ^ 2 * Q + μ * k + μ * a + μ + μ * π ^ 2 * b),
      j₀ * (T ^ 3 + π ^ 4 * T * s ^ 2 + l ^ 2 * (C.x * C.z) + e ^ 2 * ((w + c) ^ 2 * T ^ 3 + T * s ^ 2) + μ * l * T ^ 3 +
      T ^ 2 * μ * (a + π ^ 2 * δ) + μ * (1 + π ^ 2 * w) * T ^ 3), by gg, by gg, ?_⟩
    rw [← hψ, ← hψ, hS]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278 artin_galois_eq_lem_1364 artin_galois_eq_lem_4184 matrix_linear_eq_lem_266 matrix_linear_eq_lem_11610 finrank_eq_lem_10 prop_fld_1818 matrix_linear_eq_zero_lem_256 val_fld_5336 a0 a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 core_arithmetic_le_lem_6554 artin_galois_le_lem_2288 ⊢
    have two : (2 : B) = 0 := by linear_combination a0 + ψ μ ^ 2 * ψ π ^ 16 * matrix_linear_eq_lem_11610
    refine ⟨?_, by linear_combination (ψ e ^ 2 - ψ μ) * polynomial_rings_le_lem_1128 + ψ e * ψ i * g2 - ψ y * ψ i * matrix_linear_eq_lem_266 + matrix_linear_eq_lem_11610⟩
    linear_combination ψ j₀ * core_arithmetic_prop_lem_3402 two a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 core_arithmetic_le_lem_6554 rfl artin_galois_le_lem_2288 g1 coreArithmeticDef_2204 artin_galois_eq_lem_10278 artin_galois_eq_lem_1364 artin_galois_eq_lem_4184 matrix_linear_eq_lem_266 matrix_linear_eq_lem_11610 finrank_eq_lem_10 prop_fld_1818 matrix_linear_eq_zero_lem_256 + ψ Q ^ 4 * val_fld_5336
  obtain ⟨u, u', det_eq_lem_344, h_step_hyp_5932, e2⟩ := N.core_arithmetic_exists_lem_1178 (S := G ^ 4 * C.p) (y := k ^ 4 * T * C.p + e ^ 4 * y₀)
    (y' := l ^ 4 * C.p + e ^ 4 * y₁) artinGaloisDef_1328 m1 log_sum_prod_exists_lem (by gg) (by gg) (by
      obtain ⟨B, _, ψ, hψ⟩ := core_arithmetic_mem_lem_4 (K := K) (t := t) (schemes_curves_ne_zero_lem_188 (pow_ne_zero 2 sumDef_200))
      have g1 := (hψ _).2 (core_arithmetic_ne_zero_lem_184 he (polynomial_rings_eq_lem_2428 hW.le (schemes_curves_le_lem_272 (y ^ 2) (j₀ * S))))
      have g2 := (hψ _).2 (core_arithmetic_ne_zero_lem_184 m1 m1.le)
      have a0 := congrArg ψ N.two
      rw [← hψ, show s ^ 2 + T + π ^ 2 * s = e * Q + k * T ^ 2 + l + y * G by linear_combination hg]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 a0 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + ψ π ^ 16 * g2
      c2 two, g1)
  obtain ⟨R, ⟨o, core_arithmetic_prop_lem_698, hs, hG, hu, hu'⟩, z, z', hz, hz', e1⟩ := N.core_arithmetic_exists_lem_718 [(1, s), (2, G), (3, u), (3, u')]
    ⟨N.subsetLogPrice, mvpolyPolyDef_250, det_eq_lem_344, h_step_hyp_5932⟩ artinGaloisDef_1328 m1 g₀ g₁ hW
  choose d hd matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308 using fun v => PolynomialRingsNs712.matrix_det_prod_exists_lem (R.core_arithmetic_mem_lem_348 v) (N.matrixLinearDef_666 R v) (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 ci v) (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 val_lt_lem_128 v) (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 artinGaloisDef_132 v) (hs.1 v)
    (hG.1 v) (hz.1 v) (hz'.1 v) (hu.1 v) (hu'.1 v) (by
      have a1 := R.z (h₀.trans_lt (sp 1 hμ)) v
      have a2 := e1 v
      rw [hS] at a2
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2
      rw [N.IsMvpolyPolyCoeffEventuallyPred, N.convexMeasureDef_866, N.separable_eq_lem_16] at a1
      rwa [mul_right_cancel₀ (PolynomialRingsNs712.core_arithmetic_ne_zero_lem_128 (R.core_arithmetic_mem_lem_348 v)) (show R.ρ v j₀ * R.T v = 1 * R.T v by linear_combination -a1),
        one_mul] at a2) (by
      have := e2 R v
      rwa [map_mul, map_pow, N.IsMvpolyPolyCoeffEventuallyPred] at this)
  have hG' : R.CoreArithmeticNs3170 2 fun v => R.ρ v G := hG
  have hu1 : R.CoreArithmeticNs3170 3 fun v => R.ρ v u := hu
  have h_step_hyp_12280 : R.CoreArithmeticNs3170 1 fun v => R.T v := core_arithmetic_prop_lem_698
  have o' : R.CoreArithmeticNs3170 0 fun _ => 1 := (PolynomialRingsNs6.CoreArithmeticNs3170.combinatoricsGraphDef_36 ArtinGaloisNs2926.mvpoly_poly_eq_lem).congr fun v => (map_one _).symm
  obtain ⟨d', cd, hd'⟩ := PolynomialRingsNs6.core_arithmetic_exists_lem_120 (j := 3) (k := 4) (y := fun v => R.T v ^ 2) o core_arithmetic_prop_lem_698 hd 1 0 (by tac_step_4 o)
    (fun v d b => PolynomialRingsNs712.core_arithmetic_exists_lem_180 d b)
    (PolynomialRingsNs6.CoreArithmeticNs3170.congr (y := fun v => R.ρ v u + R.ρ v i ^ 2) (by tac_step_4 o) fun v => by c2 (R.G v).two, matrix_linear_eq_lem_8308 v)
    (PolynomialRingsNs6.CoreArithmeticNs3170.congr (y := fun v => R.ρ v G ^ 2 + R.ρ v i * (R.T v * (1 + R.T v) ^ 2) + R.ρ v j) (by tac_step_4 o)
      fun v => by c2 (R.G v).two, matrix_linear_eq_lem_662 v)
  obtain ⟨d1, c1, f1⟩ := ci.matrix_linear_exists_of_poly_lem two_pos
  obtain ⟨d2, h_le_hyp_13938, f2⟩ := cd.matrix_linear_exists_of_poly_lem two_pos
  obtain ⟨d3, matrix_linear_eq_lem_12938, linear_recurrence_eq_lem_228⟩ := (cd.add val_lt_lem_128).matrix_linear_exists_of_poly_lem two_pos
  have h_le_hyp_672 := ho y G d1 d2 d3 ideal_norm_ideal_iff_lem (left_ne_zero_of_mul (pow_two y ▸ sumDef_200)) hg c1 h_le_hyp_13938 matrix_linear_eq_lem_12938 ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) f1
    have a2 := congrArg (R.ρ v) f2
    have a3 := congrArg (R.ρ v) linear_recurrence_eq_lem_228
    have polynomial_rings_le_lem_1128 := matrix_linear_eq_lem_662 v
    rw [hd' v] at polynomial_rings_le_lem_1128
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2 a3 polynomial_rings_le_lem_1128 ⊢
    exact sub_eq_zero.2 ((R.G v).core_arithmetic_eq_zero_lem (by
      c2 (R.G v).two, polynomial_rings_le_lem_1128 + R.ρ v Q ^ 2 * a1 + R.T v ^ 4 * a2 + a3 + R.ρ v i * N.core_arithmetic_le_lem_4244 R v)))
  have polynomial_rings_le_lem_1128 : R.ρ R.root G ^ 2 = _ := matrix_linear_eq_lem_662 R.root
  rw [R.z h_le_hyp_672, zero_pow two_ne_zero] at polynomial_rings_le_lem_1128
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := PolynomialRingsNs712.core_arithmetic_eq_zero_lem_700 (R.core_arithmetic_mem_lem_348 _) (N.matrixLinearDef_666 R _) (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 ci _) (hd _) (add_mem (hd _) (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 val_lt_lem_128 _)) polynomial_rings_le_lem_1128.symm
  rw [matrix_linear_ne_zero_lem_38, zero_add] at matrix_linear_mem_lem_616
  refine (max_lt (max_lt ?_ ?_) (max_lt ?_ ?_)).ne eL.symm
  · rw [mul_pow]; exact artinGaloisDef_1328.core_arithmetic_le_lem_36 sumDef_200 (sp 1 h_le_hyp_672)
  · rw [h4]; exact artinGaloisDef_1328.core_arithmetic_le_lem_36 sumDef_200 (R.prop_fld_450 _ ci _ matrix_linear_mem_lem_1776)
  · rw [h5]; exact artinGaloisDef_1328.core_arithmetic_le_lem_36 sumDef_200 (R.prop_fld_450 _ val_lt_lem_128 _ matrix_linear_mem_lem_616)
  · rw [hx]; exact artinGaloisDef_1328.core_arithmetic_le_lem_36 sumDef_200 (R.prop_fld_450 _ artinGaloisDef_132 _ (matrix_linear_eq_lem_9940 R.root))

end Arithmetic2.ArtinGaloisNs780.CoreArithmeticStepNs2
