import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmetic3402

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Arithmetic2.CoreArithmeticNs2070

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [CoreArithmeticTypeclass2 K t]
local notation "T" => coeff_abs_eq_zero_lem K t

structure CoreArithmeticStepNs2 (C : CoreArithmeticNs104 K t) (μ π a δ s w b c r n Q : coreArithmeticDef_1030 K t) : Prop extends MatrixLinearNs1586 C μ (π ^ 2) a δ where
  hμ : polynomial_rings_eq_lem_2 μ < 1
  hπ : polynomial_rings_eq_lem_2 π < 1
  val_fld_2010 : ArtinGaloisNs2926 π
  mvpolyPolyDef_574 : ArtinGaloisNs2926 w
  IsCoreArithmeticLtPred24 : ArtinGaloisNs2926 b
  cc : ArtinGaloisNs2926 c
  subsetLogPrice : SchemesCurvesNs400 1 s
  matrixLinearDef_1292 : SchemesCurvesNs400 1 r
  ha : a = 1 + T + π ^ 2 * (s + w)
  hs : polynomial_rings_eq_lem_2 (s ^ 2 - T) < 1
  hd : δ = b * T + c + π * r
  hb : b ^ 2 = 1 + π ^ 2 * b
  hc : c ^ 2 = 1 + π ^ 2 * w
  hQ : Q = s * (1 + T) + π * r * T + (w + c) * T
  hr : r ^ 2 = Q + n
  hn : polynomial_rings_eq_lem_2 (n ^ 2) ≤ max (polynomial_rings_eq_lem_2 (μ ^ 2)) (polynomial_rings_eq_lem_2 ((π ^ 2) ^ 2 * μ))

variable {C : CoreArithmeticNs104 K t} {μ π a δ s w b c r n Q : coreArithmeticDef_1030 K t}
theorem MatrixLinearNs1586.coeffSumDef_2 (N : MatrixLinearNs1586 C μ (π ^ 2) a δ) (hμ : polynomial_rings_eq_lem_2 μ < 1) (hπ : polynomial_rings_eq_lem_2 π < 1) (val_fld_2010 : ArtinGaloisNs2926 π) (mvpolyPolyDef_574 : ArtinGaloisNs2926 w) (subsetLogPrice : SchemesCurvesNs400 1 s)
    (ha : a = 1 + T + π ^ 2 * (s + w)) (hs : polynomial_rings_eq_lem_2 (s ^ 2 - T) < 1) : ∃ b c r n Q, CoreArithmeticStepNs2 C μ π a δ s w b c r n Q := by
  have val_fld_3610 := N.val_fld_3610
  obtain ⟨b, IsCoreArithmeticLtPred24, hb⟩ := C.core_arithmetic_exists_lem_8 N.val_fld_1126
  obtain ⟨c, cc, hc⟩ := (show ArtinGaloisNs2926 (1 + π ^ 2 * w) by cn).matrix_linear_exists_of_poly_lem two_pos
  obtain ⟨abelianHeightsDef_526, h0⟩ := N.convexMeasureDef_116
  obtain ⟨m, hm, -⟩ := N.val_fld_1126.discr_finrank_dvd_lem (core_arithmetic_le_lem_2528 four_ne_zero ((congrArg polynomial_rings_eq_lem_2 (h0.trans
    (show _ = (π ^ 2) ^ 4 * ((π ^ 2) ^ 4 * μ ^ 2 * abelianHeightsDef_526) by ring))).trans_le (schemes_curves_le_lem_272 _ _)))
  have h1 : (m ^ 2) ^ 2 = ((π ^ 2) ^ 2 * μ) ^ 2 * abelianHeightsDef_526 :=
    mul_left_cancel₀ (pow_ne_zero 4 N.schemesCurvesDef_408) (by rw [hm] at h0; linear_combination h0)
  obtain ⟨z, hz⟩ : ∃ z, (δ - b * T - c) ^ 2 = π ^ 2 * (s * (1 + T) + (δ - b * T - c) * T + (w + c) * T + (μ * z + m)) :=
    ⟨δ * a + μ ^ 3 * (π ^ 2) ^ 7 * (c ^ 2 + b ^ 2 * T ^ 2 + T + b * c * T - δ * (b * T + c)), by
      linear_combination hm + (1 + T) * ha - hc - T ^ 2 * hb +
        (c ^ 2 + b ^ 2 * T ^ 2 + T + b * c * T - δ * (b * T + c)) * N.two⟩
  obtain ⟨r, hr, -, matrixLinearDef_1292⟩ := val_fld_2010.discr_finrank_dvd_lem (core_arithmetic_le_lem_2528 two_ne_zero ((congrArg polynomial_rings_eq_lem_2 hz).trans_le (schemes_curves_le_lem_272 _ _)))
  refine ⟨b, c, r, μ * z + m, _, N, hμ, hπ, val_fld_2010, mvpolyPolyDef_574, IsCoreArithmeticLtPred24, cc, subsetLogPrice, matrixLinearDef_1292 1 (by gg), ha, hs, by linear_combination hr, hb, hc,
    rfl, mul_left_cancel₀ N.schemesCurvesDef_408 (by rw [hr] at hz; linear_combination hz), ?_⟩
  have h2 := core_arithmetic_le_lem_2528 two_ne_zero ((congrArg polynomial_rings_eq_lem_2 h1).trans_le (schemes_curves_le_lem_272 _ _))
  rcases le_total (polynomial_rings_eq_lem_2 m) (polynomial_rings_eq_lem_2 μ) with h | h
  · refine le_max_of_le_left ?_
    rw [abs_le_lem_1528, abs_le_lem_1528]; exact pow_le_pow_left₀ (sum_exists_lem_68 _) (polynomial_rings_eq_lem_2428 (schemes_curves_le_lem_272 _ _) h) 2
  · refine le_max_of_le_right (le_trans ?_ h2)
    rw [abs_le_lem_1528, abs_le_lem_1528]; exact pow_le_pow_left₀ (sum_exists_lem_68 _) (polynomial_rings_eq_lem_2428 ((schemes_curves_le_lem_272 _ _).trans h) le_rfl) 2

namespace CoreArithmeticStepNs2
variable (N : CoreArithmeticStepNs2 C μ π a δ s w b c r n Q)
include N
omit [IsAlgClosed K]
theorem matrixDetDef_12 : SchemesCurvesNs400 2 Q := by
  have := N.subsetLogPrice; have := N.matrixLinearDef_1292; have := N.val_fld_2010; have := N.mvpolyPolyDef_574; have := N.cc
  rw [N.hQ]; gg
theorem core_arithmetic_exists_lem_718 (L : List (ℕ × coreArithmeticDef_1030 K t)) {l S y₀ y₁ : coreArithmeticDef_1030 K t} (hL : L.Forall fun q => SchemesCurvesNs400 q.1 q.2) (cl : ArtinGaloisNs2926 l)
    (h1 : polynomial_rings_eq_lem_2 (μ ^ 2) < polynomial_rings_eq_lem_2 l) (g₀ : SchemesCurvesNs400 3 y₀) (g₁ : SchemesCurvesNs400 3 y₁) (h : polynomial_rings_eq_lem_2 (Q ^ 4 * C.p - l * S - T ^ 7 * y₀ - y₁) < polynomial_rings_eq_lem_2 l) :
    ∃ R : PolynomialRingsNs6 K t, R.ConvexMeasureNs74 L ∧ ∃ y y', R.CoreArithmeticNs3170 3 y ∧ R.CoreArithmeticNs3170 3 y' ∧ ∀ v, R.ρ v S = R.T v ^ 7 * y v + y' v := by
  have := N.val_fld_2010; have := N.IsCoreArithmeticLtPred24; have := N.cc; have := C.gp
  have u := fun {f g : coreArithmeticDef_1030 K t} => (N.val_fld_1126.pow 4).up (f := f) (g := g) (pow_ne_zero 4 N.toMatrixLinearNs1586.schemesCurvesDef_408)
  refine N.toMatrixLinearNs1586.abs_prod_le_lem L (π := (π ^ 2) ^ 4 * l) (y₀ := (π ^ 2) ^ 4 * y₀ + b ^ 8 * T * C.p)
    (y₁ := (π ^ 2) ^ 4 * y₁ + c ^ 8 * C.p) hL (by cn)
    ((congrArg polynomial_rings_eq_lem_2 (by ring)).trans_lt (u ((schemes_curves_le_lem_254 ((π ^ 2) ^ 4) _).trans_lt h1))) (by gg) (by gg) ?_
  obtain ⟨B, _, ψ, hψ⟩ := core_arithmetic_mem_lem_4 (K := K) (t := t) ((sum_exists_lem_68 _).trans_lt (u h))
  have g1 := (hψ _).2 (u h)
  have g2 := (hψ _).2 (u h1)
  have coreArithmeticDef_2204 := congrArg ψ N.two
  rw [← hψ, show a * (1 + T) + π ^ 2 * δ * (T + μ * a) = c ^ 2 + b ^ 2 * T ^ 2 + 2 * T + π ^ 2 * (Q + μ * (δ * a)) by
    linear_combination (1 + T) * N.ha + π ^ 2 * T * N.hd - N.hc - T ^ 2 * N.hb - π ^ 2 * N.hQ]
  generalize δ * a = x
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 coreArithmeticDef_2204 ⊢
  have two : (2 : B) = 0 := by linear_combination coreArithmeticDef_2204 + ψ μ ^ 2 * ψ π ^ 8 * g2
  c2 two, g1 + ψ μ ^ 2 * ψ x ^ 4 * ψ C.p * g2
theorem core_arithmetic_exists_lem_1178 {l S y y' : coreArithmeticDef_1030 K t} (cl : ArtinGaloisNs2926 l) (h1 : polynomial_rings_eq_lem_2 (μ ^ 2) < polynomial_rings_eq_lem_2 l) (h2 : polynomial_rings_eq_lem_2 ((π ^ 2) ^ 2 * μ) < polynomial_rings_eq_lem_2 l) (hy : SchemesCurvesNs400 3 y)
    (hy' : SchemesCurvesNs400 3 y') (h : polynomial_rings_eq_lem_2 ((s ^ 2 + T + π ^ 2 * s) ^ 4 * C.p - l ^ 2 * S - T ^ 7 * y - y') < polynomial_rings_eq_lem_2 (l ^ 2)) :
    ∃ u u', SchemesCurvesNs400 3 u ∧ SchemesCurvesNs400 3 u' ∧ ∀ (R : PolynomialRingsNs6 K t) v, R.ρ v S = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have := N.val_fld_2010; have := N.mvpolyPolyDef_574; have := C.gp
  have u := fun {f g : coreArithmeticDef_1030 K t} => (N.val_fld_1126.pow 8).up (f := f) (g := g) (pow_ne_zero 8 N.toMatrixLinearNs1586.schemesCurvesDef_408)
  refine N.toMatrixLinearNs1586.logFinPlaceDef (π := (π ^ 2) ^ 8 * l ^ 2) (y := (π ^ 2) ^ 8 * y + T * C.p)
    (y' := (π ^ 2) ^ 8 * y' + ((1 + π ^ 2 * w) ^ 8 + (π ^ 2) ^ 8 * (1 + π ^ 2 * w) ^ 4) * C.p) (by cn)
    ((congrArg polynomial_rings_eq_lem_2 (by ring)).trans_lt (u ((schemes_curves_le_lem_254 ((π ^ 2) ^ 4) _).trans_lt (core_arithmetic_ne_zero_lem_184 h2 h2.le)))) (by gg) (by gg) ?_
  obtain ⟨B, _, ψ, hψ⟩ := core_arithmetic_mem_lem_4 (K := K) (t := t) ((sum_exists_lem_68 _).trans_lt (u h))
  have g1 := (hψ _).2 (u h)
  have g2 := (hψ _).2 (u (core_arithmetic_ne_zero_lem_184 h1 h1.le))
  have coreArithmeticDef_2204 := congrArg ψ N.two
  rw [← hψ, show a = T + (1 + π ^ 2 * w) + π ^ 2 * s by linear_combination N.ha]
  generalize 1 + π ^ 2 * w = x
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 coreArithmeticDef_2204 ⊢
  have two : (2 : B) = 0 := by linear_combination coreArithmeticDef_2204 + g2
  c2 two, g1
theorem convexMeasureDef_866 (R : PolynomialRingsNs6 K t) (v : R.V) : R.ρ v C.x = R.T v := by
  rw [N.hx, map_add, map_mul, R.z N.hμ, zero_mul, add_zero]
theorem separable_eq_lem_16 (R : PolynomialRingsNs6 K t) (v : R.V) : R.ρ v C.z = 1 := by
  rw [N.hz, map_add, map_mul, R.z N.hμ, zero_mul, add_zero, map_one]
theorem IsMvpolyPolyCoeffEventuallyPred (R : PolynomialRingsNs6 K t) (v : R.V) : R.ρ v C.p = R.T v := by
  have := R.z C.speed v
  rwa [map_sub, map_mul, N.convexMeasureDef_866, N.separable_eq_lem_16, mul_one, sub_eq_zero] at this
theorem matrixLinearDef_666 (R : PolynomialRingsNs6 K t) (v : R.V) : R.ρ v s ^ 2 = R.T v := by
  have := R.z N.hs v
  rwa [map_sub, map_pow, sub_eq_zero] at this
theorem small : polynomial_rings_eq_lem_2 (w + c) < 1 := by
  have z : SchemesCurvesNs400 3 (0 : coreArithmeticDef_1030 K t) := (SchemesCurvesNs400.combinatoricsGraphDef_36 ArtinGaloisNs2926.mvpoly_poly_eq_lem_20).mono (by decide)
  obtain ⟨R, -, y, y', hy, hy', e⟩ := N.core_arithmetic_exists_lem_718 [] (S := Q ^ 4 * C.p) trivial ArtinGaloisNs2926.mvpoly_poly_eq_lem
    (by rw [schemes_curves_eq_zero_lem_50, pow_two]; exact (schemes_curves_le_lem_272 _ _).trans_lt N.hμ) z z (by simp [schemes_curves_eq_zero_lem_124, schemes_curves_eq_zero_lem_50])
  refine (R.ker _).2 fun v => ?_
  have e1 := e v
  have h0 := PolynomialRingsNs6.mvpoly_poly_eq_lem_10 (R := R) (N.mvpolyPolyDef_574.add N.cc) v
  have h1 := hy.1 v
  have h2 := hy'.1 v
  rw [N.hQ] at e1
  generalize w + c = h at *
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at e1
  rw [R.z N.hπ, N.IsMvpolyPolyCoeffEventuallyPred] at e1
  have := PolynomialRingsNs712.core_arithmetic_le_lem_1308 (x := R.ρ v h ^ 4 * R.T v) (y := y v + 1) (y' := y' v + R.T v ^ 3) (R.core_arithmetic_mem_lem_348 v) (by hh) (by hh) (by hh)
    (by c2 (R.G v).two, e1 + (R.ρ v s ^ 2 + R.T v) * (1 + R.T v) ^ 4 * R.T v * N.matrixLinearDef_666 R v)
  exact pow_eq_zero_iff four_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right (PolynomialRingsNs712.core_arithmetic_ne_zero_lem_128 (R.core_arithmetic_mem_lem_348 v)))
theorem core_arithmetic_le_lem_4244 (R : PolynomialRingsNs6 K t) (v : R.V) : R.ρ v Q ^ 2 = R.T v * (1 + R.T v) ^ 2 := by
  rw [N.hQ, map_add, map_add, map_mul, map_mul, map_mul, map_mul, R.z N.hπ, R.z N.small, map_add, map_one]
  linear_combination (1 + R.T v) ^ 2 * N.matrixLinearDef_666 R v
theorem both {k k' j m : coreArithmeticDef_1030 K t} (coreArithmeticDef_926 : ArtinGaloisNs2926 k) (h_computable_hyp_40 : ArtinGaloisNs2926 k') (val_lt_lem_128 : ArtinGaloisNs2926 j)
    (h : polynomial_rings_eq_lem_2 ((C.z ^ 8 - 1) * C.p - j * (k * T ^ 8 + k') * (C.x * C.z)) ≤ polynomial_rings_eq_lem_2 m) :
    polynomial_rings_eq_lem_2 (T * C.x' - C.x * C.t' - -(j * k) * C.x * T) ≤ polynomial_rings_eq_lem_2 m ∧ polynomial_rings_eq_lem_2 (C.z' - j * k' * C.z) ≤ polynomial_rings_eq_lem_2 m := by
  have := C.convexMeasureDef_464; have := C.submoduleZmodDef_2; have := C.val_fld_1648; have := C.val_fld_5336
  have h1 := (C.matrixDef_798 (y := -(C.z * (T * C.x' - C.x * C.t' - -(j * k) * C.x * T))) (y' := C.x * (C.z' - j * k' * C.z))
    (by gg) (by gg)).trans ((congrArg polynomial_rings_eq_lem_2 (by rw [C.artinGaloisDef_44]; ring)).trans_le h)
  rwa [schemes_curves_eq_lem_2264, C.core_arithmetic_prop_of_tendsto_lem_2 fun R v => by rw [N.separable_eq_lem_16]; exact one_ne_zero,
    C.core_arithmetic_prop_of_tendsto_lem_2 fun R v => by rw [N.convexMeasureDef_866]; exact PolynomialRingsNs712.core_arithmetic_ne_zero_lem_128 (R.core_arithmetic_mem_lem_348 v), max_le_iff] at h1
end CoreArithmeticStepNs2

end Arithmetic2.ArtinGaloisNs780
