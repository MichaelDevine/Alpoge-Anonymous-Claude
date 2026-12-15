import Proofs.CoreArithmetic.CoreArithmeticNs104CoreArithmeticExists

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

theorem core_arithmetic_exists_lem_836 {B : Type} [CommRing B] (m e f v s t : B) (h : 2 = m ^ 4 * (e * f) ^ 8) : ∃ w,
    (v * (1 + t) + e * s) ^ 8 + (e * f) ^ 8 * (v * (1 + t) + e * s) ^ 4 =
      e ^ 8 * (s ^ 8 + f ^ 8 * v ^ 4 * (1 + m ^ 4 * v ^ 4) * t ^ 4) + v ^ 8 * t ^ 8 + (v ^ 8 + (e * f) ^ 8 * v ^ 4) +
        e ^ 8 * (e * f * w) := by
  obtain ⟨r1, h1⟩ := core_arithmetic_exists_lem_1130 (v * (1 + t)) (e * s)
  obtain ⟨r2, h2⟩ := core_arithmetic_exists_lem_956 v (v * t)
  obtain ⟨matrix_linear_le_lem_238, matrix_linear_le_lem_1950, h3⟩ : ∃ matrix_linear_le_lem_238 matrix_linear_le_lem_1950, (v * (1 + t) + e * s) ^ 4 = v ^ 4 * t ^ 4 + v ^ 4 + e * matrix_linear_le_lem_238 + 2 * matrix_linear_le_lem_1950 :=
    ⟨s * (2 * v * (1 + t) + e * s) * ((v * (1 + t) + e * s) ^ 2 + (v * (1 + t)) ^ 2),
      v ^ 4 * (2 * t + 3 * t ^ 2 + 2 * t ^ 3), by ring⟩
  exact ⟨m ^ 4 * f ^ 7 * s * r1 + m ^ 8 * f ^ 8 * (e * f) ^ 7 * r2 + m ^ 4 * f ^ 8 * (e * f) ^ 7 * matrix_linear_le_lem_1950 + f ^ 7 * matrix_linear_le_lem_238, by
    linear_combination h1 + h2 + (e * f) ^ 8 * h3 +
      (e * s * r1 + v ^ 8 * t ^ 4 + (2 + m ^ 4 * (e * f) ^ 8) * r2 + (e * f) ^ 8 * matrix_linear_le_lem_1950) * h⟩

theorem PolynomialRingsNs712.mvpoly_poly_eq_lem {κ : Type} [Field κ] {G : PolynomialRingsNs712 κ} {t e f c n k₀ s d y y' u u' : κ} (ht : t ∉ G.C) (hf : f ∈ G.C)
    (hc : c ∈ G.C) (hn : n ∈ G.C) (hk₀ : k₀ ∈ G.C) (hs : G.H t 1 s) (hy : G.H t 3 y) (hy' : G.H t 3 y')
    (hu : G.H t 3 u) (hu' : G.H t 3 u') (coreArithmeticDef_570 : e * f = 0) (core_arithmetic_exists_lem_920 : d ^ 2 = (c ^ 2 * (1 + t) + e * s) * (1 + t))
    (e1 : (s * (1 + t) + f * d * (t + n * (1 + t))) ^ 4 * ((t + n * (1 + t)) * (1 + n * (1 + t))) = t ^ 7 * y + y')
    (e2 : (s ^ 8 + k₀ * t ^ 4) * ((t + n * (1 + t)) * (1 + n * (1 + t))) = t ^ 7 * u + u') :
    ∃ k ∈ G.C, ∃ k' ∈ G.C, (s + f * c * (t + n * (1 + t))) ^ 4 = k * t * (t + (n + n ^ 2) * (1 + t) ^ 2) + k' * (1 + t) ^ 4 ∧
      y = k * (1 + (n + n ^ 2) ^ 2 * t ^ 2) + k' * t * (t + (n + n ^ 2) * (1 + t) ^ 2) ∧
      k₀ = k ^ 2 ∧ k ^ 2 * (n + n ^ 2) ^ 3 = 0 := by
  have two := G.two
  have matrix_linear_eq_lem_9940 : f * d = f * c * (1 + t) := G.core_arithmetic_eq_zero_lem (by linear_combination f ^ 2 * core_arithmetic_exists_lem_920 + f * s * (1 + t) * coreArithmeticDef_570)
  rw [show (t + n * (1 + t)) * (1 + n * (1 + t)) = t + (n + n ^ 2) * (1 + t) ^ 2 by ring] at e1 e2
  have hm : n + n ^ 2 ∈ G.C := add_mem hn (pow_mem hn 2)
  generalize n + n ^ 2 = m at *
  obtain ⟨k, hk, k', hk', matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308⟩ := PolynomialRingsNs712.sum_le_lem_8 (x := (s + f * c * (t + n * (1 + t))) ^ 4) ht hm (by hh) hy hy'
    (by rw [← e1, matrix_linear_eq_lem_9940]; ring)
  refine ⟨k, hk, k', hk', matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, ?_⟩
  obtain ⟨a, ha, b, hb, core_arithmetic_eq_lem_18972⟩ : ∃ a ∈ G.C, ∃ b ∈ G.C, s ^ 4 = k * t * (t + m * (1 + t) ^ 2) + a * t ^ 4 + b :=
    ⟨k' + (f * c * (1 + n)) ^ 4, add_mem hk' (pow_mem (mul_mem (mul_mem hf hc) (add_mem (one_mem _) hn)) 4),
      k' + (f * c * n) ^ 4, add_mem hk' (pow_mem (mul_mem (mul_mem hf hc) hn) 4), by c2 two, matrix_linear_eq_lem_662⟩
  have hw : k ^ 2 * (m + m ^ 3) + k₀ * m ∈ G.C :=
    add_mem (mul_mem (pow_mem hk 2) (add_mem hm (pow_mem hm 3))) (mul_mem hk₀ hm)
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := PolynomialRingsNs712.propIndicator ht hw (add_mem (pow_mem hk 2) hk₀) hw (PolynomialRingsNs712.core_arithmetic_le_lem_1308
    (y := u + a ^ 2 * t * (t + m * (1 + t) ^ 2) + k ^ 2 * (m ^ 2 + m ^ 3 * t))
    (y' := u' + b ^ 2 * (t + m * (1 + t) ^ 2) + k ^ 2 * (m ^ 2 * t ^ 3 + m ^ 3 * t ^ 2)) ht (by hh) (by hh) (by hh)
    (by rw [show s ^ 8 = (s ^ 4) ^ 2 by ring, core_arithmetic_eq_lem_18972] at e2; c2 two, e2))
  exact ⟨by c2 two, polynomial_rings_eq_lem_4406, by c2 two, mvpoly_poly_eq_lem_1986 + m * polynomial_rings_eq_lem_4406⟩
theorem PolynomialRingsNs712.core_arithmetic_eq_lem_23234 {κ : Type} [Field κ] {G : PolynomialRingsNs712 κ} {t m : κ} (hm : m ∈ G.C) (d : G.D) (h : G.v d (1 + t) < 1) :
    G.v d (t * (t + m * (1 + t) ^ 2)) = 1 := by
  have h1 : G.v d t ≤ 1 := by simpa using Valuation.map_sub_le _ h.le (map_one (G.v d)).le
  rw [show t * (t + m * (1 + t) ^ 2) = 1 + (1 + t) * ((1 + t) * (1 + m * t)) by c2 G.two, G.two]
  refine Valuation.map_one_add_of_lt _ ?_
  rw [map_mul, map_mul]
  refine mul_lt_one_of_lt_of_le h (mul_le_one' h.le (Valuation.map_add_le _ (map_one _).le ?_))
  rw [map_mul]; exact mul_le_one' (G.const d m hm) h1

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [CoreArithmeticTypeclass2 K t]
local notation "T" => coeff_abs_eq_zero_lem K t
theorem MatrixLinearNs1586.mvpoly_poly_eq_lem {C : CoreArithmeticNs104 K t} {μ φ a δ n : coreArithmeticDef_1030 K t} (N : MatrixLinearNs1586 C μ φ a δ) (hφ : polynomial_rings_eq_lem_2 φ < 1) (ha : ¬ polynomial_rings_eq_lem_2 a < 1) (hn : ArtinGaloisNs2926 n)
    (hσ : polynomial_rings_eq_lem_2 (μ * a - n * (1 + T)) < 1) (h : n = 0 ∧ polynomial_rings_eq_lem_2 μ < 1 ∨ polynomial_rings_eq_lem_2 n = 1 ∧ polynomial_rings_eq_lem_2 (1 + n) = 1) : polynomial_rings_eq_lem_2 μ < 1 ∧ ∃ v c g s, ArtinGaloisNs2926 v ∧
      ArtinGaloisNs2926 c ∧ ArtinGaloisNs2926 g ∧ polynomial_rings_eq_lem_2 v = 1 ∧ a = (v - φ * (c + g)) * T + (v - φ * g) + φ * s ∧ polynomial_rings_eq_lem_2 (s ^ 2 - v * T) < 1 := by
  have ga := N.ga
  have gp := C.gp
  have val_fld_852 := N.val_fld_852
  obtain ⟨v, IsNormLePred22, -, ho⟩ := C.core_arithmetic_exists_lem_150 (f := 1 + T) (by gg) (fun R v => by
    rw [map_add, map_one]; exact PolynomialRingsNs712.abelian_heights_ne_zero_lem_288 (R.core_arithmetic_mem_lem_348 v)) ga
  obtain ⟨e, f, s, ce, cf, subsetLogPrice, matrix_linear_eq_lem_13958, rfl, hf⟩ : ∃ e f s, ArtinGaloisNs2926 e ∧ ArtinGaloisNs2926 f ∧ SchemesCurvesNs400 1 s ∧ a - v * (1 + T) = e * s ∧ φ = e * f ∧
      (f = 1 ∨ polynomial_rings_eq_lem_2 f < 1 ∧ ¬ polynomial_rings_eq_lem_2 s < 1) := by
    rcases le_or_gt (polynomial_rings_eq_lem_2 (a - v * (1 + T))) (polynomial_rings_eq_lem_2 φ) with b | b
    · obtain ⟨s, sum_eq_lem_1098, -, subsetLogPrice⟩ := N.val_fld_1126.discr_finrank_dvd_lem b
      exact ⟨φ, 1, s, N.val_fld_1126, ArtinGaloisNs2926.mvpoly_poly_eq_lem, subsetLogPrice 1 (by gg), sum_eq_lem_1098, (mul_one _).symm, Or.inl rfl⟩
    · obtain ⟨e, ce, he⟩ := schemes_curves_eq_lem_1730 (a - v * (1 + T))
      obtain ⟨s, sum_eq_lem_1098, -, subsetLogPrice⟩ := ce.discr_finrank_dvd_lem he.ge
      obtain ⟨f, coreArithmeticDef_570, cf, -⟩ := ce.discr_finrank_dvd_lem (b.le.trans he.ge)
      exact ⟨e, f, s, ce, cf N.val_fld_1126, subsetLogPrice 1 (by gg), sum_eq_lem_1098, coreArithmeticDef_570, Or.inr ⟨ce.schemes_curves_lt_lem_130 (((congrArg polynomial_rings_eq_lem_2 coreArithmeticDef_570.symm).trans_lt b).trans_eq he.symm),
        fun z => (ce.core_arithmetic_le_lem_36 (artin_galois_ne_zero_lem_640 (((sum_exists_lem_68 _).trans_lt b).trans_eq he.symm)) z).ne ((congrArg polynomial_rings_eq_lem_2 sum_eq_lem_1098.symm).trans he.symm)⟩⟩
  have e0 : e ≠ 0 := left_ne_zero_of_mul N.schemesCurvesDef_408
  have matrix_linear_le_lem_2338 : ∀ (k : ℕ) (x w : coreArithmeticDef_1030 K t), x = e ^ k * (e * f * w) → polynomial_rings_eq_lem_2 x < polynomial_rings_eq_lem_2 (e ^ k) := fun k x w hx =>
    (congrArg polynomial_rings_eq_lem_2 hx).trans_lt ((ce.pow k).core_arithmetic_le_lem_36 (pow_ne_zero k e0) ((schemes_curves_le_lem_272 _ _).trans_lt hφ))
  obtain ⟨c, cc, rfl⟩ := IsNormLePred22.matrix_linear_exists_of_poly_lem two_pos
  obtain rfl : a = c ^ 2 * (1 + T) + e * s := by linear_combination matrix_linear_eq_lem_13958
  obtain ⟨w, hw⟩ := core_arithmetic_exists_lem_836 μ e f (c ^ 2) s T N.two
  obtain ⟨u, u', det_eq_lem_344, h_step_hyp_5932, e2⟩ := N.logFinPlaceDef (s := (s ^ 8 + f ^ 8 * (c ^ 2) ^ 4 * (1 + μ ^ 4 * (c ^ 2) ^ 4) * T ^ 4) * C.p)
    (y := (c ^ 2) ^ 8 * T * C.p) (y' := ((c ^ 2) ^ 8 + (e * f) ^ 8 * (c ^ 2) ^ 4) * C.p) (ce.pow 8)
    (matrix_linear_le_lem_2338 8 _ (f ^ 8 * (e * f) ^ 7 * μ ^ 2) (by ring)) (by gg) (by gg) (matrix_linear_le_lem_2338 8 _ (w * C.p) (by rw [hw]; ring))
  obtain ⟨R, ⟨o, core_arithmetic_prop_lem_698, hs, hu, hu'⟩, y, y', hy, hy', e1⟩ := N.abs_prod_le_lem [(1, s), (3, u), (3, u')]
    (s := (s * (1 + T) + f * δ * (T + μ * (c ^ 2 * (1 + T) + e * s))) ^ 4 * C.p) (y₀ := c ^ 8 * T * C.p)
    (y₁ := c ^ 8 * C.p) ⟨subsetLogPrice, det_eq_lem_344, h_step_hyp_5932⟩ (ce.pow 4) (matrix_linear_le_lem_2338 4 _ (f ^ 4 * (e * f) ^ 3 * μ ^ 2) (by ring)) (by gg) (by gg) (by
      obtain ⟨B, _, ψ, hψ⟩ := core_arithmetic_mem_lem_4 (K := K) (t := t) (schemes_curves_ne_zero_lem_188 (pow_ne_zero 4 e0))
      have two := (hψ 2).2 (matrix_linear_le_lem_2338 4 _ (f ^ 4 * (e * f) ^ 3 * μ ^ 4) (by linear_combination N.two))
      rw [← hψ]
      generalize T + μ * (c ^ 2 * (1 + T) + e * s) = x
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at two ⊢
      c2 two, two)
  obtain ⟨r, hr⟩ := N.convexMeasureDef_116
  have linear_recurrence_eq_lem_476 : ArtinGaloisNs2926 (f ^ 8 * (c ^ 2) ^ 4 * (1 + μ ^ 4 * (c ^ 2) ^ 4)) := by cn
  have coreArithmeticDef_570 := fun v => (map_mul _ _ _).symm.trans (R.z hφ v)
  have sum_eq_lem_1098 : ∀ v, R.ρ v μ * (R.ρ v c ^ 2 * (1 + R.T v) + R.ρ v e * R.ρ v s) = R.ρ v n * (1 + R.T v) := fun v => by
    have := R.z hσ v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    exact sub_eq_zero.1 this
  have tensor_liouville_eq_lem : ∀ v, R.ρ v C.p = (R.T v + R.ρ v n * (1 + R.T v)) * (1 + R.ρ v n * (1 + R.T v)) := fun v => by
    have := R.z C.speed v
    rw [N.hx, N.hz] at this
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [coreArithmeticDef_570 v, zero_mul, add_zero, sum_eq_lem_1098 v] at this
    exact sub_eq_zero.1 this
  choose k hk k' hk' matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308 core_arithmetic_eq_lem_18972 h_eq_hyp_5750 using fun v => PolynomialRingsNs712.mvpoly_poly_eq_lem (d := R.ρ v δ) (R.core_arithmetic_mem_lem_348 v) (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 cf v) (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 cc v) (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 hn v)
    (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 linear_recurrence_eq_lem_476 v) (hs.1 v) (hy.1 v) (hy'.1 v) (hu.1 v) (hu'.1 v) (coreArithmeticDef_570 v) (by
      have := congrArg (R.ρ v) hr
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
      rw [coreArithmeticDef_570 v, zero_pow (by norm_num), zero_mul, zero_mul, zero_mul, zero_mul, add_zero] at this
      exact sub_eq_zero.1 (pow_eq_zero_iff four_ne_zero |>.1 this)) (by
      have := e1 v
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
      rwa [sum_eq_lem_1098 v, tensor_liouville_eq_lem v] at this) (by
      have := e2 R v
      rw [map_mul, map_add, map_mul, map_pow, map_pow, tensor_liouville_eq_lem v] at this
      exact this)
  have key : ∀ j, ArtinGaloisNs2926 j → (∀ v, k v = R.ρ v j) → ∃ g, ArtinGaloisNs2926 g ∧ ∀ v, k' v = R.ρ v g ^ 4 := fun j val_lt_lem_128 hj => by
    have hs' : R.CoreArithmeticNs3170 1 fun v => R.ρ v s := hs
    have h_step_hyp_12280 : R.CoreArithmeticNs3170 1 fun v => R.T v := core_arithmetic_prop_lem_698
    have o' : R.CoreArithmeticNs3170 0 fun _ => 1 := (PolynomialRingsNs6.CoreArithmeticNs3170.combinatoricsGraphDef_36 ArtinGaloisNs2926.mvpoly_poly_eq_lem).congr fun v => (map_one _).symm
    have hy1 : R.CoreArithmeticNs3170 3 fun v => y v := hy
    obtain ⟨g, cg, hg⟩ := PolynomialRingsNs6.core_arithmetic_exists_lem_120 (j := 3) (k := 4)
      (y := fun v => R.T v * (R.T v + (R.ρ v n + R.ρ v n ^ 2) * (1 + R.T v) ^ 2)) o core_arithmetic_prop_lem_698 hk' 0 0 (by tac_step_4 o)
      (fun v d b => PolynomialRingsNs712.core_arithmetic_eq_lem_23234 (add_mem (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 hn v) (pow_mem (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 hn v) 2)) d b)
      (PolynomialRingsNs6.CoreArithmeticNs3170.congr (y := fun v => y v + R.ρ v j * (1 + (R.ρ v n + R.ρ v n ^ 2) ^ 2 * R.T v ^ 2)) (by tac_step_4 o)
        fun v => by rw [← hj v]; c2 (R.G v).two, matrix_linear_eq_lem_8308 v)
      (PolynomialRingsNs6.CoreArithmeticNs3170.congr (y := fun v => (R.ρ v s + R.ρ v f * R.ρ v c * (R.T v + R.ρ v n * (1 + R.T v))) ^ 4 +
        R.ρ v j * R.T v * (R.T v + (R.ρ v n + R.ρ v n ^ 2) * (1 + R.T v) ^ 2)) (by tac_step_4 o)
        fun v => by rw [← hj v]; c2 (R.G v).two, matrix_linear_eq_lem_662 v)
    obtain ⟨g', cg', rfl⟩ := cg.matrix_linear_exists_of_poly_lem four_pos
    exact ⟨g', cg', fun v => by rw [hg v, map_pow]⟩
  rcases hf with rfl | ⟨hf, hs1⟩
  · simp only [mul_one, map_one, one_mul, one_pow] at *
    have core_arithmetic_le_lem_4224 : polynomial_rings_eq_lem_2 (c ^ 2) = 1 := le_antisymm (schemes_curves_le_lem_120 _) (le_of_not_gt fun b =>
      ha (schemes_curves_le_lem_88 ((schemes_curves_le_lem_272 _ _).trans_lt b) ((schemes_curves_le_lem_272 _ _).trans_lt hφ)))
    rcases h with ⟨rfl, hμ⟩ | ⟨h1, h2⟩
    · have mvpolyPolyDef_862 : ∀ v, k v = R.ρ v (c ^ 4) := fun v => (R.G v).core_arithmetic_eq_zero_lem (by
        rw [← core_arithmetic_eq_lem_18972 v]
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
        rw [R.z hμ v]; ring)
      obtain ⟨g, cg, hg⟩ := key _ (cc.pow 4) mvpolyPolyDef_862
      refine ⟨hμ, c ^ 2, c, g, s + c * T + g * (1 + T), IsNormLePred22, cc, cg, core_arithmetic_le_lem_4224, by ring, (R.ker _).2 fun v => ?_⟩
      have := matrix_linear_eq_lem_662 v
      rw [hg v, mvpolyPolyDef_862 v] at this
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
      exact sub_eq_zero.2 ((R.G v).core_arithmetic_eq_zero_lem (by c2 (R.G v).two, this))
    · exfalso
      have mvpoly_poly_eq_lem_1986 := R.nz hn h1 R.root
      have polynomial_rings_eq_lem_4406 := R.nz (ArtinGaloisNs2926.mvpoly_poly_eq_lem.add hn) h2 R.root
      have polynomial_rings_eq_lem_3516 := R.nz IsNormLePred22 core_arithmetic_le_lem_4224 R.root
      have polynomial_rings_exists_lem_690 := sum_eq_lem_1098 R.root
      rw [coreArithmeticDef_570, zero_mul, add_zero, ← mul_assoc] at polynomial_rings_exists_lem_690
      have core_arithmetic_le_lem_4402 := mul_right_cancel₀ (PolynomialRingsNs712.abelian_heights_ne_zero_lem_288 (R.core_arithmetic_mem_lem_348 R.root)) polynomial_rings_exists_lem_690
      have val_fld_2500 := h_eq_hyp_5750 R.root
      rw [← core_arithmetic_eq_lem_18972] at val_fld_2500
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 val_fld_2500
      refine mul_ne_zero (pow_ne_zero 4 polynomial_rings_eq_lem_3516) (mul_ne_zero (pow_ne_zero 7 polynomial_rings_eq_lem_4406) (pow_ne_zero 3 mvpoly_poly_eq_lem_1986)) ?_
      rw [← mul_pow (R.ρ R.root μ), core_arithmetic_le_lem_4402] at val_fld_2500
      c2 (R.G R.root).two, val_fld_2500
  · have mvpolyPolyDef_862 : ∀ v, k v = R.ρ v 0 := fun v => (R.G v).core_arithmetic_eq_zero_lem (by
      rw [← core_arithmetic_eq_lem_18972 v]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      rw [R.z hf v]; ring)
    obtain ⟨g, cg, hg⟩ := key _ ArtinGaloisNs2926.mvpoly_poly_eq_lem_20 mvpolyPolyDef_862
    refine (hs1 (ho e s g ce e0 matrix_linear_eq_lem_13958 cg ((R.ker _).2 fun v => ?_))).elim
    have := matrix_linear_eq_lem_662 v
    rw [hg v, mvpolyPolyDef_862 v, R.z hf v] at this
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    exact sub_eq_zero.2 ((R.G v).core_arithmetic_eq_zero_lem ((R.G v).core_arithmetic_eq_zero_lem (by linear_combination this)))

end Arithmetic2.ArtinGaloisNs780
