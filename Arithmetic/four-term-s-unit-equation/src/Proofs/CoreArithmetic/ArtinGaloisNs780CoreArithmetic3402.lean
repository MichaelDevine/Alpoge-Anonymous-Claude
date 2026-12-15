import Proofs.CoreArithmetic.CoreArithmeticNs104CoreArithmeticExists

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Arithmetic2.CoreArithmeticNs2070

theorem core_arithmetic_prop_lem_3402 {B : Type} [CommRing B] (two : (2 : B) = 0) {t s r p m e y k l h w b c G i j x n Q N a d : B}
    (hQ : Q = s * (1 + t) + p * r * t + h * t) (hs : s ^ 2 + t + p ^ 2 * s - (e * Q + k * t ^ 2 + l * 1) = y * G)
    (hr : r ^ 2 = Q + n) (h4 : e ^ 2 + m = y ^ 2 * i) (h5 : k ^ 2 + l ^ 2 + h ^ 4 + m * (k + l) = y ^ 2 * j)
    (hx : m * p ^ 2 + e ^ 3 = y ^ 2 * x) (ha : a = 1 + t + p ^ 2 * (s + w)) (hd : d = b * t + c + p * r)
    (h0 : h = w + c) (hN : N = (t + m * (a + p ^ 2 * d)) * (1 + m * a)) (g1 : y ^ 2 * p = 0) (coreArithmeticDef_2204 : y ^ 2 * k = 0)
    (artin_galois_eq_lem_10278 : y ^ 2 * l = 0) (artin_galois_eq_lem_1364 : y ^ 2 * h = 0) (artin_galois_eq_lem_4184 : y ^ 2 * y = 0) (matrix_linear_eq_lem_266 : m * y = 0) (matrix_linear_eq_lem_11610 : m ^ 2 = 0) (finrank_eq_lem_10 : m * n = 0)
    (prop_fld_1818 : n ^ 2 = 0) (matrix_linear_eq_zero_lem_256 : (p ^ 2) ^ 2 * m = 0) :
    Q ^ 4 * N = y ^ 2 * (i * t ^ 4 * (1 + t) ^ 2 + j * t ^ 5 + x * s * t ^ 3 * (1 + t) ^ 3 + (1 + t) ^ 4 * G ^ 2 * t) +
      t ^ 7 * (1 + p ^ 4 * (s ^ 2 + p ^ 2 * r ^ 2 + h ^ 2) + k ^ 2 * t * N + e ^ 2 * (h ^ 2 + s ^ 2) + m * p ^ 2 * Q +
        m * k + m * a + m + m * p ^ 2 * b) +
      (t ^ 3 + p ^ 4 * t * s ^ 2 + l ^ 2 * N + e ^ 2 * (h ^ 2 * t ^ 3 + t * s ^ 2) + m * l * t ^ 3 +
        t ^ 2 * m * (a + p ^ 2 * d) + m * (1 + p ^ 2 * w) * t ^ 3) := by
  have core_arithmetic_exists_lem_182 : Q ^ 2 = s ^ 2 * (1 + t) ^ 2 + p ^ 2 * r ^ 2 * t ^ 2 + h ^ 2 * t ^ 2 := by
    c2 two, (Q + s * (1 + t) + p * r * t + h * t) * hQ
  have core_arithmetic_exists_lem_1208 : Q ^ 4 = s ^ 4 * (1 + t) ^ 4 + p ^ 4 * Q ^ 2 * t ^ 4 + h ^ 4 * t ^ 4 := by
    c2 two, (Q ^ 2 + s ^ 2 * (1 + t) ^ 2 + p ^ 2 * r ^ 2 * t ^ 2 + h ^ 2 * t ^ 2) * core_arithmetic_exists_lem_182 +
      p ^ 4 * t ^ 4 * ((r ^ 2 + Q + n) * hr + prop_fld_1818)
  have witt_subspace_eq_lem_3180 : s ^ 4 = t ^ 2 + p ^ 4 * s ^ 2 + e ^ 2 * Q ^ 2 + k ^ 2 * t ^ 4 + l ^ 2 + y ^ 2 * G ^ 2 := by
    c2 two, (s ^ 2 + t + p ^ 2 * s + e * Q + k * t ^ 2 + l + y * G) * hs
  have hA : e ^ 2 * s ^ 2 = e ^ 2 * t + m * p ^ 2 * s + m * p ^ 2 * Q + y ^ 2 * x * s * (1 + t) + m * (k * t ^ 2 + l) := by
    c2 two, e ^ 2 * hs + (p ^ 2 * s + k * t ^ 2 + l + y * G) * h4 + i * (p * s * g1 + t ^ 2 * coreArithmeticDef_2204 + artin_galois_eq_lem_10278 + G * artin_galois_eq_lem_4184) +
      G * matrix_linear_eq_lem_266 + Q * hx + y ^ 2 * x * hQ + x * t * (r * g1 + artin_galois_eq_lem_1364)
  have hB : e ^ 2 * Q ^ 2 = e ^ 2 * s ^ 2 * (1 + t) ^ 2 + m * p ^ 2 * Q * t ^ 2 + e ^ 2 * h ^ 2 * t ^ 2 := by
    c2 two, e ^ 2 * core_arithmetic_exists_lem_182 + p ^ 2 * r ^ 2 * t ^ 2 * h4 + i * p * r ^ 2 * t ^ 2 * g1 + m * p ^ 2 * t ^ 2 * hr +
      p ^ 2 * t ^ 2 * finrank_eq_lem_10
  have hC : m * Q ^ 4 = m * (t ^ 2 * (1 + t) ^ 4 + k ^ 2 * t ^ 8 + l ^ 2) := by
    c2 two, m * core_arithmetic_exists_lem_1208 + m * (1 + t) ^ 4 * witt_subspace_eq_lem_3180 + (Q ^ 2 * t ^ 4 + s ^ 2 * (1 + t) ^ 4) * matrix_linear_eq_zero_lem_256 + m * Q ^ 2 * (1 + t) ^ 4 * h4 +
      m * t ^ 4 * h5 + (Q ^ 2 * (1 + t) ^ 4 + (k + l) * t ^ 4) * matrix_linear_eq_lem_11610 +
      y * (i * Q ^ 2 * (1 + t) ^ 4 + j * t ^ 4 + G ^ 2 * (1 + t) ^ 4) * matrix_linear_eq_lem_266
  have WittSubspaceWeightNs10 : N = t + m * (a * (1 + t) + p ^ 2 * d) := by c2 two, hN + a * (a + p ^ 2 * d) * matrix_linear_eq_lem_11610
  c2 two, (Q ^ 4 + k ^ 2 * t ^ 8 + l ^ 2) * WittSubspaceWeightNs10 + (a * (1 + t) + p ^ 2 * d) * hC + t * core_arithmetic_exists_lem_1208 + t * (1 + t) ^ 4 * witt_subspace_eq_lem_3180 +
    p ^ 4 * t ^ 5 * core_arithmetic_exists_lem_182 + t * (1 + t) ^ 4 * hB + t ^ 3 * (1 + t) ^ 2 * hA + t ^ 5 * h5 + t ^ 4 * (1 + t) ^ 2 * h4 +
    m * (t ^ 3 + t ^ 6) * ha + m * p ^ 2 * t ^ 6 * (hd + h0) + m * p ^ 2 * t ^ 5 * hQ

namespace PolynomialRingsNs712
variable {κ : Type} [Field κ] {G : PolynomialRingsNs712 κ} {t s : κ} (ht : t ∉ G.C) (sum_eq_lem_1098 : s ^ 2 = t)
include ht sum_eq_lem_1098
theorem IsSchemesCurvesNeZeroPred10 {c x : κ} {k : ℕ} (hc : c ∈ G.C) (hx : G.H t k x) (e : c = s * x) : c = 0 ∧ x = 0 := by
  obtain ⟨h1, h2⟩ := zero' ht (pow_mem hc 2) (hx.pow 2) (by rw [e, mul_pow, sum_eq_lem_1098])
  exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2⟩
theorem core_arithmetic_eq_zero_lem_700 {a b c : κ} (ha : a ∈ G.C) (hb : b ∈ G.C) (hc : c ∈ G.C)
    (e : a * (t * (1 + t) ^ 2) + b * t ^ 4 + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨h1, h2⟩ := zero' (k := 3) (x := a * (1 + t) ^ 2 + b * t ^ 3) ht hc (by hh) (by c2 G.two, e)
  obtain ⟨h3, h4⟩ := zero' (k := 2) (x := a * t + b * t ^ 2) ht ha (by hh) (by c2 G.two, h2)
  rw [h3, zero_mul, zero_add] at h4
  exact ⟨h3, (mul_eq_zero.1 h4).resolve_right (pow_ne_zero 2 (core_arithmetic_ne_zero_lem_128 ht)), h1⟩
theorem matrix_det_prod_exists_lem {i j x g y y' u u' : κ} (hi : i ∈ G.C) (hj : j ∈ G.C) (hx : x ∈ G.C) (hs : G.H t 1 s) (hg : G.H t 2 g)
    (hy : G.H t 3 y) (hy' : G.H t 3 y') (hu : G.H t 3 u) (hu' : G.H t 3 u')
    (e1 : i * t ^ 4 * (1 + t) ^ 2 + j * t ^ 5 + x * s * t ^ 3 * (1 + t) ^ 3 + (1 + t) ^ 4 * g ^ 2 * t = t ^ 7 * y + y')
    (e2 : g ^ 4 * t = t ^ 7 * u + u') :
    ∃ c ∈ G.C, x = 0 ∧ g ^ 2 = i * (t * (1 + t) ^ 2) + c * t ^ 4 + (c + j) ∧ u = (i + c * t) ^ 2 := by
  have two := G.two
  obtain ⟨a, b, ha, hb, rfl, -, matrix_linear_eq_lem_9940⟩ := sqrtNormIntegralDef ht hg hu hu' e2
  rw [matrix_linear_eq_lem_9940] at e1
  obtain ⟨z, hz⟩ : ∃ z, z = i * (1 + t) ^ 2 + j * t + a + t * b + t ^ 4 * a + t ^ 3 * y := ⟨_, rfl⟩
  have submoduleZmodDef_2 : G.H t 6 z := by rw [hz]; hh
  have h1 := (witt_subspace_prop_lem_2 (G := G) (t := t) (k := 7) (j := 0) (x := x * s * (1 + t) ^ 3 + t * z) (y := y' + t * b) (core_arithmetic_eq_lem_3956 3)
    (by hh) (by hh)
    (by c2 two, e1 + t ^ 4 * hz)).toC
  have h2 := (IsSchemesCurvesNeZeroPred10 (k := 7) (x := x * (1 + t) ^ 3 + s * z) ht sum_eq_lem_1098 h1 (by hh) (by linear_combination -z * sum_eq_lem_1098)).2
  obtain ⟨rfl, -⟩ := IsSchemesCurvesNeZeroPred10 (k := 6) (x := z + x * s * (1 + t + t ^ 2)) ht sum_eq_lem_1098 hx (by hh)
    (by c2 two, h2 + x * (1 + t + t ^ 2) * sum_eq_lem_1098)
  obtain ⟨c, hc, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 ht ha hb hi hj hi (core_arithmetic_le_lem_1308 (y := y + t * a) (y' := y' + t * b) ht (by hh) (by hh) (by hh)
    (by c2 two, e1))
  exact ⟨c, hc, rfl, by rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308]; c2 two, two, by rw [matrix_linear_eq_lem_662]⟩
omit ht sum_eq_lem_1098 in
theorem core_arithmetic_exists_lem_180 (d : G.D) (h : G.v d (1 + t) < 1) : G.v d (t ^ 2) = 1 := by
  rw [map_pow, show t = 1 + (1 + t) by c2 G.two, G.two, Valuation.map_one_add_of_lt _ h, one_pow]
end PolynomialRingsNs712

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [CoreArithmeticTypeclass2 K t]
local notation "T" => coeff_abs_eq_zero_lem K t
theorem IdealStruct62 (c : coreArithmeticDef_1030 K t) : ∃ (B : Type) (_ : CommRing B) (φ : coreArithmeticDef_1030 K t →+* B), φ c = 0 ∧ ∀ g, φ g = 0 → polynomial_rings_eq_lem_2 g ≤ polynomial_rings_eq_lem_2 c :=
  ⟨coreArithmeticDef_1030 K t ⧸ Ideal.span {c}, inferInstance, Ideal.Quotient.mk _,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self c), fun g h => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
      exact schemes_curves_le_lem_272 _ _⟩
theorem core_arithmetic_ne_zero_lem_14 {f g : coreArithmeticDef_1030 K t} (h : polynomial_rings_eq_lem_2 (f ^ 2) < polynomial_rings_eq_lem_2 (g ^ 2)) : polynomial_rings_eq_lem_2 f < polynomial_rings_eq_lem_2 g := by
  rw [abs_le_lem_1528, abs_le_lem_1528] at h; exact lt_of_pow_lt_pow_left₀ 2 (sum_exists_lem_68 _) h
theorem core_arithmetic_le_lem_2528 {f g : coreArithmeticDef_1030 K t} {n : ℕ} (hn : n ≠ 0) (h : polynomial_rings_eq_lem_2 (f ^ n) ≤ polynomial_rings_eq_lem_2 (g ^ n)) : polynomial_rings_eq_lem_2 f ≤ polynomial_rings_eq_lem_2 g := by
  rw [abs_le_lem_1528, abs_le_lem_1528] at h; exact le_of_pow_le_pow_left₀ hn (sum_exists_lem_68 _) h
theorem core_arithmetic_ne_zero_lem_184 {f g c : coreArithmeticDef_1030 K t} (a : polynomial_rings_eq_lem_2 f < polynomial_rings_eq_lem_2 c) (b : polynomial_rings_eq_lem_2 g ≤ polynomial_rings_eq_lem_2 c) : polynomial_rings_eq_lem_2 (f * g) < polynomial_rings_eq_lem_2 (c ^ 2) := by
  rw [abs_le_lem_1528, pow_two]
  exact (abs_le_lem_2278 f g).trans_lt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos a b (sum_exists_lem_68 _) ((sum_exists_lem_68 _).trans_lt a))
theorem ArtinGaloisNs2926.up {c f g : coreArithmeticDef_1030 K t} (h : ArtinGaloisNs2926 c) (h0 : c ≠ 0) (a : polynomial_rings_eq_lem_2 f < polynomial_rings_eq_lem_2 g) : polynomial_rings_eq_lem_2 (c * f) < polynomial_rings_eq_lem_2 (c * g) := by
  rw [h.abs_le_lem_2278, h.abs_le_lem_2278]; exact mul_lt_mul_of_pos_left a (schemes_curves_ne_zero_lem_188 h0)
theorem CoreArithmeticNs104.core_arithmetic_exists_lem_8 [IsAlgClosed K] (C : CoreArithmeticNs104 K t) {φ : coreArithmeticDef_1030 K t} (h : ArtinGaloisNs2926 φ) : ∃ b, ArtinGaloisNs2926 b ∧ b ^ 2 = 1 + φ * b := by
  obtain ⟨y, ideal_norm_ideal_iff_lem, hy, h1⟩ : ∃ y, ArtinGaloisNs2926 y ∧ y ^ 2 = φ ^ 2 + 4 ∧ polynomial_rings_eq_lem_2 (φ + y) ≤ polynomial_rings_eq_lem_2 (2 : coreArithmeticDef_1030 K t) := by
    obtain ⟨y, ideal_norm_ideal_iff_lem, hy⟩ := (show ArtinGaloisNs2926 (φ ^ 2 + 4) by cn).matrix_linear_exists_of_poly_lem two_pos
    by_contra b
    have mvpoly_poly_eq_lem_1986 : polynomial_rings_eq_lem_2 (2 : coreArithmeticDef_1030 K t) < polynomial_rings_eq_lem_2 (φ + y) := lt_of_not_ge fun z => b ⟨y, ideal_norm_ideal_iff_lem, hy, z⟩
    have polynomial_rings_eq_lem_4406 : polynomial_rings_eq_lem_2 (2 : coreArithmeticDef_1030 K t) < polynomial_rings_eq_lem_2 (φ + -y) := lt_of_not_ge fun z => b ⟨-y, ideal_norm_ideal_iff_lem.mvpoly_poly_eq_lem_14, by rw [neg_sq, hy], z⟩
    have := mul_lt_mul'' mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 (sum_exists_lem_68 _) (sum_exists_lem_68 _)
    rw [← (ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).abs_le_lem_2278, ← (h.add ideal_norm_ideal_iff_lem).abs_le_lem_2278, ← schemes_curves_eq_lem_2264,
      show (φ + y) * (φ + -y) = -(2 * 2) by linear_combination -hy] at this
    exact this.false
  obtain ⟨b, hb, IsCoreArithmeticLtPred24, -⟩ := (ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).discr_finrank_dvd_lem h1
  exact ⟨b, IsCoreArithmeticLtPred24 (h.add ideal_norm_ideal_iff_lem), mul_left_cancel₀ (pow_ne_zero 2 C.schemes_curves_ne_zero_lem_44) (by
    linear_combination hy - (y - φ + 2 * b) * hb)⟩

end Arithmetic2.ArtinGaloisNs780
