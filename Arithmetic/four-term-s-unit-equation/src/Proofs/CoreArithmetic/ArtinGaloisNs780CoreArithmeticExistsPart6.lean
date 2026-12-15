import Proofs.CoreArithmetic.ConvexMeasureNs1988CoreArithmeticEq
import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmetic3402

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Arithmetic2.CoreArithmeticNs2070

theorem core_arithmetic_exists_lem_1210 {B : Type} [CommRing B] {w p q k l r s a c t X Y D : B} (h2 : w ^ 8 = 2)
    (ha : a ^ 2 + k * t ^ 2 - w ^ 2 * p * c = w ^ 14 * r) (hc : c ^ 2 + l - w ^ 2 * q * (a * t) = w ^ 14 * s)
    (e : a ^ 8 + 1 = t ^ 8 + c ^ 8) (hX : X = p ^ 4 - l ^ 2) (hY : Y = q ^ 4 - k ^ 2) (hD : D = k * p ^ 2 - l * q ^ 2) :
    ∃ W₁ W₂ W₃ h_scheme_hyp_58, -(k ^ 4 + 1 + w ^ 8 * k ^ 2 * Y) * t ^ 8 + (l ^ 4 + 1 + w ^ 8 * l ^ 2 * X) +
      -(w ^ 12 * (3 * k * l + p ^ 2 * q ^ 2) * D) * t ^ 4 + -(q * (w ^ 14 * (p ^ 2 * Y - w ^ 8 * k * D))) * (a * t ^ 5) +
      w ^ 18 * k * p * Y * (c * t ^ 6) + -(w ^ 18 * l * q * X) * (a * t) +
      p * (w ^ 14 * (q ^ 2 * X + w ^ 8 * l * D)) * (c * t ^ 2) + -(p * q * (w ^ 24 * D)) * (a * c * t ^ 3) =
      -(w ^ 26 * (Y * W₁ + X * W₂) + w ^ 34 * D * W₃ + w ^ 36 * h_scheme_hyp_58) := by
  subst hX hY hD
  refine ⟨-c*p*r*t^4*w^6 + k*r*t^6*w^4 - p^2*s*t^4, a*q*s*t*w^6 - l*s*w^4 + q^2*r*t^2, k*s*t^4 + l*r*t^2,
    3*k^2*r^2*t^4 - 3*l^2*s^2 + p*(3*c*l*q^2*s*t^2 + p*(-3*a*k*q*r*t^3 + p*(-c*k*s*t^2 - c*l*r +
      p*s^2))) + q^3*(a*k*s*t^5 + a*l*r*t^3 - q*r^2*t^4) + w^2*(p*(a*c*p^2*q*r*t - a*c*q^3*s*t^3) +
      w^2*(p*(c*k^2*r*t^4 - 3*l*p*r^2) + q*(-a*l^2*s*t + 3*k*q*s^2*t^4) + w^2*(-k*l*q^2*s*t^4 +
      p*(-3*c*q^2*s^2*t^2 + p*(3*a*q*r^2*t + k*l*r*t^2)) + w^4*(3*a*l*q*s^2*t - 3*c*k*p*r^2*t^2 +
      w^2*(-3*k*p^2*r*s*t^2 + 3*l*q^2*r*s*t^2 + w^2*(-a*q^3*r*s*t^3 + c*p^3*r*s + w^4*(3*p^2*r^2*s -
      3*q^2*r*s^2*t^2 + w^2*(r^4 - s^4 + w^2*(-k*r^3*t^2 + l*s^3 + w^2*(-a*q*s^3*t + c*p*r^3)))))))))), ?_⟩
  have h1 := ConvexMeasureNs1988.core_arithmetic_eq_lem_13954 (a := a) (c := c) (A := -k * t ^ 2 + w ^ 14 * r) (B := -l + w ^ 14 * s) (x := w ^ 2 * p)
    (y := w ^ 2 * q) (b := t) (d := 1) (by linear_combination ha) (by linear_combination hc)
  have h3 := ConvexMeasureNs1988.core_arithmetic_eq_lem_19396 (a := a) (c := c) (A := -k * t ^ 2 + w ^ 14 * r) (B := -l + w ^ 14 * s) (x := w ^ 2 * p)
    (y := w ^ 2 * q) (b := t) (d := 1) (by linear_combination ha) (by linear_combination hc)
  linear_combination e - h1 + h3 - (-k^4*t^8 + l^4 + w^2*(-2*a*l^3*q*t + 2*c*k^3*p*t^6 + w^2*(3*k^2*l*p^2*t^4 - 3*k*l^2*q^2*t^4 +
      w^2*(2*a*k*l*q^3*t^5 + p*(3*c*l^2*q^2*t^2 + p*(-3*a*k^2*q*t^5 - 2*c*k*l*p*t^2)) + w^2*(p*(2*a*c*k*p^2*q*t^3 -
      2*a*c*l*q^3*t^3) + w^2*(-a*l^3*q*t + p*(a*l*p^3*q*t + c*k^3*t^6 - c*k*q^4*t^6) + w^4*(a*k*l*q^3*t^5 +
      2*k^3*r*t^6 - 2*l^3*s + p*(c*l^2*q^2*t^2 + p*(-a*k^2*q*t^5 - c*k*l*p*t^2)) + w^2*(6*a*l^2*q*s*t +
      p*(a*c*k*p^2*q*t^3 - a*c*l*q^3*t^3 - 6*c*k^2*r*t^4) + w^2*(p^2*(-3*k^2*s*t^4 - 6*k*l*r*t^2) +
      q^2*(6*k*l*s*t^4 + 3*l^2*r*t^2) + w^2*(p*(-6*c*l*q^2*s*t^2 + p*(6*a*k*q*r*t^3 + p*(2*c*k*s*t^2 +
      2*c*l*r))) + q^3*(-2*a*k*s*t^5 - 2*a*l*r*t^3) + w^2*(k^3*r*t^6 - k*q^4*r*t^6 - l^3*s + p*(2*a*c*q^3*s*t^3 +
      p^2*(-2*a*c*q*r*t + l*p*s)) + w^2*(3*a*l^2*q*s*t + p*(-a*p^3*q*s*t - 3*c*k^2*r*t^4 + c*q^4*r*t^4) +
      w^2*(p^2*(-k^2*s*t^4 - 3*k*l*r*t^2) + q^2*(3*k*l*s*t^4 + l^2*r*t^2) + w^2*(-3*k^2*r^2*t^4 +
      3*l^2*s^2 + p*(-3*c*l*q^2*s*t^2 + p*(3*a*k*q*r*t^3 + p*(c*k*s*t^2 + c*l*r))) + q^3*(-a*k*s*t^5 -
      a*l*r*t^3) + w^2*(-6*a*l*q*s^2*t + p*(-a*c*p^2*q*r*t + a*c*q^3*s*t^3 + 6*c*k*r^2*t^2) +
      w^2*(p*(-c*k^2*r*t^4 + p*r*(6*k*s*t^2 + 3*l*r)) + q*(a*l^2*s*t + q*(-3*k*s^2*t^4 - 6*l*r*s*t^2)) +
      w^2*(p*(3*c*q^2*s^2*t^2 + p*(-3*a*q*r^2*t - 2*c*p*r*s - k*l*r*t^2)) + q^2*(2*a*q*r*s*t^3 +
      k*l*s*t^4) + w^4*(-3*a*l*q*s^2*t + 3*c*k*p*r^2*t^2 + w^2*(3*k*p^2*r*s*t^2 - 3*l*q^2*r*s*t^2 +
      w^2*(a*q^3*r*s*t^3 - c*p^3*r*s + 2*k*r^3*t^2 - 2*l*s^3 + w^2*(2*a*q*s^3*t - 2*c*p*r^3 +
      w^2*(-3*p^2*r^2*s + 3*q^2*r*s^2*t^2 + w^4*(k*r^3*t^2 - l*s^3 + w^2*(a*q*s^3*t - c*p*r^3)))))))))))))))))))))))) * h2
theorem PolynomialRingsNs712.core_arithmetic_eq_zero_lem_506 {κ : Type} [Field κ] {G : PolynomialRingsNs712 κ} {t : κ} (ht : t ∉ G.C) (L : List κ) (h : ∀ x ∈ L, x ∈ G.C) :
    G.H t L.length (L.foldr (fun c x => c + t * x) 0) ∧ (L.foldr (fun c x => c + t * x) 0 = 0 → ∀ x ∈ L, x = 0) := by
  induction L with
  | nil => exact ⟨PolynomialRingsNs712.H.mvpoly_poly_eq_lem_10 (zero_mem _), fun _ _ h => nomatch h⟩
  | cons c L ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨h1, h3⟩ := ih h.2
    refine ⟨((PolynomialRingsNs712.H.mvpoly_poly_eq_lem_10 h.1).add (PolynomialRingsNs712.H.coeff_abs_eq_zero_lem.mul h1)).mono (by simp [add_comm]), fun e => ?_⟩
    rw [List.foldr_cons] at e
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := PolynomialRingsNs712.zero' ht h.1 h1 (by c2 G.two, e)
    exact List.forall_mem_cons.2 ⟨mvpoly_poly_eq_lem_1986, h3 polynomial_rings_eq_lem_4406⟩

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [CoreArithmeticTypeclass2 K t]
local notation "T" => coeff_abs_eq_zero_lem K t
theorem ArtinGaloisNs2926.core_arithmetic_le_lem_5160 {c f g : coreArithmeticDef_1030 K t} (h : ArtinGaloisNs2926 c) (h0 : c ≠ 0) (a : polynomial_rings_eq_lem_2 (c * f) ≤ polynomial_rings_eq_lem_2 (c * g)) : polynomial_rings_eq_lem_2 f ≤ polynomial_rings_eq_lem_2 g :=
  le_of_not_gt fun b => a.not_gt (h.up h0 b)
theorem ArtinGaloisNs2926.core_arithmetic_le_lem_6642 {c f g : coreArithmeticDef_1030 K t} (h : ArtinGaloisNs2926 c) (a : polynomial_rings_eq_lem_2 f ≤ polynomial_rings_eq_lem_2 g) : polynomial_rings_eq_lem_2 (c * f) ≤ polynomial_rings_eq_lem_2 (c * g) := by
  rw [h.abs_le_lem_2278, h.abs_le_lem_2278]; exact mul_le_mul_of_nonneg_left a (sum_exists_lem_68 _)
theorem ArtinGaloisNs2926.subsetEqualIndicator {c : coreArithmeticDef_1030 K t} (h : ArtinGaloisNs2926 c) (h1 : polynomial_rings_eq_lem_2 c = 1) (g : coreArithmeticDef_1030 K t) : polynomial_rings_eq_lem_2 (c * g) = polynomial_rings_eq_lem_2 g := by rw [h.abs_le_lem_2278, h1, one_mul]
theorem CoreArithmeticNs104.matrix_eq_zero_lem_78 (C : CoreArithmeticNs104 K t) {μ a b ρ matrix_linear_prop_lem_1058 c0 combinatoricsGraphDef_634 core_arithmetic_le_lem_2382 h_norm_hyp_106 x1 matrix_linear_ne_zero_lem_38 xz : coreArithmeticDef_1030 K t} (val_fld_852 : ArtinGaloisNs2926 μ) (core_arithmetic_ne_zero_lem_264 : μ ≠ 0) (hμ : polynomial_rings_eq_lem_2 μ < 1)
    (hz : C.z = 1 + μ * a) (hx : C.x = T + μ * b) (ha : polynomial_rings_eq_lem_2 (a - (1 + T)) < 1) (hb : polynomial_rings_eq_lem_2 (b - (1 + T)) < 1)
    (h_dvd_hyp_98 : ArtinGaloisNs2926 matrix_linear_prop_lem_1058) (h0 : ArtinGaloisNs2926 c0) (h4 : ArtinGaloisNs2926 combinatoricsGraphDef_634) (h5 : ArtinGaloisNs2926 core_arithmetic_le_lem_2382) (core_arithmetic_eq_lem_23628 : ArtinGaloisNs2926 h_norm_hyp_106) (h1 : ArtinGaloisNs2926 x1) (h2 : ArtinGaloisNs2926 matrix_linear_ne_zero_lem_38) (h3 : ArtinGaloisNs2926 xz)
    (h : polynomial_rings_eq_lem_2 (matrix_linear_prop_lem_1058 * T ^ 8 + c0 + combinatoricsGraphDef_634 * T ^ 4 + core_arithmetic_le_lem_2382 * (C.x * T ^ 5) + h_norm_hyp_106 * (C.z * T ^ 6) + x1 * (C.x * T) +
      matrix_linear_ne_zero_lem_38 * (C.z * T ^ 2) + xz * (C.x * C.z * T ^ 3)) ≤ polynomial_rings_eq_lem_2 (μ * ρ)) :
    polynomial_rings_eq_lem_2 matrix_linear_prop_lem_1058 ≤ polynomial_rings_eq_lem_2 ρ ∧ polynomial_rings_eq_lem_2 c0 ≤ polynomial_rings_eq_lem_2 ρ ∧ polynomial_rings_eq_lem_2 core_arithmetic_le_lem_2382 ≤ polynomial_rings_eq_lem_2 ρ ∧ polynomial_rings_eq_lem_2 matrix_linear_ne_zero_lem_38 ≤ polynomial_rings_eq_lem_2 ρ ∧ polynomial_rings_eq_lem_2 xz ≤ polynomial_rings_eq_lem_2 ρ := by
  obtain ⟨R, -⟩ := C.red [] trivial
  have all : ∀ {P : Fin 8 → Prop}, P 0 → P 1 → P 2 → P 3 → P 4 → P 5 → P 6 → P 7 → ∀ i, P i :=
    fun a0 a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 i => by
      fin_cases i
      exacts [a0, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7]
  have key := fun i => (sum_le_lem_1432 R ![T ^ 8, 1, T ^ 4, C.z * T ^ 6, C.z * T ^ 2, (b - a * T) * T ^ 5, (b - a * T) * T,
    (a * T + b + μ * a * b) * T ^ 3] R.root (fun y m e => by
      rw [Fin.sum_univ_eight] at e
      have e' : y 0 * R.ρ _ (T ^ 8) + y 1 * R.ρ _ 1 + y 2 * R.ρ _ (T ^ 4) + y 3 * R.ρ _ (C.z * T ^ 6) +
        y 4 * R.ρ _ (C.z * T ^ 2) + y 5 * R.ρ _ ((b - a * T) * T ^ 5) + y 6 * R.ρ _ ((b - a * T) * T) +
        y 7 * R.ρ _ ((a * T + b + μ * a * b) * T ^ 3) = 0 := e
      have a1 := R.z ha R.root
      have a2 := R.z hb R.root
      rw [hz] at e'
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at e' a1 a2
      rw [R.z hμ, sub_eq_zero.1 a1, sub_eq_zero.1 a2] at e'
      have mvpoly_poly_eq_lem_1986 := (PolynomialRingsNs712.core_arithmetic_eq_zero_lem_506 (R.core_arithmetic_mem_lem_348 R.root) [y 1, y 6, y 4, y 6 + y 7, y 2, y 5 + y 7, y 3, y 5, y 0] (by
        simp only [List.forall_mem_cons]
        exact ⟨m 1, m 6, m 4, add_mem (m 6) (m 7), m 2, add_mem (m 5) (m 7), m 3, m 5, m 0, fun _ h => nomatch h⟩)).2 (by
        simp only [List.foldr]
        c2 (R.G R.root).two, e')
      simp only [List.forall_mem_cons] at mvpoly_poly_eq_lem_1986
      obtain ⟨mvpoly_poly_eq_lem_1986, val_fld_2500, polynomial_rings_exists_lem_690, val_fld_2352, polynomial_rings_eq_lem_4406, -, polynomial_rings_eq_lem_3516, core_arithmetic_le_lem_4402, matrix_linear_eq_lem_4104, -⟩ := mvpoly_poly_eq_lem_1986
      exact all matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402 val_fld_2500 (by rwa [val_fld_2500, zero_add] at val_fld_2352))
    ![matrix_linear_prop_lem_1058, c0, combinatoricsGraphDef_634 + xz, h_norm_hyp_106 + core_arithmetic_le_lem_2382, matrix_linear_ne_zero_lem_38 + x1, μ * core_arithmetic_le_lem_2382, μ * x1, μ * xz]
    (all h_dvd_hyp_98 h0 (h4.add h3) (core_arithmetic_eq_lem_23628.add h5) (h2.add h1) (val_fld_852.mul h5) (val_fld_852.mul h1) (val_fld_852.mul h3)) i).trans
    ((congrArg polynomial_rings_eq_lem_2 (by
      rw [Fin.sum_univ_eight]
      show matrix_linear_prop_lem_1058 * T ^ 8 + c0 * 1 + (combinatoricsGraphDef_634 + xz) * T ^ 4 + (h_norm_hyp_106 + core_arithmetic_le_lem_2382) * (C.z * T ^ 6) + (matrix_linear_ne_zero_lem_38 + x1) * (C.z * T ^ 2) +
        μ * core_arithmetic_le_lem_2382 * ((b - a * T) * T ^ 5) + μ * x1 * ((b - a * T) * T) + μ * xz * ((a * T + b + μ * a * b) * T ^ 3) = _
      rw [hx, hz]; ring)).trans_le h)
  have linear_recurrence_eq_lem_844 : polynomial_rings_eq_lem_2 (matrix_linear_ne_zero_lem_38 + x1) ≤ polynomial_rings_eq_lem_2 (μ * ρ) := key 4
  exact ⟨(key 0).trans (schemes_curves_le_lem_254 _ _), (key 1).trans (schemes_curves_le_lem_254 _ _), val_fld_852.core_arithmetic_le_lem_5160 core_arithmetic_ne_zero_lem_264 (key 5),
    (congrArg polynomial_rings_eq_lem_2 (by ring)).trans_le (schemes_curves_le_lem_358 (linear_recurrence_eq_lem_844.trans (schemes_curves_le_lem_254 _ _)) (val_fld_852.core_arithmetic_le_lem_5160 core_arithmetic_ne_zero_lem_264 (key 6))), val_fld_852.core_arithmetic_le_lem_5160 core_arithmetic_ne_zero_lem_264 (key 7)⟩
theorem core_arithmetic_exists_lem_1170 {c : coreArithmeticDef_1030 K t} {n : ℕ} (hn : n ≠ 0) (h : c ^ n = 1) : polynomial_rings_eq_lem_2 c = 1 :=
  (pow_eq_one_iff_of_nonneg (sum_exists_lem_68 c) hn).1 (by rw [← abs_le_lem_1528, h, schemes_curves_eq_zero_lem_50])
theorem CoreArithmeticNs104.norm_eq_lem_86 (C : CoreArithmeticNs104 K t) {u c r : coreArithmeticDef_1030 K t} (matrix_linear_eq_lem_2250 : ArtinGaloisNs2926 u) (cc : ArtinGaloisNs2926 c) (h1 : polynomial_rings_eq_lem_2 c = 1)
    (h : polynomial_rings_eq_lem_2 (u ^ 2 - c ^ 2) ≤ polynomial_rings_eq_lem_2 (2 * r)) : ∃ d, ArtinGaloisNs2926 d ∧ d ^ 2 = c ^ 2 ∧ polynomial_rings_eq_lem_2 (u - d) ≤ polynomial_rings_eq_lem_2 r := by
  have key : ∀ d, ArtinGaloisNs2926 d → d ^ 2 = c ^ 2 → polynomial_rings_eq_lem_2 (2 : coreArithmeticDef_1030 K t) ≤ polynomial_rings_eq_lem_2 (u + d) → polynomial_rings_eq_lem_2 (u - d) ≤ polynomial_rings_eq_lem_2 r := fun d cd e b => by
    rw [← e, show u ^ 2 - d ^ 2 = (u + d) * (u - d) by ring, (matrix_linear_eq_lem_2250.add cd).abs_le_lem_2278, (ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).abs_le_lem_2278] at h
    exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right b (sum_exists_lem_68 _)).trans h) (schemes_curves_ne_zero_lem_188 C.schemes_curves_ne_zero_lem_44)
  rcases le_or_gt (polynomial_rings_eq_lem_2 (2 : coreArithmeticDef_1030 K t)) (polynomial_rings_eq_lem_2 (u + c)) with b | b
  · exact ⟨c, cc, rfl, key c cc rfl b⟩
  · refine ⟨-c, cc.mvpoly_poly_eq_lem_14, neg_sq c, key _ cc.mvpoly_poly_eq_lem_14 (neg_sq c) (le_of_not_gt fun b' => ?_)⟩
    have := schemes_curves_lt_lem_68 b b'
    rw [show u + c - (u + -c) = c * 2 by ring, cc.subsetEqualIndicator h1] at this
    exact this.false
variable [IsAlgClosed K]
theorem CoreArithmeticNs104.zeta (C : CoreArithmeticNs104 K t) {w k : coreArithmeticDef_1030 K t} (h2 : w ^ 8 = 2) (coreArithmeticDef_926 : ArtinGaloisNs2926 k) (h : polynomial_rings_eq_lem_2 (k ^ 4 + 1) ≤ polynomial_rings_eq_lem_2 (w ^ 27)) :
    ∃ z, ArtinGaloisNs2926 z ∧ z ^ 8 = -1 ∧ polynomial_rings_eq_lem_2 (k ^ 2 - z ^ 4) ≤ polynomial_rings_eq_lem_2 (w ^ 19) ∧ polynomial_rings_eq_lem_2 (k - z ^ 2) ≤ polynomial_rings_eq_lem_2 (w ^ 11) := by
  obtain ⟨i, ci, hi⟩ := (ArtinGaloisNs2926.mvpoly_poly_eq_lem.mvpoly_poly_eq_lem_14 : ArtinGaloisNs2926 (-1 : coreArithmeticDef_1030 K t)).matrix_linear_exists_of_poly_lem two_pos
  obtain ⟨i', ci', e1, mvpoly_poly_eq_lem_1986⟩ := C.norm_eq_lem_86 (r := w ^ 19) (coreArithmeticDef_926.pow 2) ci (core_arithmetic_exists_lem_1170 four_ne_zero (by linear_combination (i ^ 2 - 1) * hi))
    (((congrArg polynomial_rings_eq_lem_2 (by linear_combination -hi)).trans_le h).trans_eq (congrArg polynomial_rings_eq_lem_2 (by linear_combination w ^ 19 * h2)))
  obtain ⟨j, val_lt_lem_128, rfl⟩ := ci'.matrix_linear_exists_of_poly_lem two_pos
  rw [hi] at e1
  obtain ⟨j', artin_galois_prop_lem_84, e2, polynomial_rings_eq_lem_4406⟩ := C.norm_eq_lem_86 (r := w ^ 11) coreArithmeticDef_926 val_lt_lem_128
    (core_arithmetic_exists_lem_1170 (n := 8) (by norm_num) (by linear_combination (j ^ 4 - 1) * e1))
    (mvpoly_poly_eq_lem_1986.trans_eq (congrArg polynomial_rings_eq_lem_2 (by linear_combination w ^ 11 * h2)))
  obtain ⟨z, submoduleDef_248, rfl⟩ := artin_galois_prop_lem_84.matrix_linear_exists_of_poly_lem two_pos
  exact ⟨z, submoduleDef_248, by linear_combination e1 + (z ^ 4 + j ^ 2) * e2,
    (congrArg polynomial_rings_eq_lem_2 (by linear_combination -e2)).trans_le mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩
theorem CoreArithmeticNs104.core_arithmetic_eq_lem_13896 (C : CoreArithmeticNs104 K t) {μ a b w p q k l r s : coreArithmeticDef_1030 K t} (val_fld_852 : ArtinGaloisNs2926 μ) (hz : C.z = 1 + μ * a) (hx : C.x = T + μ * b)
    (ha : polynomial_rings_eq_lem_2 (a - (1 + T)) < 1) (hb : polynomial_rings_eq_lem_2 (b - (1 + T)) < 1) (mvpolyPolyDef_574 : ArtinGaloisNs2926 w) (h2 : w ^ 8 = 2) (h_ne_hyp_436 : polynomial_rings_eq_lem_2 μ = polynomial_rings_eq_lem_2 w) (cp : ArtinGaloisNs2926 p)
    (matrix_linear_prop_of_prime_lem_26 : ArtinGaloisNs2926 q) (coreArithmeticDef_926 : ArtinGaloisNs2926 k) (cl : ArtinGaloisNs2926 l) (polynomial_rings_exists_of_coeff_lem_6 : polynomial_rings_eq_lem_2 p = 1) (euclid_norm_eq_lem_8 : polynomial_rings_eq_lem_2 q = 1)
    (h1 : C.x ^ 2 + k * T ^ 2 - w ^ 2 * p * C.z = w ^ 14 * r) (h3 : C.z ^ 2 + l - w ^ 2 * q * (C.x * T) = w ^ 14 * s) :
    ∃ matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 al e1 e2, ArtinGaloisNs2926 matrix_linear_mem_lem_1776 ∧ ArtinGaloisNs2926 matrix_linear_ne_zero_lem_38 ∧ ArtinGaloisNs2926 al ∧ ArtinGaloisNs2926 e1 ∧ ArtinGaloisNs2926 e2 ∧ matrix_linear_mem_lem_1776 ^ 8 = -1 ∧ matrix_linear_ne_zero_lem_38 ^ 8 = -1 ∧ al ^ 4 = 2 ∧
      polynomial_rings_eq_lem_2 (al * e1) < polynomial_rings_eq_lem_2 (2 : coreArithmeticDef_1030 K t) ∧ polynomial_rings_eq_lem_2 (al * e2) < polynomial_rings_eq_lem_2 (2 : coreArithmeticDef_1030 K t) ∧
      polynomial_rings_eq_lem_2 (C.x ^ 2 + (matrix_linear_mem_lem_1776 * T) ^ 2 - al * (C.z * matrix_linear_ne_zero_lem_38) - e1 * (C.z * matrix_linear_ne_zero_lem_38)) < polynomial_rings_eq_lem_2 (2 * al) ∧
      polynomial_rings_eq_lem_2 (C.z ^ 2 + matrix_linear_ne_zero_lem_38 ^ 2 - al * (C.x * (matrix_linear_mem_lem_1776 * T)) - e2 * (C.x * (matrix_linear_mem_lem_1776 * T))) < polynomial_rings_eq_lem_2 (2 * al) := by
  have polynomial_rings_lt_lem_158 : w ≠ 0 := by rintro rfl; exact C.schemes_curves_ne_zero_lem_44 (by simpa using h2.symm)
  have hw : polynomial_rings_eq_lem_2 w < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← abs_le_lem_1528, h2, C.polynomial_rings_not_lem_24]; norm_num)
  obtain ⟨X, hX⟩ : ∃ X, X = p ^ 4 - l ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = q ^ 4 - k ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = k * p ^ 2 - l * q ^ 2 := ⟨_, rfl⟩
  have mvpoly_poly_coeff_le_lem_128 : ArtinGaloisNs2926 X := by rw [hX]; cn
  have abelianHeightsDef_244 : ArtinGaloisNs2926 Y := by rw [hY]; cn
  have cont_deriv_norm_eq_lem_4 : ArtinGaloisNs2926 D := by rw [hD]; cn
  obtain ⟨W₁, W₂, W₃, h_scheme_hyp_58, e⟩ := core_arithmetic_exists_lem_1210 h2 h1 h3 C.eq hX hY hD
  have mono : ∀ {x : coreArithmeticDef_1030 K t} (i j n : ℕ) (y : coreArithmeticDef_1030 K t), polynomial_rings_eq_lem_2 x ≤ polynomial_rings_eq_lem_2 (w ^ i) → n ≤ j + i → polynomial_rings_eq_lem_2 (w ^ j * x * y) ≤ polynomial_rings_eq_lem_2 (w ^ n) :=
    fun i j n y h hn => ((schemes_curves_le_lem_272 _ _).trans ((mvpolyPolyDef_574.pow j).core_arithmetic_le_lem_6642 h)).trans (by
      rw [← pow_add, abs_le_lem_1528, abs_le_lem_1528]; exact pow_le_pow_of_le_one (sum_exists_lem_68 _) hw.le hn)
  have z0 : ∀ x : coreArithmeticDef_1030 K t, polynomial_rings_eq_lem_2 x ≤ polynomial_rings_eq_lem_2 (w ^ 0) := fun x => by rw [pow_zero, schemes_curves_eq_zero_lem_50]; exact schemes_curves_le_lem_120 x
  have step : ∀ i j n, n + 25 ≤ 26 + i → n + 25 ≤ 34 + j → n + 25 ≤ 36 + 0 → polynomial_rings_eq_lem_2 X ≤ polynomial_rings_eq_lem_2 (w ^ i) → polynomial_rings_eq_lem_2 Y ≤ polynomial_rings_eq_lem_2 (w ^ i) →
      polynomial_rings_eq_lem_2 D ≤ polynomial_rings_eq_lem_2 (w ^ j) → polynomial_rings_eq_lem_2 X ≤ polynomial_rings_eq_lem_2 (w ^ (n + 8)) ∧ polynomial_rings_eq_lem_2 Y ≤ polynomial_rings_eq_lem_2 (w ^ (n + 8)) ∧ polynomial_rings_eq_lem_2 D ≤ polynomial_rings_eq_lem_2 (w ^ n) ∧
        polynomial_rings_eq_lem_2 (k ^ 4 + 1) ≤ polynomial_rings_eq_lem_2 (w ^ (n + 16)) ∧ polynomial_rings_eq_lem_2 (l ^ 4 + 1) ≤ polynomial_rings_eq_lem_2 (w ^ (n + 16)) := fun i j n a1 a2 a3 mvpoly_poly_eq_lem_126 coreArithmeticDef_1234 derivDef_20 => by
    obtain ⟨h_eq_hyp_6982, matrix_linear_eq_lem_4104, core_arithmetic_le_lem_4402, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := C.matrix_eq_zero_lem_78 (ρ := w ^ (n + 24)) val_fld_852 (artin_galois_ne_zero_lem_640 ((schemes_curves_ne_zero_lem_188 polynomial_rings_lt_lem_158).trans_eq h_ne_hyp_436.symm)) (h_ne_hyp_436.trans_lt hw)
      hz hx ha hb (by cn) (by cn) (by cn) (by cn) (by cn) (by cn) (by cn) (by cn) ((congrArg polynomial_rings_eq_lem_2 e).trans_le (by
        rw [schemes_curves_eq_lem_2264, val_fld_852.abs_le_lem_2278, h_ne_hyp_436, ← mvpolyPolyDef_574.abs_le_lem_2278, ← pow_succ']
        exact (congrArg polynomial_rings_eq_lem_2 (by ring)).trans_le (polynomial_rings_eq_lem_2428 (polynomial_rings_eq_lem_2428 (polynomial_rings_eq_lem_2428 (mono i 26 _ W₁ coreArithmeticDef_1234 a1) (mono i 26 _ W₂ mvpoly_poly_eq_lem_126 a1))
          (mono j 34 _ W₃ derivDef_20 a2)) (mono 0 36 _ 1 (z0 h_scheme_hyp_58) a3))))
    rw [schemes_curves_eq_lem_2264, mul_assoc, cp.subsetEqualIndicator polynomial_rings_exists_of_coeff_lem_6, matrix_linear_prop_of_prime_lem_26.subsetEqualIndicator euclid_norm_eq_lem_8, add_comm n, pow_add] at polynomial_rings_eq_lem_3516
    replace polynomial_rings_eq_lem_3516 := (mvpolyPolyDef_574.pow 24).core_arithmetic_le_lem_5160 (pow_ne_zero _ polynomial_rings_lt_lem_158) polynomial_rings_eq_lem_3516
    rw [schemes_curves_eq_lem_2264, matrix_linear_prop_of_prime_lem_26.subsetEqualIndicator euclid_norm_eq_lem_8, show n + 24 = 14 + (n + 10) by ring, pow_add] at core_arithmetic_le_lem_4402
    rw [cp.subsetEqualIndicator polynomial_rings_exists_of_coeff_lem_6, show n + 24 = 14 + (n + 10) by ring, pow_add] at polynomial_rings_eq_lem_4406
    have c1 : polynomial_rings_eq_lem_2 Y ≤ polynomial_rings_eq_lem_2 (w ^ (n + 8)) := (((cp.pow 2).subsetEqualIndicator (by rw [abs_le_lem_1528, polynomial_rings_exists_of_coeff_lem_6, one_pow]) Y).symm.trans
      (congrArg polynomial_rings_eq_lem_2 (by ring))).trans_le (polynomial_rings_eq_lem_2428 (mono _ 0 _ 1 ((mvpolyPolyDef_574.pow 14).core_arithmetic_le_lem_5160 (pow_ne_zero _ polynomial_rings_lt_lem_158) core_arithmetic_le_lem_4402) (by omega))
        (mono n 8 _ k polynomial_rings_eq_lem_3516 (by omega)))
    have matrix_linear_eq_lem_12938 : polynomial_rings_eq_lem_2 X ≤ polynomial_rings_eq_lem_2 (w ^ (n + 8)) := (((matrix_linear_prop_of_prime_lem_26.pow 2).subsetEqualIndicator (by rw [abs_le_lem_1528, euclid_norm_eq_lem_8, one_pow]) X).symm.trans
      (congrArg polynomial_rings_eq_lem_2 (by ring))).trans_le (schemes_curves_le_lem_358 (mono _ 0 _ 1 ((mvpolyPolyDef_574.pow 14).core_arithmetic_le_lem_5160 (pow_ne_zero _ polynomial_rings_lt_lem_158) polynomial_rings_eq_lem_4406) (by omega))
        (mono n 8 _ l polynomial_rings_eq_lem_3516 (by omega)))
    rw [schemes_curves_eq_lem_2264] at h_eq_hyp_6982
    exact ⟨matrix_linear_eq_lem_12938, c1, polynomial_rings_eq_lem_3516,
      (congrArg polynomial_rings_eq_lem_2 (by ring)).trans_le (schemes_curves_le_lem_358 (mono _ 0 _ 1 h_eq_hyp_6982 (by omega)) (mono _ 8 _ (k ^ 2) c1 (by omega))),
      (congrArg polynomial_rings_eq_lem_2 (by ring)).trans_le (schemes_curves_le_lem_358 (mono _ 0 _ 1 matrix_linear_eq_lem_4104 (by omega)) (mono _ 8 _ (l ^ 2) matrix_linear_eq_lem_12938 (by omega)))⟩
  obtain ⟨a1, a2, a3, -⟩ := step 0 0 1 (by omega) (by omega) (by omega) (z0 _) (z0 _) (z0 _)
  obtain ⟨a1, a2, a3, -⟩ := step _ _ 10 (by omega) (by omega) (by omega) a1 a2 a3
  obtain ⟨a1, -, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := step _ _ 11 (by omega) (by omega) (by omega) a1 a2 a3
  obtain ⟨matrix_linear_mem_lem_1776, c1, e1, -, mvpoly_poly_eq_lem_1986⟩ := C.zeta h2 coreArithmeticDef_926 polynomial_rings_le_lem_1128
  obtain ⟨matrix_linear_ne_zero_lem_38, matrix_linear_eq_lem_12938, e2, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := C.zeta h2 cl polynomial_rings_le_lem_1056
  obtain ⟨ε, h_le_hyp_14670, matrix_linear_eq_lem_9940, polynomial_rings_exists_lem_690⟩ := C.norm_eq_lem_86 (u := (p * matrix_linear_ne_zero_lem_38 ^ 7) ^ 2) (r := w ^ 11) (by cn) ArtinGaloisNs2926.mvpoly_poly_eq_lem schemes_curves_eq_zero_lem_50
    (((congrArg polynomial_rings_eq_lem_2 (by linear_combination (matrix_linear_ne_zero_lem_38 ^ 8 - 1) * (matrix_linear_ne_zero_lem_38 ^ 16 + 1) * e2 - matrix_linear_ne_zero_lem_38 ^ 28 * hX)).trans_le
      ((schemes_curves_le_lem_254 (matrix_linear_ne_zero_lem_38 ^ 28) _).trans (polynomial_rings_eq_lem_2428 a1 polynomial_rings_eq_lem_4406))).trans_eq (congrArg polynomial_rings_eq_lem_2 (by linear_combination w ^ 11 * h2)))
  have core_arithmetic_le_lem_4402 : polynomial_rings_eq_lem_2 ((q * matrix_linear_mem_lem_1776 ^ 7) ^ 2 - ε) ≤ polynomial_rings_eq_lem_2 (w ^ 11) := (congrArg polynomial_rings_eq_lem_2 (by
      linear_combination p ^ 2 * matrix_linear_ne_zero_lem_38 ^ 14 * (matrix_linear_mem_lem_1776 ^ 8 - 1) * e1 - q ^ 2 * matrix_linear_mem_lem_1776 ^ 14 * (matrix_linear_ne_zero_lem_38 ^ 8 - 1) * e2 +
        (matrix_linear_mem_lem_1776 * matrix_linear_ne_zero_lem_38) ^ 14 * hD)).trans_le (schemes_curves_le_lem_358 polynomial_rings_exists_lem_690 ((schemes_curves_le_lem_254 ((matrix_linear_mem_lem_1776 * matrix_linear_ne_zero_lem_38) ^ 14) _).trans
      (polynomial_rings_eq_lem_2428 (schemes_curves_le_lem_358 a3 ((schemes_curves_le_lem_272 _ (p ^ 2)).trans mvpoly_poly_eq_lem_1986)) ((schemes_curves_le_lem_272 _ (q ^ 2)).trans polynomial_rings_eq_lem_3516))))
  obtain ⟨η, core_arithmetic_eq_lem_22240, rfl⟩ := h_le_hyp_14670.matrix_linear_exists_of_poly_lem two_pos
  have h_step_hyp_62738 : polynomial_rings_eq_lem_2 η = 1 := core_arithmetic_exists_lem_1170 four_ne_zero (by linear_combination matrix_linear_eq_lem_9940)
  have lt : ∀ i j, i < j → polynomial_rings_eq_lem_2 (w ^ j) < polynomial_rings_eq_lem_2 (w ^ i) := fun i j h => by
    rw [abs_le_lem_1528, abs_le_lem_1528]; exact pow_lt_pow_right_of_lt_one₀ (schemes_curves_ne_zero_lem_188 polynomial_rings_lt_lem_158) hw h
  have fin : ∀ {P : coreArithmeticDef_1030 K t}, polynomial_rings_eq_lem_2 (P ^ 2 - η ^ 2) ≤ polynomial_rings_eq_lem_2 (w ^ 11) → polynomial_rings_eq_lem_2 (w ^ 2 * η * (w ^ 2 * (-P - η))) < polynomial_rings_eq_lem_2 (2 : coreArithmeticDef_1030 K t) := by
    intro P h
    have e : (-P - η) ^ 2 = P ^ 2 - η ^ 2 - w ^ 8 * (η * (-P - η)) := by linear_combination η * (-P - η) * h2
    have f1 : polynomial_rings_eq_lem_2 (-P - η) < 1 := (core_arithmetic_ne_zero_lem_14 (g := w ^ 0) ((congrArg polynomial_rings_eq_lem_2 e).trans_lt ((schemes_curves_lt_lem_68 (h.trans_lt (lt 0 11 (by omega)))
      ((schemes_curves_le_lem_272 _ _).trans_lt (lt 0 8 (by omega)))).trans_eq (congrArg polynomial_rings_eq_lem_2 (by ring))))).trans_le (schemes_curves_le_lem_120 _)
    have f2 : polynomial_rings_eq_lem_2 (-P - η) < polynomial_rings_eq_lem_2 (w ^ 4) := core_arithmetic_ne_zero_lem_14 ((congrArg polynomial_rings_eq_lem_2 e).trans_lt ((schemes_curves_lt_lem_68 (h.trans_lt (lt 8 11 (by omega)))
      ((mvpolyPolyDef_574.pow 8).core_arithmetic_le_lem_36 (pow_ne_zero _ polynomial_rings_lt_lem_158) ((schemes_curves_le_lem_254 _ _).trans_lt f1))).trans_eq (congrArg polynomial_rings_eq_lem_2 (by ring))))
    exact ((congrArg polynomial_rings_eq_lem_2 (by ring)).trans_le (schemes_curves_le_lem_254 η _)).trans_lt (((mvpolyPolyDef_574.pow 4).up (pow_ne_zero _ polynomial_rings_lt_lem_158) f2).trans_eq
      (congrArg polynomial_rings_eq_lem_2 (by linear_combination h2)))
  have h_le_hyp_20 : polynomial_rings_eq_lem_2 (w ^ 10) = polynomial_rings_eq_lem_2 (2 * (w ^ 2 * η)) := (core_arithmetic_eq_lem_22240.subsetEqualIndicator h_step_hyp_62738 _).symm.trans
    (congrArg polynomial_rings_eq_lem_2 (by linear_combination w ^ 2 * η * h2))
  refine ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, w ^ 2 * η, w ^ 2 * (-(p * matrix_linear_ne_zero_lem_38 ^ 7) - η), w ^ 2 * (-(q * matrix_linear_mem_lem_1776 ^ 7) - η), c1, matrix_linear_eq_lem_12938,
    by cn, by cn, by cn, e1, e2, by linear_combination w ^ 8 * matrix_linear_eq_lem_9940 + h2,
    fin polynomial_rings_exists_lem_690, fin core_arithmetic_le_lem_4402, ?_, ?_⟩
  · exact ((congrArg polynomial_rings_eq_lem_2 (by linear_combination h1 + w ^ 2 * p * C.z * e2)).trans_lt (schemes_curves_lt_lem_68
      ((schemes_curves_le_lem_272 _ r).trans_lt (lt 10 14 (by omega))) (((schemes_curves_le_lem_272 _ (T ^ 2)).trans mvpoly_poly_eq_lem_1986).trans_lt (lt 10 11 (by omega))))).trans_eq h_le_hyp_20
  · exact ((congrArg polynomial_rings_eq_lem_2 (by linear_combination h3 + w ^ 2 * q * C.x * T * e1)).trans_lt (schemes_curves_lt_lem_68
      ((schemes_curves_le_lem_272 _ s).trans_lt (lt 10 14 (by omega))) (polynomial_rings_eq_lem_3516.trans_lt (lt 10 11 (by omega))))).trans_eq h_le_hyp_20

end Arithmetic2.ArtinGaloisNs780
