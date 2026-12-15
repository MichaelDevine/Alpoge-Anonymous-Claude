import Proofs.ArtinGalois.SmoothHypersurfacesDefsPolynomialRingsNs10
import Proofs.CoreArithmetic.MatrixLinearNs352DerivEq828
set_option autoImplicit false

namespace SmoothHypersurfaces.MatrixLinearNs352
open NumberField Module
variable {L : Type} [Field L] {A B : ℝ} {x y : L}
theorem mono (h : PolynomialRingsNs10 A x) (l : A ≤ B) : PolynomialRingsNs10 B x := ⟨h.1.imp fun _ q => ⟨q.1, q.2.1.trans l, q.2.2⟩, fun ι => (h.2 ι).trans l⟩
theorem polynomial_rings_le_lem_1492 (h : PolynomialRingsNs10 A x) : 1 ≤ A := h.1.elim fun _ q => (Nat.one_le_cast.2 q.1).trans q.2.1
theorem polynomial_rings_eq_of_mvpoly_poly_lem_4 (b : ℕ) : IsIntegral ℤ (b : L) := by simpa using isIntegral_algebraMap (R := ℤ) (A := L) (x := (b : ℤ))
theorem mul (h : PolynomialRingsNs10 A x) (k : PolynomialRingsNs10 B y) : PolynomialRingsNs10 (A * B) (x * y) := by
  have a := zero_le_one.trans (polynomial_rings_le_lem_1492 h)
  obtain ⟨⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_card_le_lem_30, bi⟩, h⟩ := h
  obtain ⟨⟨c, c0, artinGaloisDef_92, ci⟩, k⟩ := k
  refine ⟨⟨b * c, Nat.mul_pos matrix_linear_eq_lem_4104 c0, ?_, ?_⟩, fun ι => ?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul mvpoly_poly_card_le_lem_30 artinGaloisDef_92 c.cast_nonneg a
  · rw [Nat.cast_mul, mul_mul_mul_comm]
    exact bi.mul ci
  · rw [map_mul, norm_mul]
    exact mul_le_mul (h ι) (k ι) (norm_nonneg _) a
theorem add (h : PolynomialRingsNs10 A x) (k : PolynomialRingsNs10 B y) : PolynomialRingsNs10 (A * B * 2) (x + y) := by
  have a := polynomial_rings_le_lem_1492 h
  have a' := polynomial_rings_le_lem_1492 k
  obtain ⟨⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_card_le_lem_30, bi⟩, h⟩ := h
  obtain ⟨⟨c, c0, artinGaloisDef_92, ci⟩, k⟩ := k
  refine ⟨⟨b * c, Nat.mul_pos matrix_linear_eq_lem_4104 c0, ?_, ?_⟩, fun ι => ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul mvpoly_poly_card_le_lem_30 artinGaloisDef_92 c.cast_nonneg (zero_le_one.trans a)).trans (by nlinarith)
  · rw [Nat.cast_mul, show (b : L) * c * (x + y) = c * (b * x) + b * (c * y) by ring]
    exact ((polynomial_rings_eq_of_mvpoly_poly_lem_4 c).mul bi).add ((polynomial_rings_eq_of_mvpoly_poly_lem_4 b).mul ci)
  · rw [map_add]
    exact (norm_add_le _ _).trans ((add_le_add (h ι) (k ι)).trans (by nlinarith))
theorem core_arithmetic_eq_lem_90 [NumberField L] {r : ℕ} (hr : finrank ℚ L ≤ r) (h : PolynomialRingsNs10 A x) (x0 : x ≠ 0) : PolynomialRingsNs10 (A ^ (2 * r + 1)) x⁻¹ := by
  have a := polynomial_rings_le_lem_1492 h
  obtain ⟨⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_card_le_lem_30, bi⟩, h⟩ := h
  have n0 : (b : L) ≠ 0 := Nat.cast_ne_zero.2 matrix_linear_eq_lem_4104.ne'
  have artin_galois_le_lem_2234 : PolynomialRingsNs10 A (b : L) := ⟨⟨1, one_pos, by simpa using a, (polynomial_rings_eq_of_mvpoly_poly_lem_4 1).mul (polynomial_rings_eq_of_mvpoly_poly_lem_4 b)⟩, fun ι => by simpa using mvpoly_poly_card_le_lem_30⟩
  have q : PolynomialRingsNs10 ((A ^ 2) ^ r) ((b : L) * x)⁻¹ := deriv_eq_lem_828 hr bi (mul_ne_zero n0 x0) (one_le_pow₀ a) fun ι => by
    rw [map_mul, norm_mul, sq]
    exact mul_le_mul (artin_galois_le_lem_2234.2 ι) (h ι) (norm_nonneg _) (zero_le_one.trans a)
  have e := mul q artin_galois_le_lem_2234
  rwa [← pow_mul, ← pow_succ, mul_inv_rev, inv_mul_cancel_right₀ n0] at e
theorem matrix_linear_exists_of_poly_lem [NumberField L] {r m : ℕ} (hr : finrank ℚ L ≤ r) (A2 : 2 ≤ A) {f : Polynomial L} (linear_recurrence_eq_lem_96 : f ≠ 0) (dg : f.natDegree ≤ m) (h : ∀ i ≤ m, PolynomialRingsNs10 A (f.coeff i))
    (e : f.IsRoot y) : PolynomialRingsNs10 (A ^ (m + 1 + (2 * r + 1) + 1)) y := by
  have a : 1 ≤ A := one_le_two.trans A2
  have convexMeasureDef_642 : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 linear_recurrence_eq_lem_96
  obtain ⟨⟨c, c0, coreArithmeticDef_2748, ci⟩, k⟩ : PolynomialRingsNs10 _ f.leadingCoeff⁻¹ := core_arithmetic_eq_lem_90 hr (h _ dg) convexMeasureDef_642
  choose! b hb using fun i hi => (h i hi).1
  have p1 : 1 ≤ A ^ (2 * r + 1) := one_le_pow₀ a
  refine ⟨⟨(∏ i ∈ Finset.range (m + 1), b i) * c, Nat.mul_pos (Finset.prod_pos fun i hi => (hb i (Finset.mem_range_succ_iff.1 hi)).1) c0, ?_, ?_⟩, fun ι => ?_⟩
  · refine le_trans ?_ (pow_le_pow_right₀ a (Nat.le_succ _))
    rw [Nat.cast_mul, pow_add, Nat.cast_prod]
    refine mul_le_mul ((Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i hi => (hb i (Finset.mem_range_succ_iff.1 hi)).2.1).trans_eq ?_) coreArithmeticDef_2748 c.cast_nonneg (by positivity)
    rw [Finset.prod_const, Finset.card_range]
  · have q := lead (f := Polynomial.C ((∏ i ∈ Finset.range (m + 1), b i : ℕ) : L) * f) (y := y) (fun i => by
      rw [Polynomial.coeff_C_mul]
      rcases le_or_gt i m with hi | hi
      · rw [← Finset.prod_erase_mul _ _ (Finset.mem_range_succ_iff.2 hi), Nat.cast_mul, mul_assoc]
        exact (polynomial_rings_eq_of_mvpoly_poly_lem_4 _).mul (hb i hi).2.2
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (dg.trans_lt hi), mul_zero]
        exact isIntegral_zero) (by rw [Polynomial.IsRoot, Polynomial.eval_mul, e.eq_zero, mul_zero])
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at q
    have w := q.mul ci
    rwa [mul_right_comm, mul_mul_mul_comm, mul_inv_cancel₀ convexMeasureDef_642, mul_one, ← Nat.cast_mul] at w
  · have q := matrix_linear_le_lem_666 (f := f.map ι) (y := ι y) (A := A) (B := A ^ (2 * r + 1)) (Polynomial.map_ne_zero linear_recurrence_eq_lem_96) e.map (zero_le_one.trans a)
      (fun i hi => by
        rw [Polynomial.coeff_map]
        exact (h i (hi.le.trans (Polynomial.natDegree_map_le.trans dg))).2 ι) (by rw [Polynomial.leadingCoeff_map, ← map_inv₀]; exact k ι)
    refine q.trans (le_trans ?_ (pow_le_pow_right₀ a (show 2 * r + 1 + 2 ≤ _ by omega)))
    rw [pow_add A _ 2]
    generalize A ^ (2 * r + 1) = u at p1
    nlinarith [mul_le_mul_of_nonneg_left A2 (mul_nonneg (zero_le_one.trans p1) (zero_le_one.trans a)), one_le_mul_of_one_le_of_one_le p1 a]
theorem witt_subspace_eq_of_mvpoly_poly_lem {p : ℕ} (P : MvPolynomial (Fin p) ℚ) : ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (a : Fin p → L) (G : ℝ), 2 ≤ G → (∀ i, PolynomialRingsNs10 G (a i)) →
    PolynomialRingsNs10 (G ^ c) (MvPolynomial.aeval a P) := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    obtain ⟨c, hc⟩ := exists_nat_ge (q.den + ‖(q : ℂ)‖)
    refine ⟨c, fun L _ _ a G G2 _ => mono (A := q.den + ‖(q : ℂ)‖) ?_ (hc.trans (le_trans ?_ (pow_le_pow_left₀ zero_le_two G2 c)))⟩
    · rw [MvPolynomial.aeval_C, eq_ratCast]
      refine ⟨⟨q.den, q.den_pos, le_add_of_nonneg_right (norm_nonneg _), ?_⟩, fun ι => by rw [map_ratCast]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)⟩
      have e : (q.den : L) * q = algebraMap ℤ L q.num := by rw [eq_intCast]; exact_mod_cast Rat.den_mul_eq_num q
      rw [e]
      exact isIntegral_algebraMap
    · exact_mod_cast c.lt_two_pow_self.le
  | add P Q hP hQ =>
    obtain ⟨c, hc⟩ := hP
    obtain ⟨d, hd⟩ := hQ
    refine ⟨c + d + 1, fun L _ _ a G G2 h => ?_⟩
    rw [map_add, pow_succ, pow_add]
    exact mono (add (hc L a G G2 h) (hd L a G G2 h)) (mul_le_mul_of_nonneg_left G2 (by positivity))
  | mul_X P i hP =>
    obtain ⟨c, hc⟩ := hP
    refine ⟨c + 1, fun L _ _ a G G2 h => ?_⟩
    rw [map_mul, MvPolynomial.aeval_X, pow_succ]
    exact mul (hc L a G G2 h) (h i)
end SmoothHypersurfaces.MatrixLinearNs352
open SmoothHypersurfaces.MatrixLinearNs352 in
theorem SmoothHypersurfaces.coeff_nat_deg_exists_lem_4 : SmoothHypersurfaces.IsMvpolyPolyFinrankExistsPred40 := by
  intro p r Q
  choose c hc using fun i => witt_subspace_eq_of_mvpoly_poly_lem (Q.coeff i)
  obtain ⟨s, s1, hs⟩ : ∃ s, s ≠ 0 ∧ ∀ i ≤ Q.natDegree, c i ≤ s := ⟨∑ i ∈ Finset.range (Q.natDegree + 1), c i + 1, Nat.succ_ne_zero _, fun i hi =>
    (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 hi)).trans (Nat.le_succ _)⟩
  refine ⟨2 ^ (s * (Q.natDegree + 1 + (2 * r + 1) + 1)), fun L _ _ a y H hr H1 ha convexMeasureDef_642 e => ?_⟩
  have G2 : 2 ≤ 2 * H := by linarith
  have CoreArithmeticNs3954 : 1 ≤ 2 * H := by linarith
  refine mono (matrix_linear_exists_of_poly_lem (A := (2 * H) ^ s) (m := Q.natDegree) (f := Q.map (MvPolynomial.aeval a : MvPolynomial (Fin p) ℚ →ₐ[ℚ] L).toRingHom) hr
    (G2.trans (le_self_pow₀ CoreArithmeticNs3954 s1)) (fun z => convexMeasureDef_642 ?_) Polynomial.natDegree_map_le (fun i hi => ?_) ((Polynomial.eval_map _ _).trans e)) ?_
  · have q := congrArg (fun g => Polynomial.coeff g Q.natDegree) z
    beta_reduce at q
    rwa [Polynomial.coeff_map] at q
  · rw [Polynomial.coeff_map]
    exact mono (hc i L a _ G2 fun j => mono (ha j) (by linarith)) (pow_le_pow_right₀ CoreArithmeticNs3954 (hs i hi))
  · rw [← pow_mul, mul_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H1 Nat.lt_two_pow_self.le) (by positivity)
