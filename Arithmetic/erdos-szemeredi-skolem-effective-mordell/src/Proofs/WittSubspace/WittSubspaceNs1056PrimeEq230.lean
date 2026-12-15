module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

theorem prime_eq_lem_230 {R : Type*} [CommRing R] [CharP R p] (z : ℤ) : (z : R) ^ p = z := by
  refine Int.induction_on z ?_ ?_ ?_
  · simp [zero_pow (Fact.out : p.Prime).ne_zero]
  · intro n ih
    push_cast at ih ⊢
    rw [add_pow_char, ih, one_pow]
  · intro n ih
    push_cast at ih ⊢
    rw [sub_pow_char, ih, one_pow]

theorem artin_galois_eq_lem_4456 {R : Type*} [CommRing R] [CharP R p] (n : ℕ) : (n : R) ^ p = n := by
  have h := prime_eq_lem_230 (p := p) (R := R) (n : ℤ)
  simpa using h

theorem mvpoly_poly_deriv_eq_lem_178 {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    pderiv 0 (expand p f) = (p : MvPolynomial (Fin 2) R) * X 0 ^ (p - 1) * expand p (pderiv 0 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add, mul_add]
  | mul_X f n ih =>
    by_cases h : n = 0
    · subst h
      simp [Derivation.leibniz, Derivation.leibniz_pow, ih, nsmul_eq_mul, smul_eq_mul] <;> ring
    · simp [Derivation.leibniz, Derivation.leibniz_pow, ih, nsmul_eq_mul, smul_eq_mul, pderiv_X,
        Pi.single_apply, h] <;> ring

theorem deriv_eq_of_mvpoly_poly_lem_132 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (i : Fin 2)
    (f : MvPolynomial (Fin 2) R) : pderiv i (map φ f) = map φ (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f n ih =>
    by_cases h : n = i
    · subst h
      simp [Derivation.leibniz, ih]
    · simp [Derivation.leibniz, ih, pderiv_X, Pi.single_apply, h]

theorem mvpoly_poly_deriv_eq_zero_lem_6 (i : Fin 2) (f : MatrixLinearNs1918 p) : pderiv i (f ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

theorem witt_subspace_eq_of_mvpoly_poly_lem_258 {S : Type*} [CommRing S] [CharP S p] (f : MvPolynomial (Fin 2) ℤ) :
    map (Int.castRingHom S) (expand p f) = map (Int.castRingHom S) f ^ p := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [expand_C, map_C, eq_intCast, ← C_pow, prime_eq_lem_230]
  | add f g hf hg => simp only [map_add, hf, hg, add_pow_char]
  | mul_X f n ih => simp only [map_mul, expand_X, ih, map_pow, map_X, mul_pow]

theorem mvpoly_poly_eq_lem_528 (Ψ : MvPolynomial (Fin 2) ℤ) :
    (p : MvPolynomial (Fin 2) ℤ) * mvpolyPolySuppDef_86 p Ψ = expand p Ψ - Ψ ^ p := by
  set F := expand p Ψ - Ψ ^ p with hF
  have hdvd : ∀ m, (p : ℤ) ∣ F.coeff m := by
    intro m
    have h0 : map (Int.castRingHom (ZMod p)) F = 0 := by
      rw [hF, map_sub, map_pow, witt_subspace_eq_of_mvpoly_poly_lem_258, sub_self]
    have h1 := congrArg (fun q : MvPolynomial (Fin 2) (ZMod p) => q.coeff m) h0
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, eq_intCast] at h1
    exact (CharP.intCast_eq_zero_iff (ZMod p) p _).mp h1
  rw [mvpolyPolySuppDef_86, ← hF, Finset.mul_sum]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p, C_mul_monomial, Int.mul_ediv_cancel' (hdvd m)]

theorem deriv_eq_of_mvpoly_poly_lem_16 (Ψ : MvPolynomial (Fin 2) ℤ) :
    pderiv 0 (mvpolyPolyMvpolyDef_56 p Ψ) = X 0 ^ (p - 1) * pderiv 0 (mvpolyPolyMvpolyDef_204 p Ψ) ^ p - mvpolyPolyMvpolyDef_204 p Ψ ^ (p - 1) * pderiv 0 (mvpolyPolyMvpolyDef_204 p Ψ) := by
  have hp0 : (p : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
    rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p]
    exact fun h => (Fact.out : p.Prime).ne_zero (by exact_mod_cast (C_eq_zero.mp h))
  have IsConvexMeasureExistsPred82 : pderiv 0 (mvpolyPolySuppDef_86 p Ψ) = X 0 ^ (p - 1) * expand p (pderiv 0 Ψ) - Ψ ^ (p - 1) * pderiv 0 Ψ := by
    apply mul_left_cancel₀ hp0
    have h := congrArg (pderiv 0) (mvpoly_poly_eq_lem_528 (p := p) Ψ)
    rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p, pderiv_C_mul, map_natCast, map_sub,
      mvpoly_poly_deriv_eq_lem_178, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    rw [h]
    ring
  simp only [mvpolyPolyMvpolyDef_56, mvpolyPolyMvpolyDef_204, deriv_eq_of_mvpoly_poly_lem_132, IsConvexMeasureExistsPred82, map_sub, map_mul, map_pow, map_X, witt_subspace_eq_of_mvpoly_poly_lem_258]

theorem poly_deriv_eq_lem_120 (b : ℕ) (u v : MatrixLinearNs1918 p) :
    mvpolyPolyDerivDef_70 p b (Polynomial.C u * Polynomial.X + Polynomial.C v) =
      Polynomial.C (pderiv 0 u) * Polynomial.X +
        Polynomial.C (pderiv 0 v - C (b : CoreArithmeticNs2718 p) * X 1 ^ p * X 0 ^ (p - 1) * u) := by
  have hsum : (Polynomial.C u * Polynomial.X + Polynomial.C v).sum
      (fun j q => Polynomial.monomial j (pderiv 0 q)) =
      Polynomial.C (pderiv 0 u) * Polynomial.X + Polynomial.C (pderiv 0 v) := by
    rw [Polynomial.sum_add_index _ _ (fun j q => Polynomial.monomial j (pderiv 0 q)) (fun _ => by simp)
      (fun _ _ _ => by simp [map_add]), Polynomial.C_mul_X_eq_monomial,
      Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_C_index (by simp)]
    simp only [← Polynomial.C_mul_X_eq_monomial, Polynomial.monomial_zero_left]
  rw [mvpolyPolyDerivDef_70, hsum]
  simp [Polynomial.C_sub, Polynomial.C_mul] <;> ring

theorem weighted_homog_prop_of_mvpoly_poly_lem_62 {a b d : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ}
    (hΨ : IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) Ψ d) :
    (mvpolyPolyMvpolyDef_204 p Ψ).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) d := by
  intro m hm
  rw [mvpolyPolyMvpolyDef_204, MvPolynomial.coeff_map] at hm
  apply hΨ
  intro h0
  rw [h0, map_zero] at hm
  exact hm rfl

theorem deriv_eq_of_mvpoly_poly_lem_12 {a b δ : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ} (hΨ : IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) Ψ δ) :
    (a : MatrixLinearNs1918 p) * X 0 ^ p * pderiv 0 (mvpolyPolyMvpolyDef_204 p Ψ) ^ p + (b : MatrixLinearNs1918 p) * X 1 ^ p * pderiv 1 (mvpolyPolyMvpolyDef_204 p Ψ) ^ p =
      (δ : MatrixLinearNs1918 p) * mvpolyPolyMvpolyDef_204 p Ψ ^ p := by
  have h := (weighted_homog_prop_of_mvpoly_poly_lem_62 (p := p) hΨ).sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_two, Arithmetic2.Roth.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    nsmul_eq_mul] at h
  have h2 := congrArg (· ^ p) h
  simp only [add_pow_char, mul_pow, artin_galois_eq_lem_4456] at h2
  linear_combination h2

theorem witt_subspace_eq_lem_2312 : IsMvpolyPolyWeightedHomogExistsPred32 := by
  intro p _ a b δ Ψ
  have hc := deriv_eq_of_mvpoly_poly_lem_16 (p := p) Ψ
  have deriv_coeff_nat_deg_le_lem_6 : mvpolyPolyMvpolyDef_204 p Ψ ^ p = mvpolyPolyMvpolyDef_204 p Ψ ^ (p - 1) * mvpolyPolyMvpolyDef_204 p Ψ := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
  have hB : ∀ f : MatrixLinearNs1918 p, pderiv 0 (C (b : CoreArithmeticNs2718 p) * X 1 ^ p * f) = C (b : CoreArithmeticNs2718 p) * X 1 ^ p * pderiv 0 f := by
    intro f
    simp only [Derivation.leibniz, mvpoly_poly_deriv_eq_zero_lem_6, pderiv_C, smul_zero, add_zero, zero_add, smul_eq_mul]
    ring
  have hA : ∀ f : MatrixLinearNs1918 p, pderiv 0 (C (a : CoreArithmeticNs2718 p) * X 0 ^ p * f) = C (a : CoreArithmeticNs2718 p) * X 0 ^ p * pderiv 0 f := by
    intro f
    simp only [Derivation.leibniz, mvpoly_poly_deriv_eq_zero_lem_6, pderiv_C, smul_zero, add_zero, zero_add, smul_eq_mul]
    ring
  refine ⟨?_, fun hΨ l m => ?_⟩
  · rw [mvpolyPolyDerivDef_54, poly_deriv_eq_lem_120, mvpoly_poly_deriv_eq_zero_lem_6, hB, hc]
    simp only [map_zero, zero_mul, zero_add]
    rw [← Polynomial.C_neg]
    congr 1
    ring
  · set l' : MatrixLinearNs1918 p := C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l) with hl
    set m' : MatrixLinearNs1918 p := C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m) with hm
    have hD : polyZmodMvpolyDef p a b l m Ψ = Polynomial.C (l' * pderiv 0 (mvpolyPolyMvpolyDef_204 p Ψ) ^ p + m' * pderiv 1 (mvpolyPolyMvpolyDef_204 p Ψ) ^ p) *
        Polynomial.X + Polynomial.C (l' * (C (b : CoreArithmeticNs2718 p) * X 1 ^ p * mvpolyPolyMvpolyDef_56 p Ψ) -
          m' * (C (a : CoreArithmeticNs2718 p) * X 0 ^ p * mvpolyPolyMvpolyDef_56 p Ψ)) := by
      simp only [polyZmodMvpolyDef, mvpolyPolyDerivDef_54, mvpolyPolyDerivDef_80, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_sub]
      ring
    have hu : pderiv 0 (l' * pderiv 0 (mvpolyPolyMvpolyDef_204 p Ψ) ^ p + m' * pderiv 1 (mvpolyPolyMvpolyDef_204 p Ψ) ^ p) = 0 := by
      simp only [map_add, Derivation.leibniz, mvpoly_poly_deriv_eq_zero_lem_6, hl, hm, pderiv_C, smul_zero, add_zero]
    have core_arithmetic_eq_lem_15176 : pderiv 0 (l' * (C (b : CoreArithmeticNs2718 p) * X 1 ^ p * mvpolyPolyMvpolyDef_56 p Ψ) - m' * (C (a : CoreArithmeticNs2718 p) * X 0 ^ p * mvpolyPolyMvpolyDef_56 p Ψ)) =
        l' * (C (b : CoreArithmeticNs2718 p) * X 1 ^ p * pderiv 0 (mvpolyPolyMvpolyDef_56 p Ψ)) - m' * (C (a : CoreArithmeticNs2718 p) * X 0 ^ p * pderiv 0 (mvpolyPolyMvpolyDef_56 p Ψ)) := by
      simp only [map_sub, Derivation.leibniz, hl, hm, pderiv_C, mvpoly_poly_deriv_eq_zero_lem_6, smul_zero, add_zero, zero_add,
        smul_eq_mul]
      ring
    have hE : C (a : CoreArithmeticNs2718 p) * X 0 ^ p * pderiv 0 (mvpolyPolyMvpolyDef_204 p Ψ) ^ p + C (b : CoreArithmeticNs2718 p) * X 1 ^ p * pderiv 1 (mvpolyPolyMvpolyDef_204 p Ψ) ^ p =
        C (δ : CoreArithmeticNs2718 p) * mvpolyPolyMvpolyDef_204 p Ψ ^ p := by
      simpa only [map_natCast] using deriv_eq_of_mvpoly_poly_lem_12 (p := p) hΨ
    refine ⟨-(l' * (C (b : CoreArithmeticNs2718 p) * X 1 ^ p) * pderiv 0 (mvpolyPolyMvpolyDef_204 p Ψ)) +
      m' * (C (a : CoreArithmeticNs2718 p) * X 0 ^ p) * pderiv 0 (mvpolyPolyMvpolyDef_204 p Ψ) - m' * X 0 ^ (p - 1) * C (δ : CoreArithmeticNs2718 p) * mvpolyPolyMvpolyDef_204 p Ψ, ?_⟩
    rw [hD, poly_deriv_eq_lem_120, hu, core_arithmetic_eq_lem_15176, hc]
    simp only [map_zero, zero_mul, zero_add]
    congr 1
    linear_combination (-(m' * X 0 ^ (p - 1))) * hE - m' * X 0 ^ (p - 1) * C (δ : CoreArithmeticNs2718 p) * deriv_coeff_nat_deg_le_lem_6

end

end Arithmetic2.Roth.WittSubspaceNs1056
