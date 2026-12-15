module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

local instance (priority := 2000) h_step_hyp_17904 (R : Type*) [CommRing R] : Algebra ℤ R :=
  (Int.castRingHom R).toAlgebra

theorem polynomial_rings_eq_of_mvpoly_poly_lem_440 {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (s : Fin 2 → A)
    (g : MvPolynomial (Fin 2) ℤ) : φ (aeval s g) = aeval (fun i => φ (s i)) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, aeval_X, aeval_X]

theorem deriv_dvd_of_mvpoly_poly_lem_4 {A : Type*} [CommRing A] (a u : Fin 2 → A) (q : A)
    (g : MvPolynomial (Fin 2) ℤ) :
    q ^ 2 ∣ aeval (a + q • u) g - aeval a g -
      q * (u 0 * aeval a (pderiv 0 g) + u 1 * aeval a (pderiv 1 g)) := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp
  · rename_i f g hf hg
    convert dvd_add hf hg using 1
    simp only [map_add]
    ring
  · rename_i f i hf
    obtain ⟨r, hr⟩ := hf
    have he : u 0 * aeval a (pderiv 0 (X i : MvPolynomial (Fin 2) ℤ)) +
        u 1 * aeval a (pderiv 1 (X i : MvPolynomial (Fin 2) ℤ)) = u i := by
      fin_cases i <;> simp [pderiv_X, Pi.single_apply]
    refine ⟨r * (a i + q * u i) + (u 0 * aeval a (pderiv 0 f) + u 1 * aeval a (pderiv 1 f)) * u i, ?_⟩
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, Pi.add_apply, Pi.smul_apply]
    linear_combination (a i + q * u i) * hr - q * aeval a f * he

theorem witt_subspace_eq_of_mvpoly_poly_lem_394 {S : Type*} [CommRing S] (p : ℕ) (s : Fin 2 → S) (g : MvPolynomial (Fin 2) ℤ) :
    aeval s (expand p g) = aeval (fun i => s i ^ p) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    rw [expand_C, aeval_C, aeval_C]
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, expand_X, map_pow, aeval_X, aeval_X]

theorem witt_subspace_eq_of_mvpoly_poly_lem_396 {S : Type*} [CommRing S] (p : ℕ) [hp : Fact p.Prime] [CharP S p] (s : Fin 2 → S)
    (g : MvPolynomial (Fin 2) ℤ) : aeval s g ^ p = aeval (fun i => s i ^ p) g := by
  haveI : ExpChar S p := ExpChar.prime hp.out
  induction g using MvPolynomial.induction_on
  · rename_i c
    rw [aeval_C, aeval_C]
    change (Int.castRingHom S c) ^ p = Int.castRingHom S c
    rw [eq_intCast, ← frobenius_def, map_intCast]
  · rename_i f g hf hg
    rw [map_add, map_add, add_pow_char, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, mul_pow, hf, aeval_X, aeval_X]

theorem coeff_dvd_of_mvpoly_poly_lem_6 (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ)
    (m : Fin 2 →₀ ℕ) : (p : ℤ) ∣ (expand p Φ - Φ ^ p).coeff m := by
  have h : map (Int.castRingHom (ZMod p)) (expand p Φ - Φ ^ p) = 0 := by
    rw [map_sub, map_pow, map_expand, MvPolynomial.expand_zmod, sub_self]
  have hm : (Int.castRingHom (ZMod p)) ((expand p Φ - Φ ^ p).coeff m) = 0 := by
    rw [← MvPolynomial.coeff_map, h]
    rfl
  exact (CharP.intCast_eq_zero_iff (ZMod p) p _).1 hm

theorem witt_subspace_eq_of_mvpoly_poly_lem_296 (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) :
    C (p : ℤ) * mvpolyPolySuppDef_86 p Φ = expand p Φ - Φ ^ p := by
  conv_rhs => rw [as_sum (expand p Φ - Φ ^ p)]
  rw [mvpolyPolySuppDef_86, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [C_mul_monomial, Int.mul_ediv_cancel' (coeff_dvd_of_mvpoly_poly_lem_6 p Φ m)]

theorem witt_subspace_eq_of_mvpoly_poly_lem_224 (p : ℕ) [Fact p.Prime] (g : MvPolynomial (Fin 2) ℤ) :
    lo p (map (Int.castRingHom (CoreArithmeticNs2718 p)) g) = aeval (fun i => (X (IsNormLePred22 i 0) : CoreArithmeticNs16 (CoreArithmeticNs2718 p) wittPrimeDef_4)) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp [lo]
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, map_X, aeval_X]
    simp [lo]

theorem witt_coeff_eq_of_prime_lem_8 (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] (w : WittVector p A) :
    WittVector.ghostComponent 0 w = w.coeff 0 := by
  simp [WittVector.ghostComponent_apply, aeval_wittPolynomial]

theorem witt_coeff_eq_lem_20 (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] (w : WittVector p A) :
    WittVector.ghostComponent 1 w = w.coeff 0 ^ p + (p : A) * w.coeff 1 := by
  simp [WittVector.ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ] <;> ring

theorem coeff_eq_of_prime_lem_12 (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] (i : Fin 2) :
    (threeSiteGhzOrWittVar p wittPrimeDef_4 K i).coeff 0 = X (IsNormLePred22 i 0) ∧ (threeSiteGhzOrWittVar p wittPrimeDef_4 K i).coeff 1 = X (IsNormLePred22 i 1) := by
  constructor <;> simp [threeSiteGhzOrWittVar, IsNormLePred22, wittPrimeDef_4]

theorem witt_mvpoly_poly_prop_lem_12 (p : ℕ) [Fact p.Prime] {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) (i : Fin 2) :
    WittVector.map (map φ : CoreArithmeticNs16 K wittPrimeDef_4 →+* CoreArithmeticNs16 L wittPrimeDef_4) (threeSiteGhzOrWittVar p wittPrimeDef_4 K i) = threeSiteGhzOrWittVar p wittPrimeDef_4 L i := by
  ext j : 1
  rw [WittVector.map_coeff]
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs
  · exact map_X φ _
  · exact map_zero (map φ)

theorem deriv_coeff_eq_of_mvpoly_poly_lem_2 (p : ℕ) [hp : Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) :
    (wittMvpolyPolyDef_52 p Φ).coeff 1 = lo p (pderiv 0 (mvpolyPolyMvpolyDef_204 p Φ)) ^ p * X (IsNormLePred22 0 1) +
      lo p (pderiv 1 (mvpolyPolyMvpolyDef_204 p Φ)) ^ p * X (IsNormLePred22 1 1) + lo p (mvpolyPolyMvpolyDef_56 p Φ) := by
  have huni : (fun i => WittVector.map (map (Int.castRingHom (CoreArithmeticNs2718 p)) : CoreArithmeticNs16 ℤ wittPrimeDef_4 →+* CoreArithmeticNs16 (CoreArithmeticNs2718 p) wittPrimeDef_4)
      (threeSiteGhzOrWittVar p wittPrimeDef_4 ℤ i)) = threeSiteGhzOrWittVar p wittPrimeDef_4 (CoreArithmeticNs2718 p) := by
    funext i
    exact witt_mvpoly_poly_prop_lem_12 p _ i
  rw [show wittMvpolyPolyDef_52 p Φ = aeval (threeSiteGhzOrWittVar p wittPrimeDef_4 (CoreArithmeticNs2718 p)) Φ from rfl, ← huni, ← polynomial_rings_eq_of_mvpoly_poly_lem_440 (WittVector.map (map (Int.castRingHom (CoreArithmeticNs2718 p)) : CoreArithmeticNs16 ℤ wittPrimeDef_4 →+* CoreArithmeticNs16 (CoreArithmeticNs2718 p) wittPrimeDef_4))
    (threeSiteGhzOrWittVar p wittPrimeDef_4 ℤ) Φ, WittVector.map_coeff]
  have hg0 : (aeval (threeSiteGhzOrWittVar p wittPrimeDef_4 ℤ) Φ).coeff 0 = aeval (fun i => (X (IsNormLePred22 i 0) : CoreArithmeticNs16 ℤ wittPrimeDef_4)) Φ := by
    rw [← witt_coeff_eq_of_prime_lem_8 p, polynomial_rings_eq_of_mvpoly_poly_lem_440]
    simp only [witt_coeff_eq_of_prime_lem_8, (coeff_eq_of_prime_lem_12 p _).1]
  have hg1 : (aeval (threeSiteGhzOrWittVar p wittPrimeDef_4 ℤ) Φ).coeff 0 ^ p + (p : CoreArithmeticNs16 ℤ wittPrimeDef_4) * (aeval (threeSiteGhzOrWittVar p wittPrimeDef_4 ℤ) Φ).coeff 1 =
      aeval ((fun i => (X (IsNormLePred22 i 0) : CoreArithmeticNs16 ℤ wittPrimeDef_4) ^ p) + (p : CoreArithmeticNs16 ℤ wittPrimeDef_4) • fun i => X (IsNormLePred22 i 1)) Φ := by
    rw [← witt_coeff_eq_lem_20 p, polynomial_rings_eq_of_mvpoly_poly_lem_440]
    refine congrArg (fun F => aeval F Φ) ?_
    funext i
    simp only [witt_coeff_eq_lem_20, (coeff_eq_of_prime_lem_12 p _).1, (coeff_eq_of_prime_lem_12 p _).2, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [hg0] at hg1
  obtain ⟨r, hr⟩ := deriv_dvd_of_mvpoly_poly_lem_4 (fun i => (X (IsNormLePred22 i 0) : CoreArithmeticNs16 ℤ wittPrimeDef_4) ^ p) (fun i => X (IsNormLePred22 i 1))
    (p : CoreArithmeticNs16 ℤ wittPrimeDef_4) Φ
  have matrix_linear_eq_lem_5150 := witt_subspace_eq_of_mvpoly_poly_lem_394 p (fun i => (X (IsNormLePred22 i 0) : CoreArithmeticNs16 ℤ wittPrimeDef_4)) Φ
  have hc := congrArg (aeval (fun i => (X (IsNormLePred22 i 0) : CoreArithmeticNs16 ℤ wittPrimeDef_4))) (witt_subspace_eq_of_mvpoly_poly_lem_296 p Φ)
  rw [map_mul, aeval_C, map_sub, map_pow] at hc
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast] at hc
  have hq : (p : CoreArithmeticNs16 ℤ wittPrimeDef_4) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have key : (aeval (threeSiteGhzOrWittVar p wittPrimeDef_4 ℤ) Φ).coeff 1 = aeval (fun i => (X (IsNormLePred22 i 0) : CoreArithmeticNs16 ℤ wittPrimeDef_4)) (mvpolyPolySuppDef_86 p Φ) +
      (X (IsNormLePred22 0 1) * aeval (fun i => (X (IsNormLePred22 i 0) : CoreArithmeticNs16 ℤ wittPrimeDef_4) ^ p) (pderiv 0 Φ) +
        X (IsNormLePred22 1 1) * aeval (fun i => (X (IsNormLePred22 i 0) : CoreArithmeticNs16 ℤ wittPrimeDef_4) ^ p) (pderiv 1 Φ)) + (p : CoreArithmeticNs16 ℤ wittPrimeDef_4) * r := by
    refine mul_left_cancel₀ hq ?_
    linear_combination hg1 + hr - matrix_linear_eq_lem_5150 - hc
  rw [key]
  simp only [map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero, polynomial_rings_eq_of_mvpoly_poly_lem_440,
    map_X, map_pow]
  rw [mvpolyPolyMvpolyDef_56, witt_subspace_eq_of_mvpoly_poly_lem_224, mvpolyPolyMvpolyDef_204, pderiv_map, pderiv_map, witt_subspace_eq_of_mvpoly_poly_lem_224, witt_subspace_eq_of_mvpoly_poly_lem_224, witt_subspace_eq_of_mvpoly_poly_lem_396 p,
    witt_subspace_eq_of_mvpoly_poly_lem_396 p]
  ring

theorem witt_subspace_eq_lem_670 (h_step_hyp_43056 : IsMvpolyPolyPrimeEqPred12) : IsMvpolyPolyDerivEqPred := by
  intro p _ Φ
  exact deriv_coeff_eq_of_mvpoly_poly_lem_2 p Φ

end Arithmetic2.Roth.WittSubspaceNs1056
