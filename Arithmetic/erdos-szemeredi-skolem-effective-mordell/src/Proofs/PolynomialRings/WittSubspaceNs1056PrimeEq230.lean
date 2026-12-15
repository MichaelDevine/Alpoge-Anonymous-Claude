module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private theorem prime_eq_lem_230 {R : Type*} [CommRing R] [CharP R p] (z : ℤ) : (z : R) ^ p = z := by
  refine Int.induction_on z ?_ ?_ ?_
  · simp [zero_pow (Fact.out : p.Prime).ne_zero]
  · intro n ih
    push_cast at ih ⊢
    rw [add_pow_char, ih, one_pow]
  · intro n ih
    push_cast at ih ⊢
    rw [sub_pow_char, ih, one_pow]

private theorem artin_galois_eq_lem_4456 {R : Type*} [CommRing R] [CharP R p] (n : ℕ) : (n : R) ^ p = n := by
  have h := prime_eq_lem_230 (p := p) (R := R) (n : ℤ)
  simpa using h

private theorem weighted_homog_prop_of_mvpoly_poly_lem_38 {w : Fin 2 → ℕ} {δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous w Φ δ) : IsWeightedHomogeneous w (mvpolyPolyMvpolyDef_204 p Φ) δ := by
  intro n hn
  apply hΦ
  intro h0
  apply hn
  simp [mvpolyPolyMvpolyDef_204, coeff_map, h0]

private theorem weighted_homog_deriv_prop_lem {w : Fin 2 → ℕ} {φ : MatrixLinearNs1918 p} {δ : ℕ}
    (h : φ.IsWeightedHomogeneous w δ) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (δ - w i) := by
  intro n hn
  rw [coeff_pderiv] at hn
  have h2 := h (left_ne_zero_of_mul hn)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem weighted_homog_prop_lem_36 {w : Fin 2 → ℕ} {φ : MatrixLinearNs1918 p} {δ : ℕ} (c : CoreArithmeticNs2718 p)
    (h : φ.IsWeightedHomogeneous w δ) : (C c * φ).IsWeightedHomogeneous w δ := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact h (right_ne_zero_of_mul hn)

private theorem weighted_homog_prop_of_mvpoly_poly_lem_20 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {l m : ZMod p}
    (hΦ : IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) Φ δ) (hab : a = b ∨ l * m = 0) :
    ∃ w : ℕ, (CoreArithmeticNs2920 p l m Φ).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) w := by
  have h0 := weighted_homog_deriv_prop_lem (weighted_homog_prop_of_mvpoly_poly_lem_38 (p := p) hΦ) 0
  have h1 := weighted_homog_deriv_prop_lem (weighted_homog_prop_of_mvpoly_poly_lem_38 (p := p) hΦ) 1
  have e0 : Arithmetic2.Roth.wt a b 0 = a := rfl
  have e1 : Arithmetic2.Roth.wt a b 1 = b := rfl
  rw [e0] at h0
  rw [e1] at h1
  rcases hab with rfl | hlm
  · exact ⟨_, (weighted_homog_prop_lem_36 _ h0).add (weighted_homog_prop_lem_36 _ h1)⟩
  · rcases mul_eq_zero.1 hlm with rfl | rfl
    · refine ⟨δ - b, ?_⟩
      have : CoreArithmeticNs2920 p 0 m Φ = C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m) * pderiv 1 (mvpolyPolyMvpolyDef_204 p Φ) := by simp [CoreArithmeticNs2920]
      rw [this]
      exact weighted_homog_prop_lem_36 _ h1
    · refine ⟨δ - a, ?_⟩
      have : CoreArithmeticNs2920 p l 0 Φ = C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l) * pderiv 0 (mvpolyPolyMvpolyDef_204 p Φ) := by simp [CoreArithmeticNs2920]
      rw [this]
      exact weighted_homog_prop_lem_36 _ h0

private theorem deriv_zmod_eq_of_mvpoly_poly_lem_2 (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) :
    CoreArithmeticNs2920 p l m Φ ^ p = C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l) * pderiv 0 (mvpolyPolyMvpolyDef_204 p Φ) ^ p +
      C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m) * pderiv 1 (mvpolyPolyMvpolyDef_204 p Φ) ^ p := by
  haveI : CharP (CoreArithmeticNs2718 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (CoreArithmeticNs2718 p)).injective p
  haveI : CharP (MatrixLinearNs1918 p) p := charP_of_injective_algebraMap (algebraMap (CoreArithmeticNs2718 p) (MatrixLinearNs1918 p)).injective p
  rw [CoreArithmeticNs2920, add_pow_char, mul_pow, mul_pow, ← C_pow, ← C_pow, ← map_pow (algebraMap (ZMod p) (CoreArithmeticNs2718 p)),
    ← map_pow (algebraMap (ZMod p) (CoreArithmeticNs2718 p)), ZMod.pow_card, ZMod.pow_card]

private theorem mvpoly_poly_deriv_eq_lem_132 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) Φ δ) :
    (a : MatrixLinearNs1918 p) * X 0 ^ p * pderiv 0 (mvpolyPolyMvpolyDef_204 p Φ) ^ p + (b : MatrixLinearNs1918 p) * X 1 ^ p * pderiv 1 (mvpolyPolyMvpolyDef_204 p Φ) ^ p =
      (δ : MatrixLinearNs1918 p) * mvpolyPolyMvpolyDef_204 p Φ ^ p := by
  haveI : CharP (CoreArithmeticNs2718 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (CoreArithmeticNs2718 p)).injective p
  haveI : CharP (MatrixLinearNs1918 p) p := charP_of_injective_algebraMap (algebraMap (CoreArithmeticNs2718 p) (MatrixLinearNs1918 p)).injective p
  have h := (weighted_homog_prop_of_mvpoly_poly_lem_38 (p := p) hΦ).sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_two, Arithmetic2.Roth.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    nsmul_eq_mul] at h
  have h2 := congrArg (· ^ p) h
  simp only [add_pow_char, mul_pow, artin_galois_eq_lem_4456] at h2
  linear_combination h2

private theorem poly_zmod_eq_of_mvpoly_lem (a b : ℕ) (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) :
    polyZmodMvpolyDef p a b l m Φ = Polynomial.C (CoreArithmeticNs2920 p l m Φ ^ p) * Polynomial.X +
      Polynomial.C (C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l) * (C (b : CoreArithmeticNs2718 p) * X 1 ^ p * mvpolyPolyMvpolyDef_56 p Φ) -
        C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m) * (C (a : CoreArithmeticNs2718 p) * X 0 ^ p * mvpolyPolyMvpolyDef_56 p Φ)) := by
  rw [deriv_zmod_eq_of_mvpoly_poly_lem_2, polyZmodMvpolyDef, mvpolyPolyDerivDef_54, mvpolyPolyDerivDef_80]
  simp only [map_add, map_mul, map_sub, map_neg, map_pow]
  ring

private theorem poly_zmod_eq_of_mvpoly_lem_2 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) Φ δ) (l m l' m' : ZMod p) :
    Polynomial.C (CoreArithmeticNs2920 p l m Φ ^ p) * polyZmodMvpolyDef p a b l' m' Φ = Polynomial.C (CoreArithmeticNs2920 p l' m' Φ ^ p) * polyZmodMvpolyDef p a b l m Φ +
      Polynomial.C (mvpolyPolyMvpolyDef_204 p Φ ^ p * (mvpolyPolyMvpolyDef_56 p Φ * (C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l') * C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m) -
        C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l) * C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m')) * (δ : MatrixLinearNs1918 p))) := by
  have E := mvpoly_poly_deriv_eq_lem_132 (p := p) hΦ
  have hR : CoreArithmeticNs2920 p l m Φ ^ p * (C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l') * (C (b : CoreArithmeticNs2718 p) * X 1 ^ p * mvpolyPolyMvpolyDef_56 p Φ) -
        C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m') * (C (a : CoreArithmeticNs2718 p) * X 0 ^ p * mvpolyPolyMvpolyDef_56 p Φ)) =
      CoreArithmeticNs2920 p l' m' Φ ^ p * (C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l) * (C (b : CoreArithmeticNs2718 p) * X 1 ^ p * mvpolyPolyMvpolyDef_56 p Φ) -
        C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m) * (C (a : CoreArithmeticNs2718 p) * X 0 ^ p * mvpolyPolyMvpolyDef_56 p Φ)) +
      mvpolyPolyMvpolyDef_204 p Φ ^ p * (mvpolyPolyMvpolyDef_56 p Φ * (C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l') * C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m) -
        C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l) * C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m')) * (δ : MatrixLinearNs1918 p)) := by
    rw [deriv_zmod_eq_of_mvpoly_poly_lem_2, deriv_zmod_eq_of_mvpoly_poly_lem_2]
    simp only [map_natCast]
    linear_combination (mvpolyPolyMvpolyDef_56 p Φ * (C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l') * C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m) -
        C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l) * C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m'))) * E
  rw [poly_zmod_eq_of_mvpoly_lem a b l m, poly_zmod_eq_of_mvpoly_lem a b l' m']
  have hC := congrArg (Polynomial.C : MatrixLinearNs1918 p → ArtinGaloisNs444 p) hR
  simp only [map_mul, map_add, map_sub] at hC ⊢
  linear_combination hC

private theorem polynomial_rings_prop_of_poly_weighted_homog_lem {a b r w' : ℕ} {h u u' t : MatrixLinearNs1918 p} {om matrix_linear_mem_lem_1432 Q : ArtinGaloisNs444 p}
    (hu' : u'.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) w') (hrel : IsRelPrime u' h)
    (heq : Polynomial.C u * matrix_linear_mem_lem_1432 = Polynomial.C u' * om + Polynomial.C (h ^ p * t))
    (hQ : IsPolyWeightedHomogPrimeExistsPred p a b h om r Q) : IsPolyWeightedHomogPrimeExistsPred p a b h matrix_linear_mem_lem_1432 r Q := by
  haveI : DecompositionMonoid (MatrixLinearNs1918 p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (MatrixLinearNs1918 p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (MatrixLinearNs1918 p); exact inferInstance)
  obtain ⟨s, w, n, c, hs, h_coeff_eq_hyp_48, hdvd, h_le_hyp_532⟩ := hQ
  obtain ⟨y, hy⟩ : ∃ y : MatrixLinearNs1918 p, y = -(h ^ p * t) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℕ → MatrixLinearNs1918 p, ∀ j i, d j i = u ^ i * y ^ (j - i) * (j.choose i : MatrixLinearNs1918 p) :=
    ⟨_, fun _ _ => rfl⟩
  have matrix_linear_eq_lem_5150 : ∀ j ∈ Finset.range (n + 1), (Polynomial.C u' * om) ^ j =
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (d j i) * matrix_linear_mem_lem_1432 ^ i := by
    intro j hj
    have hjn : j < n + 1 := Finset.mem_range.1 hj
    have e1 : Polynomial.C u' * om = Polynomial.C u * matrix_linear_mem_lem_1432 + Polynomial.C y := by
      rw [heq, hy, map_neg]
      ring
    rw [e1]
    calc (Polynomial.C u * matrix_linear_mem_lem_1432 + Polynomial.C y) ^ j
        = ∑ i ∈ Finset.range (j + 1), (Polynomial.C u * matrix_linear_mem_lem_1432) ^ i * Polynomial.C y ^ (j - i) *
            (j.choose i : ArtinGaloisNs444 p) := add_pow _ _ _
      _ = ∑ i ∈ Finset.range (n + 1), (Polynomial.C u * matrix_linear_mem_lem_1432) ^ i * Polynomial.C y ^ (j - i) *
            (j.choose i : ArtinGaloisNs444 p) := by
          apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
          intro i _ hi
          rw [Finset.mem_range, not_lt] at hi
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      _ = ∑ i ∈ Finset.range (n + 1), Polynomial.C (d j i) * matrix_linear_mem_lem_1432 ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hd, map_mul, map_pow, map_natCast]
          ring
  refine ⟨u' ^ n * s, n • w' + w, n, fun i => ∑ j ∈ Finset.range (n + 1), c j * u' ^ (n - j) * d j i,
    (hu'.pow n).mul hs, hrel.pow_left.mul_left h_coeff_eq_hyp_48, ?_, ?_⟩
  · intro i
    apply Finset.dvd_sum
    intro j _
    by_cases hij : i ≤ j
    · have hpy : y ^ (j - i) = h ^ (p * (j - i)) * (-t) ^ (j - i) := by
        rw [hy, ← mul_neg, mul_pow, pow_mul]
      have hle : r - p * i ≤ (r - p * j) + p * (j - i) := by
        have e : p * (j - i) + p * i = p * j := by rw [← mul_add, Nat.sub_add_cancel hij]
        omega
      refine (pow_dvd_pow h hle).trans ?_
      rw [pow_add]
      have e2 : c j * u' ^ (n - j) * d j i =
          c j * h ^ (p * (j - i)) * (u' ^ (n - j) * u ^ i * (-t) ^ (j - i) * (j.choose i : MatrixLinearNs1918 p)) := by
        rw [hd, hpy]
        ring
      rw [e2]
      exact (mul_dvd_mul (hdvd j) (dvd_refl _)).mul_right _
    · have matrix_linear_eq_lem_9940 : (j.choose i : MatrixLinearNs1918 p) = 0 := by
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      rw [hd, matrix_linear_eq_lem_9940, mul_zero, mul_zero]
      exact dvd_zero _
  · calc Polynomial.C (u' ^ n * s) * Q = Polynomial.C (u' ^ n) * (Polynomial.C s * Q) := by
          rw [map_mul]
          ring
      _ = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j * u' ^ (n - j)) * (Polynomial.C u' * om) ^ j := by
          rw [h_le_hyp_532, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have matrix_linear_eq_lem_662 : u' ^ n = u' ^ (n - j) * u' ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
          rw [matrix_linear_eq_lem_662]
          simp only [map_mul, map_pow, mul_pow]
          ring
      _ = ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
            Polynomial.C (c j * u' ^ (n - j) * d j i) * matrix_linear_mem_lem_1432 ^ i := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [matrix_linear_eq_lem_5150 j hj, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul Polynomial.C (c j * u' ^ (n - j)) (d j i)]
          ring
      _ = ∑ i ∈ Finset.range (n + 1),
            Polynomial.C (∑ j ∈ Finset.range (n + 1), c j * u' ^ (n - j) * d j i) * matrix_linear_mem_lem_1432 ^ i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum, Finset.sum_mul]

theorem polynomial_rings_eq_lem_434 : IsMvpolyPolyPrimeEqZeroPred2 := by
  intro p _ a b δ r Φ l m l' m' Q hD _ _ _ _ h_sum_hyp_324 hab' hQ
  obtain ⟨w', hw'⟩ := weighted_homog_prop_of_mvpoly_poly_lem_20 (p := p) hD.iso hab'
  exact polynomial_rings_prop_of_poly_weighted_homog_lem (hw'.pow p) h_sum_hyp_324.pow_left (poly_zmod_eq_of_mvpoly_lem_2 hD.iso l m l' m') hQ

end Arithmetic2.Roth.WittSubspaceNs1056
