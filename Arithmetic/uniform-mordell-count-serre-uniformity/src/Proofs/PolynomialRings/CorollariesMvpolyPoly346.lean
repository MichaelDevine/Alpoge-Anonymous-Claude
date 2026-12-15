module
public import Proofs.PolynomialRings.PolynomialRingsNs110MvpolyPolyDeriv
public import Proofs.CoreArithmetic.CorollariesDeriv114

@[expose] public section

namespace Corollaries

open PowerSeries Corollaries.PolynomialRingsNs110

variable {K : Type} [Field K]

private noncomputable def mvpolyPolyDef_346 (j₀ : K) (ψ : K⟦X⟧) : MvPolynomial (Fin 2) K →ₐ[K] K⟦X⟧ :=
  MvPolynomial.aeval ![C j₀ + X, C j₀ + ψ]

private theorem mvpoly_poly_eq_lem_2410 (j₀ : K) (ψ : K⟦X⟧) :
    mvpolyPolyDef_346 j₀ ψ (MvPolynomial.X 0) = C j₀ + X := by
  simp [mvpolyPolyDef_346]

private theorem mvpoly_poly_eq_lem_1226 (j₀ : K) (ψ : K⟦X⟧) :
    mvpolyPolyDef_346 j₀ ψ (MvPolynomial.X 1) = C j₀ + ψ := by
  simp [mvpolyPolyDef_346]

private theorem mvpoly_poly_deriv_eq_lem_282 (j₀ : K) (ψ : K⟦X⟧) (P : MvPolynomial (Fin 2) K) :
    derivative (mvpolyPolyDef_346 j₀ ψ P) = mvpolyPolyDef_346 j₀ ψ (MvPolynomial.pderiv 0 P) +
      mvpolyPolyDef_346 j₀ ψ (MvPolynomial.pderiv 1 P) * derivative ψ := by
  induction P using MvPolynomial.induction_on with
  | C a => ?_
  | add p q hp hq => ?_
  | mul_X p i hp => ?_
  · simp
  · simp only [map_add, hp, hq]; ring
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp [Derivation.leibniz, MvPolynomial.pderiv_X, mvpoly_poly_eq_lem_2410, hp]; ring
    · simp [Derivation.leibniz, MvPolynomial.pderiv_X, mvpoly_poly_eq_lem_1226, hp]; ring

private theorem polynomial_rings_dvd_of_mvpoly_poly_lem_24 (j₀ : K) {ψ χ : K⟦X⟧} {N : ℕ} (h : (X : K⟦X⟧) ^ N ∣ ψ - χ)
    (P : MvPolynomial (Fin 2) K) : (X : K⟦X⟧) ^ N ∣ mvpolyPolyDef_346 j₀ ψ P - mvpolyPolyDef_346 j₀ χ P := by
  induction P using MvPolynomial.induction_on with
  | C a => ?_
  | add p q hp hq => ?_
  | mul_X p i hp => ?_
  · simp
  · rw [map_add, map_add, add_sub_add_comm]; exact dvd_add hp hq
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp only [map_mul, mvpoly_poly_eq_lem_2410]
      rw [← sub_mul]; exact dvd_mul_of_dvd_left hp _
    · simp only [map_mul, mvpoly_poly_eq_lem_1226]
      have : mvpolyPolyDef_346 j₀ ψ p * (C j₀ + ψ) - mvpolyPolyDef_346 j₀ χ p * (C j₀ + χ) =
          (mvpolyPolyDef_346 j₀ ψ p - mvpolyPolyDef_346 j₀ χ p) * (C j₀ + ψ) + mvpolyPolyDef_346 j₀ χ p * (ψ - χ) := by ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right h _)

private theorem mvpoly_poly_deriv_dvd_lem_4 (j₀ : K) (ψ t : K⟦X⟧) (P : MvPolynomial (Fin 2) K) :
    t ^ 2 ∣ mvpolyPolyDef_346 j₀ (ψ + t) P - mvpolyPolyDef_346 j₀ ψ P - mvpolyPolyDef_346 j₀ ψ (MvPolynomial.pderiv 1 P) * t := by
  induction P using MvPolynomial.induction_on with
  | C a => ?_
  | add p q hp hq => ?_
  | mul_X p i hp => ?_
  · simp
  · have : mvpolyPolyDef_346 j₀ (ψ + t) (p + q) - mvpolyPolyDef_346 j₀ ψ (p + q) -
        mvpolyPolyDef_346 j₀ ψ (MvPolynomial.pderiv 1 (p + q)) * t =
        (mvpolyPolyDef_346 j₀ (ψ + t) p - mvpolyPolyDef_346 j₀ ψ p - mvpolyPolyDef_346 j₀ ψ (MvPolynomial.pderiv 1 p) * t) +
        (mvpolyPolyDef_346 j₀ (ψ + t) q - mvpolyPolyDef_346 j₀ ψ q - mvpolyPolyDef_346 j₀ ψ (MvPolynomial.pderiv 1 q) * t) := by
      simp only [map_add]; ring
    rw [this]; exact dvd_add hp hq
  · obtain ⟨r, hr⟩ := hp
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · refine ⟨r * (C j₀ + X), ?_⟩
      simp only [map_mul, map_add, Derivation.leibniz, MvPolynomial.pderiv_X, mvpoly_poly_eq_lem_2410,
        smul_eq_mul]
      simp only [Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
        Pi.single_eq_of_ne, map_zero, mul_zero, zero_add]
      linear_combination (C j₀ + X) * hr
    · refine ⟨mvpolyPolyDef_346 j₀ ψ (MvPolynomial.pderiv 1 p) + r * (C j₀ + ψ + t), ?_⟩
      simp only [map_mul, map_add, Derivation.leibniz, MvPolynomial.pderiv_X, mvpoly_poly_eq_lem_1226,
        smul_eq_mul, Pi.single_eq_same, mul_one]
      linear_combination (C j₀ + ψ + t) * hr

private noncomputable def mvpolyPolyMvpolyDef_390 (A P : MvPolynomial (Fin 2) K) (m : ℕ) :
    MvPolynomial (Fin 2) K :=
  MvPolynomial.pderiv 1 A * (MvPolynomial.pderiv 1 A * MvPolynomial.pderiv 0 P -
      MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 P) -
    (m : MvPolynomial (Fin 2) K) * P * (MvPolynomial.pderiv 1 A *
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 A) -
      MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A))

private noncomputable def mvpolyPolyDerivDef_62 (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  -MvPolynomial.pderiv 0 A

private noncomputable def mvpolyPolyMvpolyDef_20 (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  mvpolyPolyMvpolyDef_390 A (mvpolyPolyDerivDef_62 A) 1

private noncomputable def mvpolyPolyMvpolyDef_434 (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  mvpolyPolyMvpolyDef_390 A (mvpolyPolyMvpolyDef_20 A) 3

private noncomputable def mvpolyPolyMvpolyDef_424 (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  let x : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  let a := MvPolynomial.pderiv 1 A
  (2 * mvpolyPolyDerivDef_62 A * mvpolyPolyMvpolyDef_434 A - 3 * mvpolyPolyMvpolyDef_20 A ^ 2) *
      (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
    mvpolyPolyDerivDef_62 A ^ 4 * a ^ 2 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
    mvpolyPolyDerivDef_62 A ^ 2 * a ^ 4 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)

private theorem deriv_dvd_lem_6 {f : K⟦X⟧} {n : ℕ} (h : (X : K⟦X⟧) ^ n ∣ f) :
    (X : K⟦X⟧) ^ (n - 1) ∣ derivative f := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro m hm
  rw [coeff_derivative, h (m + 1) (by omega), zero_mul]

private theorem mvpoly_poly_deriv_eq_lem_130 (A P : MvPolynomial (Fin 2) K) (j₀ : K) (ψ d : K⟦X⟧) (m : ℕ) :
    mvpolyPolyDef_346 j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 3) * derivative d -
        mvpolyPolyDef_346 j₀ ψ (mvpolyPolyMvpolyDef_390 A P (m + 1)) =
      mvpolyPolyDef_346 j₀ ψ (MvPolynomial.pderiv 1 A) ^ 2 *
          derivative (mvpolyPolyDef_346 j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 1) * d - mvpolyPolyDef_346 j₀ ψ P) +
        mvpolyPolyDef_346 j₀ ψ (MvPolynomial.pderiv 1 A) * mvpolyPolyDef_346 j₀ ψ (MvPolynomial.pderiv 1 P) *
          derivative (mvpolyPolyDef_346 j₀ ψ A) -
        (m + 1) * (mvpolyPolyDef_346 j₀ ψ (MvPolynomial.pderiv 1 A) *
            mvpolyPolyDef_346 j₀ ψ (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 A)) -
          mvpolyPolyDef_346 j₀ ψ (MvPolynomial.pderiv 0 A) *
            mvpolyPolyDef_346 j₀ ψ (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A))) *
          (mvpolyPolyDef_346 j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 1) * d - mvpolyPolyDef_346 j₀ ψ P) -
        (m + 1) * mvpolyPolyDef_346 j₀ ψ (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A)) *
          derivative (mvpolyPolyDef_346 j₀ ψ A) *
          (mvpolyPolyDef_346 j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 1) * d - mvpolyPolyDef_346 j₀ ψ P +
            mvpolyPolyDef_346 j₀ ψ P) := by
  rw [map_sub, Derivation.leibniz, derivative_pow, mvpoly_poly_deriv_eq_lem_282 j₀ ψ P,
    mvpoly_poly_deriv_eq_lem_282 j₀ ψ A, mvpoly_poly_deriv_eq_lem_282 j₀ ψ (MvPolynomial.pderiv 1 A)]
  simp only [mvpolyPolyMvpolyDef_390, map_sub, map_mul, map_natCast, smul_eq_mul, Nat.add_sub_cancel]
  push_cast
  ring

private theorem mvpoly_poly_deriv_dvd_lem (A : MvPolynomial (Fin 2) K) (j₀ : K) (ψ : K⟦X⟧) {M : ℕ}
    (hM : (X : K⟦X⟧) ^ M ∣ mvpolyPolyDef_346 j₀ ψ A) :
    (X : K⟦X⟧) ^ (M - 3) ∣ mvpolyPolyDef_346 j₀ ψ (MvPolynomial.pderiv 1 A) ^ 6 * derivDef_114 j₀ ψ -
      mvpolyPolyDef_346 j₀ ψ (mvpolyPolyMvpolyDef_424 A) := by
  set a := mvpolyPolyDef_346 j₀ ψ (MvPolynomial.pderiv 1 A) with ha
  set p1 := mvpolyPolyDef_346 j₀ ψ (mvpolyPolyDerivDef_62 A) with hp1
  set p2 := mvpolyPolyDef_346 j₀ ψ (mvpolyPolyMvpolyDef_20 A) with hp2
  set core_arithmetic_ne_zero_lem_70 := mvpolyPolyDef_346 j₀ ψ (mvpolyPolyMvpolyDef_434 A) with hp3
  have hE : (X : K⟦X⟧) ^ (M - 1) ∣ derivative (mvpolyPolyDef_346 j₀ ψ A) := deriv_dvd_lem_6 hM
  have he1 : a ^ (0 + 1) * derivative ψ - p1 = derivative (mvpolyPolyDef_346 j₀ ψ A) := by
    rw [mvpoly_poly_deriv_eq_lem_282, hp1, mvpolyPolyDerivDef_62, map_neg, ha]; ring
  have h1 : (X : K⟦X⟧) ^ (M - 1) ∣ a ^ (0 + 1) * derivative ψ - p1 := he1 ▸ hE
  have h2 : (X : K⟦X⟧) ^ (M - 2) ∣ a ^ (2 + 1) * derivative (derivative ψ) - p2 := by
    have hs := mvpoly_poly_deriv_eq_lem_130 A (mvpolyPolyDerivDef_62 A) j₀ ψ (derivative ψ) 0
    rw [← ha, ← hp1] at hs
    rw [hp2, mvpolyPolyMvpolyDef_20, show (2 + 1 : ℕ) = 0 + 3 from rfl, hs]
    have hd := deriv_dvd_lem_6 h1
    have h_exp_le_hyp_114 : (X : K⟦X⟧) ^ (M - 2) ∣ derivative (mvpolyPolyDef_346 j₀ ψ A) :=
      (pow_dvd_pow _ (by omega)).trans hE
    have h_eq_hyp_8490 : (X : K⟦X⟧) ^ (M - 2) ∣ a ^ (0 + 1) * derivative ψ - p1 :=
      (pow_dvd_pow _ (by omega)).trans h1
    have hd' : (X : K⟦X⟧) ^ (M - 2) ∣ derivative (a ^ (0 + 1) * derivative ψ - p1) :=
      (pow_dvd_pow _ (by omega)).trans hd
    exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_right hd' _) (dvd_mul_of_dvd_right h_exp_le_hyp_114 _))
      (dvd_mul_of_dvd_right h_eq_hyp_8490 _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h_exp_le_hyp_114 _) _)
  have h3 : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (4 + 1) * derivative (derivative (derivative ψ)) - core_arithmetic_ne_zero_lem_70 := by
    have hs := mvpoly_poly_deriv_eq_lem_130 A (mvpolyPolyMvpolyDef_20 A) j₀ ψ (derivative (derivative ψ)) 2
    rw [← ha, ← hp2] at hs
    rw [hp3, mvpolyPolyMvpolyDef_434, show (4 + 1 : ℕ) = 2 + 3 from rfl, show (3 : ℕ) = 2 + 1 from rfl, hs]
    have hd := deriv_dvd_lem_6 h2
    have h_exp_le_hyp_114 : (X : K⟦X⟧) ^ (M - 3) ∣ derivative (mvpolyPolyDef_346 j₀ ψ A) :=
      (pow_dvd_pow _ (by omega)).trans hE
    have h2' : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (2 + 1) * derivative (derivative ψ) - p2 :=
      (pow_dvd_pow _ (by omega)).trans h2
    have hd' : (X : K⟦X⟧) ^ (M - 3) ∣
        derivative (a ^ (2 + 1) * derivative (derivative ψ) - p2) :=
      (pow_dvd_pow _ (by omega)).trans hd
    exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_right hd' _) (dvd_mul_of_dvd_right h_exp_le_hyp_114 _))
      (dvd_mul_of_dvd_right h2' _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h_exp_le_hyp_114 _) _)
  have h_step_hyp_18510 : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (0 + 1) * derivative ψ - p1 :=
    (pow_dvd_pow _ (by omega)).trans h1
  have h_le_hyp_2360 : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (2 + 1) * derivative (derivative ψ) - p2 :=
    (pow_dvd_pow _ (by omega)).trans h2
  set e1 := a ^ (0 + 1) * derivative ψ - p1 with h_step_hyp_21144
  set e2 := a ^ (2 + 1) * derivative (derivative ψ) - p2 with h_step_hyp_35618
  set matrix_linear_eq_lem_9940 := a ^ (4 + 1) * derivative (derivative (derivative ψ)) - core_arithmetic_ne_zero_lem_70 with h_step_hyp_22212
  have hx : mvpolyPolyDef_346 j₀ ψ (MvPolynomial.X 0) = C j₀ + X := by simp [mvpolyPolyDef_346]
  have hy : mvpolyPolyDef_346 j₀ ψ (MvPolynomial.X 1) = C j₀ + ψ := by simp [mvpolyPolyDef_346]
  set x := C j₀ + (X : K⟦X⟧) with hxd
  set y := C j₀ + ψ with h_step_hyp_37684
  have key : a ^ 6 * derivDef_114 j₀ ψ - mvpolyPolyDef_346 j₀ ψ (mvpolyPolyMvpolyDef_424 A) =
      e1 * ((x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * (2 * core_arithmetic_ne_zero_lem_70 + 2 * matrix_linear_eq_lem_9940) +
          (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) * a ^ 2 *
            (4 * p1 ^ 3 + 6 * p1 ^ 2 * e1 + 4 * p1 * e1 ^ 2 + e1 ^ 3) -
          (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) * a ^ 4 * (2 * p1 + e1)) +
        e2 * ((x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * (-3) * (2 * p2 + e2)) +
        matrix_linear_eq_lem_9940 * ((x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * 2 * p1) := by
    simp only [mvpolyPolyMvpolyDef_424, derivDef_114, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy,
      ← ha, ← hp1, ← hp2, ← hp3, h_step_hyp_21144, h_step_hyp_35618, h_step_hyp_22212]
    ring
  rw [key]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left h_step_hyp_18510 _) (dvd_mul_of_dvd_left h_le_hyp_2360 _))
    (dvd_mul_of_dvd_left h3 _)

private theorem mvpoly_poly_deg_eq_zero_lem_2 (i : Fin 2) (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : MvPolynomial (Fin 2) K).degreeOf i = 0 := by
  rw [← map_ofNat (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K) n]
  exact MvPolynomial.degreeOf_C _ _

private theorem mvpoly_poly_deg_eq_zero_lem_16 (i : Fin 2) (n : ℕ) :
    (n : MvPolynomial (Fin 2) K).degreeOf i = 0 := by
  rw [← map_natCast (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K) n]
  exact MvPolynomial.degreeOf_C _ _

private theorem mvpoly_poly_deg_le_lem_16 (i k : Fin 2) :
    (MvPolynomial.X k : MvPolynomial (Fin 2) K).degreeOf i ≤ if i = k then 1 else 0 := by
  rw [MvPolynomial.degreeOf_X]

private theorem mvpoly_poly_deg_le_lem_2 (i k : Fin 2) :
    ((MvPolynomial.X k : MvPolynomial (Fin 2) K) ^ 2 * (MvPolynomial.X k - 1728) ^ 2).degreeOf i ≤
      if i = k then 4 else 0 := by
  have h1 := mvpoly_poly_deg_le_lem_16 (K := K) i k
  have h2 : ((MvPolynomial.X k : MvPolynomial (Fin 2) K) - 1728).degreeOf i ≤
      if i = k then 1 else 0 :=
    (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le h1 (by rw [mvpoly_poly_deg_eq_zero_lem_2]; omega))
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have h3 := (MvPolynomial.degreeOf_pow_le i (MvPolynomial.X k : MvPolynomial (Fin 2) K) 2).trans
    (Nat.mul_le_mul_left 2 h1)
  have h4 := (MvPolynomial.degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left 2 h2)
  split_ifs at h3 h4 ⊢ <;> omega

private theorem mvpoly_poly_deg_le_lem_14 (i k : Fin 2) :
    ((MvPolynomial.X k : MvPolynomial (Fin 2) K) ^ 2 - 1968 * MvPolynomial.X k +
      2654208).degreeOf i ≤ if i = k then 2 else 0 := by
  have h1 := mvpoly_poly_deg_le_lem_16 (K := K) i k
  have h3 := (MvPolynomial.degreeOf_pow_le i (MvPolynomial.X k : MvPolynomial (Fin 2) K) 2).trans
    (Nat.mul_le_mul_left 2 h1)
  have h4 := (MvPolynomial.degreeOf_mul_le i (1968 : MvPolynomial (Fin 2) K)
    (MvPolynomial.X k)).trans (Nat.add_le_add_left h1 _)
  rw [mvpoly_poly_deg_eq_zero_lem_2] at h4
  refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ (by rw [mvpoly_poly_deg_eq_zero_lem_2]; omega))
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_) <;>
    split_ifs at h3 h4 ⊢ <;> omega

private theorem deg_le_of_mvpoly_poly_lem_14 {A P : MvPolynomial (Fin 2) K} {δ d : ℕ}
    (hA : ∀ i, A.degreeOf i ≤ δ) (i : Fin 2) (hP : P.degreeOf i ≤ d) (m : ℕ) :
    (mvpolyPolyMvpolyDef_390 A P m).degreeOf i ≤ 2 * δ + d := by
  have ha := (mvpoly_poly_deriv_le_lem_36 i 1 A).trans (hA i)
  have hx := (mvpoly_poly_deriv_le_lem_36 i 0 A).trans (hA i)
  have hax := ((mvpoly_poly_deriv_le_lem_36 i 0 _).trans (mvpoly_poly_deriv_le_lem_36 i 1 A)).trans (hA i)
  have hay := ((mvpoly_poly_deriv_le_lem_36 i 1 _).trans (mvpoly_poly_deriv_le_lem_36 i 1 A)).trans (hA i)
  have hpx := (mvpoly_poly_deriv_le_lem_36 i 0 P).trans hP
  have hpy := (mvpoly_poly_deriv_le_lem_36 i 1 P).trans hP
  unfold mvpolyPolyMvpolyDef_390
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have := (MvPolynomial.degreeOf_sub_le i (MvPolynomial.pderiv 1 A * MvPolynomial.pderiv 0 P)
      (MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 P)).trans
      (max_le ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha hpx))
        ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add hx hpy)))
    omega
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have h1 := (MvPolynomial.degreeOf_mul_le i (m : MvPolynomial (Fin 2) K) P).trans
      (Nat.add_le_add_right (le_of_eq (mvpoly_poly_deg_eq_zero_lem_16 i m)) _)
    have h2 := (MvPolynomial.degreeOf_sub_le i
      (MvPolynomial.pderiv 1 A * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 A))
      (MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A))).trans
      (max_le ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha hax))
        ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add hx hay)))
    omega

private theorem deg_le_of_mvpoly_poly_lem_4 {A : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hA : ∀ i, A.degreeOf i ≤ δ) (i : Fin 2) : (mvpolyPolyMvpolyDef_424 A).degreeOf i ≤ 6 * δ + 4 := by
  have ha := (mvpoly_poly_deriv_le_lem_36 i 1 A).trans (hA i)
  have h1 : (mvpolyPolyDerivDef_62 A).degreeOf i ≤ δ := by
    unfold mvpolyPolyDerivDef_62
    rw [MvPolynomial.degreeOf_neg]
    exact (mvpoly_poly_deriv_le_lem_36 i 0 A).trans (hA i)
  have h2 : (mvpolyPolyMvpolyDef_20 A).degreeOf i ≤ 2 * δ + δ := deg_le_of_mvpoly_poly_lem_14 hA i h1 1
  have h3 : (mvpolyPolyMvpolyDef_434 A).degreeOf i ≤ 2 * δ + (2 * δ + δ) := deg_le_of_mvpoly_poly_lem_14 hA i h2 3
  have qx := mvpoly_poly_deg_le_lem_2 (K := K) i 0
  have h_step_hyp_7324 := mvpoly_poly_deg_le_lem_2 (K := K) i 1
  have matrixLinearDef_1608 := mvpoly_poly_deg_le_lem_14 (K := K) i 0
  have IsMatrixSumEqPred2 := mvpoly_poly_deg_le_lem_14 (K := K) i 1
  have hxy : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  unfold mvpolyPolyMvpolyDef_424
  simp only
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      have u1 : (2 * mvpolyPolyDerivDef_62 A * mvpolyPolyMvpolyDef_434 A).degreeOf i ≤ 6 * δ := by
        have := (MvPolynomial.degreeOf_mul_le i (2 * mvpolyPolyDerivDef_62 A) (mvpolyPolyMvpolyDef_434 A)).trans
          (Nat.add_le_add ((MvPolynomial.degreeOf_mul_le i 2 (mvpolyPolyDerivDef_62 A)).trans
            (Nat.add_le_add (le_of_eq (mvpoly_poly_deg_eq_zero_lem_2 i 2)) h1)) h3)
        omega
      have core_arithmetic_eq_lem_20322 : (3 * mvpolyPolyMvpolyDef_20 A ^ 2).degreeOf i ≤ 6 * δ := by
        have := (MvPolynomial.degreeOf_mul_le i 3 (mvpolyPolyMvpolyDef_20 A ^ 2)).trans
          (Nat.add_le_add (le_of_eq (mvpoly_poly_deg_eq_zero_lem_2 i 3))
            ((MvPolynomial.degreeOf_pow_le i (mvpolyPolyMvpolyDef_20 A) 2).trans (Nat.mul_le_mul_left 2 h2)))
        omega
      have t1 := (MvPolynomial.degreeOf_sub_le i (2 * mvpolyPolyDerivDef_62 A * mvpolyPolyMvpolyDef_434 A)
        (3 * mvpolyPolyMvpolyDef_20 A ^ 2)).trans (max_le u1 core_arithmetic_eq_lem_20322)
      have t2 := (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add qx h_step_hyp_7324)
      rcases hxy with rfl | rfl <;> simp at t2 <;> omega
    · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      have t1 := (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
        ((MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
          ((MvPolynomial.degreeOf_pow_le i _ 4).trans (Nat.mul_le_mul_left 4 h1))
          ((MvPolynomial.degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left 2 ha)))) IsMatrixSumEqPred2)
      rcases hxy with rfl | rfl <;> simp at t1 qx <;> omega
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have t1 := (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
      ((MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
        ((MvPolynomial.degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left 2 h1))
        ((MvPolynomial.degreeOf_pow_le i _ 4).trans (Nat.mul_le_mul_left 4 ha)))) matrixLinearDef_1608)
    rcases hxy with rfl | rfl <;> simp at t1 h_step_hyp_7324 <;> omega

private theorem witt_subspace_prop_of_witt_lem_50 (j₀ : K) (φ : K⟦X⟧) (A : MvPolynomial (Fin 2) K) {M k : ℕ}
    (hM : (X : K⟦X⟧) ^ M ∣ mvpolyPolyDef_346 j₀ φ A) (hk : k ≤ M) {w : K⟦X⟧} (hw : IsUnit w)
    (ha : mvpolyPolyDef_346 j₀ φ (MvPolynomial.pderiv 1 A) = X ^ k * w) :
    ∃ ψ : K⟦X⟧, (X : K⟦X⟧) ^ (M - k) ∣ ψ - φ ∧ (X : K⟦X⟧) ^ (2 * (M - k)) ∣ mvpolyPolyDef_346 j₀ ψ A := by
  obtain ⟨e, he⟩ := hM
  obtain ⟨v, rfl⟩ := hw
  obtain ⟨r, hr⟩ := mvpoly_poly_deriv_dvd_lem_4 j₀ φ (-(X ^ (M - k) * e * (↑(v⁻¹) : K⟦X⟧))) A
  refine ⟨φ + -(X ^ (M - k) * e * (↑(v⁻¹) : K⟦X⟧)), ⟨-(e * (↑(v⁻¹) : K⟦X⟧)), by ring⟩,
    ⟨(e * (↑(v⁻¹) : K⟦X⟧)) ^ 2 * r, ?_⟩⟩
  have h_step_hyp_34626 : (X : K⟦X⟧) ^ M = X ^ k * X ^ (M - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  have core_arithmetic_eq_lem_15176 : (↑v : K⟦X⟧) * (↑(v⁻¹) : K⟦X⟧) = 1 := Units.mul_inv v
  rw [he, ha, h_step_hyp_34626] at hr
  have h2 : (X : K⟦X⟧) ^ (2 * (M - k)) = (X ^ (M - k)) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [h2]
  linear_combination hr - X ^ k * X ^ (M - k) * e * core_arithmetic_eq_lem_15176

theorem polynomial_rings_eq_zero_lem_186 : MvpolyPolyIrredStruct := by
  intro K _ _ j₀ u φ A δ prop_fld_236 hu hφ hA IsPolyCoeffNatDegLePred6 hdvd
  change (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1) ∣ mvpolyPolyDef_346 (j₀ : K) φ A at hdvd
  change mvpolyPolyDef_346 (j₀ : K) φ A = 0
  have h_step_hyp_61992 := core_arithmetic_eq_zero_lem_1044 hφ
  have h_eq_hyp_6288 : ∀ (ψ : K⟦X⟧) (R : Polynomial K), mvpolyPolyDef_346 (j₀ : K) ψ
      (Polynomial.aeval (MvPolynomial.X 0) R) = Polynomial.aeval (C (j₀ : K) + X) R := by
    intro ψ R
    rw [← Polynomial.aeval_algHom_apply]
    simp [mvpolyPolyDef_346]
  have helim : ∀ {B : MvPolynomial (Fin 2) K} {b N : ℕ}, 0 < A.degreeOf 1 → ¬ A ∣ B →
      (∀ i, B.degreeOf i ≤ b) → (X : K⟦X⟧) ^ N ∣ mvpolyPolyDef_346 (j₀ : K) φ A →
      (X : K⟦X⟧) ^ N ∣ mvpolyPolyDef_346 (j₀ : K) φ B → N ≤ 2 * δ * b := by
    intro B b N hpos hAB hb h_mem_hyp_2742 hNB
    obtain ⟨R, h_step_hyp_14068, h_step_hyp_33862, U, V, hUV⟩ := mvpoly_poly_card_ne_zero_lem_4 hA hpos hAB IsPolyCoeffNatDegLePred6 hb
    have hN : (X : K⟦X⟧) ^ N ∣ Polynomial.aeval (C (j₀ : K) + X) R := by
      rw [← h_eq_hyp_6288 φ R, hUV, map_add, map_mul, map_mul]
      exact dvd_add (dvd_mul_of_dvd_right h_mem_hyp_2742 _) (dvd_mul_of_dvd_right hNB _)
    exact (nat_deg_le_of_poly_lem_14 _ h_step_hyp_14068 hN).trans h_step_hyp_33862
  by_cases h1 : A.degreeOf 1 = 0
  · exfalso
    obtain ⟨R, h_deg_hyp_20, rfl⟩ := mvpoly_poly_deg_le_lem_20 h1
    have hR : R ≠ 0 := by
      rintro rfl
      simp at hA
    rw [h_eq_hyp_6288] at hdvd
    have := nat_deg_le_of_poly_lem_14 _ hR hdvd
    have := IsPolyCoeffNatDegLePred6 0
    nlinarith
  have hpos : 0 < A.degreeOf 1 := Nat.pos_of_ne_zero h1
  have hδ : 1 ≤ δ := hpos.trans_le (IsPolyCoeffNatDegLePred6 1)
  have h_step_hyp_49166 : ¬ (X : K⟦X⟧) ^ (2 * δ * δ + 1) ∣
      mvpolyPolyDef_346 (j₀ : K) φ (MvPolynomial.pderiv 1 A) := by
    intro h
    have := helim hpos (mvpoly_poly_deriv_dvd_lem_2 hA hpos)
      (fun i => (mvpoly_poly_deriv_le_lem_36 i 1 A).trans (IsPolyCoeffNatDegLePred6 i))
      ((pow_dvd_pow _ (by nlinarith)).trans hdvd) h
    omega
  obtain ⟨k, hk, w, hw, ha⟩ := polynomial_rings_eq_lem_5124 h_step_hyp_49166
  by_cases hB : A ∣ mvpolyPolyMvpolyDef_424 A
  · have step : ∀ M, 60 * δ ^ 2 + 1 ≤ M → (X : K⟦X⟧) ^ M ∣ mvpolyPolyDef_346 (j₀ : K) φ A →
        (X : K⟦X⟧) ^ (M + 1) ∣ mvpolyPolyDef_346 (j₀ : K) φ A := by
      intro M hM h_mem_hyp_444
      have h_abs_le_hyp_130 : 8 * k + 5 ≤ M := by nlinarith
      obtain ⟨ψ, hψφ, h_step_hyp_58592⟩ := witt_subspace_prop_of_witt_lem_50 (j₀ : K) φ A h_mem_hyp_444 (by omega) hw ha
      obtain ⟨w', hw', ha'⟩ : ∃ w' : K⟦X⟧, IsUnit w' ∧
          mvpolyPolyDef_346 (j₀ : K) ψ (MvPolynomial.pderiv 1 A) = X ^ k * w' := by
        obtain ⟨r, hr⟩ := polynomial_rings_dvd_of_mvpoly_poly_lem_24 (j₀ : K) hψφ (MvPolynomial.pderiv 1 A)
        refine ⟨w + X ^ (M - k - k) * r, ?_, ?_⟩
        · rw [PowerSeries.isUnit_iff_constantCoeff] at hw ⊢
          have : M - k - k ≠ 0 := by omega
          simpa [map_add, map_mul, map_pow, constantCoeff_X, zero_pow this] using hw
        · have e : (X : K⟦X⟧) ^ (M - k) = X ^ k * X ^ (M - k - k) := by
            rw [← pow_add]; congr 1; omega
          rw [e] at hr
          linear_combination hr + ha
      have happ := mvpoly_poly_deriv_dvd_lem A (j₀ : K) ψ h_step_hyp_58592
      obtain ⟨CoreArithmeticNs816, h_step_hyp_5396⟩ := hB
      have h_dvd_hyp_180 : (X : K⟦X⟧) ^ (2 * (M - k)) ∣ mvpolyPolyDef_346 (j₀ : K) ψ (mvpolyPolyMvpolyDef_424 A) := by
        rw [h_step_hyp_5396, map_mul]
        exact dvd_mul_of_dvd_left h_step_hyp_58592 _
      have core_arithmetic_eq_lem_23628 : (X : K⟦X⟧) ^ (2 * (M - k) - 3) ∣ (X ^ k * w') ^ 6 * derivDef_114 (j₀ : K) ψ := by
        rw [← ha']
        have := dvd_add happ ((pow_dvd_pow X (Nat.sub_le _ 3)).trans h_dvd_hyp_180)
        simpa using this
      have h_dvd_hyp_220 : (X : K⟦X⟧) ^ (2 * (M - k) - 3 - 6 * k) ∣ derivDef_114 (j₀ : K) ψ := by
        have e1 : 2 * (M - k) - 3 = 6 * k + (2 * (M - k) - 3 - 6 * k) := by omega
        rw [e1, pow_add, mul_pow, ← pow_mul, mul_comm k 6, mul_assoc] at core_arithmetic_eq_lem_23628
        have h_ne_zero_hyp_922 := (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp core_arithmetic_eq_lem_23628
        exact ((hw'.pow 6).dvd_mul_left).mp h_ne_zero_hyp_922
      have hc := PowerSeries.X_pow_dvd_iff.mp hψφ
      have h0 := hc 0 (by omega)
      have h1 := hc 1 (by omega)
      simp only [map_sub, sub_eq_zero] at h0 h1
      have h_ne_zero_hyp_1598 : constantCoeff ψ = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply, h0, coeff_zero_eq_constantCoeff_apply, hφ.1]
      have h_step_hyp_23498 : coeff 1 ψ = u := by rw [h1, hφ.2.1]
      have huniq := core_arithmetic_dvd_of_coeff_lem prop_fld_236 hu hφ.1 hφ.2.1 h_ne_zero_hyp_1598 h_step_hyp_23498 h_step_hyp_61992 h_dvd_hyp_220
      have hdiff := polynomial_rings_dvd_of_mvpoly_poly_lem_24 (j₀ : K) huniq A
      have hfin : (X : K⟦X⟧) ^ (M + 1) ∣
          mvpolyPolyDef_346 (j₀ : K) ψ A - (mvpolyPolyDef_346 (j₀ : K) ψ A - mvpolyPolyDef_346 (j₀ : K) φ A) :=
        dvd_sub ((pow_dvd_pow X (by omega)).trans h_step_hyp_58592) ((pow_dvd_pow X (by omega)).trans hdiff)
      simpa using hfin
    have core_arithmetic_eq_lem_7230 : ∀ n, (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1 + n) ∣ mvpolyPolyDef_346 (j₀ : K) φ A := by
      intro n
      induction n with
      | zero => simpa using hdvd
      | succ n ih => simpa [add_assoc] using step _ (by omega) ih
    ext n
    have := PowerSeries.X_pow_dvd_iff.mp (core_arithmetic_eq_lem_7230 n)
    simpa using this n (by omega)
  · have hres := mvpoly_poly_deriv_dvd_lem A (j₀ : K) φ hdvd
    rw [h_step_hyp_61992, mul_zero, zero_sub, dvd_neg] at hres
    have := helim hpos hB (deg_le_of_mvpoly_poly_lem_4 IsPolyCoeffNatDegLePred6)
      ((pow_dvd_pow X (Nat.sub_le _ 3)).trans hdvd) hres
    have h3 : 3 ≤ 60 * δ ^ 2 + 1 := by nlinarith
    zify [h3] at this
    nlinarith

end Corollaries
