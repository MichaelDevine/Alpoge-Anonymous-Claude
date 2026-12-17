module
public import Proofs.MvPolynomial.MvpolyPolyPowerSeriesLe
public import Proofs.Derivation.DerivationPowerSeriesCoeff

@[expose] public section

namespace AuxNs3019

open PowerSeries AuxNs3019.MvpolyPolyNs2

variable {K : Type} [Field K]

private noncomputable def mvpolyPowerSeriesAlgHomDef (j₀ : K) (ψ : K⟦X⟧) : MvPolynomial (Fin 2) K →ₐ[K] K⟦X⟧ :=
  MvPolynomial.aeval ![C j₀ + X, C j₀ + ψ]

private theorem mvpoly_eq_of_power_series_lem_2 (j₀ : K) (ψ : K⟦X⟧) :
    mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.X 0) = C j₀ + X := by
  simp [mvpolyPowerSeriesAlgHomDef]

private theorem mvpoly_eq_of_power_series_lem (j₀ : K) (ψ : K⟦X⟧) :
    mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.X 1) = C j₀ + ψ := by
  simp [mvpolyPowerSeriesAlgHomDef]

private theorem mvpoly_eq_of_power_series_lem_3 (j₀ : K) (ψ : K⟦X⟧) (P : MvPolynomial (Fin 2) K) :
    derivative (mvpolyPowerSeriesAlgHomDef j₀ ψ P) = mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.pderiv 0 P) +
      mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.pderiv 1 P) * derivative ψ := by
  induction P using MvPolynomial.induction_on with
  | C a => ?_
  | add p q hp hq => ?_
  | mul_X p i hp => ?_
  · simp
  · simp only [map_add, hp, hq]; ring
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp [Derivation.leibniz, MvPolynomial.pderiv_X, mvpoly_eq_of_power_series_lem_2, hp]; ring
    · simp [Derivation.leibniz, MvPolynomial.pderiv_X, mvpoly_eq_of_power_series_lem, hp]; ring

private theorem power_series_of_mvpoly_lem (j₀ : K) {ψ χ : K⟦X⟧} {N : ℕ} (h : (X : K⟦X⟧) ^ N ∣ ψ - χ)
    (P : MvPolynomial (Fin 2) K) : (X : K⟦X⟧) ^ N ∣ mvpolyPowerSeriesAlgHomDef j₀ ψ P - mvpolyPowerSeriesAlgHomDef j₀ χ P := by
  induction P using MvPolynomial.induction_on with
  | C a => ?_
  | add p q hp hq => ?_
  | mul_X p i hp => ?_
  · simp
  · rw [map_add, map_add, add_sub_add_comm]; exact dvd_add hp hq
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp only [map_mul, mvpoly_eq_of_power_series_lem_2]
      rw [← sub_mul]; exact dvd_mul_of_dvd_left hp _
    · simp only [map_mul, mvpoly_eq_of_power_series_lem]
      have : mvpolyPowerSeriesAlgHomDef j₀ ψ p * (C j₀ + ψ) - mvpolyPowerSeriesAlgHomDef j₀ χ p * (C j₀ + χ) =
          (mvpolyPowerSeriesAlgHomDef j₀ ψ p - mvpolyPowerSeriesAlgHomDef j₀ χ p) * (C j₀ + ψ) + mvpolyPowerSeriesAlgHomDef j₀ χ p * (ψ - χ) := by ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right h _)

private theorem mvpoly_of_power_series_lem_2 (j₀ : K) (ψ t : K⟦X⟧) (P : MvPolynomial (Fin 2) K) :
    t ^ 2 ∣ mvpolyPowerSeriesAlgHomDef j₀ (ψ + t) P - mvpolyPowerSeriesAlgHomDef j₀ ψ P - mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.pderiv 1 P) * t := by
  induction P using MvPolynomial.induction_on with
  | C a => ?_
  | add p q hp hq => ?_
  | mul_X p i hp => ?_
  · simp
  · have : mvpolyPowerSeriesAlgHomDef j₀ (ψ + t) (p + q) - mvpolyPowerSeriesAlgHomDef j₀ ψ (p + q) -
        mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.pderiv 1 (p + q)) * t =
        (mvpolyPowerSeriesAlgHomDef j₀ (ψ + t) p - mvpolyPowerSeriesAlgHomDef j₀ ψ p - mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.pderiv 1 p) * t) +
        (mvpolyPowerSeriesAlgHomDef j₀ (ψ + t) q - mvpolyPowerSeriesAlgHomDef j₀ ψ q - mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.pderiv 1 q) * t) := by
      simp only [map_add]; ring
    rw [this]; exact dvd_add hp hq
  · obtain ⟨r, hr⟩ := hp
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · refine ⟨r * (C j₀ + X), ?_⟩
      simp only [map_mul, map_add, Derivation.leibniz, MvPolynomial.pderiv_X, mvpoly_eq_of_power_series_lem_2,
        smul_eq_mul]
      simp only [Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
        Pi.single_eq_of_ne, map_zero, mul_zero, zero_add]
      linear_combination (C j₀ + X) * hr
    · refine ⟨mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.pderiv 1 p) + r * (C j₀ + ψ + t), ?_⟩
      simp only [map_mul, map_add, Derivation.leibniz, MvPolynomial.pderiv_X, mvpoly_eq_of_power_series_lem,
        smul_eq_mul, Pi.single_eq_same, mul_one]
      linear_combination (C j₀ + ψ + t) * hr

private noncomputable def mvpolyDef_302 (A P : MvPolynomial (Fin 2) K) (m : ℕ) :
    MvPolynomial (Fin 2) K :=
  MvPolynomial.pderiv 1 A * (MvPolynomial.pderiv 1 A * MvPolynomial.pderiv 0 P -
      MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 P) -
    (m : MvPolynomial (Fin 2) K) * P * (MvPolynomial.pderiv 1 A *
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 A) -
      MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A))

private noncomputable def mvpolyDef_259 (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  -MvPolynomial.pderiv 0 A

private noncomputable def mvpolyDef_18 (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  mvpolyDef_302 A (mvpolyDef_259 A) 1

private noncomputable def mvpolyDef_344 (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  mvpolyDef_302 A (mvpolyDef_18 A) 3

private noncomputable def mvpolyDef_338 (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  let x : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  let a := MvPolynomial.pderiv 1 A
  (2 * mvpolyDef_259 A * mvpolyDef_344 A - 3 * mvpolyDef_18 A ^ 2) *
      (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
    mvpolyDef_259 A ^ 4 * a ^ 2 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
    mvpolyDef_259 A ^ 2 * a ^ 4 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)

private theorem of_power_series_lem_5 {f : K⟦X⟧} {n : ℕ} (h : (X : K⟦X⟧) ^ n ∣ f) :
    (X : K⟦X⟧) ^ (n - 1) ∣ derivative f := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro m hm
  rw [coeff_derivative, h (m + 1) (by omega), zero_mul]

private theorem mvpoly_of_power_series_lem (A P : MvPolynomial (Fin 2) K) (j₀ : K) (ψ d : K⟦X⟧) (m : ℕ) :
    mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 3) * derivative d -
        mvpolyPowerSeriesAlgHomDef j₀ ψ (mvpolyDef_302 A P (m + 1)) =
      mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.pderiv 1 A) ^ 2 *
          derivative (mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 1) * d - mvpolyPowerSeriesAlgHomDef j₀ ψ P) +
        mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.pderiv 1 A) * mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.pderiv 1 P) *
          derivative (mvpolyPowerSeriesAlgHomDef j₀ ψ A) -
        (m + 1) * (mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.pderiv 1 A) *
            mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 A)) -
          mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.pderiv 0 A) *
            mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A))) *
          (mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 1) * d - mvpolyPowerSeriesAlgHomDef j₀ ψ P) -
        (m + 1) * mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A)) *
          derivative (mvpolyPowerSeriesAlgHomDef j₀ ψ A) *
          (mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 1) * d - mvpolyPowerSeriesAlgHomDef j₀ ψ P +
            mvpolyPowerSeriesAlgHomDef j₀ ψ P) := by
  rw [map_sub, Derivation.leibniz, derivative_pow, mvpoly_eq_of_power_series_lem_3 j₀ ψ P,
    mvpoly_eq_of_power_series_lem_3 j₀ ψ A, mvpoly_eq_of_power_series_lem_3 j₀ ψ (MvPolynomial.pderiv 1 A)]
  simp only [mvpolyDef_302, map_sub, map_mul, map_natCast, smul_eq_mul, Nat.add_sub_cancel]
  push_cast
  ring

private theorem mvpoly_power_series_lem_2 (A : MvPolynomial (Fin 2) K) (j₀ : K) (ψ : K⟦X⟧) {M : ℕ}
    (hM : (X : K⟦X⟧) ^ M ∣ mvpolyPowerSeriesAlgHomDef j₀ ψ A) :
    (X : K⟦X⟧) ^ (M - 3) ∣ mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.pderiv 1 A) ^ 6 * powerSeriesDef_26 j₀ ψ -
      mvpolyPowerSeriesAlgHomDef j₀ ψ (mvpolyDef_338 A) := by
  set a := mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.pderiv 1 A) with ha
  set p1 := mvpolyPowerSeriesAlgHomDef j₀ ψ (mvpolyDef_259 A) with hp1
  set p2 := mvpolyPowerSeriesAlgHomDef j₀ ψ (mvpolyDef_18 A) with hp2
  set aux_sym_838 := mvpolyPowerSeriesAlgHomDef j₀ ψ (mvpolyDef_344 A) with hp3
  have hE : (X : K⟦X⟧) ^ (M - 1) ∣ derivative (mvpolyPowerSeriesAlgHomDef j₀ ψ A) := of_power_series_lem_5 hM
  have he1 : a ^ (0 + 1) * derivative ψ - p1 = derivative (mvpolyPowerSeriesAlgHomDef j₀ ψ A) := by
    rw [mvpoly_eq_of_power_series_lem_3, hp1, mvpolyDef_259, map_neg, ha]; ring
  have h1 : (X : K⟦X⟧) ^ (M - 1) ∣ a ^ (0 + 1) * derivative ψ - p1 := he1 ▸ hE
  have h2 : (X : K⟦X⟧) ^ (M - 2) ∣ a ^ (2 + 1) * derivative (derivative ψ) - p2 := by
    have hs := mvpoly_of_power_series_lem A (mvpolyDef_259 A) j₀ ψ (derivative ψ) 0
    rw [← ha, ← hp1] at hs
    rw [hp2, mvpolyDef_18, show (2 + 1 : ℕ) = 0 + 3 from rfl, hs]
    have hd := of_power_series_lem_5 h1
    have h_step_42058 : (X : K⟦X⟧) ^ (M - 2) ∣ derivative (mvpolyPowerSeriesAlgHomDef j₀ ψ A) :=
      (pow_dvd_pow _ (by omega)).trans hE
    have h_step_48525 : (X : K⟦X⟧) ^ (M - 2) ∣ a ^ (0 + 1) * derivative ψ - p1 :=
      (pow_dvd_pow _ (by omega)).trans h1
    have hd' : (X : K⟦X⟧) ^ (M - 2) ∣ derivative (a ^ (0 + 1) * derivative ψ - p1) :=
      (pow_dvd_pow _ (by omega)).trans hd
    exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_right hd' _) (dvd_mul_of_dvd_right h_step_42058 _))
      (dvd_mul_of_dvd_right h_step_48525 _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h_step_42058 _) _)
  have h3 : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (4 + 1) * derivative (derivative (derivative ψ)) - aux_sym_838 := by
    have hs := mvpoly_of_power_series_lem A (mvpolyDef_18 A) j₀ ψ (derivative (derivative ψ)) 2
    rw [← ha, ← hp2] at hs
    rw [hp3, mvpolyDef_344, show (4 + 1 : ℕ) = 2 + 3 from rfl, show (3 : ℕ) = 2 + 1 from rfl, hs]
    have hd := of_power_series_lem_5 h2
    have h_step_42058 : (X : K⟦X⟧) ^ (M - 3) ∣ derivative (mvpolyPowerSeriesAlgHomDef j₀ ψ A) :=
      (pow_dvd_pow _ (by omega)).trans hE
    have h2' : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (2 + 1) * derivative (derivative ψ) - p2 :=
      (pow_dvd_pow _ (by omega)).trans h2
    have hd' : (X : K⟦X⟧) ^ (M - 3) ∣
        derivative (a ^ (2 + 1) * derivative (derivative ψ) - p2) :=
      (pow_dvd_pow _ (by omega)).trans hd
    exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_right hd' _) (dvd_mul_of_dvd_right h_step_42058 _))
      (dvd_mul_of_dvd_right h2' _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h_step_42058 _) _)
  have h_step_16367 : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (0 + 1) * derivative ψ - p1 :=
    (pow_dvd_pow _ (by omega)).trans h1
  have h_step_8682 : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (2 + 1) * derivative (derivative ψ) - p2 :=
    (pow_dvd_pow _ (by omega)).trans h2
  set e1 := a ^ (0 + 1) * derivative ψ - p1 with h_step_18707
  set e2 := a ^ (2 + 1) * derivative (derivative ψ) - p2 with h_step_31421
  set aux_sym_7858 := a ^ (4 + 1) * derivative (derivative (derivative ψ)) - aux_sym_838 with h_step_19640
  have hx : mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.X 0) = C j₀ + X := by simp [mvpolyPowerSeriesAlgHomDef]
  have hy : mvpolyPowerSeriesAlgHomDef j₀ ψ (MvPolynomial.X 1) = C j₀ + ψ := by simp [mvpolyPowerSeriesAlgHomDef]
  set x := C j₀ + (X : K⟦X⟧) with hxd
  set y := C j₀ + ψ with h_step_33282
  have key : a ^ 6 * powerSeriesDef_26 j₀ ψ - mvpolyPowerSeriesAlgHomDef j₀ ψ (mvpolyDef_338 A) =
      e1 * ((x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * (2 * aux_sym_838 + 2 * aux_sym_7858) +
          (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) * a ^ 2 *
            (4 * p1 ^ 3 + 6 * p1 ^ 2 * e1 + 4 * p1 * e1 ^ 2 + e1 ^ 3) -
          (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) * a ^ 4 * (2 * p1 + e1)) +
        e2 * ((x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * (-3) * (2 * p2 + e2)) +
        aux_sym_7858 * ((x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * 2 * p1) := by
    simp only [mvpolyDef_338, powerSeriesDef_26, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy,
      ← ha, ← hp1, ← hp2, ← hp3, h_step_18707, h_step_31421, h_step_19640]
    ring
  rw [key]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left h_step_16367 _) (dvd_mul_of_dvd_left h_step_8682 _))
    (dvd_mul_of_dvd_left h3 _)

private theorem mvpoly_eq_zero_lem_3 (i : Fin 2) (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : MvPolynomial (Fin 2) K).degreeOf i = 0 := by
  rw [← map_ofNat (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K) n]
  exact MvPolynomial.degreeOf_C _ _

private theorem mvpoly_eq_zero_lem_72 (i : Fin 2) (n : ℕ) :
    (n : MvPolynomial (Fin 2) K).degreeOf i = 0 := by
  rw [← map_natCast (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K) n]
  exact MvPolynomial.degreeOf_C _ _

private theorem mvpoly_le_lem_257 (i k : Fin 2) :
    (MvPolynomial.X k : MvPolynomial (Fin 2) K).degreeOf i ≤ if i = k then 1 else 0 := by
  rw [MvPolynomial.degreeOf_X]

private theorem mvpoly_le_lem_4 (i k : Fin 2) :
    ((MvPolynomial.X k : MvPolynomial (Fin 2) K) ^ 2 * (MvPolynomial.X k - 1728) ^ 2).degreeOf i ≤
      if i = k then 4 else 0 := by
  have h1 := mvpoly_le_lem_257 (K := K) i k
  have h2 : ((MvPolynomial.X k : MvPolynomial (Fin 2) K) - 1728).degreeOf i ≤
      if i = k then 1 else 0 :=
    (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le h1 (by rw [mvpoly_eq_zero_lem_3]; omega))
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have h3 := (MvPolynomial.degreeOf_pow_le i (MvPolynomial.X k : MvPolynomial (Fin 2) K) 2).trans
    (Nat.mul_le_mul_left 2 h1)
  have h4 := (MvPolynomial.degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left 2 h2)
  split_ifs at h3 h4 ⊢ <;> omega

private theorem mvpoly_le_lem_251 (i k : Fin 2) :
    ((MvPolynomial.X k : MvPolynomial (Fin 2) K) ^ 2 - 1968 * MvPolynomial.X k +
      2654208).degreeOf i ≤ if i = k then 2 else 0 := by
  have h1 := mvpoly_le_lem_257 (K := K) i k
  have h3 := (MvPolynomial.degreeOf_pow_le i (MvPolynomial.X k : MvPolynomial (Fin 2) K) 2).trans
    (Nat.mul_le_mul_left 2 h1)
  have h4 := (MvPolynomial.degreeOf_mul_le i (1968 : MvPolynomial (Fin 2) K)
    (MvPolynomial.X k)).trans (Nat.add_le_add_left h1 _)
  rw [mvpoly_eq_zero_lem_3] at h4
  refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ (by rw [mvpoly_eq_zero_lem_3]; omega))
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_) <;>
    split_ifs at h3 h4 ⊢ <;> omega

private theorem le_of_mvpoly_lem_97 {A P : MvPolynomial (Fin 2) K} {δ d : ℕ}
    (hA : ∀ i, A.degreeOf i ≤ δ) (i : Fin 2) (hP : P.degreeOf i ≤ d) (m : ℕ) :
    (mvpolyDef_302 A P m).degreeOf i ≤ 2 * δ + d := by
  have ha := (mvpoly_le_lem_318 i 1 A).trans (hA i)
  have hx := (mvpoly_le_lem_318 i 0 A).trans (hA i)
  have hax := ((mvpoly_le_lem_318 i 0 _).trans (mvpoly_le_lem_318 i 1 A)).trans (hA i)
  have hay := ((mvpoly_le_lem_318 i 1 _).trans (mvpoly_le_lem_318 i 1 A)).trans (hA i)
  have hpx := (mvpoly_le_lem_318 i 0 P).trans hP
  have hpy := (mvpoly_le_lem_318 i 1 P).trans hP
  unfold mvpolyDef_302
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have := (MvPolynomial.degreeOf_sub_le i (MvPolynomial.pderiv 1 A * MvPolynomial.pderiv 0 P)
      (MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 P)).trans
      (max_le ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha hpx))
        ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add hx hpy)))
    omega
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have h1 := (MvPolynomial.degreeOf_mul_le i (m : MvPolynomial (Fin 2) K) P).trans
      (Nat.add_le_add_right (le_of_eq (mvpoly_eq_zero_lem_72 i m)) _)
    have h2 := (MvPolynomial.degreeOf_sub_le i
      (MvPolynomial.pderiv 1 A * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 A))
      (MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A))).trans
      (max_le ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha hax))
        ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add hx hay)))
    omega

private theorem le_of_mvpoly_lem_22 {A : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hA : ∀ i, A.degreeOf i ≤ δ) (i : Fin 2) : (mvpolyDef_338 A).degreeOf i ≤ 6 * δ + 4 := by
  have ha := (mvpoly_le_lem_318 i 1 A).trans (hA i)
  have h1 : (mvpolyDef_259 A).degreeOf i ≤ δ := by
    unfold mvpolyDef_259
    rw [MvPolynomial.degreeOf_neg]
    exact (mvpoly_le_lem_318 i 0 A).trans (hA i)
  have h2 : (mvpolyDef_18 A).degreeOf i ≤ 2 * δ + δ := le_of_mvpoly_lem_97 hA i h1 1
  have h3 : (mvpolyDef_344 A).degreeOf i ≤ 2 * δ + (2 * δ + δ) := le_of_mvpoly_lem_97 hA i h2 3
  have qx := mvpoly_le_lem_4 (K := K) i 0
  have h_step_6418 := mvpoly_le_lem_4 (K := K) i 1
  have aux_sym_10903 := mvpoly_le_lem_251 (K := K) i 0
  have aux_sym_4960 := mvpoly_le_lem_251 (K := K) i 1
  have hxy : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  unfold mvpolyDef_338
  simp only
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      have u1 : (2 * mvpolyDef_259 A * mvpolyDef_344 A).degreeOf i ≤ 6 * δ := by
        have := (MvPolynomial.degreeOf_mul_le i (2 * mvpolyDef_259 A) (mvpolyDef_344 A)).trans
          (Nat.add_le_add ((MvPolynomial.degreeOf_mul_le i 2 (mvpolyDef_259 A)).trans
            (Nat.add_le_add (le_of_eq (mvpoly_eq_zero_lem_3 i 2)) h1)) h3)
        omega
      have aux_sym_8753 : (3 * mvpolyDef_18 A ^ 2).degreeOf i ≤ 6 * δ := by
        have := (MvPolynomial.degreeOf_mul_le i 3 (mvpolyDef_18 A ^ 2)).trans
          (Nat.add_le_add (le_of_eq (mvpoly_eq_zero_lem_3 i 3))
            ((MvPolynomial.degreeOf_pow_le i (mvpolyDef_18 A) 2).trans (Nat.mul_le_mul_left 2 h2)))
        omega
      have t1 := (MvPolynomial.degreeOf_sub_le i (2 * mvpolyDef_259 A * mvpolyDef_344 A)
        (3 * mvpolyDef_18 A ^ 2)).trans (max_le u1 aux_sym_8753)
      have t2 := (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add qx h_step_6418)
      rcases hxy with rfl | rfl <;> simp at t2 <;> omega
    · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      have t1 := (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
        ((MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
          ((MvPolynomial.degreeOf_pow_le i _ 4).trans (Nat.mul_le_mul_left 4 h1))
          ((MvPolynomial.degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left 2 ha)))) aux_sym_4960)
      rcases hxy with rfl | rfl <;> simp at t1 qx <;> omega
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have t1 := (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
      ((MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
        ((MvPolynomial.degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left 2 h1))
        ((MvPolynomial.degreeOf_pow_le i _ 4).trans (Nat.mul_le_mul_left 4 ha)))) aux_sym_10903)
    rcases hxy with rfl | rfl <;> simp at t1 h_step_6418 <;> omega

private theorem aux_lem_16537 (j₀ : K) (φ : K⟦X⟧) (A : MvPolynomial (Fin 2) K) {M k : ℕ}
    (hM : (X : K⟦X⟧) ^ M ∣ mvpolyPowerSeriesAlgHomDef j₀ φ A) (hk : k ≤ M) {w : K⟦X⟧} (hw : IsUnit w)
    (ha : mvpolyPowerSeriesAlgHomDef j₀ φ (MvPolynomial.pderiv 1 A) = X ^ k * w) :
    ∃ ψ : K⟦X⟧, (X : K⟦X⟧) ^ (M - k) ∣ ψ - φ ∧ (X : K⟦X⟧) ^ (2 * (M - k)) ∣ mvpolyPowerSeriesAlgHomDef j₀ ψ A := by
  obtain ⟨e, he⟩ := hM
  obtain ⟨v, rfl⟩ := hw
  obtain ⟨r, hr⟩ := mvpoly_of_power_series_lem_2 j₀ φ (-(X ^ (M - k) * e * (↑(v⁻¹) : K⟦X⟧))) A
  refine ⟨φ + -(X ^ (M - k) * e * (↑(v⁻¹) : K⟦X⟧)), ⟨-(e * (↑(v⁻¹) : K⟦X⟧)), by ring⟩,
    ⟨(e * (↑(v⁻¹) : K⟦X⟧)) ^ 2 * r, ?_⟩⟩
  have h_step_30511 : (X : K⟦X⟧) ^ M = X ^ k * X ^ (M - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  have aux_sym_6589 : (↑v : K⟦X⟧) * (↑(v⁻¹) : K⟦X⟧) = 1 := Units.mul_inv v
  rw [he, ha, h_step_30511] at hr
  have h2 : (X : K⟦X⟧) ^ (2 * (M - k)) = (X ^ (M - k)) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [h2]
  linear_combination hr - X ^ k * X ^ (M - k) * e * aux_sym_6589

theorem aux_lem_10591 : mvpolyPowerSeriesAevalDef := by
  intro K _ _ j₀ u φ A δ aux_sym_1391 hu hφ hA aux_sym_8921 hdvd
  change (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1) ∣ mvpolyPowerSeriesAlgHomDef (j₀ : K) φ A at hdvd
  change mvpolyPowerSeriesAlgHomDef (j₀ : K) φ A = 0
  have h_step_54887 := eq_zero_of_power_series_lem_6 hφ
  have h_step_36172 : ∀ (ψ : K⟦X⟧) (R : Polynomial K), mvpolyPowerSeriesAlgHomDef (j₀ : K) ψ
      (Polynomial.aeval (MvPolynomial.X 0) R) = Polynomial.aeval (C (j₀ : K) + X) R := by
    intro ψ R
    rw [← Polynomial.aeval_algHom_apply]
    simp [mvpolyPowerSeriesAlgHomDef]
  have helim : ∀ {B : MvPolynomial (Fin 2) K} {b N : ℕ}, 0 < A.degreeOf 1 → ¬ A ∣ B →
      (∀ i, B.degreeOf i ≤ b) → (X : K⟦X⟧) ^ N ∣ mvpolyPowerSeriesAlgHomDef (j₀ : K) φ A →
      (X : K⟦X⟧) ^ N ∣ mvpolyPowerSeriesAlgHomDef (j₀ : K) φ B → N ≤ 2 * δ * b := by
    intro B b N hpos hAB hb h_step_35558 hNB
    obtain ⟨R, h_step_12408, h_step_29834, U, V, hUV⟩ := mvpoly_ne_zero_lem_4 hA hpos hAB aux_sym_8921 hb
    have hN : (X : K⟦X⟧) ^ N ∣ Polynomial.aeval (C (j₀ : K) + X) R := by
      rw [← h_step_36172 φ R, hUV, map_add, map_mul, map_mul]
      exact dvd_add (dvd_mul_of_dvd_right h_step_35558 _) (dvd_mul_of_dvd_right hNB _)
    exact (poly_le_of_power_series_aeval_lem _ h_step_12408 hN).trans h_step_29834
  by_cases h1 : A.degreeOf 1 = 0
  · exfalso
    obtain ⟨R, h_step_51560, rfl⟩ := mvpoly_poly_le_lem_63 h1
    have hR : R ≠ 0 := by
      rintro rfl
      simp at hA
    rw [h_step_36172] at hdvd
    have := poly_le_of_power_series_aeval_lem _ hR hdvd
    have := aux_sym_8921 0
    nlinarith
  have hpos : 0 < A.degreeOf 1 := Nat.pos_of_ne_zero h1
  have hδ : 1 ≤ δ := hpos.trans_le (aux_sym_8921 1)
  have h_step_43492 : ¬ (X : K⟦X⟧) ^ (2 * δ * δ + 1) ∣
      mvpolyPowerSeriesAlgHomDef (j₀ : K) φ (MvPolynomial.pderiv 1 A) := by
    intro h
    have := helim hpos (mvpoly_lem_237 hA hpos)
      (fun i => (mvpoly_le_lem_318 i 1 A).trans (aux_sym_8921 i))
      ((pow_dvd_pow _ (by nlinarith)).trans hdvd) h
    omega
  obtain ⟨k, hk, w, hw, ha⟩ := power_series_le_lem h_step_43492
  by_cases hB : A ∣ mvpolyDef_338 A
  · have step : ∀ M, 60 * δ ^ 2 + 1 ≤ M → (X : K⟦X⟧) ^ M ∣ mvpolyPowerSeriesAlgHomDef (j₀ : K) φ A →
        (X : K⟦X⟧) ^ (M + 1) ∣ mvpolyPowerSeriesAlgHomDef (j₀ : K) φ A := by
      intro M hM h_step_5088
      have h_step_24474 : 8 * k + 5 ≤ M := by nlinarith
      obtain ⟨ψ, hψφ, h_step_51863⟩ := aux_lem_16537 (j₀ : K) φ A h_step_5088 (by omega) hw ha
      obtain ⟨w', hw', ha'⟩ : ∃ w' : K⟦X⟧, IsUnit w' ∧
          mvpolyPowerSeriesAlgHomDef (j₀ : K) ψ (MvPolynomial.pderiv 1 A) = X ^ k * w' := by
        obtain ⟨r, hr⟩ := power_series_of_mvpoly_lem (j₀ : K) hψφ (MvPolynomial.pderiv 1 A)
        refine ⟨w + X ^ (M - k - k) * r, ?_, ?_⟩
        · rw [PowerSeries.isUnit_iff_constantCoeff] at hw ⊢
          have : M - k - k ≠ 0 := by omega
          simpa [map_add, map_mul, map_pow, constantCoeff_X, zero_pow this] using hw
        · have e : (X : K⟦X⟧) ^ (M - k) = X ^ k * X ^ (M - k - k) := by
            rw [← pow_add]; congr 1; omega
          rw [e] at hr
          linear_combination hr + ha
      have happ := mvpoly_power_series_lem_2 A (j₀ : K) ψ h_step_51863
      obtain ⟨aux_sym_2031, h_step_4739⟩ := hB
      have h_step_40836 : (X : K⟦X⟧) ^ (2 * (M - k)) ∣ mvpolyPowerSeriesAlgHomDef (j₀ : K) ψ (mvpolyDef_338 A) := by
        rw [h_step_4739, map_mul]
        exact dvd_mul_of_dvd_left h_step_51863 _
      have aux_sym_10106 : (X : K⟦X⟧) ^ (2 * (M - k) - 3) ∣ (X ^ k * w') ^ 6 * powerSeriesDef_26 (j₀ : K) ψ := by
        rw [← ha']
        have := dvd_add happ ((pow_dvd_pow X (Nat.sub_le _ 3)).trans h_step_40836)
        simpa using this
      have h_step_45274 : (X : K⟦X⟧) ^ (2 * (M - k) - 3 - 6 * k) ∣ powerSeriesDef_26 (j₀ : K) ψ := by
        have e1 : 2 * (M - k) - 3 = 6 * k + (2 * (M - k) - 3 - 6 * k) := by omega
        rw [e1, pow_add, mul_pow, ← pow_mul, mul_comm k 6, mul_assoc] at aux_sym_10106
        have h_step_25839 := (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp aux_sym_10106
        exact ((hw'.pow 6).dvd_mul_left).mp h_step_25839
      have hc := PowerSeries.X_pow_dvd_iff.mp hψφ
      have h0 := hc 0 (by omega)
      have h1 := hc 1 (by omega)
      simp only [map_sub, sub_eq_zero] at h0 h1
      have h_step_43690 : constantCoeff ψ = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply, h0, coeff_zero_eq_constantCoeff_apply, hφ.1]
      have h_step_20810 : coeff 1 ψ = u := by rw [h1, hφ.2.1]
      have huniq := power_series_of_coeff_lem aux_sym_1391 hu hφ.1 hφ.2.1 h_step_43690 h_step_20810 h_step_54887 h_step_45274
      have hdiff := power_series_of_mvpoly_lem (j₀ : K) huniq A
      have hfin : (X : K⟦X⟧) ^ (M + 1) ∣
          mvpolyPowerSeriesAlgHomDef (j₀ : K) ψ A - (mvpolyPowerSeriesAlgHomDef (j₀ : K) ψ A - mvpolyPowerSeriesAlgHomDef (j₀ : K) φ A) :=
        dvd_sub ((pow_dvd_pow X (by omega)).trans h_step_51863) ((pow_dvd_pow X (by omega)).trans hdiff)
      simpa using hfin
    have aux_sym_3246 : ∀ n, (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1 + n) ∣ mvpolyPowerSeriesAlgHomDef (j₀ : K) φ A := by
      intro n
      induction n with
      | zero => simpa using hdvd
      | succ n ih => simpa [add_assoc] using step _ (by omega) ih
    ext n
    have := PowerSeries.X_pow_dvd_iff.mp (aux_sym_3246 n)
    simpa using this n (by omega)
  · have hres := mvpoly_power_series_lem_2 A (j₀ : K) φ hdvd
    rw [h_step_54887, mul_zero, zero_sub, dvd_neg] at hres
    have := helim hpos hB (le_of_mvpoly_lem_22 aux_sym_8921)
      ((pow_dvd_pow X (Nat.sub_le _ 3)).trans hdvd) hres
    have h3 : 3 ≤ 60 * δ ^ 2 + 1 := by nlinarith
    zify [h3] at this
    nlinarith

end AuxNs3019
