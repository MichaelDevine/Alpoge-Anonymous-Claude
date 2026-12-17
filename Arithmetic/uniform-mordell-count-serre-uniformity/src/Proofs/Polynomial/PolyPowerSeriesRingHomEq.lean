module
public import Proofs.Polynomial.PolyPowerSeriesCoeff2

@[expose] public section

namespace AuxNs3019

open PowerSeries

private theorem eq_of_power_series_ring_hom_lem_4 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (φ : R⟦X⟧) : map f (derivative φ) = derivative (map f φ) := by
  ext n
  simp [coeff_derivative]

private theorem eq_of_power_series_ring_hom_lem_3 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (φ : R⟦X⟧) : map f (powerSeriesDef_21 (j₀ : R) φ) = powerSeriesDef_21 (j₀ : S) (map f φ) := by
  simp only [powerSeriesDef_21, map_sub, map_add, map_mul, map_pow, map_ofNat, map_X, map_intCast,
    eq_of_power_series_ring_hom_lem_4]

private theorem poly_power_series_eq_zero_of_aeval_lem (j₀ : ℤ) (p : ℕ → Polynomial ℚ)
    (hp : ∀ (K : Type) [Field K] [CharZero K] (u : K), u ≠ 0 →
      auxDef_9398 (j₀ : K) u (PowerSeries.mk fun n => Polynomial.aeval u (p n))) :
    constantCoeff (PowerSeries.mk p) = 0 ∧ coeff 1 (PowerSeries.mk p) = Polynomial.X ∧
      powerSeriesDef_21 (j₀ : Polynomial ℚ) (PowerSeries.mk p) = 0 := by
  set ι := algebraMap (Polynomial ℚ) (RatFunc ℚ) with h_step_29164
  have hι : Function.Injective ι := RatFunc.algebraMap_injective ℚ
  have aux_sym_1068 : (PowerSeries.mk fun n => Polynomial.aeval (RatFunc.X : RatFunc ℚ) (p n)) =
      map ι (PowerSeries.mk p) := by
    ext n
    rw [coeff_mk, coeff_map, coeff_mk, ← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply,
      Polynomial.aeval_X_left_apply]
  obtain ⟨h0, h1, h2⟩ := hp (RatFunc ℚ) RatFunc.X RatFunc.X_ne_zero
  rw [aux_sym_1068] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · apply hι
    rw [map_zero, ← h0, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      coeff_map]
  · apply hι
    rw [← coeff_map, h1, RatFunc.algebraMap_X]
  · apply map_injective ι hι
    rw [eq_of_power_series_ring_hom_lem_3, map_zero, powerSeriesDef_21, h2 _ _ rfl rfl, sub_self]

private theorem aux_lem_27195 (m : ℕ) :
    auxDef_6202 0 (m + 2) =
      ((2 ^ 25 * 3 ^ 10 * ((m + 1) * (3 * m + 2) * (3 * m + 4)) : ℕ) : ℤ) := by
  simp only [auxDef_6202]
  push_cast
  ring

private theorem aux_lem_8573 (m : ℕ) :
    auxDef_6202 1728 (m + 2) =
      ((2 ^ 23 * 3 ^ 12 * ((m + 1) * (2 * m + 1) * (2 * m + 3)) : ℕ) : ℤ) := by
  simp only [auxDef_6202, show ((1728 : ℤ) = 0) = False by norm_num, reduceIte]
  push_cast
  ring

private theorem aux_lem_6475 (n : ℕ) (hn : 2 ≤ n) : 2 ^ 5 * 3 ^ 3 ∣ 6 * (3 * n + 1).factorial := by
  have h7 : (7 : ℕ).factorial ∣ (3 * n + 1).factorial := Nat.factorial_dvd_factorial (by omega)
  have h_step_31010 : 144 ∣ (7 : ℕ).factorial := by decide
  have : 6 * 144 ∣ 6 * (3 * n + 1).factorial := Nat.mul_dvd_mul_left 6 (h_step_31010.trans h7)
  simpa using this

private theorem aux_lem_33364 (n a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha' : a ≤ 3 * n + 1) (hb' : b ≤ 3 * n + 1) (hc' : c ≤ 3 * n + 1) :
    a * b * c ∣ (6 * (3 * n + 1).factorial) ^ 3 := by
  have hF : (3 * n + 1).factorial ∣ 6 * (3 * n + 1).factorial := dvd_mul_left _ _
  rw [pow_three, ← mul_assoc]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul ((Nat.dvd_factorial ha ha').trans hF)
    ((Nat.dvd_factorial hb hb').trans hF)) ((Nat.dvd_factorial hc hc').trans hF)

private theorem aux_ne_zero_lem_270 (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (N n : ℕ) (hN : 2 ≤ N)
    (h_step_45970 : N ≤ n) : auxDef_6202 j₀ N ≠ 0 ∧
      auxDef_6202 j₀ N ∣ ((6 * (3 * n + 1).factorial : ℕ) : ℤ) ^ 8 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have hb := aux_lem_6475 n (by omega)
  have h5 : (2 ^ 5 * 3 ^ 3) ^ 5 ∣ (6 * (3 * n + 1).factorial) ^ 5 := pow_dvd_pow_of_dvd hb 5
  have hsplit : (6 * (3 * n + 1).factorial) ^ 8 =
      (6 * (3 * n + 1).factorial) ^ 5 * (6 * (3 * n + 1).factorial) ^ 3 := by ring
  rw [← Nat.cast_pow]
  rcases hj with rfl | rfl
  · rw [aux_lem_27195]
    refine ⟨by positivity, Int.natCast_dvd_natCast.mpr ?_⟩
    rw [hsplit]
    refine Nat.mul_dvd_mul (Dvd.dvd.trans ?_ h5)
      (aux_lem_33364 n _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    exact ⟨3 ^ 5, by norm_num⟩
  · rw [aux_lem_8573]
    refine ⟨by positivity, Int.natCast_dvd_natCast.mpr ?_⟩
    rw [hsplit]
    refine Nat.mul_dvd_mul (Dvd.dvd.trans ?_ h5)
      (aux_lem_33364 n _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    exact ⟨2 ^ 2 * 3 ^ 3, by norm_num⟩

private theorem aux_le_lem_450 (n : ℕ) (hn : 2 ≤ n) :
    30240 ≤ 6 * (3 * n + 1).factorial ∧ n + 2 ≤ 6 * (3 * n + 1).factorial := by
  have h7 : (7 : ℕ).factorial ≤ (3 * n + 1).factorial := Nat.factorial_le (by omega)
  have hs : 3 * n + 1 ≤ (3 * n + 1).factorial := Nat.self_le_factorial _
  have : (7 : ℕ).factorial = 5040 := by decide
  constructor <;> omega

private theorem coeff_le_of_poly_power_series_lem (hR : powerSeriesCoeffDef_7) (hW : polyPowerSeriesCoeffDef_2) (hD : polyPowerSeriesCoeffDef_7)
    (j₀ : ℤ) (φ : (Polynomial ℚ)⟦X⟧) (hj : j₀ = 0 ∨ j₀ = 1728) (h0 : constantCoeff φ = 0)
    (h1 : coeff 1 φ = Polynomial.X) (hE : powerSeriesDef_21 (j₀ : Polynomial ℚ) φ = 0) (n : ℕ)
    (hn : 2 ≤ n) : ∀ N, 2 ≤ N → N ≤ n →
      polyDef_191 (6 * (3 * n + 1).factorial) (100 * ((N : ℤ) - 1) - 50) (coeff N φ) := by
  obtain ⟨h_step_59, h_step_38948⟩ := aux_le_lem_450 n hn
  obtain ⟨hmono, -, -, -, -, -, hneg, -, aux_sym_2075, h_step_31342, -, -⟩ :=
    hW (6 * (3 * n + 1).factorial) (by omega)
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro hN h_step_45970
  have hrec := hR (Polynomial ℚ) j₀ φ N hj hN h0
  rw [hE, map_zero, h1] at hrec
  have hB := hD (6 * (3 * n + 1).factorial) N j₀ φ hj hN h_step_59 (by omega) h0 h1
    (fun k hk h_step_47642 => ih k h_step_47642 hk (by omega))
  have heq : Polynomial.C ((auxDef_6202 j₀ N : ℤ) : ℚ) * (Polynomial.X ^ 3 * coeff N φ) =
      -coeff (N + 1) (powerSeriesDef_21 (j₀ : Polynomial ℚ) (trunc N φ : (Polynomial ℚ)⟦X⟧)) := by
    rw [Polynomial.C_eq_intCast]
    linear_combination -hrec
  obtain ⟨h_step_14704, h_step_30822⟩ := aux_ne_zero_lem_270 j₀ hj N n hN h_step_45970
  have aux_sym_5024 := aux_sym_2075 _ 8 _ _ h_step_14704 h_step_30822 (heq ▸ hneg _ _ hB)
  exact hmono _ _ _ (by push_cast; omega) (h_step_31342 _ _ aux_sym_5024)

theorem aux_lem_24060 : auxDef_7890 := by
  intro hR hW hD j₀ p hj _ hp n
  obtain ⟨h0, h1, hE⟩ := poly_power_series_eq_zero_of_aeval_lem j₀ p hp
  have h_step_43708 : 2 ≤ 6 * (3 * n + 1).factorial := by
    have := Nat.factorial_pos (3 * n + 1)
    omega
  obtain ⟨-, aux_sym_6647, hX, -, -, -, -, -, -, -, -, hfin⟩ := hW _ h_step_43708
  have aux_sym_5406 : ∀ a b : ℕ, a ≤ b →
      (6 * (3 * n + 1).factorial) ^ a ≤ (6 * (3 * n + 1).factorial) ^ b :=
    fun a b hab => Nat.pow_le_pow_right (by omega) hab
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
  · have hp0 : p 0 = 0 := by simpa using h0
    obtain ⟨Q, hQ, hQb⟩ := hfin 0 (100 * 0) (p 0) (by rw [hp0]; exact aux_sym_6647 0) (by omega)
    exact ⟨Q, hQ, fun i => (hQb i).trans (aux_sym_5406 _ _ (by omega))⟩
  · have hp1 : p 1 = Polynomial.X := by simpa using h1
    obtain ⟨Q, hQ, hQb⟩ := hfin 0 (100 * 1) (p 1) (by rw [hp1]; exact hX) (by omega)
    exact ⟨Q, hQ, fun i => (hQb i).trans (aux_sym_5406 _ _ (by omega))⟩
  · have h_step_21305 := coeff_le_of_poly_power_series_lem hR hW hD j₀ (PowerSeries.mk p) hj h0 h1 hE n hn n hn le_rfl
    rw [coeff_mk] at h_step_21305
    have h_step_38568 : polyDef_191 (6 * (3 * n + 1).factorial) ((100 * n - 150 : ℕ) : ℤ) (p n) := by
      convert h_step_21305 using 2
      push_cast [Nat.cast_sub (by omega : 150 ≤ 100 * n)]
      ring
    obtain ⟨Q, hQ, hQb⟩ := hfin (100 * n - 150) (100 * n) (p n) h_step_38568 (by omega)
    exact ⟨Q, hQ, fun i => (hQb i).trans (aux_sym_5406 _ _ (by omega))⟩

end AuxNs3019
