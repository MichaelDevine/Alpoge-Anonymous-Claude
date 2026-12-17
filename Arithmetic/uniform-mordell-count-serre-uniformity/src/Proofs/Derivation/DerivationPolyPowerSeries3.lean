module
public import Proofs.Polynomial.PolyPowerSeriesFinset

@[expose] public section

namespace AuxNs3019

open PowerSeries

section h_step_14188

variable {R : Type*} [CommRing R] (s r₁ r₀ c : R) (h_step_33089 : ℕ → R)

private noncomputable def powerSeriesCoeffDef_10 : ℕ → R⟦X⟧
  | 0 => X
  | k + 1 => powerSeriesCoeffDef_10 k + C (-(h_step_33089 (k + 2) *
      coeff (k + 3) (powerSeriesDef_12 s r₁ r₀ c (powerSeriesCoeffDef_10 k)))) * X ^ (k + 2)

private lemma coeff_lem_19 (k : ℕ) :
    powerSeriesCoeffDef_10 s r₁ r₀ c h_step_33089 (k + 1) - powerSeriesCoeffDef_10 s r₁ r₀ c h_step_33089 k =
      C (-(h_step_33089 (k + 2) * coeff (k + 3) (powerSeriesDef_12 s r₁ r₀ c (powerSeriesCoeffDef_10 s r₁ r₀ c h_step_33089 k)))) *
        X ^ (k + 2) := by
  rw [powerSeriesCoeffDef_10]; ring

private lemma aux_lem_11372 {k l : ℕ} (h : k ≤ l) :
    X ^ (k + 2) ∣ powerSeriesCoeffDef_10 s r₁ r₀ c h_step_33089 l - powerSeriesCoeffDef_10 s r₁ r₀ c h_step_33089 k := by
  induction l, h using Nat.le_induction with
  | base => simp
  | succ l aux_sym_8910 ih =>
    have e : powerSeriesCoeffDef_10 s r₁ r₀ c h_step_33089 (l + 1) - powerSeriesCoeffDef_10 s r₁ r₀ c h_step_33089 k =
        (powerSeriesCoeffDef_10 s r₁ r₀ c h_step_33089 (l + 1) - powerSeriesCoeffDef_10 s r₁ r₀ c h_step_33089 l) +
          (powerSeriesCoeffDef_10 s r₁ r₀ c h_step_33089 l - powerSeriesCoeffDef_10 s r₁ r₀ c h_step_33089 k) := by ring
    rw [e, coeff_lem_19]
    exact dvd_add (Dvd.dvd.mul_left (pow_dvd_pow X (by omega)) _) ih

private lemma aux_lem_17903 (k : ℕ) : X ^ 2 ∣ powerSeriesCoeffDef_10 s r₁ r₀ c h_step_33089 k - X := by
  have := aux_lem_11372 s r₁ r₀ c h_step_33089 (Nat.zero_le k)
  simpa [powerSeriesCoeffDef_10] using this

private lemma of_power_series_lem_3 {ψ : R⟦X⟧} (h : X ^ 2 ∣ ψ - X) : X ∣ ψ := by
  have : ψ = (ψ - X) + X := by ring
  rw [this]
  exact dvd_add ((dvd_pow_self X two_ne_zero).trans h) (dvd_refl X)

private lemma coeff_eq_zero_of_power_series_lem {ψ : R⟦X⟧} (h : X ^ 2 ∣ ψ - X) :
    constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 := by
  rw [X_pow_dvd_iff] at h
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  simp only [map_sub, coeff_zero_eq_constantCoeff_apply, constantCoeff_X, sub_zero,
    coeff_one_X] at h0 h1
  exact ⟨h0, sub_eq_zero.1 h1⟩

variable (hL : ∀ n, 2 ≤ n → auxDef_10118 s r₀ n * h_step_33089 n = 1)
include hL

private lemma aux_lem_1799 (k : ℕ) :
    X ^ (k + 3) ∣ powerSeriesDef_12 s r₁ r₀ c (powerSeriesCoeffDef_10 s r₁ r₀ c h_step_33089 k) := by
  induction k with
  | zero => simpa [powerSeriesCoeffDef_10] using aux_lem_737 s r₁ r₀ c
  | succ k ih =>
    obtain ⟨h0, h1⟩ := coeff_eq_zero_of_power_series_lem (aux_lem_17903 s r₁ r₀ c h_step_33089 k)
    set A := powerSeriesCoeffDef_10 s r₁ r₀ c h_step_33089 k
    set δ := -(h_step_33089 (k + 2) * coeff (k + 3) (powerSeriesDef_12 s r₁ r₀ c A))
    have hA : powerSeriesCoeffDef_10 s r₁ r₀ c h_step_33089 (k + 1) = A + C δ * X ^ (k + 2) := by
      rw [powerSeriesCoeffDef_10]
    have hd := of_power_series_lem_10 s r₁ r₀ c
      (of_power_series_lem_3 (aux_lem_17903 s r₁ r₀ c h_step_33089 (k + 1)))
      (of_power_series_lem_3 (aux_lem_17903 s r₁ r₀ c h_step_33089 k)) (k + 2)
      (by rw [coeff_lem_19]; exact Dvd.intro_left _ rfl)
    rw [X_pow_dvd_iff] at ih hd ⊢
    intro m hm
    rcases Nat.lt_or_ge m (k + 3) with hm' | hm'
    · have := hd m hm'
      rw [map_sub, ih m hm', sub_zero] at this
      exact this
    · have aux_sym_1068 : m = k + 3 := by omega
      subst aux_sym_1068
      rw [hA, show k + 1 + 2 = k +    2 + 1 by ring,
        coeff_of_power_series_lem_2 s r₁ r₀               c h0 h1 (by omega) δ]
      simp only [δ]
      have := hL (k + 2) (by omega)
      linear_combination (-(coeff     (k + 2 + 1) (powerSeriesDef_12 s r₁ r₀ c A))) * this


private noncomputable def powerSeriesCoeffDef_6 : R⟦X⟧ :=
  PowerSeries.mk fun n => coeff n (powerSeriesCoeffDef_10 s r₁ r₀ c h_step_33089 n)

omit hL in
private lemma aux_lem_29868 (k : ℕ) :
    X ^ (k + 2) ∣ powerSeriesCoeffDef_6 s r₁ r₀ c h_step_33089 - powerSeriesCoeffDef_10 s r₁ r₀ c h_step_33089 k := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, powerSeriesCoeffDef_6, coeff_mk, sub_eq_zero]
  rcases le_total m k with h | h
  · have := aux_lem_11372 s r₁ r₀ c h_step_33089 h
    rw [X_pow_dvd_iff] at this
    exact (sub_eq_zero.1 (by simpa using this m (by omega))).symm
  · have := aux_lem_11372 s r₁ r₀ c h_step_33089 h
    rw [X_pow_dvd_iff] at this
    exact sub_eq_zero.1 (by simpa using this m (by omega))

omit hL in
private lemma aux_lem_29029 : X ^ 2 ∣ powerSeriesCoeffDef_6 s r₁ r₀ c h_step_33089 - X := by
  have h := dvd_add (aux_lem_29868 s r₁ r₀ c h_step_33089 0) (aux_lem_17903 s r₁ r₀ c h_step_33089 0)
  simpa using h

private lemma aux_eq_zero_lem_232 : powerSeriesDef_12 s r₁ r₀ c (powerSeriesCoeffDef_6 s r₁ r₀ c h_step_33089) = 0 := by
  ext m
  have hd := of_power_series_lem_10 s r₁ r₀ c (of_power_series_lem_3 (aux_lem_29029 s r₁ r₀ c h_step_33089))
    (of_power_series_lem_3 (aux_lem_17903 s r₁ r₀ c h_step_33089 m)) (m + 2) (aux_lem_29868 s r₁ r₀ c h_step_33089 m)
  have ha := aux_lem_1799 s r₁ r₀ c h_step_33089 hL m
  rw [X_pow_dvd_iff] at hd ha
  have := hd m (by omega)
  rw [map_sub, ha m (by omega), sub_zero] at this
  rw [map_zero]; exact this

private lemma eq_of_power_series_lem_27 {ψ φ : R⟦X⟧} (hψ : X ^ 2 ∣ ψ - X) (hφ : X ^ 2 ∣ φ - X)
    (h_step_11656 : powerSeriesDef_12 s r₁ r₀ c ψ = 0) (h_step_34247 : powerSeriesDef_12 s r₁ r₀ c φ = 0) : ψ = φ := by
  have key : ∀ n, X ^ (n + 2) ∣ ψ - φ := by
    intro n
    induction n with
    | zero =>
      have : ψ - φ = (ψ - X) - (φ - X) := by ring
      rw [this]; exact dvd_sub hψ hφ
    | succ n ih =>
      set δ := coeff (n + 2) (ψ - φ)
      obtain ⟨h0, h1⟩ := coeff_eq_zero_of_power_series_lem hφ
      have hφ' : X ^ 2 ∣ (φ + C δ * X ^ (n + 2)) - X := by
        have : (φ + C δ * X ^ (n + 2)) - X = (φ - X) + C δ * X ^ 2 * X ^ n := by ring
        rw [this]; exact dvd_add hφ (Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _)
      have h_step_18966 : X ^ (n + 2 + 1) ∣ ψ - (φ + C δ * X ^ (n + 2)) := by
        rw [X_pow_dvd_iff] at ih ⊢
        intro m hm
        rcases Nat.lt_or_ge m (n + 2) with h | h
        · have := ih m h
          simp only [map_sub, map_add, coeff_C_mul_X_pow] at this ⊢
          rw [ite_eq_right (by omega)]; simpa using this
        · have hm' : m = n + 2 := by omega
          rw [hm', map_sub, map_add, coeff_C_mul_X_pow, ite_eq_left rfl]
          simp only [δ, map_sub]
          ring
      have hd := of_power_series_lem_10 s r₁ r₀ c (of_power_series_lem_3 hψ) (of_power_series_lem_3 hφ') _ h_step_18966
      rw [X_pow_dvd_iff] at hd
      have h3 := hd (n + 2 + 1) (by omega)
      rw [map_sub, h_step_11656, coeff_of_power_series_lem_2 s r₁ r₀ c h0 h1 (by omega) δ, h_step_34247] at h3
      simp only [map_zero, zero_sub, zero_add, neg_eq_zero] at h3
      have hδ : δ = 0 := by
        have := hL (n + 2) (by omega)
        linear_combination (h_step_33089 (n + 2)) * h3 - δ * this
      rw [X_pow_dvd_iff] at ih ⊢
      intro m hm
      rcases Nat.lt_or_ge m (n + 2) with h | h
      · exact ih m h
      · have hm' : m = n + 2 := by omega
        subst hm'; exact hδ
  ext m
  have := key m
  rw [X_pow_dvd_iff] at this
  exact sub_eq_zero.1 (by simpa using this m (by omega))

end h_step_14188


section Map

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma eq_of_power_series_ring_hom_lem_2 (f : R →+* S) (ψ : R⟦X⟧) :
    d⁄dX (map f ψ) = map f (d⁄dX ψ) := by
  ext n; simp [coeff_derivative, coeff_map]

private lemma eq_of_power_series_ring_hom_lem_3 (f : R →+* S) (s r₁ r₀ c : R) (ψ : R⟦X⟧) :
    map f (powerSeriesDef_12 s r₁ r₀ c ψ) = powerSeriesDef_12 (f s) (f r₁) (f r₀) (f c) (map f ψ) := by
  simp only [powerSeriesDef_12, map_mul, map_add, map_sub, map_pow, eq_of_power_series_ring_hom_lem_2, map_X, map_C,
    map_ofNat]

private lemma of_power_series_ring_hom_lem_2 (f : R →+* S) {k : ℕ} {ψ : R⟦X⟧} (h : X ^ k ∣ ψ) :
    X ^ k ∣ map f ψ := by
  simpa [map_pow, map_X] using map_dvd (map f) h

end Map

private lemma eq_of_power_series_lem_20 {K : Type*} [CommRing K] (u : K) (f : K⟦X⟧) :
    d⁄dX (C u * f) = C u * d⁄dX f := by
  rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]

private lemma of_power_series_lem_9 (K : Type) [Field K] {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) (u : K)
    (ψ x y φ : K⟦X⟧) (hφ : φ = C u * ψ) (hx : x = C (j₀ : K) + X) (hy : y = C (j₀ : K) + φ) :
    (2 * d⁄dX φ * d⁄dX (d⁄dX (d⁄dX φ)) - 3 * d⁄dX (d⁄dX φ) ^ 2) *
        (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      d⁄dX φ ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
      d⁄dX φ ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) =
    C (u ^ 4) * powerSeriesDef_12 (2 * (j₀ : K) - 1728) (2 * (j₀ : K) - 1968)
      ((j₀ : K) ^ 2 - 1968 * (j₀ : K) + 2654208) u ψ := by
  subst hφ hx hy
  simp only [eq_of_power_series_lem_20, powerSeriesDef_12]
  rcases hj with rfl | rfl <;>
    simp only [Int.cast_zero, Int.cast_ofNat, map_zero, map_sub, map_mul, map_pow, map_add,
      map_ofNat] <;> ring

private lemma poly_coeff_eq_zero_lem_12 {s r₁ r₀ : ℚ} (q : ℕ → ℚ) (k : ℕ) :
    ∀ m i, m ≤ i → (coeff m (powerSeriesCoeffDef_10 (Polynomial.C s) (Polynomial.C r₁) (Polynomial.C r₀)
      Polynomial.X (fun n => Polynomial.C (q n)) k)).coeff i = 0 := by
  induction k with
  | zero =>
    intro m i hmi
    rw [powerSeriesCoeffDef_10, coeff_X]
    split_ifs with h
    · subst h; rw [Polynomial.coeff_one, ite_eq_right (by omega)]
    · simp
  | succ k ih =>
    intro m i hmi
    rw [powerSeriesCoeffDef_10, map_add, coeff_C_mul_X_pow, Polynomial.coeff_add, ih m i hmi, zero_add]
    split_ifs with h
    · subst h
      rw [Polynomial.coeff_neg, Polynomial.coeff_C_mul,
        poly_coeff_eq_zero_of_power_series_lem (hψ := ih) (k + 3) i (by omega), mul_zero, neg_zero]
    · simp

private lemma aux_lt_lem_1206 {s r₀ : ℚ} (hs : s ≠ 0) (hr : 0 < r₀) {n : ℕ} (hn : 2 ≤ n) :
    0 < auxDef_10118 s r₀ n := by
  have h2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
  have h0 : (0 : ℚ) ≤ (n : ℚ) * ((n : ℚ) - 2) := mul_nonneg (by linarith) (by linarith)
  have h3 := mul_nonneg h0 (sq_nonneg s)
  unfold auxDef_10118
  exact mul_pos (mul_pos (by positivity) h1) (by linarith)

private lemma aux_ne_zero_lem_730 {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) {n : ℕ} (hn : 2 ≤ n) :
    auxDef_10118 (2 * (j₀ : ℚ) - 1728) ((j₀ : ℚ) ^ 2 - 1968 * j₀ + 2654208) n ≠ 0 := by
  refine (aux_lt_lem_1206 ?_ ?_ hn).ne'
  · rcases hj with rfl | rfl <;> norm_num
  · rcases hj with rfl | rfl <;> norm_num

theorem aux_lem_29380 : polyPowerSeriesCoeffDef_8 := by
  intro j₀ hj
  set sq : ℚ := 2 * (j₀ : ℚ) - 1728 with hsq
  set h_step_35249 : ℚ := 2 * (j₀ : ℚ) - 1968 with h_step_8912
  set h_step_4053 : ℚ := (j₀ : ℚ) ^ 2 - 1968 * j₀ + 2654208 with h_step_52363
  set q : ℕ → ℚ := fun n => (auxDef_10118 sq h_step_4053 n)⁻¹ with hq
  have h_step_10133 : ∀ n, auxDef_10118 (Polynomial.C sq) (Polynomial.C h_step_4053) n =
      Polynomial.C (auxDef_10118 sq h_step_4053 n) := by
    intro n
    simp only [auxDef_10118, map_mul, map_sub, map_pow, map_add, map_natCast, map_ofNat, map_one]
  have hL : ∀ n, 2 ≤ n → auxDef_10118 (Polynomial.C sq) (Polynomial.C h_step_4053) n *
      Polynomial.C (q n) = 1 := by
    intro n hn
    rw [h_step_10133, ← map_mul, hq, mul_inv_cancel₀ (aux_ne_zero_lem_730 hj hn), map_one]
  set S := powerSeriesCoeffDef_6 (Polynomial.C sq) (Polynomial.C h_step_35249) (Polynomial.C h_step_4053) Polynomial.X
    (fun n => Polynomial.C (q n)) with hS
  refine ⟨fun n => Polynomial.X * coeff n S, fun n => ?_, ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Polynomial.coeff_X_mul, hS, powerSeriesCoeffDef_6, coeff_mk]
    exact poly_coeff_eq_zero_lem_12 q n n N (by omega)
  · intro K _ _ u φ hu
    set f : Polynomial ℚ →+* K := (Polynomial.aeval u).toRingHom with hf
    set h_step_17149 := map f S with h_step_22824
    have hfC : ∀ a : ℚ, f (Polynomial.C a) = (a : K) := by
      intro a; simp [hf, Polynomial.aeval_C]
    have hfX : f Polynomial.X = u := by simp [hf]
    have hKsub : X ^ 2 ∣ h_step_17149 - X := by
      have := of_power_series_ring_hom_lem_2 f (aux_lem_29029 (Polynomial.C sq) (Polynomial.C h_step_35249)
        (Polynomial.C h_step_4053) Polynomial.X (fun n => Polynomial.C (q n)))
      simpa [map_sub, map_X] using this
    set aux_sym_9204 : K := 2 * (j₀ : K) - 1728 with hsK
    set h_step_6209 : K := 2 * (j₀ : K) - 1968 with h_step_51925
    set h_step_41555 : K := (j₀ : K) ^ 2 - 1968 * (j₀ : K) + 2654208 with h_step_30723
    have aux_sym_9274 : f (Polynomial.C sq) = aux_sym_9204 := by rw [hfC]; push_cast [hsq, hsK]; ring
    have h_step_41628 : f (Polynomial.C h_step_35249) = h_step_6209 := by rw [hfC]; push_cast [h_step_8912, h_step_51925]; ring
    have h_step_37340 : f (Polynomial.C h_step_4053) = h_step_41555 := by rw [hfC]; push_cast [h_step_52363, h_step_30723]; ring
    have h_step_23840 : powerSeriesDef_12 aux_sym_9204 h_step_6209 h_step_41555 u h_step_17149 = 0 := by
      have := congrArg (map f) (aux_eq_zero_lem_232 (Polynomial.C sq) (Polynomial.C h_step_35249)
        (Polynomial.C h_step_4053) Polynomial.X (fun n => Polynomial.C (q n)) hL)
      rw [eq_of_power_series_ring_hom_lem_3, map_zero, aux_sym_9274, h_step_41628, h_step_37340, hfX] at this
      exact this
    have hLK : ∀ n, 2 ≤ n → auxDef_10118 aux_sym_9204 h_step_41555 n * (q n : K) = 1 := by
      intro n hn
      have e : auxDef_10118 aux_sym_9204 h_step_41555 n = ((auxDef_10118 sq h_step_4053 n : ℚ) : K) := by
        rw [← aux_sym_9274, ← h_step_37340, hfC, hfC]; simp [auxDef_10118]
      rw [e, hq]
      simp only [Rat.cast_inv]
      exact mul_inv_cancel₀ (Rat.cast_ne_zero.2 (aux_ne_zero_lem_730 hj hn))
    have huniq := fun {ψ} (h1 : X ^ 2 ∣ ψ - X) (h2 : powerSeriesDef_12 aux_sym_9204 h_step_6209 h_step_41555 u ψ = 0) =>
      eq_of_power_series_lem_27 aux_sym_9204 h_step_6209 h_step_41555 u (fun n => (q n : K)) hLK h1 hKsub h2 h_step_23840
    have hcoeff : ∀ n, Polynomial.aeval u (Polynomial.X * coeff n S) = coeff n (C u * h_step_17149) := by
      intro n; simp [coeff_C_mul, h_step_22824, coeff_map, hf]
    simp only [hcoeff]
    have aux_sym_8179 : (C (u ^ 4) : K⟦X⟧) ≠ 0 := by
      intro h; apply hu
      have := congrArg (coeff 0) h
      simpa using this
    constructor
    · rintro ⟨h0, h1, heq⟩
      set ψ := C u⁻¹ * φ with hψ
      have hφ : φ = C u * ψ := by
        rw [hψ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul]
      have h_step_45035 : powerSeriesDef_12 aux_sym_9204 h_step_6209 h_step_41555 u ψ = 0 := by
        have e := of_power_series_lem_9 K hj u ψ _ _ φ hφ rfl rfl
        rw [heq _ _ rfl rfl, sub_self] at e
        exact (mul_eq_zero.1 e.symm).resolve_left aux_sym_8179
      have hsub : X ^ 2 ∣ ψ - X := by
        rw [X_pow_dvd_iff]
        intro m hm
        interval_cases m
        · simp [hψ, h0]
        · simp [hψ, coeff_C_mul, h1, hu]
      rw [hφ, huniq hsub h_step_45035]
      intro n; rfl
    · intro h
      have hφ : φ = C u * h_step_17149 := by ext n; exact h n
      obtain ⟨h0, h1⟩ := coeff_eq_zero_of_power_series_lem hKsub
      refine ⟨by rw [hφ, map_mul, h0, mul_zero], by rw [hφ, coeff_C_mul, h1, mul_one], ?_⟩
      intro x y hx hy
      have e := of_power_series_lem_9 K hj u h_step_17149 x y φ hφ hx hy
      rw [h_step_23840, mul_zero] at e
      exact sub_eq_zero.1 e

end AuxNs3019
