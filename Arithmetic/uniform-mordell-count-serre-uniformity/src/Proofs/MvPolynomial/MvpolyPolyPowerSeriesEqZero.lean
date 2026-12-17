module
public import Proofs.NumberField.NumberFieldMvpolyPoly105
public import Proofs.MvPolynomial.MvpolyPolyPowerSeries12

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real PowerSeries Matrix MvpolyPolyNs40

private theorem eq_zero_of_poly_aeval_lem_5 {K : Type} [Field K] [CharZero K] (mp : Polynomial ℤ)
    (aux_sym_8683 : ∀ r : ℚ, Polynomial.aeval r mp ≠ 0) (θ : K) (hθ : Polynomial.aeval θ mp = 0)
    (x y : ℚ) (h : (x : K) + y * θ = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy
    simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at h
    exact ⟨h, rfl⟩
  · exfalso
    have h_step_14683 : θ = algebraMap ℚ K (-x / y) := by
      have hy' : (y : K) ≠ 0 := Rat.cast_ne_zero.mpr hy
      rw [eq_ratCast]
      push_cast
      field_simp
      linear_combination h
    rw [h_step_14683, Polynomial.aeval_algebraMap_apply] at hθ
    exact aux_sym_8683 _ ((FaithfulSMul.algebraMap_eq_zero_iff ℚ K).mp hθ)

private theorem aux_le_lem_2989 (h m M : ℕ) (hh : h ≤ 3) (hm : m < M) : h * m + 1 ≤ 10 * M := by
  have : h * m ≤ 3 * m := Nat.mul_le_mul_right m hh
  omega

private noncomputable def polyCoeffDef_29 (P : ℕ → Polynomial ℤ) (M : ℕ) (j₀ : ℤ) (p h : ℕ) (a b : ℤ)
    (mp : Polynomial ℤ) (D i m : ℕ) (k : Fin (D + 1) × Fin (D + 1)) : ℤ :=
  (polyFinsetCoeffDef_20 p h a b (polyCoeffDef_48 P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m) m %ₘ mp).coeff i

private theorem poly_aeval_lem_5 (P : ℕ → Polynomial ℤ) (hPdeg : ∀ n, (P n).natDegree ≤ n)
    (j₀ : ℤ) (mp : Polynomial ℤ) (hmp : mp.Monic) (h_step_42562 : mp.natDegree = 2)
    (h p : ℕ) (a b : ℤ) (D M m : ℕ) (c : Fin (D + 1) × Fin (D + 1) → ℚ)
    {K : Type} [Field K] [CharZero K] (θ : K) (hθ : Polynomial.aeval θ mp = 0)
    (hp : (p : K) ≠ 0) :
    (p : K) ^ (h * m) * ∑ k, (c k : K) *
        Polynomial.aeval (((a : K) + b * θ) ^ (2 * h) / (p : K) ^ h)
          (polyCoeffDef_48 P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m) =
      ((∑ k, (polyCoeffDef_29 P M j₀ p h a b mp D 0 m k : ℚ) * c k : ℚ) : K) +
        ((∑ k, (polyCoeffDef_29 P M j₀ p h a b mp D 1 m k : ℚ) * c k : ℚ) : K) * θ := by
  rw [Finset.mul_sum]
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, poly_aeval_lem_14 p h a b _ m (poly_le_lem_145 P hPdeg M j₀ _ m) θ hp,
    poly_coeff_eq_lem_7 mp _ hmp h_step_42562 θ hθ, polyCoeffDef_29, polyCoeffDef_29]
  ring

private theorem mvpoly_poly_iff_of_complex_lem (P : ℕ → Polynomial ℤ)
    (hPdeg : ∀ n, (P n).natDegree ≤ n)
    (h_step_35205 : ∀ n i, ((P n).coeff i).natAbs ≤ (6 * (3 * n + 1).factorial) ^ (200 * n))
    (j₀ : ℤ) (aux_sym_1391 : |j₀| ≤ 1728)
    (hP : ∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), u ≠ 0 →
      (auxDef_9398 (j₀ : K) u φ ↔ ∀ n, ((6 * (3 * n + 1).factorial : ℕ) : K) ^ (100 * n) * coeff n φ =
        Polynomial.aeval u (P n)))
    (mp : Polynomial ℤ) (hmp : mp.Monic) (h_step_42562 : mp.natDegree = 2)
    (aux_sym_8683 : ∀ r : ℚ, Polynomial.aeval r mp ≠ 0)
    (h_step_10021 : ℂ) (h_step_5732 : Polynomial.aeval h_step_10021 mp = 0) (h_step_24775 : 1 / 2 ≤ |h_step_10021.im|) (h_step_33977 : ‖h_step_10021‖ = 1)
    (h : ℕ) (hh : h ≤ 3) (p : ℕ) (hp : 2 ^ 2 ^ 160 ≤ p) (a b : ℤ)
    (hab : ‖(a : ℂ) + b * h_step_10021‖ ^ 2 = p) (D M : ℕ) (hD : D ≤ 10 ^ 9) (hM : M ≤ 10 ^ 16) :
    ∃ α β : ℕ → Fin (D + 1) × Fin (D + 1) → ℤ,
      (∀ m < M, ∀ k, |(α m k : ℝ)| ≤ (p : ℝ) ^ (10 * M) ∧ |(β m k : ℝ)| ≤ (p : ℝ) ^ (10 * M)) ∧
      ∀ c : Fin (D + 1) × Fin (D + 1) → ℚ,
        ((∀ m < M, ∑ k, (α m k : ℚ) * c k = 0 ∧ ∑ k, (β m k : ℚ) * c k = 0) ↔
          ∀ (K : Type) [Field K] [CharZero K] (θ : K) (φ : K⟦X⟧), Polynomial.aeval θ mp = 0 →
            auxDef_9398 (j₀ : K) (((a : K) + b * θ) ^ (2 * h) / (p : K) ^ h) φ →
              (X : K⟦X⟧) ^ M ∣
                MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (mvpolySumDef_24 D c)) := by
  classical
  have h_step_27707 : 3 * aux_sym_7799 M ^ (2 * D) ≤ p := le_trans (aux_le_lem_973 M D hM hD) hp
  have h_step_55140 : 1 ≤ p := le_trans (Nat.succ_le_of_lt (by unfold aux_sym_7799; positivity)) h_step_27707
  have hpn : p ≠ 0 := Nat.pos_iff_ne_zero.mp h_step_55140
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast h_step_55140
  have h_step_20161 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpn
  have h_step_2824 : ‖((a : ℂ) + b * h_step_10021) ^ (2 * h) / (p : ℂ) ^ h‖ = 1 := by
    rw [norm_div, norm_pow, norm_pow, pow_mul, hab, Complex.norm_natCast]
    exact div_self (pow_ne_zero _ (by exact_mod_cast hpn))
  refine ⟨polyCoeffDef_29 P M j₀ p h a b mp D 0, polyCoeffDef_29 P M j₀ p h a b mp D 1, ?_, ?_⟩
  · intro m hm k
    have hW := poly_norm_le_of_complex_lem_5 P hPdeg h_step_35205 M j₀ aux_sym_1391 D ((k.1 : ℕ), (k.2 : ℕ))
      (Nat.lt_succ_iff.mp k.1.isLt) (Nat.lt_succ_iff.mp k.2.isLt) m hm _ h_step_2824
    have hR := poly_aeval_lem_14 p h a b (polyCoeffDef_48 P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m) m
      (poly_le_lem_145 P hPdeg M j₀ _ m) h_step_10021 h_step_20161
    obtain ⟨h0, h1⟩ := poly_norm_le_of_complex_lem_7 mp
      (polyFinsetCoeffDef_20 p h a b (polyCoeffDef_48 P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m) m) hmp h_step_42562 h_step_10021 h_step_5732
      h_step_24775 h_step_33977
    have h3 : (3 : ℝ) * (aux_sym_7799 M : ℝ) ^ (2 * D) ≤ p := by
      exact_mod_cast h_step_27707
    have aux_sym_4200 : h * m + 1 ≤ 10 * M := aux_le_lem_2989 h m M hh hm
    have hnorm : 3 * ‖Polynomial.aeval h_step_10021
        (polyFinsetCoeffDef_20 p h a b (polyCoeffDef_48 P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m) m)‖ ≤
        (p : ℝ) ^ (10 * M) := by
      rw [← hR, norm_mul, norm_pow, Complex.norm_natCast]
      calc 3 * ((p : ℝ) ^ (h * m) * ‖Polynomial.aeval (((a : ℂ) + b * h_step_10021) ^ (2 * h) / (p : ℂ) ^ h)
              (polyCoeffDef_48 P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m)‖)
            ≤ (p : ℝ) ^ (h * m) * (3 * (aux_sym_7799 M : ℝ) ^ (2 * D)) := by
              rw [mul_left_comm]
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ (p : ℝ) ^ (h * m) * p := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (p : ℝ) ^ (h * m + 1) := by ring
        _ ≤ (p : ℝ) ^ (10 * M) := pow_le_pow_right₀ hp1 aux_sym_4200
    exact ⟨h0.trans hnorm, h1.trans hnorm⟩
  · intro c
    constructor
    · intro hrows K _ _ θ φ hθ h_step_38998
      have h_step_48447 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hpn
      have h_step_6154 : (a : K) + b * θ ≠ 0 := by
        intro h0
        obtain ⟨ha, hb⟩ := eq_zero_of_poly_aeval_lem_5 mp aux_sym_8683 θ hθ (a : ℚ) (b : ℚ) (by simpa using h0)
        have ha' : a = 0 := by exact_mod_cast ha
        have hb' : b = 0 := by exact_mod_cast hb
        have hp0 : ((p : ℕ) : ℝ) = 0 := by rw [← hab, ha', hb']; simp
        exact hpn (by exact_mod_cast hp0)
      have hu : ((a : K) + b * θ) ^ (2 * h) / (p : K) ^ h ≠ 0 :=
        div_ne_zero (pow_ne_zero _ h_step_6154) (pow_ne_zero _ h_step_48447)
      have aux_sym_4336 := (hP K _ φ hu).mp h_step_38998
      rw [mvpoly_poly_iff_of_coeff_lem P M D j₀ _ φ (fun n _ => aux_sym_4336 n) c]
      intro m hm
      have h_step_2030 := poly_aeval_lem_5 P hPdeg j₀ mp hmp h_step_42562 h p a b D M m c θ hθ h_step_48447
      rw [(hrows m hm).1, (hrows m hm).2, Rat.cast_zero, zero_mul, add_zero] at h_step_2030
      exact (mul_eq_zero.mp h_step_2030).resolve_left (pow_ne_zero _ h_step_48447)
    · intro aux_sym_3246 m hm
      have huc : ((a : ℂ) + b * h_step_10021) ^ (2 * h) / (p : ℂ) ^ h ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at h_step_2824
        exact zero_ne_one h_step_2824
      have h_step_38998 : auxDef_9398 (j₀ : ℂ) (((a : ℂ) + b * h_step_10021) ^ (2 * h) / (p : ℂ) ^ h)
          (PowerSeries.mk fun n => Polynomial.aeval (((a : ℂ) + b * h_step_10021) ^ (2 * h) / (p : ℂ) ^ h)
            (P n) / ((6 * (3 * n + 1).factorial : ℕ) : ℂ) ^ (100 * n)) := by
        rw [hP ℂ _ _ huc]
        intro n
        rw [PowerSeries.coeff_mk, mul_div_cancel₀]
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by positivity))
      have aux_sym_4336 := (hP ℂ _ _ huc).mp h_step_38998
      have hdvd := aux_sym_3246 ℂ h_step_10021 _ h_step_5732 h_step_38998
      rw [mvpoly_poly_iff_of_coeff_lem P M D j₀ _ _ (fun n _ => aux_sym_4336 n) c] at hdvd
      have h_step_2030 := poly_aeval_lem_5 P hPdeg j₀ mp hmp h_step_42562 h p a b D M m c h_step_10021 h_step_5732 h_step_20161
      rw [hdvd m hm, mul_zero] at h_step_2030
      exact eq_zero_of_poly_aeval_lem_5 mp aux_sym_8683 h_step_10021 h_step_5732 _ _ h_step_2030.symm

private theorem poly_power_series_iff_of_prime_lem (h_step_24403 : primeDef_83) (p : ℕ) (hp : p.Prime) (a b : ℤ)
    (hab : a ^ 2 + b ^ 2 = p) (Φ : ∀ (K : Type) [Field K] [CharZero K], K → K⟦X⟧ → Prop) :
    (∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), auxDef_1142 p 1728 u →
        auxDef_9398 ((1728 : ℤ) : K) u φ → Φ K u φ) ↔
      ∀ (K : Type) [Field K] [CharZero K] (θ : K) (φ : K⟦X⟧),
        Polynomial.aeval θ (Polynomial.X ^ 2 + 1 : Polynomial ℤ) = 0 →
        auxDef_9398 ((1728 : ℤ) : K) (((a : K) + b * θ) ^ (2 * 2) / (p : K) ^ 2) φ →
          Φ K (((a : K) + b * θ) ^ (2 * 2) / (p : K) ^ 2) φ := by
  have h_step_48447 : ∀ (K : Type) [Field K] [CharZero K], (p : K) ≠ 0 := fun K _ _ => by
    exact_mod_cast hp.ne_zero
  constructor
  · intro H K _ _ θ φ hθ hφ
    refine H K _ φ ⟨a, b, θ, Or.inl ⟨rfl, by simpa using hθ, hab, ?_⟩⟩ hφ
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (h_step_48447 K))]
  · intro H K _ _ u φ hu hφ
    obtain ⟨a', b', θ, hc⟩ := hu
    rcases hc with ⟨-, hθ, hab', hu⟩ | ⟨h0, -⟩
    swap
    · norm_num at h0
    have h_step_55355 : (a : K) ^ 2 + (b : K) ^ 2 = p := by exact_mod_cast hab
    have h_step_27184 : auxDef_1142 p 1728 (((a : K) + b * θ) ^ (2 * 2) / (p : K) ^ 2) :=
      ⟨a, b, θ, Or.inl ⟨rfl, hθ, hab, by rw [div_mul_cancel₀ _ (pow_ne_zero _ (h_step_48447 K))]⟩⟩
    have h_step_34456 : auxDef_1142 p 1728 u := ⟨a', b', θ, Or.inl ⟨rfl, hθ, hab', hu⟩⟩
    rcases h_step_24403 K p 1728 _ u hp h_step_27184 h_step_34456 with h | h
    · subst h
      exact H K θ φ (by simpa using hθ) hφ
    · have aux_sym_8200 : ((a : K) + b * θ) * ((a : K) + b * (-θ)) = p := by
        linear_combination (-(b : K) ^ 2) * hθ + h_step_55355
      have h_step_7411 : ((a : K) + b * θ) ^ (2 * 2) / (p : K) ^ 2 *
          (((a : K) + b * (-θ)) ^ (2 * 2) / (p : K) ^ 2) = 1 := by
        rw [div_mul_div_comm, ← mul_pow, aux_sym_8200, ← pow_add]
        exact div_self (pow_ne_zero _ (h_step_48447 K))
      have key : u = ((a : K) + b * (-θ)) ^ (2 * 2) / (p : K) ^ 2 := by
        calc u = u * (((a : K) + b * θ) ^ (2 * 2) / (p : K) ^ 2 *
              (((a : K) + b * (-θ)) ^ (2 * 2) / (p : K) ^ 2)) := by rw [h_step_7411, mul_one]
          _ = u * (((a : K) + b * θ) ^ (2 * 2) / (p : K) ^ 2) *
              (((a : K) + b * (-θ)) ^ (2 * 2) / (p : K) ^ 2) := by ring
          _ = _ := by rw [h, one_mul]
      subst key
      exact H K (-θ) φ (by simp; linear_combination hθ) hφ

private theorem poly_power_series_iff_of_prime_lem_2 (h_step_24403 : primeDef_83) (p : ℕ) (hp : p.Prime) (a b : ℤ)
    (hab : a ^ 2 - a * b + b ^ 2 = p) (Φ : ∀ (K : Type) [Field K] [CharZero K], K → K⟦X⟧ → Prop) :
    (∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), auxDef_1142 p 0 u →
        auxDef_9398 ((0 : ℤ) : K) u φ → Φ K u φ) ↔
      ∀ (K : Type) [Field K] [CharZero K] (θ : K) (φ : K⟦X⟧),
        Polynomial.aeval θ (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) = 0 →
        auxDef_9398 ((0 : ℤ) : K) (((a : K) + b * θ) ^ (2 * 3) / (p : K) ^ 3) φ →
          Φ K (((a : K) + b * θ) ^ (2 * 3) / (p : K) ^ 3) φ := by
  have h_step_48447 : ∀ (K : Type) [Field K] [CharZero K], (p : K) ≠ 0 := fun K _ _ => by
    exact_mod_cast hp.ne_zero
  constructor
  · intro H K _ _ θ φ hθ hφ
    refine H K _ φ ⟨a, b, θ, Or.inr ⟨rfl, by simpa using hθ, hab, ?_⟩⟩ hφ
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (h_step_48447 K))]
  · intro H K _ _ u φ hu hφ
    obtain ⟨a', b', θ, hc⟩ := hu
    rcases hc with ⟨h0, -⟩ | ⟨-, hθ, hab', hu⟩
    · norm_num at h0
    have h_step_55355 : (a : K) ^ 2 - (a : K) * b + (b : K) ^ 2 = p := by exact_mod_cast hab
    have h_step_27184 : auxDef_1142 p 0 (((a : K) + b * θ) ^ (2 * 3) / (p : K) ^ 3) :=
      ⟨a, b, θ, Or.inr ⟨rfl, hθ, hab, by rw [div_mul_cancel₀ _ (pow_ne_zero _ (h_step_48447 K))]⟩⟩
    have h_step_34456 : auxDef_1142 p 0 u := ⟨a', b', θ, Or.inr ⟨rfl, hθ, hab', hu⟩⟩
    rcases h_step_24403 K p 0 _ u hp h_step_27184 h_step_34456 with h | h
    · subst h
      exact H K θ φ (by simpa using hθ) hφ
    · have aux_sym_8200 : ((a : K) + b * θ) * ((a : K) + b * (-1 - θ)) = p := by
        linear_combination (-(b : K) ^ 2) * hθ + h_step_55355
      have h_step_7411 : ((a : K) + b * θ) ^ (2 * 3) / (p : K) ^ 3 *
          (((a : K) + b * (-1 - θ)) ^ (2 * 3) / (p : K) ^ 3) = 1 := by
        rw [div_mul_div_comm, ← mul_pow, aux_sym_8200, ← pow_add]
        exact div_self (pow_ne_zero _ (h_step_48447 K))
      have key : u = ((a : K) + b * (-1 - θ)) ^ (2 * 3) / (p : K) ^ 3 := by
        calc u = u * (((a : K) + b * θ) ^ (2 * 3) / (p : K) ^ 3 *
              (((a : K) + b * (-1 - θ)) ^ (2 * 3) / (p : K) ^ 3)) := by rw [h_step_7411, mul_one]
          _ = u * (((a : K) + b * θ) ^ (2 * 3) / (p : K) ^ 3) *
              (((a : K) + b * (-1 - θ)) ^ (2 * 3) / (p : K) ^ 3) := by ring
          _ = _ := by rw [h, one_mul]
      subst key
      exact H K (-1 - θ) φ (by simp; linear_combination hθ) hφ

private def auxDef_6797 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private theorem aux_eq_lem_14425 : auxDef_5059 = auxDef_6797 160 := rfl

private theorem aux_eq_lem_11402 (k : ℕ) : auxDef_6797 k = 2 ^ 2 ^ k := rfl

private theorem poly_complex_ne_zero_lem_5 (a b : ℤ) :
    (Polynomial.X ^ 2 + 1 : Polynomial ℤ).Monic ∧
      (Polynomial.X ^ 2 + 1 : Polynomial ℤ).natDegree = 2 ∧
      (∀ r : ℚ, Polynomial.aeval r (Polynomial.X ^ 2 + 1 : Polynomial ℤ) ≠ 0) ∧
      Polynomial.aeval Complex.I (Polynomial.X ^ 2 + 1 : Polynomial ℤ) = 0 ∧
      1 / 2 ≤ |Complex.I.im| ∧ ‖Complex.I‖ = 1 ∧
      ‖(a : ℂ) + b * Complex.I‖ ^ 2 = ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by
  refine ⟨by monicity!, by compute_degree!, fun r => ?_, by simp, by simp; norm_num, by simp, ?_⟩
  · simp only [map_add, map_pow, Polynomial.aeval_X, map_one]
    positivity
  · rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring

private theorem poly_complex_ne_zero_lem_3 (a b : ℤ) :
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ).Monic ∧
      (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ).natDegree = 2 ∧
      (∀ r : ℚ, Polynomial.aeval r (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) ≠ 0) ∧
      Polynomial.aeval (⟨-1 / 2, √3 / 2⟩ : ℂ)
        (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) = 0 ∧
      1 / 2 ≤ |(⟨-1 / 2, √3 / 2⟩ : ℂ).im| ∧ ‖(⟨-1 / 2, √3 / 2⟩ : ℂ)‖ = 1 ∧
      ‖(a : ℂ) + b * (⟨-1 / 2, √3 / 2⟩ : ℂ)‖ ^ 2 = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
  have h_step_32283 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  refine ⟨by monicity!, by compute_degree!, fun r => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [map_add, map_pow, Polynomial.aeval_X, map_one]
    intro h
    nlinarith [sq_nonneg (2 * r + 1)]
  · simp only [map_add, map_pow, Polynomial.aeval_X, map_one]
    refine Complex.ext ?_ ?_
    · simp [pow_two]
      linear_combination (-1 / 4 : ℝ) * h_step_32283
    · simp [pow_two]
      ring
  · show 1 / 2 ≤ |√3 / 2|
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    linear_combination (1 / 4 : ℝ) * h_step_32283
  · rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    linear_combination ((b : ℝ) ^ 2 / 4) * h_step_32283

theorem aux_lem_22887 : matrixPrimeDef := by
  intro hAC h_step_24403 p D M hp h_step_7003 hD hM
  have hp2 : 2 ^ 2 ^ 160 ≤ p := by
    rw [aux_eq_lem_14425, aux_eq_lem_11402] at h_step_7003
    exact h_step_7003
  obtain ⟨P₁, hP₁, h_step_12605⟩ := hAC 1728 (Or.inr rfl)
  obtain ⟨P₀, hP₀, h_step_17910⟩ := hAC 0 (Or.inl rfl)
  obtain ⟨α₁, β₁, hb₁, hi₁⟩ : ∃ α β : ℕ → Fin (D + 1) × Fin (D + 1) → ℤ,
      (∀ m < M, ∀ k, |(α m k : ℝ)| ≤ (p : ℝ) ^ (10 * M) ∧ |(β m k : ℝ)| ≤ (p : ℝ) ^ (10 * M)) ∧
      ∀ c : Fin (D + 1) × Fin (D + 1) → ℚ,
        ((∀ m < M, ∑ k, (α m k : ℚ) * c k = 0 ∧ ∑ k, (β m k : ℚ) * c k = 0) ↔
          ∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), auxDef_1142 p 1728 u →
            auxDef_9398 ((1728 : ℤ) : K) u φ → (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval
              ![C ((1728 : ℤ) : K) + X, C ((1728 : ℤ) : K) + φ] (mvpolySumDef_24 D c)) := by
    by_cases hrep : ∃ a b : ℤ, a ^ 2 + b ^ 2 = p
    · obtain ⟨a, b, hab⟩ := hrep
      obtain ⟨hm1, aux_sym_3668, aux_sym_1236, h_step_12318, h_step_21979, h_step_46769, h_step_18030⟩ := poly_complex_ne_zero_lem_5 a b
      obtain ⟨α, β, aux_sym_7917, hiff⟩ := mvpoly_poly_iff_of_complex_lem P₁ (fun n => ((hP₁ n).1)) (fun n i => (hP₁ n).2 i)
        1728 (by norm_num) h_step_12605 _ hm1 aux_sym_3668 aux_sym_1236 _ h_step_12318 h_step_21979 h_step_46769 2 (by norm_num) p hp2 a b
        (h_step_18030.trans (by exact_mod_cast hab)) D M hD hM
      refine ⟨α, β, aux_sym_7917, fun c => (hiff c).trans ?_⟩
      exact (poly_power_series_iff_of_prime_lem h_step_24403 p hp a b hab (fun K _ _ _ φ => (X : K⟦X⟧) ^ M ∣
        MvPolynomial.aeval ![C ((1728 : ℤ) : K) + X, C ((1728 : ℤ) : K) + φ]
          (mvpolySumDef_24 D c))).symm
    · refine ⟨0, 0, fun m _ k => by simp, fun c => ?_⟩
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, and_self,
        implies_true, true_iff]
      intro K _ _ u φ hu
      exfalso
      obtain ⟨a, b, θ, h | h⟩ := hu
      · exact hrep ⟨a, b, h.2.2.1⟩
      · exact absurd h.1 (by norm_num)
  obtain ⟨α₀, β₀, hb₀, hi₀⟩ : ∃ α β : ℕ → Fin (D + 1) × Fin (D + 1) → ℤ,
      (∀ m < M, ∀ k, |(α m k : ℝ)| ≤ (p : ℝ) ^ (10 * M) ∧ |(β m k : ℝ)| ≤ (p : ℝ) ^ (10 * M)) ∧
      ∀ c : Fin (D + 1) × Fin (D + 1) → ℚ,
        ((∀ m < M, ∑ k, (α m k : ℚ) * c k = 0 ∧ ∑ k, (β m k : ℚ) * c k = 0) ↔
          ∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), auxDef_1142 p 0 u →
            auxDef_9398 ((0 : ℤ) : K) u φ → (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval
              ![C ((0 : ℤ) : K) + X, C ((0 : ℤ) : K) + φ] (mvpolySumDef_24 D c)) := by
    by_cases hrep : ∃ a b : ℤ, a ^ 2 - a * b + b ^ 2 = p
    · obtain ⟨a, b, hab⟩ := hrep
      obtain ⟨hm1, aux_sym_3668, aux_sym_1236, h_step_12318, h_step_21979, h_step_46769, h_step_18030⟩ := poly_complex_ne_zero_lem_3 a b
      obtain ⟨α, β, aux_sym_7917, hiff⟩ := mvpoly_poly_iff_of_complex_lem P₀ (fun n => ((hP₀ n).1)) (fun n i => (hP₀ n).2 i)
        0 (by norm_num) h_step_17910 _ hm1 aux_sym_3668 aux_sym_1236 _ h_step_12318 h_step_21979 h_step_46769 3 (by norm_num) p hp2 a b
        (h_step_18030.trans (by exact_mod_cast hab)) D M hD hM
      refine ⟨α, β, aux_sym_7917, fun c => (hiff c).trans ?_⟩
      exact (poly_power_series_iff_of_prime_lem_2 h_step_24403 p hp a b hab (fun K _ _ _ φ => (X : K⟦X⟧) ^ M ∣
        MvPolynomial.aeval ![C ((0 : ℤ) : K) + X, C ((0 : ℤ) : K) + φ]
          (mvpolySumDef_24 D c))).symm
    · refine ⟨0, 0, fun m _ k => by simp, fun c => ?_⟩
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, and_self,
        implies_true, true_iff]
      intro K _ _ u φ hu
      exfalso
      obtain ⟨a, b, θ, h | h⟩ := hu
      · exact absurd h.1 (by norm_num)
      · exact hrep ⟨a, b, h.2.2.1⟩
  let e : (Fin 2 × Fin M) × Fin 2 ≃ Fin (4 * M) :=
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv).trans
      (finCongr (by ring))
  let row : (Fin 2 × Fin M) × Fin 2 → Fin (D + 1) × Fin (D + 1) → ℤ := fun x =>
    if x.1.1 = 0 then (if x.2 = 0 then α₁ x.1.2 else β₁ x.1.2)
    else (if x.2 = 0 then α₀ x.1.2 else β₀ x.1.2)
  refine ⟨Matrix.of fun i k => row (e.symm i) k, ?_, fun c => ?_⟩
  · intro i k
    have h1 := hb₁ _ (e.symm i).1.2.isLt k
    have h0 := hb₀ _ (e.symm i).1.2.isLt k
    simp only [Matrix.of_apply, row]
    split_ifs
    · exact h1.1
    · exact h1.2
    · exact h0.1
    · exact h0.2
  · have hrows : (Matrix.of fun i k => row (e.symm i) k).map (Int.cast : ℤ → ℚ) *ᵥ c = 0 ↔
        ∀ x, ∑ k, (row x k : ℚ) * c k = 0 := by
      rw [funext_iff, ← e.forall_congr_right]
      simp [Matrix.mulVec, dotProduct]
    rw [hrows]
    simp only [Prod.forall, Fin.forall_fin_two, row]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    have hsplit : mvpolyPowerSeriesAevalDef_2 p M (mvpolySumDef_24 D c) ↔
        (∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), auxDef_1142 p 1728 u →
            auxDef_9398 ((1728 : ℤ) : K) u φ → (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval
              ![C ((1728 : ℤ) : K) + X, C ((1728 : ℤ) : K) + φ] (mvpolySumDef_24 D c)) ∧
        (∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), auxDef_1142 p 0 u →
            auxDef_9398 ((0 : ℤ) : K) u φ → (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval
              ![C ((0 : ℤ) : K) + X, C ((0 : ℤ) : K) + φ] (mvpolySumDef_24 D c)) := by
      constructor
      · intro hV
        exact ⟨fun K _ _ u φ => hV K 1728 u φ, fun K _ _ u φ => hV K 0 u φ⟩
      · rintro ⟨h1, h0⟩ K _ _ j₀ u φ hu
        have hj : j₀ = 1728 ∨ j₀ = 0 := by
          obtain ⟨a, b, θ, h | h⟩ := hu
          · exact Or.inl h.1
          · exact Or.inr h.1
        rcases hj with rfl | rfl
        · exact h1 K u φ hu
        · exact h0 K u φ hu
    rw [hsplit, ← hi₁ c, ← hi₀ c]
    constructor
    · rintro ⟨h1, h0⟩
      exact ⟨fun m hm => ⟨(h1 ⟨m, hm⟩).1, (h1 ⟨m, hm⟩).2⟩,
        fun m hm => ⟨(h0 ⟨m, hm⟩).1, (h0 ⟨m, hm⟩).2⟩⟩
    · rintro ⟨h1, h0⟩
      exact ⟨fun m => h1 m m.isLt, fun m => h0 m m.isLt⟩

end AuxNs3019
