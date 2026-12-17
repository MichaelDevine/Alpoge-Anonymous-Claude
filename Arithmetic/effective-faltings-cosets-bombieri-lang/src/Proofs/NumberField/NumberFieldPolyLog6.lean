module
public import Proofs.NumberField.NumberFieldPolyCoeff4
public import Proofs.Polynomial.PolyCoeff5
public import Mathlib.Algebra.CubicDiscriminant

@[expose] public section

namespace AuxNs3019

open Real Polynomial aux_sym_4157 NumberField

def auxDef_12138 (E X₀ : ℕ) : Prop :=
  ∀ x : ℝ, (X₀ : ℝ) ≤ x → ∀ m₁ m₂ m₃ : ℕ, x ≤ m₁ → m₁ < m₂ → m₂ < m₃ →
    (m₃ : ℝ) ≤ x + x ^ (1 / ((E : ℝ) + 1)) →
      ¬ (primeDef_135 (m₁ : ℤ) ∧ primeDef_135 (m₂ : ℤ) ∧ primeDef_135 (m₃ : ℤ))

def auxDef_978 (M : ℕ → ℕ → ℕ) : ℕ := 16 * M 3 3 + 15

def auxDef_13051 (M : ℕ → ℕ → ℕ) : ℕ := 2 ^ 16 * 3 ^ (8 * M 3 3)

private lemma aux_lem_25442 {x y : ℤ} (hx : primeDef_135 x) (hy : primeDef_135 y) :
    primeDef_135 (x * y) := by
  intro p hp hd
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h
  · exact (hx p hp h).mul_right y
  · exact (hy p hp h).mul_left x

private lemma aux_le_lem_6782 (m : ℕ) : 1 ≤ aux_sym_9553 m :=
  Finset.one_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le

private lemma aux_le_lem_10345 {x : ℤ} (hx0 : x ≠ 0) (hx : primeDef_135 x) :
    aux_sym_9553 x.natAbs ^ 2 ≤ x.natAbs := by
  have hn : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx0
  unfold aux_sym_9553
  rw [← Finset.prod_pow]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_le_prod fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hd : (p : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
  have h2 : p ^ 2 ∣ x.natAbs := Int.natCast_dvd.mp (by exact_mod_cast hx p hpr hd)
  exact (hpr.pow_dvd_iff_le_factorization hn).mp h2

private noncomputable def polyDef_23 (a b : ℤ) : ℤ[X] := (⟨1, a + b, a * b, 0⟩ : Cubic ℤ).toPoly

private lemma poly_eq_lem_164 (a b : ℤ) : (polyDef_23 a b).natDegree = 3 :=
  Cubic.natDegree_of_a_ne_zero one_ne_zero

private lemma eval_eq_lem_89 (a b m : ℤ) : (polyDef_23 a b).eval m = m * (m + a) * (m + b) := by
  simp [polyDef_23, Cubic.toPoly]
  ring

private lemma eval_eq_of_poly_lem_29 (f : ℤ[X]) (m : ℤ) : aux_decl_911 f m 1 = f.eval m := by
  rw [aux_decl_911, eval_eq_sum_range]
  simp

private lemma aux_lem_11912 {a b : ℤ} (ha : 0 < a) (hab : a < b) :
    ((polyDef_23 a b).map (Int.castRingHom ℚ)).Separable := by
  have h : (polyDef_23 a b).map (Int.castRingHom ℚ) =
      ∏ i : Fin 3, (X - C (![0, -(a : ℚ), -(b : ℚ)] i)) := by
    simp [polyDef_23, Cubic.toPoly, Fin.prod_univ_three]
    ring
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hab' : (a : ℚ) < b := by exact_mod_cast hab
  rw [h, separable_prod_X_sub_C_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

private lemma coeff_le_lem_4 {a b : ℤ} (ha : 0 < a) (hab : a < b) (i : ℕ) :
    |(polyDef_23 a b).coeff i| ≤ 2 * b ^ 2 := by
  have hb1 : 1 ≤ b := by omega
  rcases i with _ | _ | _ | _ | i
  · rw [polyDef_23, Cubic.coeff_eq_d]
    simp
    positivity
  · rw [polyDef_23, Cubic.coeff_eq_c]
    dsimp only
    rw [abs_of_pos (mul_pos ha (by omega))]
    nlinarith
  · rw [polyDef_23, Cubic.coeff_eq_b]
    dsimp only
    rw [abs_of_pos (by omega)]
    nlinarith
  · rw [polyDef_23, Cubic.coeff_eq_a]
    simp
    nlinarith
  · rw [polyDef_23, Cubic.coeff_eq_zero (by omega)]
    simp
    positivity

theorem aux_lem_2948 {M : ℕ → ℕ → ℕ} (h : polyCoeffDef_9 M) :
    auxDef_12138 (auxDef_978 M) (auxDef_13051 M) := by
  intro x hx m₁ m₂ m₃ hx1 h12 h23 h3 ⟨p1, p2, aux_sym_838⟩
  set A : ℕ := M 3 3 with h_step_53407
  have hE : ((auxDef_978 M : ℕ) : ℝ) + 1 = 16 * ((A : ℝ) + 1) := by
    simp only [auxDef_978, h_step_53407]
    push_cast
    ring
  set η : ℝ := 1 / ((auxDef_978 M : ℝ) + 1) with hη
  have h_step_37854 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have h_step_25833 : 0 < η := by rw [hη, hE]; positivity
  have h_step_16062 : η * (16 * ((A : ℝ) + 1)) = 1 := by rw [hη, hE]; field_simp
  have h_step_21851 : η ≤ 1 := by nlinarith
  have h_step_15350 : (A : ℝ) * η ≤ 1 / 16 := by nlinarith
  have h_step_11388 : 0 < log 2 := log_pos (by norm_num)
  have h_step_37045 : log 2 ≤ log 3 := log_le_log (by norm_num) (by norm_num)
  have h_step_54353 : 0 < auxDef_13051 M := by unfold auxDef_13051; positivity
  have hX1 : (1 : ℝ) ≤ auxDef_13051 M := by exact_mod_cast h_step_54353
  have h_step_19400 : log (auxDef_13051 M : ℝ) = 16 * log 2 + 8 * A * log 3 := by
    simp only [auxDef_13051, h_step_53407]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, log_mul (by positivity) (by positivity), log_pow,
      log_pow]
    push_cast
    ring
  have hx0 : 0 < x := by linarith
  have h_step_9783 : 1 ≤ x := by linarith
  set t : ℝ := (m₁ : ℝ) with ht
  have aux_sym_799 : 1 ≤ t := by linarith
  have hm₁ : 0 < m₁ := by exact_mod_cast (show (0 : ℝ) < m₁ by linarith)
  have h_step_38535 : (m₁ : ℝ) < m₂ := by exact_mod_cast h12
  have h_step_41318 : (m₂ : ℝ) < m₃ := by exact_mod_cast h23
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x ^ η := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := hy ▸ one_le_rpow h_step_9783 h_step_25833.le
  have hyx : y ≤ x := by
    have := rpow_le_rpow_of_exponent_le h_step_9783 h_step_21851
    rwa [rpow_one, ← hy] at this
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = (m₂ : ℤ) - m₁ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = (m₃ : ℤ) - m₁ := ⟨_, rfl⟩
  have ha0 : 0 < a := by omega
  have hab : a < b := by omega
  have hby : (b : ℝ) ≤ y := by
    rw [hb]
    push_cast
    linarith
  set H : ℕ := 2 * (m₃ - m₁) ^ 2 with h_step_41540
  have h_step_53716 : (H : ℤ) = 2 * b ^ 2 := by
    rw [h_step_41540, hb]
    push_cast [Nat.cast_sub (show m₁ ≤ m₃ by omega)]
    ring
  have h_step_43708 : 2 ≤ H := by rw [h_step_41540]; nlinarith [show 1 ≤ m₃ - m₁ by omega]
  have h_step_26561 : (H : ℝ) ≤ 2 * y ^ 2 := by
    have h_step_44583 : (H : ℝ) = 2 * (b : ℝ) ^ 2 := by exact_mod_cast h_step_53716
    have aux_sym_989 : (0 : ℝ) ≤ b := by exact_mod_cast (show (0 : ℤ) ≤ b by omega)
    rw [h_step_44583]
    nlinarith
  have h_step_8519 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hN : 1 * aux_decl_911 (polyDef_23 a b) m₁ 1 = ((m₁ * m₂ * m₃ : ℕ) : ℤ) := by
    rw [one_mul, eval_eq_of_poly_lem_29, eval_eq_lem_89, ha, hb]
    push_cast
    ring
  have aux_sym_6804 : m₁ * m₂ * m₃ ≠ 0 := (Nat.mul_pos (Nat.mul_pos hm₁ (by omega)) (by omega)).ne'
  have key := h (polyDef_23 a b) (aux_lem_11912 ha0 hab) H 3 h_step_43708
    (fun i => h_step_53716 ▸ coeff_le_lem_4 ha0 hab i) m₁ 1 isCoprime_one_right
    (by rw [hN]; exact_mod_cast aux_sym_6804)
  rw [hN, Int.natAbs_natCast, poly_eq_lem_164] at key
  have hmax : max |((m₁ : ℤ) : ℝ)| |((1 : ℤ) : ℝ)| = t := by
    simp only [Int.cast_natCast, Int.cast_one, abs_one]
    rw [abs_of_pos (by linarith), max_eq_left aux_sym_799]
  rw [hmax, show ((3 : ℕ) : ℝ) - 1 - 1 / ((3 : ℕ) + 1) = 7 / 4 by norm_num] at key
  set R : ℝ := (aux_sym_9553 (m₁ * m₂ * m₃) : ℝ) with hR
  have hR1 : 1 ≤ R := by
    have := aux_le_lem_6782 (m₁ * m₂ * m₃)
    rw [hR]
    exact_mod_cast this
  have aux_sym_5406 : primeDef_135 ((m₁ * m₂ * m₃ : ℕ) : ℤ) := by
    push_cast
    exact aux_lem_25442 (aux_lem_25442 p1 p2) aux_sym_838
  have hsq := aux_le_lem_10345 (by exact_mod_cast aux_sym_6804) aux_sym_5406
  rw [Int.natAbs_natCast] at hsq
  have h_step_12763 : R ^ 2 ≤ t * m₂ * m₃ := by
    rw [hR, ht]
    exact_mod_cast hsq
  have h_step_49666 : (m₃ : ℝ) ≤ 2 * t := by linarith
  have h_step_38127 : (m₂ : ℝ) * m₃ ≤ (2 * t) * (2 * t) :=
    mul_le_mul (by linarith) h_step_49666 (by positivity) (by positivity)
  have h_step_56185 : R ^ 2 ≤ 8 * t ^ 3 := by nlinarith
  set L := log t with hL
  have hxL : log x ≤ L := log_le_log hx0 hx1
  have h_step_14704 : 16 * log 2 + 8 * A * log 3 ≤ L := by
    have := log_le_log (by positivity) hx
    rw [h_step_19400] at this
    linarith
  have h1 : 7 / 4 * L ≤ A * log H + log R := by
    have := log_le_log (by positivity) key
    rwa [log_rpow (by linarith), log_mul (by positivity) (by positivity), log_pow] at this
  have h3 : log H ≤ log 2 + 2 * (η * log x) := by
    have := log_le_log h_step_8519 h_step_26561
    rwa [log_mul (by norm_num) (by positivity), log_pow, hy, log_rpow hx0] at this
  have h2 : A * log H ≤ A * (log 2 + 2 * (η * log x)) := mul_le_mul_of_nonneg_left h3 h_step_37854
  have h5 : A * (η * log x) ≤ A * (η * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxL h_step_25833.le) h_step_37854
  have aux_sym_10106 : 2 * log R ≤ log 8 + 3 * L := by
    have := log_le_log (by positivity) h_step_56185
    rwa [log_pow, log_mul (by norm_num) (by positivity), log_pow] at this
  have h_step_21241 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    norm_num
  have h7 : A * (η * L) ≤ L / 16 := by
    have := mul_le_mul_of_nonneg_right h_step_15350 (show 0 ≤ L from log_nonneg aux_sym_799)
    linarith only [this]
  have h_step_256 : A * log 2 ≤ A * log 3 := mul_le_mul_of_nonneg_left h_step_37045 h_step_37854
  linarith only [h1, h2, h5, aux_sym_10106, h7, h_step_21241, h_step_256, h_step_14704, h_step_11388]

theorem aux_le_lem_2299 {M M' : ℕ → ℕ → ℕ} (hMM' : ∀ q n, M q n ≤ M' q n) :
    auxDef_978 M ≤ auxDef_978 M' ∧
      auxDef_13051 M ≤ auxDef_13051 M' := by
  have h := hMM' 3 3
  refine ⟨by unfold auxDef_978; omega, ?_⟩
  unfold auxDef_13051
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem aux_lem_31786 {E X₀ : ℕ}
    (h : auxDef_12138 E X₀) : auxDef_4386 :=
  ⟨1 / ((E : ℝ) + 1), by positivity, X₀, h⟩

end AuxNs3019
