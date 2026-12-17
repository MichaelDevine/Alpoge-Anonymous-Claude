import Proofs.Polynomial.PolyMatrixRingHomEq5
import Proofs.NumberField.NumberFieldPlaceFinrankLt7
import Proofs.NumberField.NumberFieldFinrankLogLt3
import Proofs.NumberField.NumberFieldFinrankEq

noncomputable section

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial

private theorem aux_sym_5965 {K : Type} [Field K] [NumberField K] : numberFieldDef_78 (0 : K) ≤ 0 := by
  have := (aux_lem_11096 K).1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem le_of_number_field_lem_50 {K : Type} [Field K] [NumberField K] : numberFieldDef_78 (1 : K) ≤ 0 := by
  have := (aux_lem_11096 K).2.1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem le_of_number_field_lem_41 {K : Type} [Field K] [NumberField K] (z : ℤ) (D₀ : ℕ)
    (hz : |z| ≤ D₀) (y : K) : numberFieldDef_78 ((z : K) * y) ≤ D₀ + numberFieldDef_78 y := by
  have h0 := ((aux_lem_31187 aux_lem_2895) K (z : K) y).1
  have h1 := (aux_lem_11096 K).2.2.2.1 z
  have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |(z : ℝ)| + 1)
  have h3 : |(z : ℝ)| ≤ D₀ := by exact_mod_cast hz
  linarith

private theorem log_le_lem_612 : Real.log 2 ≤ 1 :=
  Real.log_two_lt_d9.le.trans (by norm_num)

private theorem coeff_sum_le_of_number_field_lem {K : Type} [Field K] [NumberField K] {m : ℕ} (P : K[X])
    (Q : Fin m → K[X]) (a : Fin m → K) (F A : ℝ) (hF : 0 ≤ F) (hA : 0 ≤ A)
    (hP : ∀ l, numberFieldDef_78 (P.coeff l) ≤ F) (hQ : ∀ i l, numberFieldDef_78 ((Q i).coeff l) ≤ F)
    (ha : ∀ i, numberFieldDef_78 (a i) ≤ A) (l : ℕ) :
    numberFieldDef_78 ((P + ∑ i, C (a i) * X * Q i).coeff l) ≤ (m + 1) * (F + A + 1) := by
  have hmul := fun y z : K => (aux_lem_31187 aux_lem_2895) K y z
  have h_step_3155 : ∀ i, numberFieldDef_78 ((X * Q i).coeff l) ≤ F := fun i => by
    cases l with
    | zero => rw [coeff_X_mul_zero]; exact aux_sym_5965.trans hF
    | succ l => rw [coeff_X_mul]; exact hQ i l
  have h_step_12338 : ∀ i, numberFieldDef_78 (a i * (X * Q i).coeff l) ≤ A + F := fun i =>
    (hmul _ _).1.trans (add_le_add (ha i) (h_step_3155 i))
  have hsum := (aux_lem_11096 K).1 (Fin m) Finset.univ
    (fun i => a i * (X * Q i).coeff l)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have hcoeff : (P + ∑ i, C (a i) * X * Q i).coeff l =
      P.coeff l + ∑ i, a i * (X * Q i).coeff l := by
    simp only [coeff_add, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [hcoeff]
  have h1 := (hmul (P.coeff l) (∑ i, a i * (X * Q i).coeff l)).2
  have h2 : ∑ i, numberFieldDef_78 (a i * (X * Q i).coeff l) ≤ m * (A + F) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h_step_12338 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have aux_sym_5417 := log_le_lem_612
  have h3 : (m : ℝ) * Real.log 2 ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg m) log_le_lem_612
  have h4 := hP l
  nlinarith

private theorem coeff_le_of_number_field_lem_2 {K : Type} [Field K] [NumberField K] {s m : ℕ}
    (D D₀ h : ℕ) (c : Fin m → K) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (hc : ∀ i, numberFieldDef_78 (c i) ≤ h) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)) (l : ℕ),
      numberFieldDef_78 ((aux_sym_9772 D c e n v b).coeff l) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by
  intro n
  induction n with
  | zero => intro v b l; simpa [aux_sym_9772] using aux_sym_5965
  | succ n ih =>
    intro v b l
    have hF : (0 : ℝ) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by positivity
    have hB : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by positivity
    have aux_sym_5024 : ((m : ℝ) + 1) * (n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) + (D₀ + h) + 1) ≤
        ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by
      have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ n :=
        one_le_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      have h2 : (0 : ℝ) ≤ (h : ℝ) + D₀ + 1 := by positivity
      have h3 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      push_cast
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg h3 h2)]
    rw [aux_sym_9772]
    split_ifs with aux_sym_7472 hu hd
    · rw [Pi.single_apply]
      split_ifs
      · rw [coeff_one]
        split_ifs
        · exact le_of_number_field_lem_50.trans hB
        · exact aux_sym_5965.trans hB
      · rw [coeff_zero]
        exact aux_sym_5965.trans hB
    · refine (coeff_sum_le_of_number_field_lem _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans aux_sym_5024
      have := le_of_number_field_lem_41 (-e i hu.choose) D₀ (by rw [abs_neg]; exact he _ _) (c i)
      push_cast at this
      linarith [hc i]
    · refine (coeff_sum_le_of_number_field_lem _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans aux_sym_5024
      have := le_of_number_field_lem_41 (e i hd.choose) D₀ (he _ _) (c i)
      linarith [hc i]
    · rw [Pi.zero_apply, coeff_zero]
      exact aux_sym_5965.trans hB

theorem coeff_le_of_number_field_lem {K : Type} [Field K] [NumberField K] {s m : ℕ} (D₀ h : ℕ)
    (c : Fin m → K) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (hc : ∀ i, numberFieldDef_78 (c i) ≤ h) (a b : Fin s → Fin (2 * auxDef_7611 s D₀)) (l : ℕ) :
    numberFieldDef_78 ((polyMatrixDef_10 D₀ c e a b).coeff l) ≤ auxDef_1522 s m D₀ h := by
  have hR := coeff_le_of_number_field_lem_2 (auxDef_7611 s D₀) D₀ h c e he hc (auxDef_13713 s D₀)
  simp only [polyMatrixDef_10, finsetSum_coeff, coeff_C_mul]
  have h_step_12338 : ∀ i, numberFieldDef_78 (c i * (aux_sym_9772 (auxDef_7611 s D₀) c e (auxDef_13713 s D₀)
      (auxDef_7119 (auxDef_7611 s D₀) a + e i) b).coeff l) ≤
      h + auxDef_13713 s D₀ * ((m : ℝ) + 1) ^ auxDef_13713 s D₀ * (h + D₀ + 1) :=
    fun i => ((aux_lem_31187 aux_lem_2895) K _ _).1.trans
      (add_le_add (hc i) (hR _ _ _))
  have hsum := (aux_lem_11096 K).1 (Fin m) Finset.univ (fun i => c i *
    (aux_sym_9772 (auxDef_7611 s D₀) c e (auxDef_13713 s D₀)
      (auxDef_7119 (auxDef_7611 s D₀) a + e i) b).coeff l)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h_step_12338 i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 : (m : ℝ) * Real.log 2 ≤ m :=
    mul_le_of_le_one_right (Nat.cast_nonneg m) log_le_lem_612
  have hP : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ auxDef_13713 s D₀ := by positivity
  have aux_sym_7472 : (h : ℝ) + auxDef_13713 s D₀ * ((m : ℝ) + 1) ^ auxDef_13713 s D₀ * (h + D₀ + 1)
      + 1 ≤ ((m : ℝ) + 1) ^ auxDef_13713 s D₀ * (auxDef_13713 s D₀ * (h + D₀ + 1) + 1)
        + h + 1 := by nlinarith
  have hout := mul_le_mul_of_nonneg_left aux_sym_7472 (Nat.cast_nonneg (α := ℝ) m)
  unfold auxDef_1522
  push_cast
  nlinarith

end aux_sym_5167.AuxNs191.AuxNs80
