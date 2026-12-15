import Proofs.CombinatoricsGraph.PositivityCombinatoricsGraphEqPart2
import Proofs.WittSubspace.Subspace2LogHeightFinrank
import Proofs.AbelianHeights.Subspace2FinrankLt16
import Proofs.AbelianHeights.Subspace2LogHeightFinrank

noncomputable section

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

private theorem combinatorics_graph_le_lem_1654 {K : Type} [Field K] [NumberField K] : wittSubspaceDef_416 (0 : K) ≤ 0 := by
  have := (witt_subspace_eq_lem_1154 K).1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem combinatorics_graph_le_lem_1168 {K : Type} [Field K] [NumberField K] : wittSubspaceDef_416 (1 : K) ≤ 0 := by
  have := (witt_subspace_eq_lem_1154 K).2.1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem combinatorics_graph_le_of_abs_lem_16 {K : Type} [Field K] [NumberField K] (z : ℤ) (D₀ : ℕ)
    (hz : |z| ≤ D₀) (y : K) : wittSubspaceDef_416 ((z : K) * y) ≤ D₀ + wittSubspaceDef_416 y := by
  have h0 := ((abelian_heights_eq_lem_3038 abelian_heights_eq_lem_248) K (z : K) y).1
  have h1 := (witt_subspace_eq_lem_1154 K).2.2.2.1 z
  have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |(z : ℝ)| + 1)
  have h3 : |(z : ℝ)| ≤ D₀ := by exact_mod_cast hz
  linarith

private theorem log_le_lem_1130 : Real.log 2 ≤ 1 :=
  Real.log_two_lt_d9.le.trans (by norm_num)

private theorem coeff_sum_le_lem_6 {K : Type} [Field K] [NumberField K] {m : ℕ} (P : K[X])
    (Q : Fin m → K[X]) (a : Fin m → K) (F A : ℝ) (hF : 0 ≤ F) (hA : 0 ≤ A)
    (hP : ∀ l, wittSubspaceDef_416 (P.coeff l) ≤ F) (hQ : ∀ i l, wittSubspaceDef_416 ((Q i).coeff l) ≤ F)
    (ha : ∀ i, wittSubspaceDef_416 (a i) ≤ A) (l : ℕ) :
    wittSubspaceDef_416 ((P + ∑ i, C (a i) * X * Q i).coeff l) ≤ (m + 1) * (F + A + 1) := by
  have hmul := fun y z : K => (abelian_heights_eq_lem_3038 abelian_heights_eq_lem_248) K y z
  have h_le_hyp_896 : ∀ i, wittSubspaceDef_416 ((X * Q i).coeff l) ≤ F := fun i => by
    cases l with
    | zero => rw [coeff_X_mul_zero]; exact combinatorics_graph_le_lem_1654.trans hF
    | succ l => rw [coeff_X_mul]; exact hQ i l
  have h_abs_hyp_36 : ∀ i, wittSubspaceDef_416 (a i * (X * Q i).coeff l) ≤ A + F := fun i =>
    (hmul _ _).1.trans (add_le_add (ha i) (h_le_hyp_896 i))
  have hsum := (witt_subspace_eq_lem_1154 K).1 (Fin m) Finset.univ
    (fun i => a i * (X * Q i).coeff l)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have hcoeff : (P + ∑ i, C (a i) * X * Q i).coeff l =
      P.coeff l + ∑ i, a i * (X * Q i).coeff l := by
    simp only [coeff_add, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [hcoeff]
  have h1 := (hmul (P.coeff l) (∑ i, a i * (X * Q i).coeff l)).2
  have h2 : ∑ i, wittSubspaceDef_416 (a i * (X * Q i).coeff l) ≤ m * (A + F) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h_abs_hyp_36 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have diff_on_diff_exists_lem_8 := log_le_lem_1130
  have h3 : (m : ℝ) * Real.log 2 ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg m) log_le_lem_1130
  have h4 := hP l
  nlinarith

private theorem coeff_le_of_abs_lem_2 {K : Type} [Field K] [NumberField K] {s m : ℕ}
    (D D₀ h : ℕ) (c : Fin m → K) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (hc : ∀ i, wittSubspaceDef_416 (c i) ≤ h) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)) (l : ℕ),
      wittSubspaceDef_416 ((IsSumAbsExistsPred D c e n v b).coeff l) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by
  intro n
  induction n with
  | zero => intro v b l; simpa [IsSumAbsExistsPred] using combinatorics_graph_le_lem_1654
  | succ n ih =>
    intro v b l
    have hF : (0 : ℝ) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by positivity
    have hB : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by positivity
    have core_arithmetic_exists_lem_630 : ((m : ℝ) + 1) * (n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) + (D₀ + h) + 1) ≤
        ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by
      have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ n :=
        one_le_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      have h2 : (0 : ℝ) ≤ (h : ℝ) + D₀ + 1 := by positivity
      have h3 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      push_cast
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg h3 h2)]
    rw [IsSumAbsExistsPred]
    split_ifs with core_arithmetic_prop_lem_2620 hu hd
    · rw [Pi.single_apply]
      split_ifs
      · rw [coeff_one]
        split_ifs
        · exact combinatorics_graph_le_lem_1168.trans hB
        · exact combinatorics_graph_le_lem_1654.trans hB
      · rw [coeff_zero]
        exact combinatorics_graph_le_lem_1654.trans hB
    · refine (coeff_sum_le_lem_6 _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans core_arithmetic_exists_lem_630
      have := combinatorics_graph_le_of_abs_lem_16 (-e i hu.choose) D₀ (by rw [abs_neg]; exact he _ _) (c i)
      push_cast at this
      linarith [hc i]
    · refine (coeff_sum_le_lem_6 _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans core_arithmetic_exists_lem_630
      have := combinatorics_graph_le_of_abs_lem_16 (e i hd.choose) D₀ (he _ _) (c i)
      linarith [hc i]
    · rw [Pi.zero_apply, coeff_zero]
      exact combinatorics_graph_le_lem_1654.trans hB

theorem coeff_le_of_abs_lem {K : Type} [Field K] [NumberField K] {s m : ℕ} (D₀ h : ℕ)
    (c : Fin m → K) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (hc : ∀ i, wittSubspaceDef_416 (c i) ≤ h) (a b : Fin s → Fin (2 * linearRecurrenceDef_132 s D₀)) (l : ℕ) :
    wittSubspaceDef_416 ((matrixCoeffDef_22 D₀ c e a b).coeff l) ≤ polyMatrixDef s m D₀ h := by
  have hR := coeff_le_of_abs_lem_2 (linearRecurrenceDef_132 s D₀) D₀ h c e he hc (linearRecurrenceDef_234 s D₀)
  simp only [matrixCoeffDef_22, finsetSum_coeff, coeff_C_mul]
  have h_abs_hyp_36 : ∀ i, wittSubspaceDef_416 (c i * (IsSumAbsExistsPred (linearRecurrenceDef_132 s D₀) c e (linearRecurrenceDef_234 s D₀)
      (IsMatrixLinearLePred90 (linearRecurrenceDef_132 s D₀) a + e i) b).coeff l) ≤
      h + linearRecurrenceDef_234 s D₀ * ((m : ℝ) + 1) ^ linearRecurrenceDef_234 s D₀ * (h + D₀ + 1) :=
    fun i => ((abelian_heights_eq_lem_3038 abelian_heights_eq_lem_248) K _ _).1.trans
      (add_le_add (hc i) (hR _ _ _))
  have hsum := (witt_subspace_eq_lem_1154 K).1 (Fin m) Finset.univ (fun i => c i *
    (IsSumAbsExistsPred (linearRecurrenceDef_132 s D₀) c e (linearRecurrenceDef_234 s D₀)
      (IsMatrixLinearLePred90 (linearRecurrenceDef_132 s D₀) a + e i) b).coeff l)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h_abs_hyp_36 i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 : (m : ℝ) * Real.log 2 ≤ m :=
    mul_le_of_le_one_right (Nat.cast_nonneg m) log_le_lem_1130
  have hP : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ linearRecurrenceDef_234 s D₀ := by positivity
  have core_arithmetic_prop_lem_2620 : (h : ℝ) + linearRecurrenceDef_234 s D₀ * ((m : ℝ) + 1) ^ linearRecurrenceDef_234 s D₀ * (h + D₀ + 1)
      + 1 ≤ ((m : ℝ) + 1) ^ linearRecurrenceDef_234 s D₀ * (linearRecurrenceDef_234 s D₀ * (h + D₀ + 1) + 1)
        + h + 1 := by nlinarith
  have hout := mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 (Nat.cast_nonneg (α := ℝ) m)
  unfold polyMatrixDef
  push_cast
  nlinarith

end Arithmetic2.Roth.Positivity
