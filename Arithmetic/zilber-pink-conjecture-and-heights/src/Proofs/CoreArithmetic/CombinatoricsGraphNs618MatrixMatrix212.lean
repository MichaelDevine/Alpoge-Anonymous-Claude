module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MvpolyPolySum
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace CoreArithmeticNs1702

open Classical in
def matrixMatrixDef_212 {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) ℤ) : OnePoint K :=
  if (g 0 0 : K) = 0 then OnePoint.infty else ((-(g 0 1 : K) / (g 0 0 : K) : K) : OnePoint K)

theorem core_arithmetic_prop_of_matrix_lem_76 {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) ℤ) :
    mvpolyPolySumDef_34 g (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (matrixMatrixDef_212 (K := K) g)) = 0 := by
  unfold matrixMatrixDef_212
  split_ifs with h
  · simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2, mvpolyPolySumDef_34, h]
  · simp only [ConvexMeasureNs2026.IsConvexMeasureExistsPred2, mvpolyPolySumDef_34]
    simp only [OnePoint.elim_some]
    field_simp
    ring

theorem core_arithmetic_eq_zero_of_matrix_lem_12 {K : Type} [Field K] {g h : Matrix (Fin 2) (Fin 2) ℤ} {x : K × K}
    (hx : x ≠ 0) (hg : mvpolyPolySumDef_34 g x = 0) (hh : mvpolyPolySumDef_34 h x = 0) :
    ((g 0 0 * h 0 1 - g 0 1 * h 0 0 : ℤ) : K) = 0 := by
  unfold mvpolyPolySumDef_34 at hg hh
  push_cast
  have h1 : ((g 0 0 : K) * h 0 1 - g 0 1 * h 0 0) * x.1 = 0 := by
    linear_combination (h 0 1 : K) * hg - (g 0 1 : K) * hh
  have h2 : ((g 0 0 : K) * h 0 1 - g 0 1 * h 0 0) * x.2 = 0 := by
    linear_combination (g 0 0 : K) * hh - (h 0 0 : K) * hg
  by_contra coeff_ne_zero_of_val_lem
  apply hx
  ext
  · exact (mul_eq_zero.1 h1).resolve_left coeff_ne_zero_of_val_lem
  · exact (mul_eq_zero.1 h2).resolve_left coeff_ne_zero_of_val_lem

theorem inj_eq_of_matrix_lem_2 {k : ℕ} {submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ}
    (hap : Pairwise fun v w => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 w 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 w 0 0 ≠ 0) :
    Function.Injective fun v => matrixMatrixDef_212 (K := ℚ) (submoduleZmodDef_2 v) := by
  intro v w hvw
  by_contra coeff_ne_zero_of_val_lem
  apply hap coeff_ne_zero_of_val_lem
  have hw : mvpolyPolySumDef_34 (submoduleZmodDef_2 w) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (matrixMatrixDef_212 (K := ℚ) (submoduleZmodDef_2 v))) = 0 := by
    rw [show matrixMatrixDef_212 (K := ℚ) (submoduleZmodDef_2 v) = matrixMatrixDef_212 (submoduleZmodDef_2 w) from hvw]
    exact core_arithmetic_prop_of_matrix_lem_76 (submoduleZmodDef_2 w)
  exact_mod_cast core_arithmetic_eq_zero_of_matrix_lem_12 (ConvexMeasureNs2026.convex_measure_ne_zero_lem_80 _) (core_arithmetic_prop_of_matrix_lem_76 (submoduleZmodDef_2 v)) hw

theorem core_arithmetic_prop_lem_3780 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {z : M.F} {R : ℕ} (h : IsConvexMeasureEqPred84 z 1 R) :
    ConvexMeasureNs2026.ConvexMeasureNs836 z R :=
  ⟨fun a => by simpa using h.1 a, h.2.1, h.2.2 _ (by linarith)⟩

theorem core_arithmetic_le_lem_1932 {L : Type*} [CoreArithmeticExtendNs4 L] (hm : mass_2 L = 1) {z : FilteredRingGrading L} {R : ℝ} (h : ConvexMeasureExactNs z R) :
    0 ≤ R := by
  by_contra hR
  push Not at hR
  have e : (⊥ : L) = ⊤ := (h.2 (-R) (by linarith)).symm.trans h.1
  have core_arithmetic_eq_lem_15176 := hm
  rw [mass_2, ← e, CoreArithmeticExtendNs4.val_bot] at core_arithmetic_eq_lem_15176
  norm_num at core_arithmetic_eq_lem_15176

theorem convex_measure_dvd_of_log_lem (ω : ConvexMeasureNs10) {N : ℤ} (hN : N ≠ 0) :
    ω.ConvexMeasureNs2124 (Real.log |N| / ω.Λ) fun P => ¬ ((P : ℕ) : ℤ) ∣ N := by
  classical
  have hsum : ∑ P ∈ ω.S, (if ((P : ℕ) : ℤ) ∣ N then (1 : ℝ) else 0) * Real.log (P : ℕ) ≤ Real.log |N| := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hpos : ∀ P ∈ ω.S.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ N), ((P : ℕ) : ℝ) ≠ 0 :=
      fun P _ => by exact_mod_cast P.2.ne_zero
    rw [← Real.log_prod hpos]
    have hdvd : (∏ P ∈ ω.S.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ N), (P : ℕ)) ∣ N.natAbs := by
      have h_step_hyp_6472 := Finset.prod_image (s := ω.S.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ N))
        (f := fun p : ℕ => p) (g := fun P : Nat.Primes => (P : ℕ)) (fun P _ Q _ h => Subtype.ext h)
      simp only at h_step_hyp_6472
      rw [← h_step_hyp_6472]
      refine Finset.prod_primes_dvd _ (fun p hp => ?_) (fun p hp => ?_)
      · obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hp
        exact P.2.prime
      · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hp
        exact Int.natCast_dvd.1 (Finset.mem_filter.1 hP).2
    have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hN) hdvd
    apply Real.log_le_log
    · exact Finset.prod_pos fun P _ => by exact_mod_cast P.2.pos
    · have habs : ((N.natAbs : ℕ) : ℝ) = |(N : ℝ)| := by simp [Nat.cast_natAbs, Int.cast_abs]
      rw [← habs]
      exact_mod_cast hle
  have key := ω.core_arithmetic_lt_of_log_prime_lem (fun P => if ((P : ℕ) : ℤ) ∣ N then (1 : ℝ) else 0)
    (fun P => by split_ifs <;> norm_num) one_pos hsum
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω key (by rw [one_mul]) fun P _ h => ?_
  intro hd
  simp [hd] at h

theorem core_arithmetic_le_lem_6316 {S δ Λ X : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hΛ : S ^ 20 ≤ Λ)
    (hX : X ≤ 10 ^ 5 * S ^ 7) : X / Λ ≤ δ / 3 := by
  have hS0 : 0 < S := by linarith
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h1 : X / Λ ≤ 10 ^ 5 * S ^ 7 / S ^ 20 :=
    calc X / Λ ≤ 10 ^ 5 * S ^ 7 / Λ := by gcongr
      _ ≤ 10 ^ 5 * S ^ 7 / S ^ 20 := by gcongr
  have h_step_hyp_24836 : (3 * 10 ^ 5 : ℝ) ≤ S ^ 12 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS 12)
  have h2 : 10 ^ 5 * S ^ 7 / S ^ 20 ≤ 1 / S / 3 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right h_step_hyp_24836 (le_of_lt (pow_pos hS0 8))
    calc 10 ^ 5 * S ^ 7 * (S * 3) = 3 * 10 ^ 5 * S ^ 8 := by ring
      _ ≤ S ^ 12 * S ^ 8 := this
      _ = 1 * S ^ 20 := by ring
  linarith [div_le_div_of_nonneg_right hδ (by norm_num : (0 : ℝ) ≤ 3)]

theorem abs_le_lem_2422 {t : Matrix (Fin 2) (Fin 2) ℤ} {H : ℕ} (h : matrixMatrixDef_2 t ≤ H) (i j : Fin 2) :
    |(t i j : ℝ)| ≤ H := by
  have h1 : (t i j).natAbs ≤ matrixMatrixDef_2 t := by
    unfold matrixMatrixDef_2
    exact Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (t p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  have h2 : |(t i j : ℝ)| = ((t i j).natAbs : ℝ) := by simp [Nat.cast_natAbs, Int.cast_abs]
  rw [h2]
  exact_mod_cast h1.trans h

theorem log_abs_le_of_matrix_lem_2 {t : Matrix (Fin 2) (Fin 2) ℤ} {H : ℕ} (h : matrixMatrixDef_2 t ≤ H) {i j : Fin 2}
    (coeff_ne_zero_of_val_lem : t i j ≠ 0) : Real.log |(t i j : ℝ)| ≤ Real.log H :=
  Real.log_le_log (abs_pos.2 (by exact_mod_cast coeff_ne_zero_of_val_lem)) (abs_le_lem_2422 h i j)

theorem log_abs_le_of_matrix_lem_6 {g h : Matrix (Fin 2) (Fin 2) ℤ} {H : ℕ} (hH : 1 ≤ H) (hg : matrixMatrixDef_2 g ≤ H)
    (hh : matrixMatrixDef_2 h ≤ H) (coeff_ne_zero_of_val_lem : g 0 0 * h 0 1 - g 0 1 * h 0 0 ≠ 0) :
    Real.log |((g 0 0 * h 0 1 - g 0 1 * h 0 0 : ℤ) : ℝ)| ≤ 1 + 2 * Real.log H := by
  have h_ne_zero_hyp_280 : (0 : ℝ) < H := by exact_mod_cast hH
  have hb : |((g 0 0 * h 0 1 - g 0 1 * h 0 0 : ℤ) : ℝ)| ≤ 2 * (H : ℝ) ^ 2 := by
    push_cast
    have e1 := abs_le_lem_2422 hg 0 0
    have e2 := abs_le_lem_2422 hh 0 1
    have matrix_linear_eq_lem_9940 := abs_le_lem_2422 hg 0 1
    have matrix_linear_eq_lem_662 := abs_le_lem_2422 hh 0 0
    calc |(g 0 0 : ℝ) * h 0 1 - g 0 1 * h 0 0| ≤ |(g 0 0 : ℝ) * h 0 1| + |(g 0 1 : ℝ) * h 0 0| :=
          abs_sub _ _
      _ = |(g 0 0 : ℝ)| * |(h 0 1 : ℝ)| + |(g 0 1 : ℝ)| * |(h 0 0 : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ H * H + H * H := by gcongr
      _ = 2 * (H : ℝ) ^ 2 := by ring
  calc Real.log |((g 0 0 * h 0 1 - g 0 1 * h 0 0 : ℤ) : ℝ)| ≤ Real.log (2 * (H : ℝ) ^ 2) :=
        Real.log_le_log (abs_pos.2 (by exact_mod_cast coeff_ne_zero_of_val_lem)) hb
    _ = Real.log 2 + 2 * Real.log H := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
    _ ≤ 1 + 2 * Real.log H := by linarith [Real.log_two_lt_d9]

theorem convex_measure_le_lem_1280 {S δ Λ k R X : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hΛ : S ^ 20 ≤ Λ)
    (ha0 : 0 < k * R) (ha : k * R ≤ S) (hX : X ≤ 5000 * S ^ 3) :
    2 * k * R * X / (δ ^ 2 / (4 * k * R) * Λ) ≤ δ / 3 := by
  have hS0 : 0 < S := by linarith
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have e : 2 * k * R * X / (δ ^ 2 / (4 * k * R) * Λ) = 2 * (k * R) * X * (4 * (k * R) / δ ^ 2) / Λ := by
    field_simp
  rw [e]
  apply core_arithmetic_le_lem_6316 hS hδ hΛ
  have h_le_hyp_11772 : 1 ≤ S * δ := by
    rw [div_le_iff₀ hS0] at hδ
    linarith
  have hc0 : 0 ≤ 4 * (k * R) / δ ^ 2 := by positivity
  have hc : 4 * (k * R) / δ ^ 2 ≤ 4 * S ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : 1 ≤ (S * δ) ^ 2 := one_le_pow₀ h_le_hyp_11772
    nlinarith
  have hb : 2 * (k * R) * X ≤ 10 ^ 4 * S ^ 4 := by
    have h1 : 2 * (k * R) * X ≤ 2 * (k * R) * (5000 * S ^ 3) :=
      mul_le_mul_of_nonneg_left hX (by positivity)
    have h2 : 2 * (k * R) * (5000 * S ^ 3) ≤ 2 * S * (5000 * S ^ 3) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  calc 2 * (k * R) * X * (4 * (k * R) / δ ^ 2) ≤ 10 ^ 4 * S ^ 4 * (4 * (k * R) / δ ^ 2) :=
        mul_le_mul_of_nonneg_right hb hc0
    _ ≤ 10 ^ 4 * S ^ 4 * (4 * S ^ 3) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 4 * 10 ^ 4 * S ^ 7 := by ring
    _ ≤ 10 ^ 5 * S ^ 7 := by nlinarith [pow_pos hS0 7]

end CoreArithmeticNs1702

end AnalyticZeroFree
