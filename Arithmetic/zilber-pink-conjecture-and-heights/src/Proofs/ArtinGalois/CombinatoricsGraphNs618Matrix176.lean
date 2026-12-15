module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1034
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogPrimeInj

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2156
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def matrixDef_176 : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0]

theorem matrix_exists_lem_100 : (toF (matrixDef_176 (L := L)) : Matrix (Fin 2) (Fin 2) L) = ConvexMeasureNs2026.matrixDef_26 (OnePoint.infty : OnePoint L) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toF, matrixDef_176, ConvexMeasureNs2026.matrixDef_26]

private theorem artin_galois_exists_lem_786 (i l : Fin 2) : ∃ x : ℤ, matrixDef_176 (L := L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨0, by simp [matrixDef_176], by omega⟩
  · exact ⟨1, by simp [matrixDef_176], by omega⟩
  · exact ⟨-1, by simp [matrixDef_176], by omega⟩
  · exact ⟨0, by simp [matrixDef_176], by omega⟩

private theorem artin_galois_le_lem_2856 (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, coreArithmeticDef_198 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [coreArithmeticDef_198], by omega⟩
  · exact ⟨-c, by simp [coreArithmeticDef_198], by simp⟩
  · exact ⟨0, by simp [coreArithmeticDef_198], by omega⟩
  · exact ⟨1, by simp [coreArithmeticDef_198], by omega⟩

private theorem artin_galois_eq_lem_3860 (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

private def artinGaloisDef_880 (w : CombinatoricsGraphNs232 L) {k : ℕ} (cN : Fin k → ℤ) (D : ConvexMeasureNs2026.Data2 w.W.M k)
    (hg : ∀ v, D.g v = toF (coreArithmeticDef_198 ((cN v : ℤ) : 𝓞 L))) (y : w.W.M.F) {R₁ : ℕ} (hyI : ConvexMeasureNs836 y R₁) :
    ConvexMeasureNs2026.Data2 w.W.M (k + 1) where
  g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (toF (matrixDef_176 (L := L)))
  det v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [matrix_exists_lem_100, ConvexMeasureNs2026.matrixDef_26, Matrix.det_fin_two]
    · simpa using D.det v
  IsMatrixLePred24 := by
    intro v v'
    refine Fin.lastCases ?_ (fun u => ?_) v <;> refine Fin.lastCases ?_ (fun u' => ?_) v' <;> intro h
    · exact absurd rfl h
    · simp [hg, matrix_exists_lem_100, ConvexMeasureNs2026.matrixDef_26, coreArithmeticDef_198]
    · simp [hg, matrix_exists_lem_100, ConvexMeasureNs2026.matrixDef_26, coreArithmeticDef_198]
    · simpa using D.IsMatrixLePred24 (fun e => h (by rw [e]))
  z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
  R := Fin.snoc (α := fun _ => ℕ) D.R R₁
  int v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa using hyI
    · simpa using D.int v

private def artinGaloisDef_766 (w : CombinatoricsGraphNs232 L) {k : ℕ} (cN : Fin k → ℤ) (D : ConvexMeasureNs2026.Data2 w.W.M k)
    (hg : ∀ v, D.g v = toF (coreArithmeticDef_198 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.ConvexMeasureReductionNs2 (D.z v)) (hk : 1 ≤ k)
    (y : w.W.M.F) (hyf : w.ConvexMeasureReductionNs2 y) {R₁ : ℕ} (hyI : ConvexMeasureNs836 y R₁) : w.ArtinGaloisNs1830 (k + 1) where
  toData2 := artinGaloisDef_880 w cN D hg y hyI
  submoduleZmodDef_2 := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) (𝓞 L)) (fun v => coreArithmeticDef_198 ((cN v : ℤ) : 𝓞 L)) matrixDef_176
  cast v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [artinGaloisDef_880]
    · simp [artinGaloisDef_880, hg]
  one v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [matrixDef_176, Matrix.det_fin_two]
    · simp [coreArithmeticDef_198, Matrix.det_fin_two]
  fin v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa [artinGaloisDef_880] using hyf
    · simpa [artinGaloisDef_880] using hfin v
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    have h_le_hyp_1782 : 1 ≤ ∑ v, ((cN v).natAbs + 1) := le_trans (by omega) (Finset.single_le_sum
      (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
    refine Fin.lastCases ?_ (fun v => ?_) v
    · obtain ⟨x, hx, hx1⟩ := artin_galois_exists_lem_786 (L := L) i l
      simp only [Fin.snoc_last]
      rw [hx, artin_galois_eq_lem_3860]
      exact_mod_cast hx1.trans h_le_hyp_1782
    · obtain ⟨x, hx, hxc⟩ := artin_galois_le_lem_2856 (L := L) (cN v) i l
      simp only [Fin.snoc_castSucc]
      rw [hx, artin_galois_eq_lem_3860]
      have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
        (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
      exact_mod_cast h1

private theorem card_le_of_log_lem_6 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {m : ℕ} (E : w.ArtinGaloisNs1830 m) {T X : ℝ} (hT : 100 ≤ T)
    (h_le_hyp_1638 : 500 ≤ X) (h_le_hyp_286 : T ≤ X) (h_eq_hyp_1778 : (E.PolynomialRingsNs1248 : ℝ) ≤ X) (h_step_hyp_56438 : ∑ v, w.height_2 (E.z v) ≤ X)
    (h_log_hyp_368 : Real.log (E.H : ℝ) ≤ X + X ^ 2) (prop_fld_2202 : w.artinGaloisDef_1328 ≤ T) (h_step_hyp_41072 : (Fintype.card w.D : ℝ) ≤ T)
    (hΛ : X ^ 90 ≤ ω.Λ) : 2 * (Fintype.card w.D : ℝ) * IsLogPrimeInjEqZeroPred w E / ω.Λ ≤ 1 / 4 := by
  have h_step_hyp_53190 : (0 : ℝ) ≤ (E.PolynomialRingsNs1248 : ℝ) := Nat.cast_nonneg _
  have h_le_hyp_1782 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have h_step_hyp_532 : 0 ≤ Real.log (2 * (E.H : ℝ) * (E.PolynomialRingsNs1248 : ℝ)) := by
    rcases eq_or_lt_of_le h_step_hyp_53190 with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
    · have h1 : (1 : ℝ) ≤ (E.PolynomialRingsNs1248 : ℝ) := by
        have : 0 < E.PolynomialRingsNs1248 := by exact_mod_cast h0
        exact_mod_cast this
      exact Real.log_nonneg (by nlinarith only [h1, h_le_hyp_1782])
  have h_step_hyp_54720 : Real.log (2 * (E.H : ℝ) * (E.PolynomialRingsNs1248 : ℝ)) ≤ 2 * X ^ 2 := by
    rcases eq_or_lt_of_le h_step_hyp_53190 with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
      positivity
    · rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) (by linarith only [h_le_hyp_1782])]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h3 := Real.log_le_sub_one_of_pos h0
      nlinarith only [h2, h3, h_log_hyp_368, h_eq_hyp_1778, h_le_hyp_1638]
  have h_step_hyp_61424 : 0 ≤ X := by linarith only [h_le_hyp_1638]
  have h_ne_zero_hyp_1368 : 0 ≤ (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.PolynomialRingsNs1248 : ℝ)) := by positivity
  have hA : (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.PolynomialRingsNs1248 : ℝ)) ≤ X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left h_step_hyp_54720 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_step_hyp_53190 h_eq_hyp_1778 2) (by positivity))
  have h_step_hyp_61688 : w.artinGaloisDef_1328 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.PolynomialRingsNs1248 : ℝ)) ≤ X * (2 * X ^ 4) := by
    rw [mul_assoc]
    have h1 := mul_le_mul_of_nonneg_right prop_fld_2202 h_ne_zero_hyp_1368
    have h2 := mul_le_mul h_le_hyp_286 (show (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.PolynomialRingsNs1248 : ℝ)) ≤ 2 * X ^ 4 by
      nlinarith only [hA]) h_ne_zero_hyp_1368 h_step_hyp_61424
    linarith only [h1, h2]
  have hI : ∑ v, w.height_2 (E.z v) + w.artinGaloisDef_1328 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.PolynomialRingsNs1248 : ℝ)) ≤
      X + 2 * X ^ 5 := by nlinarith only [h_step_hyp_61688, h_step_hyp_56438]
  have hE : IsLogPrimeInjEqZeroPred w E = 2 * (E.PolynomialRingsNs1248 : ℝ) * (∑ v, w.height_2 (E.z v) +
      w.artinGaloisDef_1328 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.PolynomialRingsNs1248 : ℝ))) := rfl
  have hB1 : IsLogPrimeInjEqZeroPred w E ≤ 2 * X * (X + 2 * X ^ 5) := by
    rw [hE]
    have h1 := mul_le_mul_of_nonneg_left hI (show 0 ≤ 2 * (E.PolynomialRingsNs1248 : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * (E.PolynomialRingsNs1248 : ℝ) ≤ 2 * X by linarith only [h_eq_hyp_1778])
      (show 0 ≤ X + 2 * X ^ 5 by positivity)
    linarith only [h1, h2]
  have h_card_le_hyp_84 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have val_fld_2436 : (Fintype.card w.D : ℝ) * IsLogPrimeInjEqZeroPred w E ≤ X * (2 * X * (X + 2 * X ^ 5)) :=
    (mul_le_mul_of_nonneg_left hB1 h_card_le_hyp_84).trans
      (mul_le_mul_of_nonneg_right (h_step_hyp_41072.trans h_le_hyp_286) (by positivity))
  have h_le_hyp_1786 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) ≤ X ^ 8 := by
    have h7 : 0 ≤ X ^ 7 := by positivity
    have h_dvd_hyp_30 : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ (by linarith only [h_le_hyp_1638]) (by norm_num)
    have e1 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) = 16 * X ^ 3 + 32 * X ^ 7 := by ring
    have e2 : X ^ 8 = X * X ^ 7 := by ring
    rw [e1, e2]
    nlinarith only [h7, h_dvd_hyp_30, h_le_hyp_1638]
  have h_le_hyp_8796 : X ^ 8 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [h_le_hyp_1638]) (by norm_num)
  rw [div_le_iff₀ ω.val_fld_550]
  linarith only [val_fld_2436, h_le_hyp_1786, h_le_hyp_8796, hΛ]

theorem artin_galois_prop_of_log_card_lem_24 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {k : ℕ} (cN : Fin k → ℤ) (D : ConvexMeasureNs2026.Data2 w.W.M k)
    (hg : ∀ v, D.g v = toF (coreArithmeticDef_198 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.ConvexMeasureReductionNs2 (D.z v)) {T R B : ℝ}
    (hT : 100 ≤ T) (hk : 3 ≤ k) (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hD : ∀ v, w.height_2 (D.z v) ≤ B) (diff_on_diff_exists_lem_8 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2) (prop_fld_2202 : w.artinGaloisDef_1328 ≤ T)
    (h_step_hyp_41072 : (Fintype.card w.D : ℝ) ≤ T) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ)
    (y : w.W.M.F) (hyf : w.ConvexMeasureReductionNs2 y) {R₁ : ℕ} (hyI : ConvexMeasureNs836 y R₁) (hR₁ : (R₁ : ℝ) ≤ R) (hyh : w.height_2 y ≤ R) :
    ∃ E : w.ArtinGaloisNs1830 (k + 1), (∀ v : Fin k, E.submoduleZmodDef_2 v.castSucc = coreArithmeticDef_198 ((cN v : ℤ) : 𝓞 L)) ∧
      E.submoduleZmodDef_2 (Fin.last k) = matrixDef_176 ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      2 * (Fintype.card w.D : ℝ) * IsLogPrimeInjEqZeroPred w E / ω.Λ ≤ 1 / 4 := by
  set E := artinGaloisDef_766 w cN D hg hfin (by omega) y hyf hyI with h_step_hyp_46612
  refine ⟨E, fun v => by simp [h_step_hyp_46612, artinGaloisDef_766], by simp [h_step_hyp_46612, artinGaloisDef_766],
    fun v => by simp [h_step_hyp_46612, artinGaloisDef_766, artinGaloisDef_880], fun v => by simp [h_step_hyp_46612, artinGaloisDef_766, artinGaloisDef_880],
    by simp [h_step_hyp_46612, artinGaloisDef_766, artinGaloisDef_880], by simp [h_step_hyp_46612, artinGaloisDef_766, artinGaloisDef_880], ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have core_arithmetic_exists_lem_758 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have h_le_hyp_1638 : 500 ≤ X := by rw [hX]; nlinarith only [core_arithmetic_exists_lem_758, hS]
  have h_le_hyp_540 : ∀ y : ℝ, 0 ≤ y → y ≤ R + B + T + 100 → ((k : ℝ) + 1) * y ≤ X := fun y hy0 hy => by
    rw [hX]
    exact mul_le_mul (by linarith only) hy hy0 (by linarith only [hS])
  have h_le_hyp_286 : T ≤ X := by
    have := h_le_hyp_540 T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, core_arithmetic_exists_lem_758, hT]
  have h_step_hyp_880 : (k : ℝ) ≤ X := by
    have := h_le_hyp_540 1 zero_le_one (by linarith only [hS]); linarith only [this]
  have h_sum_eq_hyp_34 : (E.PolynomialRingsNs1248 : ℝ) = ∑ v, (D.R v : ℝ) + R₁ := by
    simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, h_step_hyp_46612, artinGaloisDef_766, artinGaloisDef_880, Fin.sum_univ_castSucc]
  have h_eq_hyp_1778 : (E.PolynomialRingsNs1248 : ℝ) ≤ X := by
    have h1 : ∑ v, (D.R v : ℝ) ≤ k * R := by
      calc ∑ v, (D.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    have h2 := h_le_hyp_540 R (by linarith only [hR1]) (by linarith only [hB0, hT])
    rw [h_sum_eq_hyp_34]
    linarith only [h1, h2, hR₁]
  have h_sum_hyp_256 : ∑ v, w.height_2 (E.z v) = ∑ v, w.height_2 (D.z v) + w.height_2 y := by
    simp [h_step_hyp_46612, artinGaloisDef_766, artinGaloisDef_880, Fin.sum_univ_castSucc]
  have h_step_hyp_56438 : ∑ v, w.height_2 (E.z v) ≤ X := by
    have h1 : ∑ v, w.height_2 (D.z v) ≤ k * B := by
      calc ∑ v, w.height_2 (D.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    have h2 := h_le_hyp_540 (R + B) (by linarith only [hR1, hB0]) (by linarith only [hT])
    rw [h_sum_hyp_256]
    nlinarith only [h1, h2, hyh, core_arithmetic_exists_lem_758, hB0, hR1]
  have h_le_hyp_196 : (E.H : ℝ) ≤ k * Real.exp (T ^ 2) := by
    show (((∑ v, ((cN v).natAbs + 1) : ℕ)) : ℝ) ≤ _
    push_cast
    calc ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => by
          have h1 : (0 : ℝ) < 1 + |(cN v : ℝ)| := by positivity
          have h2 := (Real.log_le_iff_le_exp h1).1 (diff_on_diff_exists_lem_8 v)
          rw [Nat.cast_natAbs, Int.cast_abs]
          linarith only [h2]
      _ = k * Real.exp (T ^ 2) := by simp
  have h_le_hyp_1782 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have h_log_hyp_368 : Real.log (E.H : ℝ) ≤ X + X ^ 2 := by
    have h1 := Real.log_le_log (by linarith only [h_le_hyp_1782]) h_le_hyp_196
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) h_le_hyp_286 2
    linarith only [h1, h2, h3, h_step_hyp_880]
  exact card_le_of_log_lem_6 w E hT h_le_hyp_1638 h_le_hyp_286 h_eq_hyp_1778 h_step_hyp_56438 h_log_hyp_368 prop_fld_2202 h_step_hyp_41072 hΛ

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2156
