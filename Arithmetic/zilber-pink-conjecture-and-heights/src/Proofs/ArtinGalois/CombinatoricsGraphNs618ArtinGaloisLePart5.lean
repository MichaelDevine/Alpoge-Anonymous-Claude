module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1034
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogPrimeInj

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs158
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2540

private theorem artin_galois_le_lem_1390 (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, coreArithmeticDef_198 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [coreArithmeticDef_198], by omega⟩
  · exact ⟨-c, by simp [coreArithmeticDef_198], by simp⟩
  · exact ⟨0, by simp [coreArithmeticDef_198], by omega⟩
  · exact ⟨1, by simp [coreArithmeticDef_198], by omega⟩

private theorem artin_galois_eq_lem_774 (x : ℤ) :
    NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

private theorem artin_galois_le_lem_2736 (a : 𝓞 L) (i l : Fin 2) :
    NumberField.house ((coreArithmeticDef_198 a i l : 𝓞 L) : L) ≤ NumberField.house (a : L) + 1 := by
  have h0 := NumberField.house_nonneg (a : L)
  have h1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
  have hz : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
  have hneg : NumberField.house (-(a : L)) = NumberField.house (a : L) := by
    simp [NumberField.house]
  fin_cases i <;> fin_cases l <;> simp [coreArithmeticDef_198, h1, hz, hneg] <;> linarith

private theorem exp_sum_le_of_log_abs_lem {k : ℕ} (cN : Fin k → ℤ) (a : 𝓞 L) {T : ℝ}
    (diff_on_diff_exists_lem_8 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2)
    (h_step_hyp_25766 : Real.log (1 + NumberField.house (a : L)) ≤ T ^ 2) :
    ((∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 : ℕ) : ℝ) ≤
      ((k : ℝ) + 2) * Real.exp (T ^ 2) := by
  have he1 : 1 ≤ Real.exp (T ^ 2) := Real.one_le_exp (by positivity)
  have hc : ∀ v, ((cN v).natAbs : ℝ) + 1 ≤ Real.exp (T ^ 2) := fun v => by
    have h := (Real.log_le_iff_le_exp (by positivity)).1 (diff_on_diff_exists_lem_8 v)
    rw [Nat.cast_natAbs, Int.cast_abs]
    linarith only [h]
  have ha0 := NumberField.house_nonneg (a : L)
  have ha := (Real.log_le_iff_le_exp (by positivity)).1 h_step_hyp_25766
  have hceil := Nat.ceil_lt_add_one ha0
  push_cast
  have hs : ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ (k : ℝ) * Real.exp (T ^ 2) := by
    calc ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => hc v
      _ = k * Real.exp (T ^ 2) := by simp
  nlinarith only [hs, ha, hceil, he1]

private theorem card_le_of_log_lem_2 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {m : ℕ} (E : w.ArtinGaloisNs1830 m) {X : ℝ} (h_le_hyp_1638 : 500 ≤ X)
    (h_eq_hyp_1778 : (E.PolynomialRingsNs1248 : ℝ) ≤ X) (h_step_hyp_56438 : ∑ v, w.height_2 (E.z v) ≤ X) (prop_fld_2202 : w.artinGaloisDef_1328 ≤ X)
    (h_step_hyp_41072 : (Fintype.card w.D : ℝ) ≤ X) (h_log_hyp_368 : Real.log (E.H : ℝ) ≤ X + X ^ 2) (hΛ : X ^ 8 ≤ ω.Λ) :
    2 * (Fintype.card w.D : ℝ) * IsLogPrimeInjEqZeroPred w E / ω.Λ ≤ 1 / 4 := by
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
  have h_ne_zero_hyp_1368 : 0 ≤ (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.PolynomialRingsNs1248 : ℝ)) := mul_nonneg (by positivity) h_step_hyp_532
  have hA : (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.PolynomialRingsNs1248 : ℝ)) ≤ X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left h_step_hyp_54720 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_step_hyp_53190 h_eq_hyp_1778 2) (by positivity))
  have h_step_hyp_61688 : w.artinGaloisDef_1328 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.PolynomialRingsNs1248 : ℝ)) ≤ X * (2 * X ^ 4) := by
    rw [mul_assoc]
    exact mul_le_mul prop_fld_2202 (by nlinarith only [hA]) h_ne_zero_hyp_1368 h_step_hyp_61424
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
    (mul_le_mul_of_nonneg_left hB1 h_card_le_hyp_84).trans (mul_le_mul_of_nonneg_right h_step_hyp_41072 (by positivity))
  have h_le_hyp_1786 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) ≤ X ^ 8 := by
    have h7 : 0 ≤ X ^ 7 := by positivity
    have h_dvd_hyp_30 : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ (by linarith only [h_le_hyp_1638]) (by norm_num)
    have e1 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) = 16 * X ^ 3 + 32 * X ^ 7 := by ring
    have e2 : X ^ 8 = X * X ^ 7 := by ring
    rw [e1, e2]
    nlinarith only [h7, h_dvd_hyp_30, h_le_hyp_1638]
  rw [div_le_iff₀ ω.val_fld_550]
  linarith only [val_fld_2436, h_le_hyp_1786, hΛ]

end ArtinGaloisNs2540

open ArtinGaloisNs2540 in
theorem artin_galois_prop_of_log_card_lem_34 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {k : ℕ} (cN : Fin k → ℤ) (D : ConvexMeasureNs2026.Data2 w.W.M k)
    (hg : ∀ v, D.g v = toF (coreArithmeticDef_198 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.ConvexMeasureReductionNs2 (D.z v)) {T R B : ℝ}
    (hT : 100 ≤ T) (hk : 3 ≤ k) (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hD : ∀ v, w.height_2 (D.z v) ≤ B) (diff_on_diff_exists_lem_8 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2) (prop_fld_2202 : w.artinGaloisDef_1328 ≤ T)
    (h_step_hyp_41072 : (Fintype.card w.D : ℝ) ≤ T) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ)
    (a : 𝓞 L) (ha : ∀ v, a ≠ ((cN v : ℤ) : 𝓞 L)) (h_step_hyp_25766 : Real.log (1 + NumberField.house (a : L)) ≤ T ^ 2)
    (y : w.W.M.F) (hyf : w.ConvexMeasureReductionNs2 y) {R₁ : ℕ} (hyI : ConvexMeasureNs836 y R₁) (hR₁ : (R₁ : ℝ) ≤ R) (hyh : w.height_2 y ≤ R) :
    ∃ E : w.ArtinGaloisNs1830 (k + 1), (∀ v : Fin k, E.submoduleZmodDef_2 v.castSucc = coreArithmeticDef_198 ((cN v : ℤ) : 𝓞 L)) ∧
      E.submoduleZmodDef_2 (Fin.last k) = coreArithmeticDef_198 a ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      2 * (Fintype.card w.D : ℝ) * IsLogPrimeInjEqZeroPred w E / ω.Λ ≤ 1 / 4 := by
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 L) L
  obtain ⟨E, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, hH⟩ : ∃ E : w.ArtinGaloisNs1830 (k + 1),
      (∀ v : Fin k, E.submoduleZmodDef_2 v.castSucc = coreArithmeticDef_198 ((cN v : ℤ) : 𝓞 L)) ∧
      E.submoduleZmodDef_2 (Fin.last k) = coreArithmeticDef_198 a ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      E.H = ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 := by
    refine ⟨{
      toData2 :=
        { g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (toF (coreArithmeticDef_198 a))
          det := fun v => by
            induction v using Fin.lastCases with
            | last => simp [toF, coreArithmeticDef_198, Matrix.det_fin_two]
            | cast v => simpa using D.det v
          IsMatrixLePred24 := fun v u hvu => by
            induction v using Fin.lastCases with
            | last =>
              induction u using Fin.lastCases with
              | last => exact absurd rfl hvu
              | cast u =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc, hg u, toF, coreArithmeticDef_198]
                intro h
                apply ha u
                apply hinj
                simp at h
                simpa using h.symm
            | cast v =>
              induction u using Fin.lastCases with
              | last =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc, hg v, toF, coreArithmeticDef_198]
                intro h
                apply ha v
                apply hinj
                simp at h
                simpa using h
              | cast u =>
                simpa using D.IsMatrixLePred24 (fun h => hvu (by rw [h]))
          z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
          R := Fin.snoc (α := fun _ => ℕ) D.R R₁
          int := fun v => by
            induction v using Fin.lastCases with
            | last => simpa using hyI
            | cast v => simpa using D.int v }
      submoduleZmodDef_2 := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) (𝓞 L)) (fun v => coreArithmeticDef_198 ((cN v : ℤ) : 𝓞 L))
        (coreArithmeticDef_198 a)
      cast := fun v => by
        induction v using Fin.lastCases with
        | last => simp
        | cast v => simpa using hg v
      one := fun v => by
        induction v using Fin.lastCases with
        | last => simp [coreArithmeticDef_198, Matrix.det_fin_two]
        | cast v => simp [coreArithmeticDef_198, Matrix.det_fin_two]
      fin := fun v => by
        induction v using Fin.lastCases with
        | last => simpa using hyf
        | cast v => simpa using hfin v
      H := ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1
      one_le := Nat.le_add_left 1 _
      bound := fun v i l => by
        induction v using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          have h := artin_galois_le_lem_2736 a i l
          have hc := Nat.le_ceil (NumberField.house (a : L))
          push_cast
          have : (0 : ℝ) ≤ ∑ v, (((cN v).natAbs : ℝ) + 1) := by positivity
          linarith only [h, hc, this]
        | cast v =>
          simp only [Fin.snoc_castSucc]
          obtain ⟨x, hx, hxc⟩ := artin_galois_le_lem_1390 (L := L) (cN v) i l
          rw [hx, artin_galois_eq_lem_774]
          have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
            (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ v))
          have h2 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 := by omega
          exact_mod_cast h2 }, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> intros <;> simp
  refine ⟨E, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have core_arithmetic_exists_lem_758 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have h_le_hyp_1638 : 500 ≤ X := by rw [hX]; nlinarith only [core_arithmetic_exists_lem_758, hS]
  have h_le_hyp_540 : ∀ z : ℝ, 0 ≤ z → z ≤ R + B + T + 100 → (k : ℝ) * z ≤ X := fun z h_step_hyp_21172 hz => by
    rw [hX]
    exact mul_le_mul (by linarith only) hz h_step_hyp_21172 (by linarith only [hS])
  have h_le_hyp_5738 : R ≤ X := by
    have := h_le_hyp_540 R (by linarith only [hR1]) (by linarith only [hB0, hT]); nlinarith only [this, core_arithmetic_exists_lem_758, hR1]
  have h_le_hyp_286 : T ≤ X := by
    have := h_le_hyp_540 T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, core_arithmetic_exists_lem_758, hT]
  have h_step_hyp_880 : (k : ℝ) + 1 ≤ X := by
    have := h_le_hyp_540 2 (by norm_num) (by linarith only [hS]); linarith only [this, core_arithmetic_exists_lem_758]
  have h_eq_hyp_1778 : (E.PolynomialRingsNs1248 : ℝ) ≤ 2 * X := by
    unfold ConvexMeasureNs2026.Data2.PolynomialRingsNs1248
    push_cast
    rw [Fin.sum_univ_castSucc]
    simp only [h4, core_arithmetic_eq_lem_23628]
    have h1 : ∑ v : Fin k, (D.R v : ℝ) ≤ k * R := by
      calc ∑ v : Fin k, (D.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    have h2 := h_le_hyp_540 R (by linarith only [hR1]) (by linarith only [hB0, hT])
    linarith only [h1, h2, hR₁, h_le_hyp_5738]
  have h_step_hyp_56438 : ∑ v, w.height_2 (E.z v) ≤ 2 * X := by
    rw [Fin.sum_univ_castSucc]
    simp only [h3, h5]
    have h1 : ∑ v : Fin k, w.height_2 (D.z v) ≤ k * B := by
      calc ∑ v : Fin k, w.height_2 (D.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    have h2 := h_le_hyp_540 B hB0 (by linarith only [hR1, hT])
    linarith only [h1, h2, hyh, h_le_hyp_5738]
  have h_log_hyp_368 : Real.log (E.H : ℝ) ≤ 2 * X + (2 * X) ^ 2 := by
    have h_le_hyp_196 := exp_sum_le_of_log_abs_lem (L := L) cN a diff_on_diff_exists_lem_8 h_step_hyp_25766
    have h_le_hyp_1782 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
    rw [← hH] at h_le_hyp_196
    have h1 := Real.log_le_log (by linarith only [h_le_hyp_1782]) h_le_hyp_196
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 2 by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) h_le_hyp_286 2
    nlinarith only [h1, h2, h3, h_step_hyp_880, h_le_hyp_1638]
  have h_le_hyp_15082 : (2 * X) ^ 8 ≤ ω.Λ := by
    have h_dvd_hyp_98 : (2 * X) ^ 8 = 256 * X ^ 8 := by ring
    have hp : 0 ≤ X ^ 8 := by positivity
    have h_eq_hyp_32 : X ^ 9 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [h_le_hyp_1638]) (by norm_num)
    have core_arithmetic_eq_lem_2660 : X ^ 9 = X * X ^ 8 := by ring
    rw [h_dvd_hyp_98]
    nlinarith only [hp, h_eq_hyp_32, core_arithmetic_eq_lem_2660, h_le_hyp_1638, hΛ]
  exact card_le_of_log_lem_2 w E (by linarith only [h_le_hyp_1638]) h_eq_hyp_1778 h_step_hyp_56438 (by linarith only [prop_fld_2202, h_le_hyp_286, h_le_hyp_1638])
    (by linarith only [h_step_hyp_41072, h_le_hyp_286, h_le_hyp_1638]) h_log_hyp_368 h_le_hyp_15082

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs158
