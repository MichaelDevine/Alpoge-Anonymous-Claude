import Proofs.CombinatoricsGraph.AllDegreesFormCutCombinatoricsGraphEq
import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleMatrixLogCardPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

namespace CoreArithmeticNs3104

variable {A : MatrixLinearNs110} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : CoreArithmeticNs2482 A F} {e : Basis (Plane F) ℤ (𝓞 F × 𝓞 F)}

private theorem log_le_lem_1366 (m n : ℕ) (hn : 0 < n) :
    coreArithmeticDef_2634 (m * (2 * n)) ≤ 2 * n * (coreArithmeticDef_2634 m + m * (1 + Real.log n)) := by
  unfold coreArithmeticDef_2634
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have diff_on_diff_exists_lem_8 : Real.log (2 * ((m * (2 * n) : ℕ) : ℝ)) = Real.log 2 + Real.log (2 * m) + Real.log n := by
    push_cast
    rw [show (2 : ℝ) * (m * (2 * n)) = 2 * (2 * m) * n by ring, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  rw [diff_on_diff_exists_lem_8]
  have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  have hmn : (0 : ℝ) ≤ m * n := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h2 hmn]

private theorem finrank_log_le_of_matrix_lem_4 (he : IsFinrankLogExpLePred e) {ι κ : Type}
    (t : Matrix κ ι (𝓞 F)) {c : ℝ} (ht : ∀ k i, logHeightFinrankDef_2 (t k i) ≤ c) (k : κ × Plane F) (i : ι × Plane F) :
    (finrankMatrixSumDef e t k i).natAbs ≤ ⌈Real.exp (c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2)⌉₊ := by
  have hh : house ((t k.1 i.1 : 𝓞 F) : F) ≤ Real.exp (logHeightFinrankDef_2 (t k.1 i.1)) := by
    rw [logHeightFinrankDef_2, Real.exp_log (by positivity)]
    exact le_max_right _ _
  have h := (finrank_log_le_of_matrix_lem e he t k i).trans
    (mul_le_mul_of_nonneg_left (hh.trans (Real.exp_le_exp.2 (ht k.1 i.1))) (Real.exp_pos _).le)
  rw [← Real.exp_add, add_comm (8 * _)] at h
  have h' : ((finrankMatrixSumDef e t k i).natAbs : ℝ) ≤ ⌈Real.exp (c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2)⌉₊ := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h.trans (Nat.le_ceil _)
  exact_mod_cast h'

private theorem log_exp_le_lem_46 {x : ℝ} (hx : 0 ≤ x) : Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ x + Real.log 2 := by
  have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := by exact_mod_cast Nat.ceil_pos.2 (by linarith)
  have hle : (⌈Real.exp x⌉₊ : ℝ) ≤ 2 * Real.exp x := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans h1)
    linarith
  calc Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ Real.log (2 * Real.exp x) := Real.log_le_log hpos hle
    _ = x + Real.log 2 := by rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne', Real.log_exp, add_comm]

theorem core_arithmetic_prop_lem_3304 (d : ConvexMeasureNs62 A) (tensorPower : CoreArithmeticNs788 (ω := ω) B) (he : IsFinrankLogExpLePred e) :
    MatrixLogPrimeStruct (combinatoricsGraphDef_638 tensorPower.toFinrankStruct64 e d he) := by
  intro ι κ _ _ t S c s hS hc ht
  set val_fld_4966 := tensorPower.toFinrankStruct64
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD' : (finrank ℚ F : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  set Y := wittSubspaceDef_908 val_fld_4966 e S
  have hY : A.ConvexMeasureNs104 Y := core_arithmetic_eq_lem_10778 val_fld_4966 e hS
  have hsum := d.summable (finrankMatrixSumDef e t) Y hY
  have hidx : ∀ ℓ, A.matrixMatrixPrimeDef ℓ (finrankMatrixSumDef e t) Y = 2 * ((finrank ℚ F : ℝ≥0∞) * B.primeMatrixPrimeDef ℓ t S) := fun ℓ => by
    rw [core_arithmetic_eq_of_matrix_prime_lem_10, finrank_eq_of_matrix_prime_lem_2 tensorPower]
  have hfin : ∀ ℓ, B.primeMatrixPrimeDef ℓ t S ≠ ∞ := fun ℓ htop => MatrixLinearNs110.log_ne_zero_of_matrix_lem ℓ hsum (by
    rw [hidx, htop, ENNReal.mul_top hD', ENNReal.mul_top two_ne_zero])
  refine ⟨hfin, ?_⟩
  have h_eq_hyp_6764 : ∀ ℓ, A.matrixMatrixPrimeDef_2 ℓ (finrankMatrixSumDef e t) Y = 2 * finrank ℚ F * (B.primeMatrixPrimeDef ℓ t S).toReal := fun ℓ => by
    rw [MatrixLinearNs110.matrix_ne_lem_22, hidx, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
      mul_assoc]
  have hs : ∑ ℓ ∈ s, Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ (finrankMatrixSumDef e t) Y ≤ A.tau_2 (finrankMatrixSumDef e t) Y :=
    (MatrixLinearNs110.log_prime_eq_of_matrix_lem hsum).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hs' : ∑ ℓ ∈ s, Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ (finrankMatrixSumDef e t) Y =
      2 * finrank ℚ F * ∑ ℓ ∈ s, Real.log ℓ * (B.primeMatrixPrimeDef ℓ t S).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [h_eq_hyp_6764]
    ring
  set x : ℝ := c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2
  have hx : 0 ≤ x := by positivity
  have hq : ⌈Real.exp x⌉₊ ≠ 0 := (Nat.ceil_pos.2 (Real.exp_pos x)).ne'
  have hvol := CombinatoricsGraphNs838.log_card_le_of_matrix_lem_8 d hY hq (finrank_log_le_of_matrix_lem_4 he t ht)
  rw [ConvexMeasureNs62.convex_measure_eq_lem_7024, ← core_arithmetic_eq_of_matrix_lem_626 val_fld_4966 e t S, ← core_arithmetic_eq_of_matrix_lem_550 val_fld_4966 e t S, finrank_eq_lem_146] at hvol
  have diff_on_diff_exists_lem_8 := log_exp_le_lem_46 hx
  have hl : Real.log 2 ≤ (1 + Real.log (finrank ℚ F)) ^ 2 := by
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
    have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_natCast_nonneg _
    nlinarith
  have h_log_hyp_70 : Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ c + idealFinrankLogDef F := by
    unfold idealFinrankLogDef
    linarith
  have hlg := ConvexMeasureNs826.matrix_le_lem_220 (S.map (matrixLinearDef_18 t) : B.M.Sub κ)
  have mvpoly_poly_tot_deg_le_lem_206 := mul_le_mul_of_nonneg_left h_log_hyp_70 (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ F) hlg)
  have hcard : Fintype.card (ι × Plane F) + Fintype.card (κ × Plane F) =
      (Fintype.card ι + Fintype.card κ) * (2 * finrank ℚ F) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring
  have ideal_iff_lem_88 := log_le_lem_1366 (Fintype.card ι + Fintype.card κ) (finrank ℚ F) Module.finrank_pos
  rw [← hcard] at ideal_iff_lem_88
  push_cast at ideal_iff_lem_88
  simp only [finrank_eq_lem_240]
  set D : ℝ := (finrank ℚ F : ℝ)
  set σ := ∑ ℓ ∈ s, Real.log ℓ * (B.primeMatrixPrimeDef ℓ t S).toReal
  set R := ConvexMeasureNs826.matrixLinearDef_900 (S.map (matrixLinearDef_18 t) : B.M.Sub κ) * (c + idealFinrankLogDef F) +
      2 * (coreArithmeticDef_2634 (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log D))
  have key : 2 * D * (d.deg Y / (2 * D) - d.deg (wittSubspaceDef_908 val_fld_4966 e (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixLinearDef_18 t) ⊥)) / (2 * D) -
      d.deg (wittSubspaceDef_908 val_fld_4966 e (S.map (matrixLinearDef_18 t))) / (2 * D) + σ) ≤ 2 * D * R := by
    have e1 : 2 * D * (d.deg Y / (2 * D) - d.deg (wittSubspaceDef_908 val_fld_4966 e (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixLinearDef_18 t) ⊥)) / (2 * D) -
        d.deg (wittSubspaceDef_908 val_fld_4966 e (S.map (matrixLinearDef_18 t))) / (2 * D) + σ) = d.deg Y -
        d.deg (wittSubspaceDef_908 val_fld_4966 e (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixLinearDef_18 t) ⊥)) -
        d.deg (wittSubspaceDef_908 val_fld_4966 e (S.map (matrixLinearDef_18 t))) + 2 * D * σ := by
      field_simp
    rw [e1]
    have coreArithmeticDef_1016 : 2 * D * R = 2 * D * ConvexMeasureNs826.matrixLinearDef_900 (S.map (matrixLinearDef_18 t) : B.M.Sub κ) * (c + idealFinrankLogDef F) +
        2 * (2 * D * (coreArithmeticDef_2634 (Fintype.card ι + Fintype.card κ) +
          (Fintype.card ι + Fintype.card κ) * (1 + Real.log D))) := by
      ring
    rw [coreArithmeticDef_1016]
    linarith
  exact le_of_mul_le_mul_left key (by positivity)

end CoreArithmeticNs3104

end Arithmetic2.AllDegreesForm
