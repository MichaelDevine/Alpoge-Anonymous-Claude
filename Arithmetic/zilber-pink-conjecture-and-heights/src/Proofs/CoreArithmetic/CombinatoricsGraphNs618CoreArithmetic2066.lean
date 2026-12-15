module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasure306
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart12
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart62
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart86
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2
public import Proofs.WittSubspace.WittSubspaceNs806ShiftPart2
public import Proofs.WittSubspace.WittSubspaceNs806MatrixSumLePart2
public import Proofs.WittSubspace.WittSubspaceNs806AbsLe760Part2
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart18

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

variable {A : MatrixLinearNs110} (P : Nat.Primes)

def coreArithmeticDef_2066 (𝔟 : MatrixLinearNs1896 A.M) : ConvexMeasureNs1988 (A.res P).M := fun e => A.red P (𝔟.b e)

theorem core_arithmetic_le_lem_3256 (𝔟 : MatrixLinearNs1896 A.M) : (coreArithmeticDef_2066 P 𝔟).ConvexMeasureNs82 := by
  intro α β e
  have hcast : ∀ (R : Type) [CommRing R] (a b : ℤ), matrixMatrixDef_262 R (matrixDef_328 a b e) = matrixDef_328 (a : R) (b : R) e := by
    intro R _ a b
    ext i j
    simp only [matrixMatrixDef_262, Matrix.map_apply, matrixDef_328]
    split_ifs <;> simp
  have key : ∀ a b : ℤ,
      (A.red P (𝔟.b e)).map (matrixDef_328 (a : PrimeZmodPrimeStruct P) (b : PrimeZmodPrimeStruct P) e) ≤ A.red P (𝔟.b (e + 1)) := by
    intro a b
    have h1 := (A.convex_measure_le_of_matrix_lem_34 P (matrixDef_328 a b e) (𝔟.b e)).1
    rw [hcast] at h1
    refine h1.trans ((A.red P).monotone ?_)
    rw [hcast]
    exact 𝔟.sat.mul _ _ e
  have hsplit : matrixDef_328 α β e = α • matrixDef_328 (1 : PrimeZmodPrimeStruct P) 0 e + β • matrixDef_328 (0 : PrimeZmodPrimeStruct P) 1 e := by
    ext i j
    simp only [matrixDef_328, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  show (A.red P (𝔟.b e)).map (matrixDef_328 α β e) ≤ A.red P (𝔟.b (e + 1))
  rw [hsplit]
  refine (WittSubspaceNs806.matrix_sum_le_lem _ _ _).trans (sup_le ?_ ?_)
  · refine (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_4274 _ _ _).trans ?_
    simpa using key 1 0
  · refine (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_4274 _ _ _).trans ?_
    simpa using key 0 1

def coreArithmeticDef_2102 (𝔟 : MatrixLinearNs1896 A.M) : MatrixLinearNs1896 (A.res P).M := MatrixLinearNs1896.gen (coreArithmeticDef_2066 P 𝔟) (core_arithmetic_le_lem_3256 P 𝔟)

theorem core_arithmetic_prop_lem_3278 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1988 M} (h : a.ConvexMeasureNs82) {ρ : ℝ}
    (hlg : ∀ e : ℕ, ConvexMeasureNs826.matrixLinearDef_900 (a e) ≤ e * ρ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((a e).map (matrixDef_770 p e)) ≤ ρ := by
  set L := ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((a e).map (matrixDef_770 p e))
  have step : ∀ j : ℕ, ConvexMeasureNs826.matrixLinearDef_900 (a (e + j)) + L ≤ ConvexMeasureNs826.matrixLinearDef_900 (a (e + j + 1)) := by
    intro j
    have h1 := CoreArithmeticDirectedNs.combinatorics_graph_eq_lem_3868 (M := M) hp (a (e + j + 1))
    have h2 : a (e + j) ≤ (a (e + j + 1)).tensorLiouvilleDef_10 (matrixDef_328 p.2 (-p.1) (e + j)) :=
      CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 (h _ _ _)
    have h3 : (a e).map (matrixDef_770 p e) ≤ (a (e + j + 1)).map (matrixDef_770 p (e + j + 1)) :=
      CoreArithmeticDirectedNs.coeff_eq_lem_284 h hp (by omega)
    have h4 := ConvexMeasureNs826.core_arithmetic_le_lem_1328 h2
    have h5 := ConvexMeasureNs826.core_arithmetic_le_lem_1328 h3
    linarith
  have ind : ∀ j : ℕ, j * L + ConvexMeasureNs826.matrixLinearDef_900 (a e) ≤ ConvexMeasureNs826.matrixLinearDef_900 (a (e + j)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := step j
      have h' : ConvexMeasureNs826.matrixLinearDef_900 (a (e + (j + 1))) = ConvexMeasureNs826.matrixLinearDef_900 (a (e + j + 1)) := rfl
      push_cast
      linarith
  have hj : ∀ j : ℕ, (j : ℝ) * L ≤ (e + j) * ρ := by
    intro j
    have := ind j
    have := hlg (e + j)
    have := ConvexMeasureNs826.matrix_le_lem_220 (a e)
    push_cast at *
    linarith
  by_contra hc
  push_neg at hc
  obtain ⟨j, hj'⟩ := exists_nat_gt ((e * ρ) / (L - ρ))
  have hpos : 0 < L - ρ := by linarith
  have := hj j
  rw [div_lt_iff₀ hpos] at hj'
  nlinarith

theorem core_arithmetic_le_lem_3686 {𝔟 : MatrixLinearNs1896 A.M} (h : 𝔟.ConvexMeasureNs128) :
    (coreArithmeticDef_2102 P 𝔟).ConvexMeasureNs128 ∧ (coreArithmeticDef_2102 P 𝔟).artinGaloisDef_56 = 𝔟.artinGaloisDef_56 ∧ (coreArithmeticDef_2102 P 𝔟).matrix_linear_le_lem_12 ≤ 𝔟.matrix_linear_le_lem_12 ∧
      ∀ e, coreArithmeticDef_2066 P 𝔟 e ≤ (coreArithmeticDef_2102 P 𝔟).b e := by
  have h0 : ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b 0) = 0 := CoreArithmeticDirectedNs.card_sum_eq_zero_lem_2 _
  have hle : ∀ e : ℕ, ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_2066 P 𝔟 e) ≤ e * 𝔟.artinGaloisDef_56 := by
    intro e
    have := 𝔟.convex_measure_eq_of_mono_lem_38 (Nat.zero_le e)
    simp only [coreArithmeticDef_2066, A.convex_measure_eq_lem_6836]
    simp only [Nat.cast_zero, zero_mul, h0] at this
    linarith
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ s e, ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((coreArithmeticDef_2066 P 𝔟 e).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e)) ≤ 𝔟.artinGaloisDef_56 :=
    fun s e => core_arithmetic_prop_lem_3278 (core_arithmetic_le_lem_3256 P 𝔟) hle (convex_measure_ne_zero_lem_80 s) e
  have hlg : ∀ e : ℕ, e * 𝔟.artinGaloisDef_56 - 𝔟.matrix_linear_le_lem_12 ≤ ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_2066 P 𝔟 e) := by
    intro e
    simp only [coreArithmeticDef_2066, A.convex_measure_eq_lem_6836]
    have := le_ciSup h e
    unfold MatrixLinearNs1896.matrix_linear_le_lem_12
    linarith
  obtain ⟨h1, h2, h3, h4, -⟩ := MatrixLinearNs1896.coeff_tot_deg_le_of_mvpoly_poly_lem_32 (core_arithmetic_le_lem_3256 P 𝔟) 𝔟.artinGaloisDef_56 𝔟.matrix_linear_le_lem_12 matrix_linear_eq_of_mvpoly_poly_lem_12 hlg
  exact ⟨h1, h2, h3, h4⟩

theorem core_arithmetic_le_lem_832 {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 A.M} (h : 𝔟 ≤ h_step_hyp_22880) : coreArithmeticDef_2102 P 𝔟 ≤ coreArithmeticDef_2102 P h_step_hyp_22880 := by
  rw [MatrixLinearNs1896.convex_measure_iff_lem]
  intro e
  show (coreArithmeticDef_2066 P 𝔟).IsMatrixProdNeZeroPred e ≤ (coreArithmeticDef_2066 P h_step_hyp_22880).IsMatrixProdNeZeroPred e
  rw [CoreArithmeticDirectedNs.core_arithmetic_eq_lem_14254, CoreArithmeticDirectedNs.core_arithmetic_eq_lem_14254]
  refine iSup_mono fun x => ?_
  exact CoreArithmeticNs170.Sub.matrix_le_lem_8 _ ((A.red P).monotone (MatrixLinearNs1896.convex_measure_iff_lem.1 h _))

theorem core_arithmetic_ne_zero_of_mono_lem (p : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P) : Monotone fun 𝔟 : MatrixLinearNs1896 A.M => (coreArithmeticDef_2102 P 𝔟).convex_measure_eq_lem_120 p :=
  fun _ _ h => MatrixLinearNs1896.mono_le_lem_2 (core_arithmetic_le_lem_832 P h) p

theorem core_arithmetic_eq_lem_9104 {p : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P} (hp : p ≠ 0) :
    (coreArithmeticDef_2102 P (MatrixLinearNs1896.const (⊤ : A.M.Sub Unit))).convex_measure_eq_lem_120 p = ⊤ := by
  obtain ⟨-, hrk, -, -⟩ := core_arithmetic_le_lem_3686 P (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 (⊤ : A.M.Sub Unit)).1
  apply MatrixLinearNs254.matrix_linear_eq_lem_3872 le_top
  rw [(coreArithmeticDef_2102 P _).convex_measure_ne_zero_lem_90 hp, hrk, MatrixLinearNs1896.convex_measure_eq_zero_lem_842, ← A.convex_measure_eq_lem_6836 P (⊤ : A.M.Sub Unit), MatrixLinearNs110.witt_subspace_eq_lem_2762]

theorem core_arithmetic_eq_lem_19766 (p : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P) : (coreArithmeticDef_2102 P (MatrixLinearNs1896.const (⊥ : A.M.Sub Unit))).convex_measure_eq_lem_120 p = ⊥ := by
  obtain ⟨-, hrk, -, -⟩ := core_arithmetic_le_lem_3686 P (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 (⊥ : A.M.Sub Unit)).1
  rw [MatrixLinearNs1896.convex_measure_eq_zero_lem_842, ConvexMeasureNs826.convex_measure_eq_zero_lem_754] at hrk
  have hb : ∀ e, (coreArithmeticDef_2102 P (MatrixLinearNs1896.const (⊥ : A.M.Sub Unit))).b e = ⊥ := by
    intro e
    have := (coreArithmeticDef_2102 P (MatrixLinearNs1896.const (⊥ : A.M.Sub Unit))).convex_measure_eq_of_mono_lem_38 (Nat.zero_le e)
    have h0 := CoreArithmeticDirectedNs.card_sum_eq_zero_lem_2 (M := (A.res P).M) ((coreArithmeticDef_2102 P (MatrixLinearNs1896.const (⊥ : A.M.Sub Unit))).b 0)
    simp only [Nat.cast_zero, zero_mul, h0, hrk, mul_zero] at this
    exact (MatrixLinearNs254.matrix_linear_eq_lem_3872 bot_le (by rw [ConvexMeasureNs826.convex_measure_eq_zero_lem_754]; linarith)).symm
  simp [MatrixLinearNs1896.convex_measure_eq_lem_120, hb]

open Classical in
def coreArithmeticDef_1612 (c : CoreArithmeticNs2430 A.M) (p : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P) : (A.res P).M.F :=
  if hp : p ≠ 0 then (c.convex_measure_eq_of_mono_lem_18 _ (core_arithmetic_ne_zero_of_mono_lem P p) (core_arithmetic_eq_lem_9104 P hp) (core_arithmetic_eq_lem_19766 P p)).convexMeasureDef_370 else 0

theorem core_arithmetic_eq_lem_6680 (c : CoreArithmeticNs2430 A.M) {p : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P} (hp : p ≠ 0) (a : ℝ) :
    (coreArithmeticDef_1612 P c p).step a = (coreArithmeticDef_2102 P (c.step a)).convex_measure_eq_lem_120 p := by
  simp [coreArithmeticDef_1612, hp]

theorem core_arithmetic_eq_lem_11348 (c : CoreArithmeticNs2430 A.M) {p : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P} (hp : p ≠ 0) {p' : ℚ × ℚ} (hp' : p' ≠ 0) :
    (coreArithmeticDef_1612 P c p).schemes_curves_eq_lem_2 = (c.convex_measure_eq_lem_120 p').schemes_curves_eq_lem_2 := by
  apply core_arithmetic_eq_lem_3428
  intro a
  rw [core_arithmetic_eq_lem_6680 P c hp a, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920, (coreArithmeticDef_2102 P _).convex_measure_ne_zero_lem_90 hp,
    (core_arithmetic_le_lem_3686 P (c.deg a)).2.1, show (c.convex_measure_eq_lem_120 p').step a = (c.step a).convex_measure_eq_lem_120 p' from ConvexMeasureRingNs.convex_measure_eq_lem_1106 _ a,
    (c.step a).convex_measure_ne_zero_lem_90 hp']

end AnalyticZeroFree
