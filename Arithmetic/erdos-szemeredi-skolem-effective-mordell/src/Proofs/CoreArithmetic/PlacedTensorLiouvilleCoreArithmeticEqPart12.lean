module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinear1258
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666
namespace ConvexMeasureNs2026
namespace CoreArithmeticNs112
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k q : ℕ}

theorem core_arithmetic_eq_lem_13742 (D : Data2 M k) (e : ℕ) :
    D.polynomialRingsDef_1168 e = ⨅ v, complex_analytic_mem_lem (D.g v) (fun j => (D.z v).step (D.R v - j)) e := rfl

theorem abs_eq_lem_980 (Λ : ConvexMeasureNs412 K) : ArtinGaloisNs288 K Λ.q := by
  refine ⟨Λ.q_pos, fun α β => ?_⟩
  simp only [map_add, map_mul, expand_C, expand_X]
  rcases eq_or_ne α 0 with rfl | h
  · simp [Λ.q_pos.ne']
  · have : C α * X + C β = C α * (X - C (-β / α)) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ h, C_neg, sub_neg_eq_add]
    rw [this, mul_pow, Λ.poly, ← C_pow, mul_sub, ← C_mul, ← Λ.det_deriv_iff_lem, ← Λ.det_deriv_iff_lem, ← map_mul, mul_div_cancel₀ _ h, map_neg,
      C_neg, sub_neg_eq_add]

theorem prime_lt_lem_6 (P i : ℕ) [Fact P.Prime] [CharP K P] : ArtinGaloisNs288 K (P ^ i) := by
  refine ⟨pow_pos (Fact.out : P.Prime).pos i, fun α β => ?_⟩
  simp only [map_add, map_mul, expand_C, expand_X, add_pow_char_pow, mul_pow, ← C_pow]

theorem core_arithmetic_eq_lem_8982 (hq : 0 < q) {z : M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) (j : ℕ) :
    ((q : ℝ≥0) • z).step ((q * R : ℕ) - j) = z.step (R - (j / q : ℕ)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hj : (j : ℝ) = q * (j / q : ℕ) + (j % q : ℕ) := by exact_mod_cast (Nat.div_add_mod j q).symm
  have hr : ((j % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt j hq
  have hr' : (0 : ℝ) ≤ (j % q : ℕ) := Nat.cast_nonneg _
  rw [FilteredRingGrading.convex_measure_eq_lem_7182 (by exact_mod_cast hq.ne'), hz.1]
  have : ⌈(((q * R : ℕ) : ℝ) - j) / ((q : ℝ≥0) : ℝ)⌉ = (R : ℤ) - (j / q : ℕ) := by
    rw [Int.ceil_eq_iff, NNReal.coe_natCast, lt_div_iff₀ hq', div_le_iff₀ hq', Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast, Nat.cast_mul]
    constructor <;> linarith
  rw [this, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

theorem core_arithmetic_eq_lem_20996 (hq : ArtinGaloisNs288 K q) (D D' : Data2 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) (e : ℕ) :
    D'.polynomialRingsDef_1168 e = ConvexMeasureNs1988.pull q D.polynomialRingsDef_1168 e := by
  have node : ∀ v, complex_analytic_mem_lem (D'.g v) (fun j => (D'.z v).step (D'.R v - j)) e =
      ConvexMeasureNs1988.pull q (complex_analytic_mem_lem (D.g v) fun j => (D.z v).step (D.R v - j)) e := fun v => by
    rw [← matrix_linear_eq_of_matrix_det_lem_82 hq.1 (D.det v) (D'.det v) (by rw [matrixMatrixDef_274, matrixMatrixDef_274, hg, hg, hq.2])
      fun i j h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)]
    simp only [hz, hR, core_arithmetic_eq_lem_8982 hq.1 (D.int v)]
  have comap : ∀ (n : ℕ) (t : Matrix (Fin n) (Fin e) K) (B : Fin k → M.Sub (Fin n)),
      (⨅ v, B v).tensorLiouvilleDef_10 t = ⨅ v, (B v).tensorLiouvilleDef_10 t := fun n t B =>
    GaloisConnection.u_iInf (l := CoreArithmeticNs170.Sub.map t) (u := CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t) fun _ _ => CoreArithmeticNs170.Sub.matrix_iff_lem_18
  simp only [core_arithmetic_eq_lem_13742, node, ConvexMeasureNs1988.pull, comap]
  exact iInf_comm

theorem core_arithmetic_le_lem_1162 (hq : 0 < q) (D D' : Data2 M k) (hR : D'.PolynomialRingsNs1248 = q * D.PolynomialRingsNs1248) (a : ℝ) : D'.IsArtinGaloisLtPred2 a ≤ q * D.IsArtinGaloisLtPred2 (a / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h₁ : (q : ℤ) * (⌈a / q⌉ - 1) < ⌈a⌉ := by
    have := Int.ceil_lt_add_one (a / q)
    rw [Int.lt_ceil]
    push_cast
    rw [← lt_div_iff₀' hq']
    linarith
  have h₂ : (q : ℤ) * ((D.PolynomialRingsNs1248 : ℤ) - ⌈a / q⌉ + 1) ≤ q * D.IsArtinGaloisLtPred2 (a / q) :=
    mul_le_mul_of_nonneg_left (Int.self_le_toNat _) (Nat.cast_nonneg q)
  rw [Data2.IsArtinGaloisLtPred2, Int.toNat_le, hR]
  push_cast
  linarith

variable [Infinite K]
theorem core_arithmetic_eq_lem_10592 (hq : ArtinGaloisNs288 K q) (D D' : Data2 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) {p : K × K} (hp : p ≠ 0) :
    D'.matrixLinearDef_38.convex_measure_eq_lem_120 p = (q : ℝ≥0) • D.matrixLinearDef_38.convex_measure_eq_lem_120 (p.1 ^ q, p.2 ^ q) := by
  have hp' : (p.1 ^ q, p.2 ^ q) ≠ 0 := fun h0 => hp (by
    rw [Prod.ext_iff] at h0 ⊢
    exact ⟨pow_eq_zero_iff hq.1.ne' |>.1 h0.1, pow_eq_zero_iff hq.1.ne' |>.1 h0.2⟩)
  refine FilteredRingGrading.convex_measure_le_lem_550 (fun a => ?_) ?_
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 (by exact_mod_cast hq.1.ne'), Data2.convex_measure_eq_lem_4358, Data2.convex_measure_eq_lem_4358, NNReal.coe_natCast]
    have idx := core_arithmetic_le_lem_1162 hq.1 D D' (by simp only [Data2.PolynomialRingsNs1248, hR, Finset.mul_sum]) a
    let 𝔟 : MatrixLinearNs1896 M := ⟨ConvexMeasureNs1988.pull q (D.matrix_linear_le_lem_2438 (D.IsArtinGaloisLtPred2 (a / q))), nat_deg_ne_zero_lem_30 hq (D.abs_eq_lem_414 _) (D.abs_eq_lem_414 _).mul⟩
    have le : D'.matrixLinearDef_1052 (D'.IsArtinGaloisLtPred2 a) ≤ 𝔟 := by
      refine D'.matrix_linear_le_lem_382 ((core_arithmetic_eq_lem_20996 hq D D' hg hz hR _).trans_le (nat_deg_le_lem_108 fun r hr => D.matrix_linear_ne_zero_lem_210 ?_))
      exact Nat.le_of_lt_succ (Nat.lt_of_not_le fun h => by have := (deg_iff_lem_12 hr _ _).1 h; omega)
    exact (MatrixLinearNs1896.mono_le_lem_2 le p).trans (iSup_le fun e => matrix_linear_le_lem_892 hq.1 p e fun n =>
      le_iSup (fun n => ((D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 (a / q))).b n).map (matrixDef_770 (p.1 ^ q, p.2 ^ q) n)) n)
  · simp only [FilteredRingGrading.integral_le_lem_12, D.sum_eq_lem_2154 hp', D'.sum_eq_lem_2154 hp, hz, Finset.mul_sum, le_refl]

theorem core_arithmetic_eq_lem_24098 (hq : ArtinGaloisNs288 K q) (D D' : Data2 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) {p : K × K} (hp : p ≠ 0) :
    D'.matrixLinearDef_38.convex_measure_eq_lem_120 p = (q : ℝ≥0) • D.matrixLinearDef_38.convex_measure_eq_lem_120 (p.1 ^ q, p.2 ^ q) := by
  let E : Data2 M k := ⟨D'.g, D'.det, D'.IsMatrixLePred24, D'.z, fun v => q * D.R v, fun v => hz v ▸ (D.int v).smul q⟩
  have := sum_eq_lem_1406 E D' (Function.Embedding.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp [E])
    (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
  rw [← core_arithmetic_eq_lem_10592 hq D E hg hz (fun _ => rfl) hp]
  simpa using this

end CoreArithmeticNs112
end ConvexMeasureNs2026
end PlacedTensorLiouville
