module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinear1258Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54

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
  have hn : (-β) ^ Λ.q = -β ^ Λ.q := by
    simpa [Λ.det_deriv_iff_lem, zero_pow Λ.q_pos.ne'] using congrArg (eval 0) (Λ.poly β)
  have h := congrArg (aeval (C α * X)) (Λ.poly (-β))
  rw [map_pow, map_sub, map_sub, map_pow, aeval_X, aeval_C, aeval_C, Λ.det_deriv_iff_lem, hn] at h
  simp only [algebraMap_eq, map_neg, sub_neg_eq_add, mul_pow] at h
  simp only [h, map_add, map_mul, map_pow, expand_C, expand_X]

theorem prime_lt_lem_6 (P i : ℕ) [Fact P.Prime] [CharP K P] : ArtinGaloisNs288 K (P ^ i) := by
  refine ⟨pow_pos (Fact.out : P.Prime).pos i, fun α β => ?_⟩
  rw [add_pow_char_pow, mul_pow, ← C_pow, ← C_pow]
  simp

theorem core_arithmetic_eq_lem_8982 (hq : 0 < q) {z : M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) (j : ℕ) :
    ((q : ℝ≥0) • z).step ((q * R : ℕ) - j) = z.step (R - (j / q : ℕ)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [FilteredRingGrading.convex_measure_eq_lem_7182 (by exact_mod_cast hq.ne'), hz.1, NNReal.coe_natCast]
  congr 1
  have e1 : ((q * R : ℕ) - j : ℝ) / q = (R : ℤ) + -((j : ℝ) / q) := by
    rw [Nat.cast_mul, sub_div, mul_div_cancel_left₀ _ hq'.ne', Int.cast_natCast, sub_eq_add_neg]
  rw [e1, Int.ceil_intCast_add, Int.ceil_neg, Int.floor_div_natCast, Int.floor_natCast,
      ← Int.natCast_div]
  simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, sub_eq_add_neg]

theorem core_arithmetic_eq_lem_20996 (hq : ArtinGaloisNs288 K q) (D D' : Data2 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) (e : ℕ) :
    D'.polynomialRingsDef_1168 e = ConvexMeasureNs1988.pull q D.polynomialRingsDef_1168 e := by
  calc D'.polynomialRingsDef_1168 e = ⨅ v, complex_analytic_mem_lem (D'.g v) (fun j => (D.z v).step (D.R v - (j / q : ℕ))) e := by
        have hs := fun v j => core_arithmetic_eq_lem_8982 (M := M) hq.1 (D.int v) j
        simp only [core_arithmetic_eq_lem_13742, hz, hR, hs]
    _ = ⨅ v, ConvexMeasureNs1988.pull q (complex_analytic_mem_lem (D.g v) fun j => (D.z v).step (D.R v - j)) e := iInf_congr fun v =>
        matrix_linear_eq_of_matrix_det_lem_82 (g := D.g v) (g' := D'.g v) (A := fun j => (D.z v).step (D.R v - j)) hq.1
            (D.det v) (D'.det v)
          (by rw [matrixMatrixDef_274, matrixMatrixDef_274, hq.2, hg, hg])
          (fun i j h => (D.z v).anti (by simp only [sub_le_sub_iff_left, Nat.cast_le]; exact h)) e
    _ = ConvexMeasureNs1988.pull q D.polynomialRingsDef_1168 e :=
        by simp only [ConvexMeasureNs1988.pull, Data2.polynomialRingsDef_1168, complex_analytic_mem_lem, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_6]; exact iInf_comm

theorem core_arithmetic_le_lem_1162 (hq : 0 < q) (D D' : Data2 M k) (hR : D'.PolynomialRingsNs1248 = q * D.PolynomialRingsNs1248) (a : ℝ) : D'.IsArtinGaloisLtPred2 a ≤
    q * D.IsArtinGaloisLtPred2 (a / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h2 : (((q : ℤ) * (⌈a / q⌉ - 1) : ℤ) : ℝ) < (⌈a⌉ : ℤ) := by
    push_cast; exact
        ((lt_div_iff₀' hq').1 (by linarith [Int.ceil_lt_add_one (a / q)])).trans_le (Int.le_ceil a)
  have h3 := mul_le_mul_of_nonneg_left (Int.self_le_toNat ((D.PolynomialRingsNs1248 : ℤ) - ⌈a / q⌉ + 1))
      (Int.natCast_nonneg q)
  simp only [Data2.IsArtinGaloisLtPred2, hR, Int.toNat_le, Nat.cast_mul]
  linarith [Int.cast_lt.1 h2]

variable [Infinite K]
theorem core_arithmetic_eq_lem_10592 (hq : ArtinGaloisNs288 K q) (D D' : Data2 M k)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) {p : K × K} (hp : p ≠ 0) :
    D'.matrixLinearDef_38.convex_measure_eq_lem_120 p = (q : ℝ≥0) • D.matrixLinearDef_38.convex_measure_eq_lem_120 (p.1 ^ q, p.2 ^ q) := by
  have h_eq_hyp_1778 : D'.PolynomialRingsNs1248 = q * D.PolynomialRingsNs1248 := by simp only [Data2.PolynomialRingsNs1248, hR, ← Finset.mul_sum]
  have hp' : (p.1 ^ q, p.2 ^ q) ≠ 0 := by simpa [Prod.ext_iff, pow_eq_zero_iff hq.1.ne'] using hp
  refine FilteredRingGrading.convex_measure_le_lem_550 (fun a => ?_) (le_of_eq ?_)
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182
      (by exact_mod_cast hq.1.ne'), D.convex_measure_eq_lem_4358, D'.convex_measure_eq_lem_4358, NNReal.coe_natCast]
    have hi := core_arithmetic_le_lem_1162 hq.1 D D' h_eq_hyp_1778 a
    generalize D.IsArtinGaloisLtPred2 (a / q) = e0, D'.IsArtinGaloisLtPred2 a = e at hi ⊢
    let 𝔟 : MatrixLinearNs1896 M := ⟨ConvexMeasureNs1988.pull q (D.matrix_linear_le_lem_2438 e0), nat_deg_ne_zero_lem_30 hq (D.abs_eq_lem_414 e0) (D.abs_eq_lem_414 e0).mul⟩
    have hle : D'.matrixLinearDef_1052 e ≤ 𝔟 := D'.matrix_linear_le_lem_382 <| by
      rw [core_arithmetic_eq_lem_20996 hq D D' hg hz hR]
      refine nat_deg_le_lem_108 fun r hr => D.matrix_linear_ne_zero_lem_210 ?_
      exact Nat.lt_succ_iff.1
          ((Nat.div_lt_iff_lt_mul hq.1).2 (by rw [Nat.succ_mul, mul_comm]; omega))
    unfold MatrixLinearNs1896.convex_measure_eq_lem_120
    refine iSup_le fun n => (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (MatrixLinearNs1896.convex_measure_iff_lem.1 hle n)).trans ?_
    exact matrix_linear_le_lem_892 hq.1 p n fun m => le_iSup (fun m => (D.matrix_linear_le_lem_2438 e0 m).map (matrixDef_770 _ m)) m
  · rw [FilteredRingGrading.integral_le_lem_12, D.sum_eq_lem_2154 hp', D'.sum_eq_lem_2154 hp, Finset.mul_sum]
    simp only [hz, FilteredRingGrading.integral_le_lem_12]

omit [Infinite K] in
private theorem core_arithmetic_prop_lem_3748 (hq : 0 < q) {z : M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) :
    ConvexMeasureNs836 ((q : ℝ≥0) • z) (q * R) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : ∀ a, ((q : ℝ≥0) • z).step a = z.step ⌈a / q⌉ := fun a => by
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 (by exact_mod_cast hq.ne'), NNReal.coe_natCast, hz.1]
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have key : ∀ x : ℝ, ⌈x / q⌉ = -(⌊-x⌋ / q) := fun x => by
      rw [← Int.floor_div_natCast, neg_div, Int.floor_neg, neg_neg]
    rw [hs, hs, key, key, Int.floor_neg, Int.floor_neg, Int.ceil_intCast]
  · have : -((q * R : ℕ) : ℝ) / q = ((-R : ℤ) : ℝ) := by
      rw [Nat.cast_mul, neg_div, mul_div_cancel_left₀ _ hq'.ne']; simp
    rw [hs, this, Int.ceil_intCast]
    exact_mod_cast hz.2.1
  · have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have : ⌈((q * R : ℕ) + 1 : ℝ)     / q⌉ = ((R + 1 : ℕ) : ℤ) := Int.ceil_eq_iff.2
      ⟨by push_cast; rw [lt_div_iff₀  hq']; nlinarith, by push_cast; rw [div_le_iff₀ hq']; nlinarith⟩
    rw [hs, this]
    exact_mod_cast hz.2.2

theorem core_arithmetic_eq_lem_24098 (hq : ArtinGaloisNs288 K q) (D D' : Data2 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) {p : K × K} (hp : p ≠ 0) :
    D'.matrixLinearDef_38.convex_measure_eq_lem_120 p = (q : ℝ≥0) • D.matrixLinearDef_38.convex_measure_eq_lem_120 (p.1 ^ q, p.2 ^ q) := by
  let D'' : Data2 M k :=
    { D' with R := fun v => q * D.R v, int :=
        fun v => by rw [hz]; exact core_arithmetic_prop_lem_3748 hq.1 (D.int v) }
  have h := sum_eq_lem_1406 D'' D' (Function.Embedding.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩)
    (fun v => by simp [D'']) (fun w hw => (hw ⟨w, rfl⟩).elim) p 1 one_ne_zero
  simp only [one_smul, Pi.zero_apply, Finset.sum_const_zero, Int.cast_zero, FilteredRingGrading.convex_measure_eq_lem_2798] at h
  rw [h]
  exact core_arithmetic_eq_lem_10592 hq D D'' hg hz (fun v => rfl) hp

end CoreArithmeticNs112
end ConvexMeasureNs2026
end PlacedTensorLiouville
