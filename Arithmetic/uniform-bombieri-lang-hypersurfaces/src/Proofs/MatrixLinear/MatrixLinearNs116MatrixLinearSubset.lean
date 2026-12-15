import Proofs.MatrixLinear.MatrixLinearNs116NcardNormSum
import Proofs.MatrixLinear.MatrixLinearNs116SubmoduleLe32

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace MatrixLinearNs1172

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n}

theorem matrix_linear_subset_lem_10 (matrix_eq_lem_2602 : ConvexMeasureNs414) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (φ : X → ℝ) : U.core_arithmetic_eq_lem_244 φ ⊆ U.matrix_linear_eventually_lem_2 (φ + (n + 1 : ℝ) • U.α) := by
  rintro f ⟨hf, hz, C, hC⟩
  refine ⟨hf, hz, ?_⟩
  have hfin := (matrix_eq_lem_2602 n X U hU).2.2.2
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C)) hfin)
  unfold MatrixLinearNs626.mass_2
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have hx := hC x x.2.1
  have val_fld_5594 : 0 ≤ C := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hx) (Real.exp_pos _)
  beta_reduce
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul val_fld_5594]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans_eq ?_)
  rw [mul_assoc, ← Real.exp_add]
  simp

private theorem mvpoly_poly_le_lem_194 (mvpolyPolyDef_182 : IsMvpolyPolyProdExistsPred2) (tensorPower : IsDerivTotDegNormExistsPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ : X → ℝ}
    (hφ : U.ConvexMeasureAlgebraNs φ) : ∃ a b c e : ℕ, ∀ (s : ℝ) (k : ℕ), 0 ≤ s → s ≤ k → ∀ f ∈ U.matrix_linear_eventually_lem_2 (s • φ),
      (fun x => MvPolynomial.eval (U.p x) U.Δ ^ (a * k + e) * f x) ∈ U.core_arithmetic_eq_lem_244 (((b * k + c : ℕ) : ℝ) • U.α) := by
  obtain ⟨a, b, hab⟩ := mvpoly_poly_le_lem_32 mvpolyPolyDef_182 hU hφ
  obtain ⟨e, c, artin_galois_eq_lem_7246⟩ := tensorPower n X U Unit (fun _ => φ) hU fun _ => hφ
  refine ⟨a, b, c, e, fun s k hs hk f hf => ?_⟩
  have h := hab s k c hs hk _
    (artin_galois_eq_lem_7246 (s • φ) (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self ()))) f hf)
  simpa only [pow_add, mul_assoc] using h

private theorem matrix_linear_le_lem_2400 (b c n : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    ((b * ⌈s⌉₊ + c + n).choose n : ℝ) ≤ (2 * b + c + n) ^ n * s ^ n := by
  have hceil : (⌈s⌉₊ : ℝ) ≤ 2 * s := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hs)]
  have h : ((b * ⌈s⌉₊ + c + n).choose n : ℝ) ≤ ((b * ⌈s⌉₊ + c + n : ℕ) : ℝ) ^ n := by
    exact_mod_cast Nat.choose_le_pow _ _
  rw [← mul_pow]
  refine h.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ n)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg (α := ℝ) b),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) c),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n)]

end MatrixLinearNs1172

theorem matrix_linear_eq_lem_5874 : IsPolynomialRingsEqPred1018 := by
  intro sh matrix_eq_lem_2602 mvpolyPolyDef_182 be tensorPower matrix_linear_eq_lem_534 n X _ U hU
  have hα := MatrixLinearNs1172.submodule_le_lem_50 sh matrix_eq_lem_2602 be matrix_linear_eq_lem_534 hU
  refine ⟨fun m => (hα m).2, fun φ hφ => ?_⟩
  obtain ⟨a, b, c, e, hadj⟩ := MatrixLinearNs1172.mvpoly_poly_le_lem_194 mvpolyPolyDef_182 tensorPower hU hφ
  obtain ⟨a', b', hbdd⟩ := MatrixLinearNs1172.mvpoly_poly_le_lem_32 mvpolyPolyDef_182 hU hφ
  have hΔ : ∀ k : ℕ, ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ^ k ≠ 0 := fun k x hx => pow_ne_zero _ (hU.2.1 x hx)
  have h_mem_hyp_636 := fun f (hf : f ∈ U.matrix_linear_eventually_lem_2 φ) => hadj 1 1 zero_le_one (by simp) f (by rwa [one_smul])
  have h_mem_hyp_1652 := fun f (hf : f ∈ U.core_arithmetic_eq_lem_244 φ) => hbdd 1 1 0 zero_le_one (by simp) f (by simpa using hf)
  refine ⟨(MatrixLinearNs1172.submodule_le_lem_32 (hΔ _) (fun f hf => hf.2.1) h_mem_hyp_636 (hα _).1).1,
    (MatrixLinearNs1172.submodule_le_lem_32 (hΔ _) (fun f hf => hf.2.1) h_mem_hyp_1652 (hα _).1).1, ?_,
    MatrixLinearNs1172.matrix_linear_subset_lem_10 matrix_eq_lem_2602 hU φ, U.deg_ne_lem * (2 * b + c + n) ^ n, fun s hs => ?_⟩
  · rintro f (hf | hf)
    · exact MatrixLinearNs1172.matrix_linear_prop_of_mvpoly_poly_lem_530 hf.1 (h_mem_hyp_636 f hf)
    · exact MatrixLinearNs1172.matrix_linear_prop_of_mvpoly_poly_lem_530 hf.1 (h_mem_hyp_1652 f hf)
  · have h := (MatrixLinearNs1172.submodule_le_lem_32 (hΔ _) (fun f hf => hf.2.1)
      (hadj s ⌈s⌉₊ (zero_le_one.trans hs) (Nat.le_ceil s)) (hα _).1).2.trans (hα _).2
    calc (dim (U.matrix_linear_eventually_lem_2 (s • φ)) : ℝ) ≤ U.deg_ne_lem * ((b * ⌈s⌉₊ + c + n).choose n : ℝ) := by exact_mod_cast h
      _ ≤ U.deg_ne_lem * ((2 * b + c + n) ^ n * s ^ n) :=
        mul_le_mul_of_nonneg_left (MatrixLinearNs1172.matrix_linear_le_lem_2400 b c n hs) (Nat.cast_nonneg                 _)
      _ = _ := (mul_assoc _ _ _).symm

end Arithmetic2.MilnorWood.MatrixLinearNs116
