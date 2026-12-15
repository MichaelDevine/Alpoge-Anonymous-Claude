module
public import Proofs.ConvexMeasure.AbelianHeightsIntegralEqZero
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart50
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart21
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

private theorem abs_le_lem_2414 {m : matrixDef_580 g → ℤ} (hm : ArtinGaloisNs900 m) (p : matrixDef_580 g) :
    |m p| ≤ sumDef_322 m := by
  have hdiag : ∀ j, 0 ≤ m (artinGaloisDef_1484 j) := fun j => by
    have h := hm (artinGaloisDef_1484 j)
    change 2 * |m (artinGaloisDef_1484 j)| ≤ m (artinGaloisDef_1484 j) + m (artinGaloisDef_1484 j) at h
    linarith [abs_nonneg (m (artinGaloisDef_1484 j)), le_abs_self (m (artinGaloisDef_1484 j))]
  have hle : ∀ j, m (artinGaloisDef_1484 j) ≤ sumDef_322 m := fun j =>
    Finset.single_le_sum (f := fun k => m (artinGaloisDef_1484 k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

private theorem abs_le_lem_1910 (D B : ℕ) :
    {q : {q : ℕ × (matrixDef_580 g → ℤ) | ArtinGaloisNs900 q.2} |
      q.1.1 ≤ D ∧ sumDef_322 q.1.2 ≤ B}.Finite := by
  have hfin : (Set.Iic D ×ˢ Set.pi Set.univ fun _ : matrixDef_580 g => Set.Icc (-(B : ℤ)) B).Finite :=
    (Set.finite_Iic D).prod (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨⟨d, m⟩, hm⟩ ⟨hd, hB⟩
  exact ⟨hd, fun p _ => abs_le.mp ((abs_le_lem_2414 hm p).trans hB)⟩

private theorem core_arithmetic_eq_lem_9514 (m m' : matrixDef_580 g → ℤ) :
    sumDef_322 (m + m') = sumDef_322 m + sumDef_322 m' := by
  simp [sumDef_322, Finset.sum_add_distrib]

private theorem core_arithmetic_eq_lem_19410 (M d d' : ℕ) (m m' : matrixDef_580 g → ℤ) (x : matrixDef_596 g → ℂ) :
    sumDef_284 M (d + d') (m + m') x = sumDef_284 M d m x * sumDef_284 M d' m' x := by
  simp only [sumDef_284, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem convex_measure_eq_zero_lem_472 {M : ℕ} (hM : 0 < M) {F G : combinatoricsGraphDef_64 g} (hF : ConvexMeasureNs942 ⊤ M F)
    (hG : ConvexMeasureNs942 ⊤ M G) {B : ℤ} (h : ∀ d m, sumDef_322 m < B → matrixLinearDef_1414 M d m F = 0) :
    ∀ d m, sumDef_322 m < B → matrixLinearDef_1414 M d m (F * G) = 0 := by
  intro d₀ m₀ hm₀
  obtain ⟨J, artinGaloisDef_1498, h_step_hyp_22870, core_arithmetic_eq_lem_8390, -, h_card_le_hyp_190, h_step_hyp_43306, h_le_hyp_6126⟩ := hG
  let S : Set (ℕ × (matrixDef_580 g → ℤ)) := {q | ArtinGaloisNs900 q.2}
  have hfin : ∀ D B : ℕ, {i : S × J | i.1.1.1 + artinGaloisDef_1498 i.2 ≤ D ∧ sumDef_322 (i.1.1.2 + h_step_hyp_22870 i.2) ≤ B}.Finite := by
    intro D B
    refine ((abs_le_lem_1910 D B).prod (h_step_hyp_43306 D B)).subset ?_
    rintro ⟨q, j⟩ ⟨hd, hB⟩
    have h1 := abs_le_lem_448 q.2
    have h2 := abs_le_lem_448 (h_card_le_hyp_190 j)
    rw [core_arithmetic_eq_lem_9514] at hB
    exact ⟨⟨by omega, by linarith⟩, by omega, by linarith⟩
  have hsum : ∀ x : absDef_104 g,
      HasSum (fun i : S × J => matrixLinearDef_1414 M i.1.1.1 i.1.1.2 F * core_arithmetic_eq_lem_8390 i.2 *
        sumDef_284 M (i.1.1.1 + artinGaloisDef_1498 i.2) (i.1.1.2 + h_step_hyp_22870 i.2) x.1) ((F * G).1 x) ∧
      Summable fun i : S × J => ‖matrixLinearDef_1414 M i.1.1.1 i.1.1.2 F * core_arithmetic_eq_lem_8390 i.2 *
        sumDef_284 M (i.1.1.1 + artinGaloisDef_1498 i.2) (i.1.1.2 + h_step_hyp_22870 i.2) x.1‖ := by
    intro x
    obtain ⟨h_ne_zero_hyp_1302, hFn⟩ := hF.norm_eq_of_has_sum_lem_2 hM x
    obtain ⟨h_ne_zero_hyp_1812, h_step_hyp_55716⟩ := h_le_hyp_6126 x
    have hsupp : Function.support
        (fun q : ℕ × (matrixDef_580 g → ℤ) => matrixLinearDef_1414 M q.1 q.2 F * sumDef_284 M q.1 q.2 x.1) ⊆ S := by
      intro q hq
      by_contra h_mem_hyp_2486
      refine hq ?_
      change matrixLinearDef_1414 M q.1 q.2 F * sumDef_284 M q.1 q.2 x.1 = 0
      rw [hF.convex_measure_eq_zero_lem_726 hM q.1 h_mem_hyp_2486, zero_mul]
    let IsArtinGaloisExistsPred252 : S → ℂ := fun q => matrixLinearDef_1414 M q.1.1 q.1.2 F * sumDef_284 M q.1.1 q.1.2 x.1
    let mvpolyPolyDef_250 : J → ℂ := fun j => core_arithmetic_eq_lem_8390 j * sumDef_284 M (artinGaloisDef_1498 j) (h_step_hyp_22870 j) x.1
    have h_has_sum_hyp_2 : HasSum IsArtinGaloisExistsPred252 (F.1 x) := (hasSum_subtype_iff_of_support_subset hsupp).mpr h_ne_zero_hyp_1302
    have h_step_hyp_39618 : Summable fun q => ‖IsArtinGaloisExistsPred252 q‖ := hFn.subtype S
    have h_abs_hyp_36 : ∀ i : S × J, matrixLinearDef_1414 M i.1.1.1 i.1.1.2 F * core_arithmetic_eq_lem_8390 i.2 *
        sumDef_284 M (i.1.1.1 + artinGaloisDef_1498 i.2) (i.1.1.2 + h_step_hyp_22870 i.2) x.1 =
        matrixLinearDef_1414 M i.1.1.1 i.1.1.2 F * sumDef_284 M i.1.1.1 i.1.1.2 x.1 *
          (core_arithmetic_eq_lem_8390 i.2 * sumDef_284 M (artinGaloisDef_1498 i.2) (h_step_hyp_22870 i.2) x.1) := by
      intro i
      rw [core_arithmetic_eq_lem_19410]
      ring
    have hmul : HasSum (fun i : S × J => matrixLinearDef_1414 M i.1.1.1 i.1.1.2 F * sumDef_284 M i.1.1.1 i.1.1.2 x.1 *
        (core_arithmetic_eq_lem_8390 i.2 * sumDef_284 M (artinGaloisDef_1498 i.2) (h_step_hyp_22870 i.2) x.1)) (F.1 x * G.1 x) :=
      HasSum.mul (f := IsArtinGaloisExistsPred252) (g := mvpolyPolyDef_250) h_has_sum_hyp_2 h_ne_zero_hyp_1812 (summable_mul_of_summable_norm (f := IsArtinGaloisExistsPred252) (g := mvpolyPolyDef_250) h_step_hyp_39618 h_step_hyp_55716)
    have hnorm : Summable fun i : S × J => ‖matrixLinearDef_1414 M i.1.1.1 i.1.1.2 F * sumDef_284 M i.1.1.1 i.1.1.2 x.1 *
        (core_arithmetic_eq_lem_8390 i.2 * sumDef_284 M (artinGaloisDef_1498 i.2) (h_step_hyp_22870 i.2) x.1)‖ := Summable.mul_norm (f := IsArtinGaloisExistsPred252) (g := mvpolyPolyDef_250) h_step_hyp_39618 h_step_hyp_55716
    have core_arithmetic_eq_lem_15176 : (F * G).1 x = F.1 x * G.1 x := rfl
    simp only [h_abs_hyp_36, core_arithmetic_eq_lem_15176]
    exact ⟨hmul, hnorm⟩
  rw [sum_eq_of_has_sum_norm_lem (I := S × J) hM (fun i => (i.1.2 : ArtinGaloisNs900 i.1.1.2).add (h_card_le_hyp_190 i.2))
    hfin hsum d₀ m₀]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  split_ifs with hi
  · obtain ⟨-, hm⟩ := hi
    have h2 := abs_le_lem_448 (h_card_le_hyp_190 i.2)
    have matrix_linear_mem_lem_1702 := core_arithmetic_eq_lem_9514 i.1.1.2 (h_step_hyp_22870 i.2)
    rw [hm] at matrix_linear_mem_lem_1702
    rw [h _ _ (by linarith), zero_mul]
  · rfl

theorem convex_measure_eq_zero_lem_248 {M : ℕ} (hM : 0 < M) {F : combinatoricsGraphDef_64 g} {d : ℕ}
    (hF : ConvexMeasureNs942 ⊤ M F) (hd : WittSubspaceNs1122 d F) {d' : ℕ} (h : d' ≠ d) (m : matrixDef_580 g → ℤ) :
    matrixLinearDef_1414 M d' m F = 0 := by
  obtain ⟨f, hf⟩ := hd
  set c : ℂ := ((d : ℂ) - d') * I with h_step_hyp_13634
  have matrix_linear_exists_lem_288 : ∀ v : ℝ × (matrixDef_580 g → ℝ), contSumDef_6 M d' m F v =
      exp (c * v.1) * (f (matrixDef_182 (matrixLinearDef_890 ((0 : ℝ), v.2))) *
        exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (v.2 p + matrixLinearDef_1214 g p * I) / (M : ℂ) ^ 2))) := by
    intro v
    have hx := hf ⟨_, matrix_linear_mem_lem_1468 v⟩
    have schemes_curves_eq_lem_3492 : MatrixLinearNs2920.extend_2 F (matrixLinearDef_890 v) = F.1 ⟨matrixLinearDef_890 v, matrix_linear_mem_lem_1468 v⟩ :=
      MatrixLinearNs2920.matrix_linear_eq_lem_10724 F ⟨_, matrix_linear_mem_lem_1468 v⟩
    have matrix_linear_eq_lem_5150 : exp (c * v.1) = exp (v.1 * I) ^ d * exp (-(d' * v.1 * I)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, h_step_hyp_13634]
      congr 1
      ring
    rw [contSumDef_6, schemes_curves_eq_lem_3492, hx, matrix_linear_eq_lem_5150]
    have hb : matrixDef_182 (matrixLinearDef_890 v) = matrixDef_182 (matrixLinearDef_890 ((0 : ℝ), v.2)) := rfl
    change exp (v.1 * I) ^ d * f (matrixDef_182 (matrixLinearDef_890 v)) * _ * _ = _
    rw [hb]
    ring
  have hθ : ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi), exp (c * θ) = 0 := by
    have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne h.symm)) I_ne_zero
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      integral_exp_mul_complex hc]
    have h1 : exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I ((d : ℤ) - d'), h_step_hyp_13634]
      congr 1
      push_cast
      ring
    rw [h1]
    simp
  simp only [matrixLinearDef_1414, LinearMap.coe_mk, AddHom.coe_mk]
  refine mul_eq_zero_of_right _ ?_
  simp_rw [matrix_linear_exists_lem_288]
  rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict,
    MeasureTheory.integral_prod_mul (fun θ : ℝ => exp (c * θ)) (fun X : matrixDef_580 g → ℝ =>
      f (matrixDef_182 (matrixLinearDef_890 ((0 : ℝ), X))) *
        exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (X p + matrixLinearDef_1214 g p * I) / (M : ℂ) ^ 2))), hθ, zero_mul]

end Arithmetic2.AbelianHeights
