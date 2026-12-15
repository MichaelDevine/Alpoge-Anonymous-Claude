module

public import Proofs.ConvexMeasure.MatrixLinearNs370MatrixLinearLePart4
public import Proofs.CoreArithmetic.ConvexMeasureNs2096ConvexMeasure462Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_of_sum_lem_30 IsLogLePred30 IsConvexMeasureEqPred84 injDef_84 injDef_116 convexMeasureDef_528)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (det_ne_zero_lem_110 zmodZmodDef convex_measure_eq_lem_3732)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 ConvexMeasureNs2096

section Field
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k m : ℕ}

def matrixDef_138 (i : Fin (m + 1)) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -((i : ℕ) + 1); 0, 1]

theorem core_arithmetic_le_lem_5542 (i : Fin (m + 1)) :
    ConvexMeasureNs2026.matrixDef_26 (zmodDef_310 K i : OnePoint K) = matrixMatrixDef_262 K (matrixDef_138 i) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [det_ne_zero_lem_110, zmodDef_310, matrixDef_138]

theorem core_arithmetic_le_lem_3646 (i : Fin (m + 1)) : matrixMatrixDef_2 (matrixDef_138 i) ≤ m + 1 := by
  refine Finset.sup_le fun ⟨a, b⟩ _ => ?_
  have := i.isLt
  fin_cases a <;> fin_cases b <;> simp [matrixDef_138]; omega

theorem core_arithmetic_prop_of_inj_lem_28 {c : Fin k → K} (h : Function.Injective c) (U : Fin k → M.Sub Unit) {x : K}
    (hx : ∀ v, x ≠ c v) : (injDef_84 c h U).MatrixLinearNs2764 (x, 1) :=
  ⟨fun e => one_ne_zero (congrArg Prod.snd e), fun v e => hx v <| by
    simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, injDef_84, det_ne_zero_lem_110, ← sub_eq_add_neg, sub_eq_zero] using e⟩

theorem core_arithmetic_eq_of_inj_lem_32 [Infinite K] (hM : M.mass_2 = 1) {ι : Type} {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ}
    {z : ι → M.F} {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) {x : K}
    (hx : ∀ v, x ≠ ν (σ v)) :
    injDef_116 hM ν ϑ r z σ x = (ϑ • (injDef_84 _ h (convexMeasureDef_462 ϑ r z σ)).convex_measure_eq_lem_120 (x, 1)).convex_measure_eq_lem_126 (-(r * ϑ)) := by
  rw [core_arithmetic_eq_of_inj_lem_84 hM h]
  congr 2
  exact ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ (core_arithmetic_prop_of_inj_lem_28 h _ hx)

theorem core_arithmetic_eq_lem_21240 {W : ConvexMeasureNs210 K} (g : convexMeasureDef_312) (z : W.M.F) (a : ℝ) :
    FilteredRingGrading.propIndicator ((g • z).step a) = g • (FilteredRingGrading.propIndicator (z.step a) : W.M.F) :=
  FilteredRingGrading.ext <| funext fun b => by
    simp only [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_2926, FilteredRingGrading.convex_measure_le_lem_1502]
    split_ifs <;> simp

end Field

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {k m : ℕ}

theorem core_arithmetic_eq_of_inj_lem_8 {σ : Fin k → Fin (m + 1)} (h : Function.Injective (zmodDef_310 ℚ ∘ σ))
    {U : Fin k → A.M.Sub Unit} (hU : ∀ v, A.ConvexMeasureReductionNs2 (FilteredRingGrading.propIndicator (U v))) :
    ∃ E : MatrixLinearNs110.WittSubspaceNs624 A k, E.toData2 = injDef_84 _ h U ∧ E.H = m + 1 ∧ ∀ v, E.submoduleZmodDef_2 v = matrixDef_138 (σ v) :=
  ⟨⟨injDef_84 _ h U, fun v => matrixDef_138 (σ v), fun v => core_arithmetic_le_lem_5542 (σ v),
    fun _ => by simp [matrixDef_138], hU, m + 1, fun v => core_arithmetic_le_lem_3646 (σ v)⟩,
    rfl, rfl, fun _ => rfl⟩

variable {ϑ : ℝ≥0} {r : ℕ} {z₀ : A.M.F} (g : Fin (m + 1) → convexMeasureDef_312) {σ : Fin (2 * r) → Fin (m + 1)}

theorem sum_eq_lem_848 (hA : IsLogLePred30 d C) (val_fld_2606 : 0 < ϑ) (fin : A.ConvexMeasureReductionNs2 z₀)
    (IsConvexMeasureLePred64 : IsConvexMeasureEqPred84 z₀ ϑ (r * ϑ)) :
    (∀ v, A.ConvexMeasureReductionNs2 (FilteredRingGrading.propIndicator (convexMeasureDef_462 ϑ r (fun i => g i • z₀) σ v))) ∧
      ϑ * ∑ v, d.D (FilteredRingGrading.propIndicator (convexMeasureDef_462 ϑ r (fun i => g i • z₀) σ v)) = d.D z₀ := by
  obtain ⟨hfin, hsum⟩ := convex_measure_eq_of_sum_lem_30 hA fin (NNReal.coe_pos.2 val_fld_2606) IsConvexMeasureLePred64
  refine ⟨fun v => ?_, hsum ▸ congrArg _ (Finset.sum_congr rfl fun v _ => ?_)⟩ <;> erw [core_arithmetic_eq_lem_21240]
  exacts [(hfin _).matrix_linear_eq_lem_120 _, d.convex_measure_eq_lem_2552 _ (hfin _)]

theorem log_le_of_inj_lem (hA : IsLogLePred30 d C) (val_fld_2606 : 0 < ϑ) (fin : A.ConvexMeasureReductionNs2 z₀)
    (IsConvexMeasureLePred64 : IsConvexMeasureEqPred84 z₀ ϑ (r * ϑ)) (h : Function.Injective (zmodDef_310 ℚ ∘ σ)) :
    A.ConvexMeasureReductionNs2 (injDef_116 A.mass (zmodDef_310 ℚ) ϑ r (fun i => g i • z₀) σ 0) ∧
      d.D (injDef_116 A.mass (zmodDef_310 ℚ) ϑ r (fun i => g i • z₀) σ 0) ≤
        d.D z₀ + ϑ * (C * (2 * r) ^ 2 * Real.log (2 * (m + 1) * (2 * r))) := by
  have val_fld_5684 := sum_eq_lem_848 (σ := σ) g hA val_fld_2606 fin IsConvexMeasureLePred64
  obtain ⟨E, hE, hH, -⟩ := core_arithmetic_eq_of_inj_lem_8 h val_fld_5684.1
  have h0 : ∀ v, (0 : ℚ) ≠ zmodDef_310 ℚ (σ v) := fun v => (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)).symm
  have h_step_hyp_26934 : injDef_116 A.mass (zmodDef_310 ℚ) ϑ r (fun i => g i • z₀) σ 0 =
      (ϑ • E.convex_measure_eq_lem_120 (primeDef (0, 1))).convex_measure_eq_lem_126 (-(r * ϑ)) := by simp [core_arithmetic_eq_of_inj_lem_32 A.mass h h0, hE, primeDef]
  have IsDiffExistsPred6 := hA.val_fld_4722 E (0, 1) (isCoprime_zero_left.2 isUnit_one)
    (by simpa [primeDef, hE] using core_arithmetic_prop_of_inj_lem_28 h _ h0)
  simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, hE, injDef_84, hH, ht] at IsDiffExistsPred6
  refine ⟨h_step_hyp_26934 ▸ ((MatrixLinearNs110.witt_subspace_eq_lem_3204 _ E.fin _).smul _).convex_measure_eq_lem_126 _, ?_⟩
  rw [h_step_hyp_26934, d.convex_measure_eq_lem_1554, ← val_fld_5684.2, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by simpa [hE, injDef_84] using IsDiffExistsPred6) ϑ.2

theorem core_arithmetic_prop_of_prime_inj_lem_2 (P : Nat.Primes) (h : Function.Injective (zmodDef_310 ℚ ∘ σ))
    (h' : Function.Injective (zmodDef_310 (PrimeZmodPrimeStruct P) ∘ σ)) {E : MatrixLinearNs110.WittSubspaceNs624 A (2 * r)}
    (hE : E.toData2 = injDef_84 _ h (convexMeasureDef_462 ϑ r (fun i => g i • z₀) σ)) (hg : ∀ v, E.submoduleZmodDef_2 v = matrixDef_138 (σ v))
    {δ : ℝ} (hδ : ∀ E' : ConvexMeasureNs2026.Data2 (A.res P).M (2 * r), E.ArtinGaloisNs1788 P E' → ∀ x : ℤ × ℤ,
      E'.MatrixLinearNs2764 (x.1, x.2) → dist (A.primeDef_126 P (E.convex_measure_eq_lem_120 (primeDef x))) (E'.convex_measure_eq_lem_120 (x.1, x.2)) ≤ δ) (x : ℕ)
    (hx : ∀ v, (x : PrimeZmodPrimeStruct P) ≠ zmodDef_310 _ (σ v)) :
    dist (A.primeDef_126 P (injDef_116 A.mass (zmodDef_310 ℚ) ϑ r (fun i => g i • z₀) σ x))
      (injDef_116 (A.res P).mass (zmodDef_310 _) ϑ r (fun i => g i • A.primeDef_126 P z₀) σ x) ≤ ϑ * δ := by
  have red : E.ArtinGaloisNs1788 P (injDef_84 _ h' (convexMeasureDef_462 ϑ r (fun i => g i • A.primeDef_126 P z₀) σ)) :=
    ⟨fun v => hg v ▸ core_arithmetic_le_lem_5542 (σ v), fun v => by
      show FilteredRingGrading.propIndicator (convexMeasureDef_528 ϑ r (g (σ v) • A.primeDef_126 P z₀) v) = A.primeDef_126 P (E.toData2.z v)
      rw [hE, ← convex_measure_eq_lem_3732]; exact (MatrixLinearNs110.convex_measure_eq_lem_192 P _).symm, (congrArg ConvexMeasureNs2026.Data2.R hE).symm⟩
  have hxQ : ∀ v, (x : ℚ) ≠ zmodDef_310 ℚ (σ v) := fun v e => hx v (by rw [Nat.cast_inj.1 e]; rfl)
  have key := hδ _ red (x, 1) (by simpa using core_arithmetic_prop_of_inj_lem_28 h' _ hx)
  simp only [hE, primeDef, Int.cast_natCast, Int.cast_one] at key
  rw [core_arithmetic_eq_of_inj_lem_32 A.mass h hxQ, core_arithmetic_eq_of_inj_lem_32 (A.res P).mass h' hx, MatrixLinearNs110.convex_measure_eq_lem_7690,
    MatrixLinearNs110.convex_measure_eq_lem_6320, FilteredRingGrading.convex_measure_eq_lem_4590, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  exact mul_le_mul_of_nonneg_left key ϑ.2

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24
