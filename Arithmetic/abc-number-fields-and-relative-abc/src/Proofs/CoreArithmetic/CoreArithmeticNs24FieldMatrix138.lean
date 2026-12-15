module

public import Proofs.ConvexMeasure.MatrixLinearNs370MatrixLinearLe
public import Proofs.CoreArithmetic.ConvexMeasureNs2096ConvexMeasure462

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24
open CoreArithmeticNs3666 ConvexMeasureNs2096

section Field
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k m : ℕ}

def matrixDef_138 (i : Fin (m + 1)) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -((i : ℕ) + 1); 0, 1]

theorem core_arithmetic_le_lem_5542 (i : Fin (m + 1)) : ConvexMeasureNs2026.matrixDef_26 (zmodDef_310 K i : OnePoint K) = matrixMatrixDef_262 K (matrixDef_138 i) := by
  rw [det_ne_zero_lem_110]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [matrixDef_138, zmodDef_310]

theorem core_arithmetic_le_lem_3646 (i : Fin (m + 1)) : matrixMatrixDef_2 (matrixDef_138 i) ≤ m + 1 := by
  refine Finset.sup_le fun ⟨a, b⟩ _ => ?_
  have := i.2
  fin_cases a <;> fin_cases b <;> simp [matrixDef_138]
  omega

theorem core_arithmetic_prop_of_inj_lem_28 {c : Fin k → K} (h : Function.Injective c) (U : Fin k → M.Sub Unit) {x : K}
    (hx : ∀ v, x ≠ c v) : (injDef_84 c h U).MatrixLinearNs2764 (x, 1) :=
  ⟨convex_measure_ne_zero_lem_80 x, fun v => by simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, injDef_84, det_ne_zero_lem_110, ← sub_eq_add_neg, sub_eq_zero] using hx v⟩

theorem core_arithmetic_eq_of_inj_lem_32 [Infinite K] (hM : M.mass_2 = 1) {ι : Type} {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {z : ι → M.F}
    {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) {x : K} (hx : ∀ v, x ≠ ν (σ v)) :
    injDef_116 hM ν ϑ r z σ x = (ϑ • (injDef_84 _ h (convexMeasureDef_462 ϑ r z σ)).convex_measure_eq_lem_120 (x, 1)).convex_measure_eq_lem_126 (-(r * ϑ)) := by
  rw [core_arithmetic_eq_of_inj_lem_84 hM h, ← ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ (core_arithmetic_prop_of_inj_lem_28 h _ hx)]

theorem core_arithmetic_eq_lem_21240 {W : ConvexMeasureNs210 K} (g : convexMeasureDef_312) (z : W.M.F) (a : ℝ) :
    FilteredRingGrading.propIndicator ((g • z).step a) = g • (FilteredRingGrading.propIndicator (z.step a) : W.M.F) :=
  (FilteredRingGrading.convex_measure_eq_lem_568 _ (W.prop_fld_1460 g Unit) ((W.act.hom g).app Unit).map_top' _).symm
end Field

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {k m : ℕ}

theorem core_arithmetic_eq_of_inj_lem_8 {σ : Fin k → Fin (m + 1)} (h : Function.Injective (zmodDef_310 ℚ ∘ σ)) {U : Fin k → A.M.Sub Unit}
    (hU : ∀ v, A.ConvexMeasureReductionNs2 (FilteredRingGrading.propIndicator (U v))) :
    ∃ E : MatrixLinearNs110.WittSubspaceNs624 A k, E.toData2 = injDef_84 _ h U ∧ E.H = m + 1 ∧ ∀ v, E.submoduleZmodDef_2 v = matrixDef_138 (σ v) :=
  ⟨{ toData2 := injDef_84 _ h U
     submoduleZmodDef_2 := fun v => matrixDef_138 (σ v)
     cast := fun v => core_arithmetic_le_lem_5542 (σ v)
     one := fun v => by simp [matrixDef_138]
     fin := hU
     H := m + 1
     bound := fun v => core_arithmetic_le_lem_3646 (σ v) }, rfl, rfl, fun _ => rfl⟩

variable {ϑ : ℝ≥0} {r : ℕ} {z₀ : A.M.F} (g : Fin (m + 1) → convexMeasureDef_312) {σ : Fin (2 * r) → Fin (m + 1)}

theorem sum_eq_lem_848 (hA : IsLogLePred30 d C) (val_fld_2606 : 0 < ϑ) (fin : A.ConvexMeasureReductionNs2 z₀) (IsConvexMeasureLePred64 : IsConvexMeasureEqPred84 z₀ ϑ (r * ϑ)) :
    (∀ v, A.ConvexMeasureReductionNs2 (FilteredRingGrading.propIndicator (convexMeasureDef_462 ϑ r (fun i => g i • z₀) σ v))) ∧
      ϑ * ∑ v, d.D (FilteredRingGrading.propIndicator (convexMeasureDef_462 ϑ r (fun i => g i • z₀) σ v)) = d.D z₀ := by
  obtain ⟨h₁, h₂⟩ := convex_measure_eq_of_sum_lem_30 hA fin (show (0 : ℝ) < ϑ from val_fld_2606) IsConvexMeasureLePred64
  simp only [convexMeasureDef_462, convexMeasureDef_528, core_arithmetic_eq_lem_21240]
  exact ⟨fun v => (h₁ _).matrix_linear_eq_lem_120 _, by rw [← h₂]; congr 1; exact Finset.sum_congr rfl fun v _ => d.convex_measure_eq_lem_2552 _ (h₁ _)⟩

theorem log_le_of_inj_lem (hA : IsLogLePred30 d C) (val_fld_2606 : 0 < ϑ) (fin : A.ConvexMeasureReductionNs2 z₀) (IsConvexMeasureLePred64 : IsConvexMeasureEqPred84 z₀ ϑ (r * ϑ))
    (h : Function.Injective (zmodDef_310 ℚ ∘ σ)) :
    A.ConvexMeasureReductionNs2 (injDef_116 A.mass (zmodDef_310 ℚ) ϑ r (fun i => g i • z₀) σ 0) ∧
      d.D (injDef_116 A.mass (zmodDef_310 ℚ) ϑ r (fun i => g i • z₀) σ 0) ≤
        d.D z₀ + ϑ * (C * (2 * r) ^ 2 * Real.log (2 * (m + 1) * (2 * r))) := by
  obtain ⟨h₁, h₂⟩ := sum_eq_lem_848 g (σ := σ) hA val_fld_2606 fin IsConvexMeasureLePred64
  obtain ⟨E, hE, hH, -⟩ := core_arithmetic_eq_of_inj_lem_8 h h₁
  have off : ∀ v, (0 : ℚ) ≠ zmodDef_310 ℚ (σ v) := fun v => (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)).symm
  have point : primeDef (0, 1) = (0, 1) := by simp [primeDef]
  have PolynomialRingsNs1248 : E.PolynomialRingsNs1248 = 2 * r := by simp [hE, ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, injDef_84]
  have linear_recurrence_eq_lem_96 := hA.val_fld_4722 E (0, 1) isCoprime_one_right (by rw [point, hE]; exact core_arithmetic_prop_of_inj_lem_28 h _ off)
  rw [core_arithmetic_eq_of_inj_lem_32 A.mass h off, d.convex_measure_eq_lem_1554]
  refine ⟨((MatrixLinearNs110.witt_subspace_eq_lem_3204 _ h₁ _).smul _).convex_measure_eq_lem_126 _, ?_⟩
  rw [point, PolynomialRingsNs1248, hH, hE] at linear_recurrence_eq_lem_96
  rw [← h₂, ← mul_add]
  refine mul_le_mul_of_nonneg_left (linear_recurrence_eq_lem_96.trans_eq ?_) ϑ.2
  simp [ht, injDef_84]

theorem core_arithmetic_prop_of_prime_inj_lem_2 (P : Nat.Primes) (h : Function.Injective (zmodDef_310 ℚ ∘ σ))
    (h' : Function.Injective (zmodDef_310 (PrimeZmodPrimeStruct P) ∘ σ)) {E : MatrixLinearNs110.WittSubspaceNs624 A (2 * r)}
    (hE : E.toData2 = injDef_84 _ h (convexMeasureDef_462 ϑ r (fun i => g i • z₀) σ)) (hg : ∀ v, E.submoduleZmodDef_2 v = matrixDef_138 (σ v)) {δ : ℝ}
    (hδ : ∀ E' : ConvexMeasureNs2026.Data2 (A.res P).M (2 * r), E.ArtinGaloisNs1788 P E' → ∀ x : ℤ × ℤ, E'.MatrixLinearNs2764 (x.1, x.2) →
      dist (A.primeDef_126 P (E.convex_measure_eq_lem_120 (primeDef x))) (E'.convex_measure_eq_lem_120 (x.1, x.2)) ≤ δ) (x : ℕ) (hx : ∀ v, (x : PrimeZmodPrimeStruct P) ≠ zmodDef_310 _ (σ v)) :
    dist (A.primeDef_126 P (injDef_116 A.mass (zmodDef_310 ℚ) ϑ r (fun i => g i • z₀) σ x))
      (injDef_116 (A.res P).mass (zmodDef_310 _) ϑ r (fun i => g i • A.primeDef_126 P z₀) σ x) ≤ ϑ * δ := by
  have off : ∀ v, (x : ℚ) ≠ zmodDef_310 ℚ (σ v) := fun v e => hx v (congrArg _ (Nat.cast_injective e))
  have red : E.ArtinGaloisNs1788 P (injDef_84 _ h' (convexMeasureDef_462 ϑ r (fun i => g i • A.primeDef_126 P z₀) σ)) := by
    refine ⟨fun v => (hg v).symm ▸ core_arithmetic_le_lem_5542 (σ v), fun v => ?_, by rw [hE]; rfl⟩
    rw [hE]
    simp only [injDef_84, convexMeasureDef_462, convexMeasureDef_528, MatrixLinearNs110.convex_measure_eq_lem_192, ← convex_measure_eq_lem_3732, MatrixLinearNs110.convex_measure_eq_lem_2754]
  have key := hδ _ red (x, 1) (by simpa using core_arithmetic_prop_of_inj_lem_28 h' _ hx)
  rw [core_arithmetic_eq_of_inj_lem_32 _ h off, core_arithmetic_eq_of_inj_lem_32 _ h' hx, MatrixLinearNs110.convex_measure_eq_lem_7690, MatrixLinearNs110.convex_measure_eq_lem_6320, FilteredRingGrading.convex_measure_eq_lem_4590,
    CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  refine mul_le_mul_of_nonneg_left ?_ ϑ.2
  simpa [primeDef, hE] using key

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24
