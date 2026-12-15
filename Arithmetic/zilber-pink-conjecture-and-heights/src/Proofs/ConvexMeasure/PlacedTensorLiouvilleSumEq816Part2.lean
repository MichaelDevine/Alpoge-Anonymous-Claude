module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart10
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCellsCoreArithmeticLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {k : ℕ}

theorem sum_eq_lem_816 {k' : ℕ} (D : Data2 M k) (D' : Data2 M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).convex_measure_eq_lem_126 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (a : ℝ) : D'.matrixLinearDef_38.step (a + (∑ v, q v : ℤ)) = D.matrixLinearDef_38.step a := by
  let R₁ : Fin k → ℕ := fun v => D.R v + 2 * (q v).natAbs
  let R₂ : Fin k' → ℕ := Function.extend e (fun v => ((R₁ v : ℤ) + q v).toNat) 0
  have h₁ : ∀ v, ConvexMeasureNs836 (D.z v) (R₁ v) := fun v => (D.int v).mono (Nat.le_add_right _ _)
  have hR : ∀ v, (R₂ (e v) : ℤ) = R₁ v + q v := fun v => by
    simp only [R₂, R₁, e.injective.extend_apply]
    omega
  have hoff : ∀ w ∉ Set.range e, R₂ w = 0 := fun w hw =>
    Function.extend_apply' _ _ _ (by simpa using hw)
  have h₂ : ∀ w, ConvexMeasureNs836 (D'.z w) (R₂ w) := fun w => by
    by_cases hw : w ∈ Set.range e
    · obtain ⟨v, rfl⟩ := hw
      refine hz v ▸ ((D.int v).convex_measure_eq_lem_126 (q v)).mono ?_
      have := hR v
      simp only [R₁] at this ⊢
      omega
    · exact h0 w hw ▸ hoff w hw ▸ ConvexMeasureNs836.mvpoly_poly_eq_lem_20
  have h_eq_hyp_1778 : ((MatrixLinearNs2790.matrixLinearDef_1106 D' R₂ h₂).PolynomialRingsNs1248 : ℤ) = (MatrixLinearNs2790.matrixLinearDef_1106 D R₁ h₁).PolynomialRingsNs1248 + ∑ v, q v := by
    change ((∑ w, R₂ w : ℕ) : ℤ) = ((∑ v, R₁ v : ℕ) : ℤ) + ∑ v, q v
    push_cast
    rw [← Finset.sum_add_distrib]
    exact (Fintype.sum_of_injective e e.injective _ _ (by simpa using hoff) fun v => (hR v).symm).symm
  rw [← MatrixLinearNs2790.matrix_linear_eq_lem_11228 D' R₂ h₂, ← MatrixLinearNs2790.matrix_linear_eq_lem_11228 D R₁ h₁]
  exact MatrixLinearNs2790.core_arithmetic_eq_lem_9908 (MatrixLinearNs2790.core_arithmetic_eq_lem_14536 (D := MatrixLinearNs2790.matrixLinearDef_1106 D R₁ h₁)
    (D' := MatrixLinearNs2790.matrixLinearDef_1106 D' R₂ h₂) hg hz h0 hR hoff) h_eq_hyp_1778 a

theorem sum_eq_lem_1406 {k' : ℕ} (D : Data2 M k) (D' : Data2 M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).convex_measure_eq_lem_126 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) (c : K) (hc : c ≠ 0) :
    D'.matrixLinearDef_38.convex_measure_eq_lem_120 (c • p) = (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 (∑ v, q v : ℤ) := by
  refine FilteredRingGrading.ext (funext fun b => ?_)
  change (D'.matrixLinearDef_38.step b).convex_measure_eq_lem_120 (c • p) = (D.matrixLinearDef_38.step (b - (∑ v, q v : ℤ))).convex_measure_eq_lem_120 p
  rw [MatrixLinearNs1896.convex_measure_le_lem_1786 _ _ hc, ← sum_eq_lem_816 D D' e q hg hz h0, sub_add_cancel]

theorem convex_measure_le_lem_2064 (D D' : Data2 M k) (hg : D.g = D'.g) (hz : ∀ v a, (D.z v).step a ≤ (D'.z v).step a) (a : ℝ) :
    D.matrixLinearDef_38.step a ≤ D'.matrixLinearDef_38.step a :=
  MatrixLinearNs1896.convex_measure_iff_lem.2 fun e => by
    simpa only [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11784] using MatrixLinearNs2790.core_arithmetic_le_lem_4010 (f := 1) hg.symm
      (fun v b => by simpa only [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11784] using hz v b) a e

theorem convex_measure_eq_lem_6746 (D D' : Data2 M k) (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (a : ℝ) :
    D'.matrixLinearDef_38.step a = (D.matrixLinearDef_38.step a).artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ := by
  have h : ∀ v, ConvexMeasureNs836 (D'.z v) (D.R v) := fun v => hz ▸ D.int v
  rw [← MatrixLinearNs2790.matrix_linear_eq_lem_11228 D' D.R h a]
  exact MatrixLinearNs2790.core_arithmetic_eq_lem_10346 (D := D) (D' := MatrixLinearNs2790.matrixLinearDef_1106 D' D.R h) γ hg hz rfl (D.IsArtinGaloisLtPred2 a)

theorem convex_measure_eq_of_matrix_det_lem_16 (D D' : Data2 M k) (γ : Matrix (Fin 2) (Fin 2) K) (hγ : γ.det ≠ 0)
    (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (p : K × K) :
    D'.matrixLinearDef_38.convex_measure_eq_lem_120 p = D.matrixLinearDef_38.convex_measure_eq_lem_120 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  change (D'.matrixLinearDef_38.step a).convex_measure_eq_lem_120 p = (D.matrixLinearDef_38.step a).convex_measure_eq_lem_120 _
  rw [convex_measure_eq_lem_6746 D D' (Matrix.nonsingInvUnit γ (isUnit_iff_ne_zero.2 hγ)) hg hz a, MatrixLinearNs1896.convex_measure_eq_lem_1338]
  rfl

theorem convex_measure_prop_lem_854 {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (D : Data2 M k) (D' : Data2 N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (D.z v)) (a : ℝ) :
    D'.matrixLinearDef_38.step a = (D.matrixLinearDef_38.step a).hom φ := by
  obtain ⟨R, hR, hR'⟩ := MatrixLinearNs2790.matrix_linear_prop_lem_1324 D D'
  rw [← MatrixLinearNs2790.matrix_linear_eq_lem_11228 D' R hR' a, ← MatrixLinearNs2790.matrix_linear_eq_lem_11228 D R hR a]
  exact MatrixLinearNs1896.ext (funext fun e => MatrixLinearNs2790.core_arithmetic_eq_lem_22780 (D := MatrixLinearNs2790.matrixLinearDef_1106 D R hR)
    (D' := MatrixLinearNs2790.matrixLinearDef_1106 D' R hR') (convex_measure_eq_lem_4046 φ hφ) hg (fun v b => hz v ▸ rfl) rfl
    ((MatrixLinearNs2790.matrixLinearDef_1106 D R hR).IsArtinGaloisLtPred2 a) e)

theorem convex_measure_prop_lem_110 {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (D : Data2 M k) (D' : Data2 N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (D.z v)) (p : K × K) :
    D'.matrixLinearDef_38.convex_measure_eq_lem_120 p = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  change (D'.matrixLinearDef_38.step a).convex_measure_eq_lem_120 p = φ.app Unit ((D.matrixLinearDef_38.step a).convex_measure_eq_lem_120 p)
  rw [convex_measure_prop_lem_854 φ hφ D D' hg hz a, MatrixLinearNs1896.matrix_eq_lem_2718 _ φ hφ]

theorem convex_measure_le_lem_3352 {N : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (D : Data2 M k) (D' : Data2 N k) (hg : D'.g = D.g)
    (hz : ∀ v, D'.z v = d.convexMeasureDef_370 (D.z v)) (p p' : K × K) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p') := by
  obtain ⟨R, hR, hR'⟩ := MatrixLinearNs2790.matrix_linear_prop_lem_1324 D D'
  set E := MatrixLinearNs2790.matrixLinearDef_1106 D R hR
  set E' := MatrixLinearNs2790.matrixLinearDef_1106 D' R hR'
  have hE := E.sum_mem_lem_1246 hp
  have h_exp_le_hyp_114 := E'.sum_mem_lem_1246 hp'
  rw [MatrixLinearNs2790.matrix_linear_eq_lem_8952] at hE h_exp_le_hyp_114
  have hm : ∑ v, (E'.z v).integrable_integral_eq_of_tendsto_lem = ∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem :=
    Finset.sum_congr rfl fun v _ => (congrArg FilteredRingGrading.integrable_integral_eq_of_tendsto_lem (hz v)).trans (d.convex_measure_eq_lem_242 _)
  rw [show E'.PolynomialRingsNs1248 = E.PolynomialRingsNs1248 from rfl, hm, d.mass_2] at h_exp_le_hyp_114
  have hs := Finset.sum_le_sum (s := Finset.range (2 * E.PolynomialRingsNs1248)) fun e _ =>
    (d.matrix_linear_eq_lem_8036 _ _).symm.trans_le (ConvexMeasureNs826.core_arithmetic_le_lem_1328 (convex_measure_le_lem_4294 d E E' hg rfl hz (e + 1)))
  nlinarith [convex_measure_eq_zero_lem_728 (D.matrixLinearDef_38.convex_measure_eq_lem_120 p), convex_measure_eq_zero_lem_728 (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p')]

theorem convex_measure_ne_zero_lem_98 (D : Data2 M k) (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (hf : ∀ v a, ((D.z v).step a).matrixLinearDef_58 f ≤ (D.z v).step a) :
    (∀ e, (D.polynomialRingsDef_1168 e).matrixLinearDef_58 f ≤ D.polynomialRingsDef_1168 e) ∧ (∀ e e', (D.matrix_linear_le_lem_2438 e e').matrixLinearDef_58 f ≤ D.matrix_linear_le_lem_2438 e e') ∧
      ∀ p ≠ 0, ∀ a, ((D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step a).matrixLinearDef_58 f ≤ (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step a := by
  have h₂ : ∀ e e', (D.matrix_linear_le_lem_2438 e e').matrixLinearDef_58 f ≤ D.matrix_linear_le_lem_2438 e e' := fun e e' => MatrixLinearNs2790.core_arithmetic_le_lem_5856 rfl rfl hf e e'
  refine ⟨fun e => MatrixLinearNs2790.core_arithmetic_le_lem_4120 rfl rfl hf e, h₂, fun p _ a => ?_⟩
  rw [Data2.convex_measure_eq_lem_4358]
  exact MatrixLinearNs2790.core_arithmetic_le_lem_6220 (𝔟 := D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a)) (h_step_hyp_22880 := D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a)) (h₂ _) p

theorem convex_measure_prop_lem_228 (n n' : M.F) (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (D : Data2 M k) (hk : ∀ v, FilteredRingGrading.WittSubspacePointsNs4 n n' (D.z v))
    (p : K × K) (hp : p ≠ 0) : FilteredRingGrading.WittSubspacePointsNs4 n n' (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) := fun a => by
  have hw := (D.matrix_linear_prop_lem_1748 (𝒰 := {S | FilteredRingGrading.ConvexMeasureShiftNs2 n n' S}) (fun v b => .gen (hk v b)) (D.IsArtinGaloisLtPred2 a) (D.IsArtinGaloisLtPred2 a)).1
  have h := ConvexMeasureNs826.convex_measure_prop_lem_70 hn (fun U hU => hU) (hw.map (matrixDef_770 p _))
  rwa [ConvexMeasureNs826.convex_measure_iff_lem_214, ConvexMeasureNs826.convex_measure_iff_lem_214, ← D.matrix_linear_eq_lem_7538 _ hp, ← Data2.convex_measure_eq_lem_4358] at h

theorem sum_eq_lem_310 (c : ConvexMeasureNs20 M) (D D' : Data2 M k) (hg : D'.g = D.g)
    (hk : ∀ v, FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (D.z v)) (a : Fin k → ℕ) (hz : ∀ v, D'.z v = D.z v ⊞₂ (a v : ℝ≥0) • c.z)
    (p : K × K) (hp : p ≠ 0) : D'.matrixLinearDef_38.convex_measure_eq_lem_120 p = D.matrixLinearDef_38.convex_measure_eq_lem_120 p ⊞₂ ((∑ v, a v : ℕ) : ℝ≥0) • c.z := by
  obtain ⟨π, -, matrix_linear_eq_zero_lem_1342, total, IsAbsExistsPred156, steps, -, polynomial_rings_prop_lem_2038⟩ := c.convex_measure_eq_lem_58
  refine (FilteredRingGrading.convex_measure_eq_lem_494 (fun α β => MatrixLinearNs2790.core_arithmetic_le_of_sum_lem_32 (n := ∑ v, a v) matrix_linear_eq_zero_lem_1342 total steps
    (fun m α => ?_) α β) ?_).symm
  ·
    let AbelianHeightsNs490 : Data2 M k := ⟨D.g, D.det, D.IsMatrixLePred24, fun v => (D.z v).convex_measure_eq_lem_126 (a v * m : ℤ),
      fun v => D.R v + (a v * m : ℤ).natAbs, fun v => (D.int v).convex_measure_eq_lem_126 _⟩
    have hs := sum_eq_lem_816 D AbelianHeightsNs490 (Function.Embedding.refl _) (fun v => (a v * m : ℤ))
      (fun v => ⟨1, (one_smul K _).symm⟩) (fun v => rfl) (fun w hw => absurd ⟨w, rfl⟩ hw) α
    have hb : α + ((∑ v, a v : ℕ) : ℝ) * m = α + ((∑ v, (a v * m : ℤ) : ℤ) : ℝ) := by
      push_cast [Finset.sum_mul]
      rfl
    change ((D.matrixLinearDef_38.step α).convex_measure_eq_lem_120 p).matrixLinearDef_58 (π m) ≤ (D'.matrixLinearDef_38.step (α + ((∑ v, a v : ℕ) : ℝ) * m)).convex_measure_eq_lem_120 p
    rw [hb, ← hs]
    exact MatrixLinearNs2790.core_arithmetic_le_lem_6220 (fun e => MatrixLinearNs2790.core_arithmetic_le_lem_4010 (D := AbelianHeightsNs490) hg (fun v b => by
      rw [hz v]; exact MatrixLinearNs2790.core_arithmetic_le_lem_5762 IsAbsExistsPred156 (fun b m => (polynomial_rings_prop_lem_2038 _).1 (hk v b) m) (a v) m b) _ e) p
  · rw [Data2.sum_eq_lem_2154 _ hp, Data2.sum_eq_lem_2154 _ hp]
    simp only [hz, FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, Finset.sum_add_distrib]
    push_cast [Finset.sum_mul]
    rfl

end ConvexMeasureNs2026
end PlacedTensorLiouville
