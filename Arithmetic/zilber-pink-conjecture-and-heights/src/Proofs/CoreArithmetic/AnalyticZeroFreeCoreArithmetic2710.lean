module

public import Proofs.MatrixLinear.AnalyticZeroFreeMatrixInjSum
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart66
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 MatrixLinearNs370

variable {A : MatrixLinearNs110} {k : ℕ}

def coreArithmeticDef_2710 (E : MatrixLinearNs110.WittSubspaceNs624 A k) (R : Fin k → ℕ) (h : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) (R v)) :
    ConvexMeasureNs2026.Data2 A.M k where
  g := E.g
  det := E.det
  IsMatrixLePred24 := E.IsMatrixLePred24
  z := E.z
  R := R
  int := h

theorem core_arithmetic_eq_lem_16650 (E : MatrixLinearNs110.WittSubspaceNs624 A k) (R : Fin k → ℕ) (h : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) (R v))
    (h₀ : E.MatrixLinearNs2764 (0, 1)) : (coreArithmeticDef_2710 E R h).convex_measure_eq_lem_120 (0, 1) = E.convex_measure_eq_lem_120 (0, 1) := by
  have h₀' : (coreArithmeticDef_2710 E R h).MatrixLinearNs2764 (0, 1) := h₀
  rw [← ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ h₀', ← ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ h₀]
  have key := ConvexMeasureNs2026.sum_eq_lem_1406 E.toData2 (coreArithmeticDef_2710 E R h) (Function.Embedding.refl _) (fun _ => 0)
    (fun v => ⟨1, by simp [coreArithmeticDef_2710]⟩) (fun v => by simp [coreArithmeticDef_2710])
    (fun w hw => (hw ⟨w, rfl⟩).elim) ((0 : ℚ), (1 : ℚ)) 1 one_ne_zero
  simpa using key

theorem core_arithmetic_eq_lem_14562 (E : MatrixLinearNs110.WittSubspaceNs624 A k) (s : Fin k → ℕ) (n : ℕ)
    (h : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) (n * s v)) (e : ℕ) :
    (coreArithmeticDef_2710 E (fun v => n * s v) h).polynomialRingsDef_1168 e = polyDef_126 E s n e := by
  simp only [ConvexMeasureNs2026.Data2.polynomialRingsDef_1168, polyDef_126, artinGaloisDef_416, coreArithmeticDef_2710]
  push_cast
  rfl


theorem sum_eq_lem_1948 (E : MatrixLinearNs110.WittSubspaceNs624 A k) (h₀ : E.MatrixLinearNs2764 (0, 1)) (s : Fin k → ℕ) (n : ℕ)
    (h : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) (n * s v)) (j : ℕ) :
    (E.convex_measure_eq_lem_120 (0, 1)).step (((n * ∑ v, s v : ℕ) : ℝ) - j) =
      CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.matrixDef_770 ((0 : ℚ), (1 : ℚ)) (j + 1)) (polyDef_126 E s n (j + 1)) := by
  have h₀' : (coreArithmeticDef_2710 E (fun v => n * s v) h).MatrixLinearNs2764 (0, 1) := h₀
  have key := CoreArithmeticFieldNs48.convex_measure_eq_lem_3294 (coreArithmeticDef_2710 E (fun v => n * s v) h) h₀' j
  rw [core_arithmetic_eq_lem_16650 E _ h h₀, core_arithmetic_eq_lem_14562] at key
  have h_eq_hyp_1778 : ((coreArithmeticDef_2710 E (fun v => n * s v) h).PolynomialRingsNs1248 : ℝ) = ((n * ∑ v, s v : ℕ) : ℝ) := by
    simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, coreArithmeticDef_2710, Finset.mul_sum]
  rw [h_eq_hyp_1778] at key
  exact key

theorem sum_le_lem_842 (E : MatrixLinearNs110.WittSubspaceNs624 A k) (h₀ : E.MatrixLinearNs2764 (0, 1)) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : CoreArithmeticNs3414 E s W) {N : ℕ} (hN : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) (N * s v)) :
    ∀ (t : ℕ) {e : ℕ}, 2 * ∑ v, s v + 1 ≤ e →
      CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.matrixDef_770 ((0 : ℚ), (1 : ℚ)) e) (polyDef_126 E s ((N : ℤ) - t) e) =
        (E.convex_measure_eq_lem_120 (0, 1)).step ((((N : ℤ) - t) * (∑ v, s v : ℕ) - e + 1 : ℤ) : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro e he
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    convert (sum_eq_lem_1948 E h₀ s N hN j).symm using 3
    · simp
    · push_cast
      ring
  | succ t ih =>
    intro e he
    have core_arithmetic_eq_lem_15176 := sum_eq_lem_476 E h₀ hW ((N : ℤ) - (t + 1 : ℕ)) he
    have h1 : (N : ℤ) - (t + 1 : ℕ) + 1 = (N : ℤ) - t := by push_cast; ring
    rw [h1] at core_arithmetic_eq_lem_15176
    rw [← core_arithmetic_eq_lem_15176, ih (by omega)]
    congr 1
    push_cast
    ring

theorem sum_eq_lem_236 (E : MatrixLinearNs110.WittSubspaceNs624 A k) : A.ConvexMeasureReductionNs2 (E.convex_measure_eq_lem_120 (0, 1)) :=
  MatrixLinearNs110.witt_subspace_eq_lem_3204 E.toData2 E.fin ((0 : ℚ), (1 : ℚ))

theorem sum_prop_lem_40 (E : MatrixLinearNs110.WittSubspaceNs624 A k) (h₀ : E.MatrixLinearNs2764 (0, 1)) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) (m * s v)) : ConvexMeasureNs2026.ConvexMeasureNs836 (E.convex_measure_eq_lem_120 (0, 1)) (m * ∑ v, s v) := by
  have key := ConvexMeasureNs2026.Data2.convex_measure_eq_lem_882 (coreArithmeticDef_2710 E (fun v => m * s v) hm) (p := ((0 : ℚ), (1 : ℚ)))
    (by simp)
  have h₀' : (coreArithmeticDef_2710 E (fun v => m * s v) hm).MatrixLinearNs2764 (0, 1) := h₀
  rw [ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ h₀', core_arithmetic_eq_lem_16650 E _ hm h₀] at key
  have h_eq_hyp_1778 : (coreArithmeticDef_2710 E (fun v => m * s v) hm).PolynomialRingsNs1248 = m * ∑ v, s v := by
    simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, coreArithmeticDef_2710, Finset.mul_sum]
  rwa [h_eq_hyp_1778] at key

theorem sum_mem_lem_128 (d : ConvexMeasureNs62 A) {y : A.M.F} (hy : A.ConvexMeasureReductionNs2 y) {R : ℕ} (hR : ConvexMeasureNs2026.ConvexMeasureNs836 y R) :
    d.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.deg (y.step i) := by
  rw [← d.convex_measure_eq_zero_lem_158, d.sum_mem_lem_882 (MatrixLinearNs110.ConvexMeasureNs.triv A) hy hR]
  simp [d.convex_measure_eq_lem_5944]

end AnalyticZeroFree
