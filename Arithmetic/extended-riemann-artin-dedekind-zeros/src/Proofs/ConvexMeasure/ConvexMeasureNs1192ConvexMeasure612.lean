module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.ConvexMeasure.ConvexMeasureNs1192MatrixPrimeAbs

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1192
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime]

namespace ConvexMeasureNs270

variable {m : ℕ} {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ}

theorem convex_measure_prop_lem_612 {ι : Type} {x x' y y' : ℕ → ι → Ω.F} (h : CoreArithmeticNs1194 p x y) (hx : ∀ D i, x D i = x' D i)
    (hy : ∀ D i, y D i = y' D i) : CoreArithmeticNs1194 p x' y' :=
  ((CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => (hx D i).symm).trans h).trans (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 hy)

theorem convex_measure_eq_lem_4700 {N : ConvexMeasureCellNs8 Ω} {y : Ω.F} (h : ConvexMeasureCellNs4 N p fun _ (_ : Unit) => y) (ι : Type) :
    ConvexMeasureCellNs4 N p fun _ (_ : ι) => y := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun D hD _ => hD ()⟩

theorem convex_measure_prop_lem_212 (X : MatrixLinearNs850 m Ω κ) (k k' : ℕ →₀ ℤ) (D : ℕ) (s t : (AlgClosureLoc6 p)ˣ) :
    Commute ((X.core_arithmetic_le_lem_114 k).tor p D s) ((X.core_arithmetic_le_lem_114 k').tor p D t) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, ConvexMeasureCellNs8.convex_measure_eq_lem_6262, ConvexMeasureCellNs8.convex_measure_eq_lem_6262]
  exact ((X.matrix_linear_eq_lem_7750 k' k _) _).symm.eq

theorem convex_measure_eq_lem_346 (X : MatrixLinearNs850 m Ω κ) {ι : Type} {y : Ω.F} (h : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 0) p fun _ (_ : ι) => y)
    (t : ι → (AlgClosureLoc6 p)ˣ) : CoreArithmeticNs1194 p (fun D i => convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 0).tor p D (t i)) • y) fun _ _ => y := by
  have ha := MatrixLinearNs850.matrix_linear_eq_lem_13180 h h t
  have hn := convex_measure_eq_lem_4476 X h t
  simp only [add_zero, neg_zero] at ha hn
  have hs := hn.smul fun D i => convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 0).tor p D (t i))
  refine ha.trans (convex_measure_prop_lem_612 hs.symm ?_ ?_)
  · intro D i
    rw [map_mul, mul_smul]
  · intro D i
    simp

theorem convex_measure_eq_lem_1008 (X : MatrixLinearNs850 m Ω κ) {ι : Type} {y : Ω.F} (hy : ∀ k, ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k) p fun _ (_ : ι) => y)
    (t : ι → (AlgClosureLoc6 p)ˣ) (k : ℕ →₀ ℤ) (n : ℕ) :
    CoreArithmeticNs1194 p (fun D i => convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (n • k)).tor p D (t i)) • y)
      fun D i => convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 k).tor p D (t i) ^ n) • y := by
  induction n with
  | zero => simpa using convex_measure_eq_lem_346 X (hy 0) t
  | succ n ih =>
    rw [show (n + 1) • k = k + n • k by rw [add_nsmul, one_nsmul, add_comm]]
    have ha := MatrixLinearNs850.matrix_linear_eq_lem_13180 (hy k) (hy (n • k)) t
    have hs := ih.smul fun D i => convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 k).tor p D (t i))
    refine ha.trans (convex_measure_prop_lem_612 hs ?_ ?_)
    · intro D i
      rw [map_mul, mul_smul]
    · intro D i
      rw [pow_succ', map_mul, mul_smul]

theorem sum_mem_lem_856 (X : MatrixLinearNs850 m Ω κ) {ι : Type} {y : Ω.F} (hy : ∀ k, ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k) p fun _ (_ : ι) => y)
    (t : ι → (AlgClosureLoc6 p)ˣ) (j : ℕ) :
    CoreArithmeticNs1194 p (fun D i => convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) • y)
      fun D i => convexMeasureDef_274 (matrixPrimeAbsDef (fun l => X.matrixLinearDef_216 l) p D (t i) j) • y := by
  induction j with
  | zero => simpa [matrixPrimeAbsDef] using convex_measure_eq_lem_346 X (hy 0) t
  | succ j ih =>
    have hW : ∑ l ∈ Finset.range (j + 1), Finsupp.single l (l : ℤ) =
        j • Finsupp.single j (1 : ℤ) + ∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ) := by
      rw [Finset.sum_range_succ, add_comm, Finsupp.smul_single, nsmul_eq_mul, mul_one]
    have hnl : X.matrixLinearDef_216 j = X.core_arithmetic_le_lem_114 (Finsupp.single j 1) := rfl
    rw [hW]
    simp only [matrixPrimeAbsDef, hnl]
    have ha := MatrixLinearNs850.matrix_linear_eq_lem_13180 (hy (j • Finsupp.single j (1 : ℤ)))
      (hy (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))) t
    have hn := (convex_measure_eq_lem_1008 X hy t (Finsupp.single j 1) j).smul fun D i =>
      convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i))
    have hi := ih.smul fun D i => convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (Finsupp.single j 1)).tor p D (t i) ^ j)
    have e1 : CoreArithmeticNs1194 p (fun D i => convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (j • Finsupp.single j (1 : ℤ))).tor p D (t i) *
          (X.core_arithmetic_le_lem_114 (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) • y)
        fun D i => convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) •
          convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (Finsupp.single j 1)).tor p D (t i) ^ j) • y := by
      refine convex_measure_prop_lem_612 hn (fun D i => ?_) fun D i => rfl
      rw [← mul_smul, ← map_mul, (convex_measure_prop_lem_212 X _ _ D (t i) (t i)).eq]
    have e2 : CoreArithmeticNs1194 p (fun D i => convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) •
          convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (Finsupp.single j 1)).tor p D (t i) ^ j) • y)
        fun D i => convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (Finsupp.single j 1)).tor p D (t i) ^ j *
          matrixPrimeAbsDef (fun l => X.matrixLinearDef_216 l) p D (t i) j) • y := by
      refine convex_measure_prop_lem_612 hi (fun D i => ?_) fun D i => ?_
      · rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, ((convex_measure_prop_lem_212 X _ _ D (t i) (t i)).pow_right j).eq]
      · rw [map_mul, mul_smul]
    exact ha.trans (e1.trans e2)

end ConvexMeasureNs270

open ConvexMeasureNs270 in
theorem sum_eq_lem_2496 {m : ℕ} {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ) (r : ℕ) {y : Ω.F}
    (hy : ∀ k, ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k) p fun _ (_ : Unit) => y) (t : ℕ → (AlgClosureLoc6 p)ˣ) :
    CoreArithmeticNs1194 p (fun D (_ : Unit) =>
            convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (-∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ))).tor p D (t D))⁻¹ • y)
      (fun D _ => convexMeasureDef_274 (matrixPrimeAbsDef (fun l => X.matrixLinearDef_216 l) p D (t D) (r + 1)) • y) := by
  have hs : ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ) =
      ∑ l ∈ Finset.range (r + 1), Finsupp.single l (l : ℤ) :=
    Fin.sum_univ_eq_sum_range (fun l => Finsupp.single l (l : ℤ)) (r + 1)
  have hy' : ∀ k, ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k) p fun _ (_ : ℕ) => y := fun k => convex_measure_eq_lem_4700 (hy k) ℕ
  rw [hs]
  have h1 := convex_measure_eq_lem_4476 X (hy' (∑ l ∈ Finset.range (r + 1), Finsupp.single l (l : ℤ))) t
  have h2 := sum_mem_lem_856 X hy' t (r + 1)
  exact (h1.trans h2).comp fun D (_ : Unit) => D

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1192
