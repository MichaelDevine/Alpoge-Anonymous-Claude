module
public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGalois458
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticMem

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs954
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def absDef_548 {M : ℕ} (norm_le_lem matrix_linear_le_lem_1332 : ℕ) : Option (Fin M) → ℕ
  | none => norm_le_lem
  | some _ => matrix_linear_le_lem_1332

instance h_step_hyp_51352 {M norm_le_lem matrix_linear_le_lem_1332 : ℕ} [NeZero norm_le_lem] [NeZero matrix_linear_le_lem_1332] :
    ∀ i : Option (Fin M), NeZero (absDef_548 (M := M) norm_le_lem matrix_linear_le_lem_1332 i)
  | none => ‹_›
  | some _ => ‹_›

def absDef_90 {D : Type} {M norm_le_lem matrix_linear_le_lem_1332 : ℕ} (U : towerBound → convexMeasureDef_696 D norm_le_lem) (T : Fin M → towerBound → convexMeasureDef_696 D matrix_linear_le_lem_1332) :
    ∀ i : Option (Fin M), towerBound → convexMeasureDef_696 D (absDef_548 norm_le_lem matrix_linear_le_lem_1332 i)
  | none => U
  | some k => T k

def zmodDef_222 (D : Type) (M norm_le_lem matrix_linear_le_lem_1332 : ℕ) :
    (convexMeasureDef_696 D norm_le_lem × (Fin M → convexMeasureDef_696 D matrix_linear_le_lem_1332)) ≃ ∀ i : Option (Fin M), convexMeasureDef_696 D (absDef_548 norm_le_lem matrix_linear_le_lem_1332 i) where
  toFun p i := match i with
    | none => p.1
    | some k => p.2 k
  invFun c := (c none, fun k => c (some k))
  left_inv _ := rfl
  right_inv c := by funext i; rcases i with _ | _ <;> rfl

theorem artin_galois_eq_lem_3924 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050) {m m' : ℕ} {a b : ConvexMeasureNs884 L}
    (ha : E.ArtinGaloisNs1154 m a F.q) (hb : E.ArtinGaloisNs1154 m' b F.q₁) (X₀ : towerBound → convexMeasureDef_696 E.w.D F.q)
    (h_step_hyp_40824 : MatrixLinearNs1134 (fun ω => (X₀ ω, fun k => F.CombinatoricsGraphNs270 k ω))) (j : Fin F.M) :
    E.ℛ.matrix_linear_exists_lem_470 a F.q X₀ ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ (fun k => E.ℛ.matrix_linear_exists_lem_470 b F.q₁ (F.CombinatoricsGraphNs270 k)) =
      (E.ℛ.matrix_linear_exists_lem_470 a F.q X₀ ⊞₂ E.ℛ.matrix_linear_exists_lem_470 b F.q₁ (F.CombinatoricsGraphNs270 j)) ⊞₂
        core_arithmetic_prop_lem_1546 (Finset.univ.erase j) (fun k => E.ℛ.matrix_linear_exists_lem_470 b F.q₁ (F.CombinatoricsGraphNs270 k)) := by
  classical
  haveI := F.hq
  haveI := F.hq₁
  haveI : E.w.W.IsDense := E.w.toConvexMeasureReductionNs.artin_galois_eq_lem_1964
  let a' : Option (Fin F.M) → ConvexMeasureNs884 L := fun i => match i with
    | none => a
    | some _ => b
  let matrixDef_688 : ∀ i, towerBound → convexMeasureDef_696 E.w.D (absDef_548 F.q F.q₁ i) := absDef_90 X₀ F.CombinatoricsGraphNs270
  have matrix_eq_zero_lem_168 : MatrixLinearNs1134 fun ω i => matrixDef_688 i ω := by
    have h' := convex_measure_eq_lem_4042 h_step_hyp_40824 (zmodDef_222 E.w.D F.M F.q F.q₁)
    convert h' using 2 with ω
    funext i
    rcases i with _ | _ <;> rfl
  have hX' := convex_measure_iff_lem_316.1 matrix_eq_zero_lem_168
  have hx : ∀ i, ConvexMeasureConeNs14 (E.ℛ.matrix_linear_exists_lem_470 (a' i) (absDef_548 F.q F.q₁ i) (matrixDef_688 i)) ∧
      ConvexMeasureConeNs2 (matrixDef_688 i) (E.ℛ.matrix_linear_exists_lem_470 (a' i) (absDef_548 F.q F.q₁ i) (matrixDef_688 i)) := by
    intro i
    rcases i with _ | k
    · have hT : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a := ⟨ha.1, ha.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, ha.2.2.2.1⟩
      exact ⟨E.ℛ.coreArithmeticDef_824 X₀ hT ha.2.2.2.2 (hX'.1 none), E.ℛ.fix X₀ hT ha.2.2.2.2 (hX'.1 none)⟩
    · have hT : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m' b := ⟨hb.1, hb.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, hb.2.2.2.1⟩
      exact ⟨E.ℛ.coreArithmeticDef_824 (F.CombinatoricsGraphNs270 k) hT hb.2.2.2.2 (hX'.1 (some k)),
        E.ℛ.fix (F.CombinatoricsGraphNs270 k) hT hb.2.2.2.2 (hX'.1 (some k))⟩
  obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 hX'.2 hx
  have ha0 : E.ℛ.matrix_linear_exists_lem_470 a F.q X₀ ∈ 𝒦 := hmem none
  have polynomial_rings_eq_lem_496 : ∀ k, E.ℛ.matrix_linear_exists_lem_470 b F.q₁ (F.CombinatoricsGraphNs270 k) ∈ 𝒦 := fun k => hmem (some k)
  have hj : j ∉ Finset.univ.erase j := Finset.notMem_erase j _
  have hsplit : core_arithmetic_prop_lem_1546 Finset.univ (fun k => E.ℛ.matrix_linear_exists_lem_470 b F.q₁ (F.CombinatoricsGraphNs270 k)) =
      E.ℛ.matrix_linear_exists_lem_470 b F.q₁ (F.CombinatoricsGraphNs270 j) ⊞₂ core_arithmetic_prop_lem_1546 (Finset.univ.erase j) (fun k => E.ℛ.matrix_linear_exists_lem_470 b F.q₁ (F.CombinatoricsGraphNs270 k)) := by
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ j)]
    exact convex_measure_eq_lem_5106 h_step_hyp_13302 hj (fun i _ => polynomial_rings_eq_lem_496 i)
  rw [hsplit]
  exact (CoreArithmeticNs488.convex_measure_eq_lem_18 h_step_hyp_13302 ha0 (polynomial_rings_eq_lem_496 j) (AnalyticZeroFree.core_arithmetic_mem_lem_690 h_step_hyp_13302 _ (fun i _ => polynomial_rings_eq_lem_496 i))).symm

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs954

end
