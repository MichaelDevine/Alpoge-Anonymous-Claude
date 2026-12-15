module

public import Proofs.ArtinGalois.ArtinGaloisNs2948ArtinGalois568
public import Proofs.CoreArithmetic.CoreArithmeticNs368CoreArithmeticEq
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq
public import Proofs.ArtinGalois.FieldArtinGaloisEqPart18

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948.ArtinGaloisNs1802
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : SchemesCurvesNs564 L}

theorem artin_galois_iff_lem_402 (F : E.ArtinGaloisNs662) (k : ℕ) (ω ω' : towerBound) :
    E.tensor_liouville_le_lem_2 k F.X.IsAbsLePred26 ω = E.tensor_liouville_le_lem_2 k F.X.IsAbsLePred26 ω' ↔ F.X.tensor_liouville_le_lem_2 k ω = F.X.tensor_liouville_le_lem_2 k ω' := by
  have hP : F.S.P = E.P := F.matrix_linear_eq_lem_6592
  simp only [SchemesCurvesNs564.tensor_liouville_le_lem_2, Local2.CoreArithmeticNs3248.CoreArithmeticNs2822.tensor_liouville_le_lem_2, Local2.CoreArithmeticNs3248.zmodDef_106, funext_iff, zmodDef_370,
    Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, artin_galois_eq_lem_6138, Int.cast_natCast]
  refine forall_congr' fun c => ?_
  rw [ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_natCast_iff', hP]

theorem artin_galois_eq_lem_1778 (F : E.ArtinGaloisNs662) (k : ℕ) : IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 k F.X.IsAbsLePred26) = IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.tensor_liouville_le_lem_2 k) :=
  convex_measure_eq_lem_5488 (fun ω ω' h => (artin_galois_iff_lem_402 F k ω ω').2 h) (fun ω ω' h => (artin_galois_iff_lem_402 F k ω ω').1 h)

theorem artin_galois_eq_lem_990 (F : E.ArtinGaloisNs662) (j : ℕ) :
    IsMvpolyPolyIdealEqZeroPred12 E.w.W (fun ω => (F.X.tensor_liouville_le_lem_2 (j + 1) ω, F.X.V ω, F.X.A ω)) =
      IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 (j + 1) F.X.IsAbsLePred26) ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.A) := by
  have hu := F.X.deriv_norm_eventually_lem
  obtain ⟨-, h_step_hyp_7532, hI⟩ := (convex_measure_iff_lem_102 (E := F.X.IsAbsLePred26) (E' := fun ω => (F.X.V ω, F.X.A ω, F.X.U ω))).1 hu
  obtain ⟨-, -, hI'⟩ := (convex_measure_iff_lem_102 (E := F.X.V) (E' := fun ω => (F.X.A ω, F.X.U ω))).1 h_step_hyp_7532
  have h1 : PlacedTensorLiouville.MatrixLinearNs370.Indep (F.X.tensor_liouville_le_lem_2 (j + 1)) (fun ω => (F.X.V ω, F.X.A ω)) := by
    refine hI.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [Local2.CoreArithmeticNs3248.CoreArithmeticNs2822.tensor_liouville_le_lem_2, h]
    · simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2.1]
  have h2 : PlacedTensorLiouville.MatrixLinearNs370.Indep F.X.V F.X.A := hI'.mono (fun ω ω' h => h) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.1)
  rw [artin_galois_eq_lem_1778 F (j + 1), ← (convex_measure_eq_zero_lem_1022 h2).1, ← (convex_measure_eq_zero_lem_1022 h1).1]

theorem artin_galois_mem_lem_922 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, towerBound → Γ i} (hX : MatrixLinearNs1134 (fun o i => X i o)) :
    ∃ 𝒦 : Set E.w.W.M.F, CoreArithmeticNs488 𝒦 ∧ ∀ i, IsMvpolyPolyIdealEqZeroPred12 E.w.W (X i) ∈ 𝒦 := by
  have : E.w.W.IsDense := Ext.artin_galois_eq_lem_1964 _
  obtain ⟨hU, hI⟩ := convex_measure_iff_lem_316.1 hX
  obtain ⟨𝒦, h, hx, -⟩ := convex_measure_mem_lem_294 (W := E.w.W) hI (x := fun i => IsMvpolyPolyIdealEqZeroPred12 E.w.W (X i))
    fun i => ⟨convex_measure_eq_lem_3042 (hU i).1, convex_measure_eq_lem_6708 (hU i).1⟩
  exact ⟨𝒦, h, hx⟩

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948.ArtinGaloisNs1802

end
