module

public import Proofs.ConvexMeasure.CoreArithmeticNs872MatrixLinearNs1402
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBoxCompactAbsLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs1842

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

namespace PolynomialRingsNs1460

theorem zmod_eq_lem_606 {a b : ℕ} (h : a = b) (x : ZMod b) :
    ((Equiv.cast (congrArg ZMod h)).symm x).val = x.val := by
  subst h; rfl

end PolynomialRingsNs1460

theorem core_arithmetic_prop_of_zmod_lem_12 {sc : CoreArithmeticNs3364} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {P : σ → AbelianHeightsNs136}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (convexMeasureDef_770 h η P α))
    (ζ' : ∀ α, α ∈ (Finset.univ : Finset σ) → ZmodLogZmodStruct w sc (q' α) (convexMeasureDef_770 h η P α))
    (hζ : ∀ α (hα : α ∈ (Finset.univ : Finset σ)), ConvexMeasureNs1482.AbsZmodStruct2 (ζ' α hα))
    (Y : ConvexMeasureNs1988 w (∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N Finset.univ q q' k))) {R D o d ε' : ℝ}
    (hY : ∀ Z : towerBound → ∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N Finset.univ q q' k), MatrixLinearNs1134 Z →
      dist (Y.Y Z)
          (((ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)} => (ζ' k.1.1 k.2).toConvexMeasureNs1988)
            (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} => (J k.1.1).toConvexMeasureNs1988)).tensorLiouvilleDef_10
            (IsInjZmodZmodEqPred N Finset.univ q q') (convex_measure_eq_of_zmod_lem_314 N Finset.univ q q')).Y Z) ≤ d ∧
        w.ConvexMeasureNs14 (Y.Y Z) R D o)
    (hd : d ≤ ε' * Real.sqrt (Fintype.card (σ × Fin N))) :
    Nonempty (AbelianHeightsNs16 w sc h η (fun p : σ × Fin N => P p.1) (fun p : σ × Fin N => q' p.1) D R o ε') := by
  have hbq : ∀ k : σ × Fin N, IsCompactAbsLePred N Finset.univ q q' k = q' k.1 := fun k => if_pos (Finset.mem_univ _)
  let e : (∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N Finset.univ q q' k)) ≃ (∀ k : σ × Fin N, ZMod (q' k.1)) :=
    Equiv.piCongrRight fun k => Equiv.cast (congrArg ZMod (hbq k))
  have hu : ∀ X : towerBound → (∀ k : σ × Fin N, ZMod (q' k.1)), MatrixLinearNs1134 X → MatrixLinearNs1134 fun o => e.symm (X o) :=
    fun X hX => CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX e.symm
  refine ⟨⟨fun p => ζ' p.1 (Finset.mem_univ p.1), fun p => hζ p.1 (Finset.mem_univ p.1), Y.tensorLiouvilleDef_10 e.symm hu,
    fun X hX => (hY _ (hu X hX)).2, fun X hX => ?_⟩⟩
  set MvpolyPolyStruct30 : towerBound → ∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N Finset.univ q q' k) := fun o => e.symm (X o) with h_le_hyp_776
  have h1 := (hY MvpolyPolyStruct30 (hu X hX)).1
  set Z₂ := fun o => (IsInjZmodZmodEqPred N Finset.univ q q' (MvpolyPolyStruct30 o)).1 with h_step_hyp_23534
  set Z₃ := fun o => (IsInjZmodZmodEqPred N Finset.univ q q' (MvpolyPolyStruct30 o)).2 with h_ne_hyp_424
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z₂ Z₃) := convex_measure_eq_of_zmod_lem_314 N Finset.univ q q' MvpolyPolyStruct30 (hu X hX)
  obtain ⟨h_step_hyp_59756, -, -⟩ := convex_measure_iff_lem_102.1 IsConvexMeasureExistsPred82
  have h_eq_hyp_7540 : ∀ o (k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)}), Z₂ o k = X o k.1 := by
    intro o k
    show (((e.symm (X o)) k.1).val : ZMod (q' k.1.1)) = X o k.1
    rw [show ((e.symm (X o)) k.1).val = (X o k.1).val from
      PolynomialRingsNs1460.zmod_eq_lem_606 (hbq k.1) (X o k.1), ZMod.natCast_zmod_val]
  have hempty : IsEmpty {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} :=
    ⟨fun k => k.2 (Finset.mem_univ _)⟩
  have h0 : (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} => (J k.1.1).toConvexMeasureNs1988).Y Z₃ = 0 := by
    change core_arithmetic_prop_lem_1546 Finset.univ _ = 0
    exact PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_zero_lem_840 fun i _ => (IsEmpty.false i).elim
  obtain ⟨h_step_hyp_46074, hindep⟩ := convex_measure_iff_lem_316.1 h_step_hyp_59756
  obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 hindep (x := fun k => (ζ' k.1.1 k.2).toConvexMeasureNs1988.Y fun o => Z₂ o k)
    fun k => ⟨convex_measure_mem_lem_406 w.A.prod ((ζ' k.1.1 k.2).toConvexMeasureNs1988.mean _ (h_step_hyp_46074 k)), (ζ' k.1.1 k.2).toConvexMeasureNs1988.fix _ (h_step_hyp_46074 k)⟩
  have hpi : (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)} => (ζ' k.1.1 k.2).toConvexMeasureNs1988).Y Z₂ =
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun p : σ × Fin N => (ζ' p.1 (Finset.mem_univ p.1)).toConvexMeasureNs1988).Y X := by
    change core_arithmetic_prop_lem_1546 Finset.univ _ = core_arithmetic_prop_lem_1546 Finset.univ _
    rw [← Finset.map_univ_equiv (Equiv.subtypeUnivEquiv (fun k : σ × Fin N => Finset.mem_univ k.1)).symm,
      CombinatoricsGraphVarNs.core_arithmetic_eq_lem_5520 h_step_hyp_13302 _ fun k _ => hmem _]
    refine convex_measure_eq_lem_5068 fun k _ => ?_
    simp only [h_eq_hyp_7540]
    rfl
  have h_eq_hyp_322 : ((ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)} => (ζ' k.1.1 k.2).toConvexMeasureNs1988)
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} => (J k.1.1).toConvexMeasureNs1988)).tensorLiouvilleDef_10
      (IsInjZmodZmodEqPred N Finset.univ q q') (convex_measure_eq_of_zmod_lem_314 N Finset.univ q q')).Y MvpolyPolyStruct30 =
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun p : σ × Fin N => (ζ' p.1 (Finset.mem_univ p.1)).toConvexMeasureNs1988).Y X := by
    change (ConvexMeasureNs1988.coreArithmeticDef_34 _).Y Z₂ ⊞₂ (ConvexMeasureNs1988.coreArithmeticDef_34 _).Y Z₃ = _
    rw [h0, convex_measure_eq_lem_2852, hpi]
  rw [h_eq_hyp_322] at h1
  exact le_trans h1 hd

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs1842
