module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois678
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbsEqZero
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1544
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {sumDef_204 : κ → ℕ} [∀ α, NeZero (sumDef_204 α)] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364]

variable (D : ArtinGaloisNs2172 w c c₁ k κ sumDef_204 matrix_linear_exists_lem_1364) {X : κ × Fin D.N → towerBound → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364}

theorem artin_galois_ne_zero_lem_408 (α : κ) : D.M α ≠ 0 ∧ D.v' α ≠ 0 := by
  have h1 : sumDef_204 α ≠ 0 := NeZero.ne _
  have h2 : matrix_linear_exists_lem_1364 ≠ 0 := NeZero.ne _
  rw [D.prop_fld_952 α] at h1
  rw [D.prop_fld_516 α] at h2
  simp only [ArtinGaloisNs2172.M, ArtinGaloisNs2172.N₀, ne_eq, mul_eq_zero, not_or] at h1 h2 ⊢
  tauto

theorem artin_galois_ne_zero_lem_216 : D.v₁ ≠ 0 := by
  intro h
  have h1 := D.prop_fld_1288
  rw [h, Nat.cast_zero] at h1
  have : 0 < D.sc.T ^ c := pow_pos (by linarith [D.sc.artin_galois_le_lem_1846]) c
  linarith

open Classical in
theorem log_card_le_of_sum_lem_2 (hX : MatrixLinearNs1134 fun o i => X i o) :
    ∑ p ∈ D.Ps ∪ D.P₂, w.galoisLogCardDef p * ∑ i : κ × Fin D.N, D.artinGaloisDef_678 i.1 p * Real.log (Nat.card (D.CoreArithmeticNs706 i.1)) ≤
      zmodDef_96 (D.ν X) (IsMvpolyPolyIdealEqZeroPred12 w.W fun o i => zmodDef_248 (sumDef_204 i.1) (D.v' i.1) (X i o)) +
        zmodDef_96 (D.ν X) (IsMvpolyPolyIdealEqZeroPred12 w.W fun o i => zmodDef_24 w.m0 (D.M i.1) D.v₁ (sumDef_204 i.1) (X i o)) := by
  haveI : NeZero w.m0 := ⟨w.val_fld_6436.val_fld_5288.ne'⟩
  haveI : NeZero D.v₁ := ⟨artin_galois_ne_zero_lem_216 D⟩
  haveI : ∀ α, NeZero (D.M α) := fun α => ⟨(artin_galois_ne_zero_lem_408 D α).1⟩
  haveI : ∀ α, NeZero (D.v' α) := fun α => ⟨(artin_galois_ne_zero_lem_408 D α).2⟩
  haveI : ∀ α, NeZero (D.v₁ * D.v' α) := fun α => ⟨mul_ne_zero (artin_galois_ne_zero_lem_216 D) (artin_galois_ne_zero_lem_408 D α).2⟩
  have h_mem_hyp_18 : ∀ α, sumDef_204 α = w.m0 * D.M α * D.v₁ := fun α => by
    rw [D.prop_fld_952 α]; simp only [ArtinGaloisNs2172.M, ArtinGaloisNs2172.N₀]; ring
  have h_step_hyp_45578 : ∀ α, matrix_linear_exists_lem_1364 = sumDef_204 α * D.v' α := D.prop_fld_516
  have h_le_hyp_10292 := convex_measure_iff_lem_316.mp hX
  have det_exists_lem_30 : ∀ α (x y : convexMeasureDef_696 w.D matrix_linear_exists_lem_1364),
      zmodDef_220 w.m0 (D.M α) (D.v₁ * D.v' α) x = zmodDef_220 w.m0 (D.M α) (D.v₁ * D.v' α) y →
      zmodDef_24 w.m0 (D.M α) D.v₁ (sumDef_204 α) x = zmodDef_24 w.m0 (D.M α) D.v₁ (sumDef_204 α) y ∧
        zmodDef_248 (sumDef_204 α) (D.v' α) x = zmodDef_248 (sumDef_204 α) (D.v' α) y := by
    intro α x y hxy
    have h := core_arithmetic_eq_lem_9128 (D := w.D) (h_mem_hyp_18 α) (h_step_hyp_45578 α)
    have h' : Setoid.ker (fun x : convexMeasureDef_696 w.D matrix_linear_exists_lem_1364 =>
        (zmodDef_24 w.m0 (D.M α) D.v₁ (sumDef_204 α) x, zmodDef_248 (sumDef_204 α) (D.v' α) x)) x y := by
      rw [← h]; exact Setoid.ker_def.mpr hxy
    exact Prod.ext_iff.mp (Setoid.ker_def.mp h')
  have htop : ∀ i : κ × Fin D.N, MatrixLinearNs1134 fun o => zmodDef_248 (sumDef_204 i.1) (D.v' i.1) (X i o) := fun i =>
    convex_measure_eq_lem_7358 (core_arithmetic_eq_lem_20604 (h_mem_hyp_18 i.1) (h_step_hyp_45578 i.1) (h_le_hyp_10292.1 i))
  have h_eq_hyp_4572 : ∀ i : κ × Fin D.N, MatrixLinearNs1134 fun o => zmodDef_24 w.m0 (D.M i.1) D.v₁ (sumDef_204 i.1) (X i o) := fun i =>
    convex_measure_eq_lem_7358 (core_arithmetic_eq_lem_17726 (h_mem_hyp_18 i.1) (h_step_hyp_45578 i.1) (h_le_hyp_10292.1 i))
  have hcard : ∀ α, Real.log (Nat.card (D.CoreArithmeticNs706 α)) =
      Real.log (Fintype.card (w.D → ZMod (D.v' α))) +
        Real.log (Fintype.card ((w.D → ZMod D.v₁) × convexMeasureDef_696 w.D w.m0)) := by
    intro α
    have e : Nat.card (D.CoreArithmeticNs706 α) = Fintype.card (w.D → ZMod (D.v' α)) *
        Fintype.card ((w.D → ZMod D.v₁) × convexMeasureDef_696 w.D w.m0) := by
      rw [Nat.card_eq_fintype_card]
      simp only [ArtinGaloisNs2172.CoreArithmeticNs706, convexMeasureDef_696, Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
      ring
    rw [e, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have wittSubspaceDef_534 : ∀ {Γ : κ × Fin D.N → Type} (Z : ∀ i, towerBound → Γ i), CombinatoricsGraphNs454 Z → (∀ i, Loc (Z i)) →
      (∀ i, IsConvexMeasureEqPred184 (D.artinGaloisDef_352 X i) (Z i)) → ∀ (t : κ × Fin D.N → ℝ) (p : CoreArithmeticNs226 L),
      ∑ i, t i * Real.log (Nat.card (D.CoreArithmeticNs706 i.1)) ≤
        (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W fun o i => zmodDef_248 (sumDef_204 i.1) (D.v' i.1) (X i o))
            ((w.norm_iff_lem p).nu_2 (coreArithmeticDef_1216 w.W Z fun i => (t i).toNNReal)) +
          (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W fun o i => zmodDef_24 w.m0 (D.M i.1) D.v₁ (sumDef_204 i.1) (X i o))
            ((w.norm_iff_lem p).nu_2 (coreArithmeticDef_1216 w.W Z fun i => (t i).toNNReal)) := by
    intro Γ Z IsConvexMeasureExistsPred82 hL hR t p
    have hT := MatrixLinearNs1402.log_card_sum_le_lem_58 w.toConvexMeasureReductionNs Z (fun i => (t i).toNNReal) IsConvexMeasureExistsPred82 hL
      (A := fun i o => zmodDef_248 (sumDef_204 i.1) (D.v' i.1) (X i o)) htop
      (fun i o o' h => (det_exists_lem_30 i.1 _ _ (hR i o o' h)).2) p
    have hC := MatrixLinearNs1402.log_card_sum_le_lem_58 w.toConvexMeasureReductionNs Z (fun i => (t i).toNNReal) IsConvexMeasureExistsPred82 hL
      (A := fun i o => zmodDef_24 w.m0 (D.M i.1) D.v₁ (sumDef_204 i.1) (X i o)) h_eq_hyp_4572
      (fun i o o' h => (det_exists_lem_30 i.1 _ _ (hR i o o' h)).1) p
    refine le_trans ?_ (add_le_add hT hC)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hcard i.1, ← mul_add]
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _)
      (add_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))
        (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)))
  have h_step_hyp_18170 : ∀ p ∈ D.Ps ∪ D.P₂, ∑ i : κ × Fin D.N, D.artinGaloisDef_678 i.1 p * Real.log (Nat.card (D.CoreArithmeticNs706 i.1)) ≤
      (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W fun o i => zmodDef_248 (sumDef_204 i.1) (D.v' i.1) (X i o)) ((w.norm_iff_lem p).nu_2 (D.artinGaloisDef_1078 X p)) +
        (w.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 w.W fun o i => zmodDef_24 w.m0 (D.M i.1) D.v₁ (sumDef_204 i.1) (X i o))
          ((w.norm_iff_lem p).nu_2 (D.artinGaloisDef_1078 X p)) := by
    intro p hp
    by_cases hPs : p ∈ D.Ps
    · have IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 (D.artinGaloisDef_1000 X p) := AnalyticZeroFree.CombinatoricsGraphNs454.combinatorics_graph_prop_lem_496 h_le_hyp_10292.2 fun i o o' h => by
        simp only [ArtinGaloisNs2172.artinGaloisDef_1000, ArtinGaloisNs2172.artinGaloisDef_122, ArtinGaloisNs2172.artinGaloisDef_352, CombinatoricsGraphNs232.artinGaloisDef_1058, h]
      have hR : ∀ i, IsConvexMeasureEqPred184 (D.artinGaloisDef_352 X i) (D.artinGaloisDef_1000 X p i) := fun i o o' h => congrArg Prod.snd h
      have ht : D.artinGaloisDef_1078 X p = coreArithmeticDef_1216 w.W (D.artinGaloisDef_1000 X p) fun i => (D.artinGaloisDef_678 i.1 p).toNNReal := by
        simp only [ArtinGaloisNs2172.artinGaloisDef_1078, ArtinGaloisNs2172.artinGaloisDef_678, hPs, if_true]
      rw [ht]
      exact wittSubspaceDef_534 _ IsConvexMeasureExistsPred82 IsConvexMeasureExistsPred82.1 hR _ p
    · have hP₂ : p ∈ D.P₂ := by
        rcases Finset.mem_union.mp hp with h | h
        · exact absurd h hPs
        · exact h
      have IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 (D.artinGaloisDef_860 X) := AnalyticZeroFree.CombinatoricsGraphNs454.combinatorics_graph_prop_lem_496 h_le_hyp_10292.2 fun i o o' h => by
        simp only [ArtinGaloisNs2172.artinGaloisDef_860, ArtinGaloisNs2172.artinGaloisDef_122, ArtinGaloisNs2172.artinGaloisDef_352, CombinatoricsGraphNs232.artinGaloisDef_1058, h]
      have hR : ∀ i, IsConvexMeasureEqPred184 (D.artinGaloisDef_352 X i) (D.artinGaloisDef_860 X i) := fun i o o' h => congrArg Prod.snd h
      have ht : D.artinGaloisDef_1078 X p = coreArithmeticDef_1216 w.W (D.artinGaloisDef_860 X) fun i => (D.artinGaloisDef_678 i.1 p).toNNReal := by
        have e : (fun i : κ × Fin D.N => (D.artinGaloisDef_678 i.1 p).toNNReal) =
            D.a₂.toNNReal • (1 : κ × Fin D.N → ℝ≥0) := by
          funext i
          simp [ArtinGaloisNs2172.artinGaloisDef_678, hPs, hP₂]
        rw [e, AnalyticZeroFree.convex_measure_eq_lem_4372, AnalyticZeroFree.zmod_exists_lem_20 w.W IsConvexMeasureExistsPred82 IsConvexMeasureExistsPred82.1]
        simp only [ArtinGaloisNs2172.artinGaloisDef_1078, hPs, if_false, ArtinGaloisNs2172.IsCoeffExistsPred14]
      rw [ht]
      exact wittSubspaceDef_534 _ IsConvexMeasureExistsPred82 IsConvexMeasureExistsPred82.1 hR _ p
  have hwt : ∀ p : CoreArithmeticNs226 L, 0 ≤ w.galoisLogCardDef p := fun p => by
    unfold Ext.galoisLogCardDef
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
  have hb : ∀ y, zmodDef_96 (D.ν X) y =
      ∑ p ∈ D.Ps ∪ D.P₂, w.galoisLogCardDef p * (w.norm_iff_lem p).b y ((w.norm_iff_lem p).nu_2 (D.artinGaloisDef_1078 X p)) := by
    intro y
    unfold zmodDef_96
    rw [ArtinGaloisNs2172.ν, artin_galois_mem_lem_232]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [artin_galois_eq_lem_8168 _ hp]
  rw [hb, hb, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h_step_hyp_18170 p hp) (hwt p)

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1544
