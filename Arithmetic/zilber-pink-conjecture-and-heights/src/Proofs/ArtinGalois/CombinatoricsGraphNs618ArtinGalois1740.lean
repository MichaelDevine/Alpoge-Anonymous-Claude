module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart41
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Smul
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogSum12
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticAbs
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart52
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart26
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Abs78
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic1104
public import Proofs.ConvexMeasure.MatrixLinearNs370ResConvexMeasureLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3154
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem artin_galois_prop_lem_1740 {Δ : Type} {Z : towerBound → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (h0 : MatrixLinearNs370.ConvexMeasureConeNs2 Z (0 : w.W.M.F)) (hu : ∀ i ∈ s, MatrixLinearNs370.ConvexMeasureConeNs2 Z (u i)) :
    MatrixLinearNs370.ConvexMeasureConeNs2 Z (core_arithmetic_prop_lem_1546 s u) := by
  unfold core_arithmetic_prop_lem_1546
  have key : ∀ l : List σ, (∀ i ∈ l, MatrixLinearNs370.ConvexMeasureConeNs2 Z (u i)) →
      MatrixLinearNs370.ConvexMeasureConeNs2 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact ConvexMeasureNs506.convex_measure_eq_lem_178 (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem artin_galois_prop_lem_2780 {σ : Type} (s : Finset σ) {u : σ → w.W.M.F} (h0 : ConvexMeasureConeNs14 (0 : w.W.M.F))
    (hu : ∀ i ∈ s, ConvexMeasureConeNs14 (u i)) : ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 s u) := by
  unfold core_arithmetic_prop_lem_1546
  have key : ∀ l : List σ, (∀ i ∈ l, ConvexMeasureConeNs14 (u i)) → ConvexMeasureConeNs14 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (Ext.convex_measure_prop_lem_88 w.toExt).2.1 _ _ (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

end AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3154

namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1968
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem artin_galois_eq_lem_3970 (p : CoreArithmeticNs226 L) {Γ₁ : Type} {W₁ : towerBound → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ]
    [DecidableEq κ] {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, towerBound → Θ α} (hV : MatrixLinearNs1134 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : ConvexMeasureConeNs14 Λ) (h_step_hyp_61160 : MatrixLinearNs370.ConvexMeasureConeNs2 W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, towerBound → Γ α} (hE : ∀ α, IsConvexMeasureEqPred184 (E α) W₁) (h_lt_hyp_2190 : CombinatoricsGraphNs454 E) (s : κ → ℝ≥0) :
    (w.norm_iff_lem p).b Λ ((w.norm_iff_lem p).nu_2 (AnalyticZeroFree.coreArithmeticDef_1216 w.W (fun α => mvpoly_poly_eq_lem_28 (E α) (V α)) s)) ≤
      (w.norm_iff_lem p).b Λ ((w.norm_iff_lem p).nu_2 (AnalyticZeroFree.coreArithmeticDef_1216 w.W E s)) := by
  classical
  have hK : ∃ c : L, c ≠ 0 ∧ c ≠ 1 := ⟨2, two_ne_zero, by norm_num⟩
  set Z' := CoreArithmeticNs3154.absDef_78 E V with hZ'
  have h_step_hyp_14122 : CombinatoricsGraphNs454 Z' := CoreArithmeticNs3154.core_arithmetic_prop_lem_3654 hV hVW hE h_lt_hyp_2190
  have h_mem_hyp_2318 : ∀ j, Loc (Z' j) := h_step_hyp_14122.1
  set coeffSumDef_6 : Finset κ → κ ⊕ κ → ℝ≥0 := fun S => Sum.elim s fun α => if α ∈ S then s α else 0 with htS
  have h_step_hyp_18170 : AnalyticZeroFree.coreArithmeticDef_1216 w.W (fun α => mvpoly_poly_eq_lem_28 (E α) (V α)) s = AnalyticZeroFree.coreArithmeticDef_1216 w.W Z' (coeffSumDef_6 Finset.univ) := by
    have hα : ∀ α, s α • IsMvpolyPolyIdealEqZeroPred12 w.W (mvpoly_poly_eq_lem_28 (E α) (V α)) =
        AnalyticZeroFree.coreArithmeticDef_1216 w.W Z' (s α • (Pi.single (Sum.inl α) 1 + Pi.single (Sum.inr α) 1)) := by
      intro α
      rw [AnalyticZeroFree.convex_measure_eq_lem_4372]
      have h := AnalyticZeroFree.core_arithmetic_eq_lem_22204 w.W h_step_hyp_14122 h_mem_hyp_2318 (i := Sum.inl α) (j := Sum.inr α) Sum.inl_ne_inr
      rw [← h]
      rfl
    unfold AnalyticZeroFree.coreArithmeticDef_1216
    rw [show (fun α => s α • IsMvpolyPolyIdealEqZeroPred12 w.W (mvpoly_poly_eq_lem_28 (E α) (V α))) = fun α =>
        AnalyticZeroFree.coreArithmeticDef_1216 w.W Z' (s α • (Pi.single (Sum.inl α) 1 + Pi.single (Sum.inr α) 1)) from funext hα]
    rw [AnalyticZeroFree.sum_mem_lem_1466 w.W hK h_step_hyp_14122 h_mem_hyp_2318]
    unfold AnalyticZeroFree.coreArithmeticDef_1216
    congr 2
    funext j
    rcases j with β | β <;> simp [htS, Finset.sum_apply, Pi.single_apply]
  have h_step_hyp_5228 : AnalyticZeroFree.coreArithmeticDef_1216 w.W E s = AnalyticZeroFree.coreArithmeticDef_1216 w.W Z' (coeffSumDef_6 ∅) := by
    have hα : ∀ α, s α • IsMvpolyPolyIdealEqZeroPred12 w.W (E α) = AnalyticZeroFree.coreArithmeticDef_1216 w.W Z' (Pi.single (Sum.inl α) (s α)) := by
      intro α
      rw [AnalyticZeroFree.convex_measure_exists_lem_474]
      rfl
    conv_lhs => unfold AnalyticZeroFree.coreArithmeticDef_1216
    rw [show (fun α => s α • IsMvpolyPolyIdealEqZeroPred12 w.W (E α)) = fun α => AnalyticZeroFree.coreArithmeticDef_1216 w.W Z' (Pi.single (Sum.inl α) (s α)) from
      funext hα]
    rw [AnalyticZeroFree.sum_mem_lem_1466 w.W hK h_step_hyp_14122 h_mem_hyp_2318]
    congr 1
    funext j
    rcases j with β | β <;> simp [htS, Finset.sum_apply, Pi.single_apply]
  rw [h_step_hyp_18170, h_step_hyp_5228]
  have hF0 : ∀ {Δ : Type} (coreArithmeticDef_378 : towerBound → Δ), IsConvexMeasureEqPred184 W₁ coreArithmeticDef_378 → MatrixLinearNs370.ConvexMeasureConeNs2 coreArithmeticDef_378 (0 : w.W.M.F) := by
    intro Δ coreArithmeticDef_378 hW
    have h := ConvexMeasureNs506.convex_measure_eq_lem_7566 (ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (W := w.W) hW₁) hW) (0 : ℝ≥0)
    rwa [CoreArithmeticNs3666.zero_smul'] at h
  have val_fld_4070 : ConvexMeasureConeNs14 (0 : w.W.M.F) := by
    have h := (convex_measure_eq_lem_3042 (W := w.W) hW₁).smul (0 : ℝ≥0)
    rwa [CoreArithmeticNs3666.zero_smul'] at h
  have key : ∀ S : Finset κ, (w.norm_iff_lem p).b Λ ((w.norm_iff_lem p).nu_2 (AnalyticZeroFree.coreArithmeticDef_1216 w.W Z' (coeffSumDef_6 S))) ≤
      (w.norm_iff_lem p).b Λ ((w.norm_iff_lem p).nu_2 (AnalyticZeroFree.coreArithmeticDef_1216 w.W Z' (coeffSumDef_6 ∅))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact le_rfl
    | insert a S ha ih =>
      refine le_trans ?_ ih
      have hsplit : coeffSumDef_6 (insert a S) = coeffSumDef_6 S + Pi.single (Sum.inr a) (s a) := by
        funext j
        rcases j with β | β
        · simp [htS, Pi.single_apply]
        · by_cases hβ : β = a
          · subst hβ
            simp [htS, ha]
          · simp [htS, hβ, Pi.single_apply]
      rw [hsplit, AnalyticZeroFree.core_arithmetic_eq_lem_20712 w.W hK h_step_hyp_14122 h_mem_hyp_2318, AnalyticZeroFree.convex_measure_exists_lem_474]
      set coreArithmeticDef_378 : towerBound → Γ₁ × (∀ β : {β : κ // β ≠ a}, Θ β.1) := mvpoly_poly_eq_lem_28 W₁ fun o β => V β.1 o with h_step_hyp_11460
      have hW : IsConvexMeasureEqPred184 W₁ coreArithmeticDef_378 := fun o o' h => congrArg Prod.fst h
      have hind : Indep (V a) coreArithmeticDef_378 := CoreArithmeticNs3154.core_arithmetic_ne_lem_106 hV hVW a
      have h_step_hyp_21260 : MatrixLinearNs370.ConvexMeasureConeNs2 coreArithmeticDef_378 (AnalyticZeroFree.coreArithmeticDef_1216 w.W Z' (coeffSumDef_6 S)) := by
        unfold AnalyticZeroFree.coreArithmeticDef_1216
        refine CoreArithmeticNs3154.artin_galois_prop_lem_1740 w _ (hF0 coreArithmeticDef_378 hW) ?_
        intro j _
        rcases j with α | β
        · exact ConvexMeasureNs506.convex_measure_eq_lem_7566 (ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (W := w.W) (h_mem_hyp_2318 (Sum.inl α)))
            fun o o' h => hE α o o' (congrArg Prod.fst h)) _
        · by_cases hβ : β ∈ S
          · have coeff_ne_zero_of_val_lem : β ≠ a := fun h => ha (h ▸ hβ)
            exact ConvexMeasureNs506.convex_measure_eq_lem_7566 (ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (W := w.W) (h_mem_hyp_2318 (Sum.inr β)))
              fun o o' h => congrFun (congrArg Prod.snd h) ⟨β, coeff_ne_zero_of_val_lem⟩) _
          · have h0 : coeffSumDef_6 S (Sum.inr β) = 0 := by simp [htS, hβ]
            rw [h0, CoreArithmeticNs3666.zero_smul']
            exact hF0 coreArithmeticDef_378 hW
      have h_step_hyp_49048 : ConvexMeasureConeNs14 (AnalyticZeroFree.coreArithmeticDef_1216 w.W Z' (coeffSumDef_6 S)) := by
        unfold AnalyticZeroFree.coreArithmeticDef_1216
        exact CoreArithmeticNs3154.artin_galois_prop_lem_2780 w _ val_fld_4070 fun j _ => (convex_measure_eq_lem_3042 (W := w.W) (h_mem_hyp_2318 j)).smul _
      exact artin_galois_le_lem_1018 (artin_galois_eq_lem_4758 w.toConvexMeasureReductionNs) p (CoreArithmeticNs3154.core_arithmetic_prop_lem_1104 hV a) hind h_step_hyp_21260 h_step_hyp_49048
        (ConvexMeasureConeNs2.mono h_step_hyp_61160 hW) hΛ (s a)
  exact key Finset.univ

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1968
