module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart91
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart71
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart41
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart31
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart13
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois182
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure760
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart24
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1592
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ConvexMeasureNs1738 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2362

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_4176 (p : CoreArithmeticNs226 L) {w : CombinatoricsGraphNs232 L} {N : ℕ} (Z : towerBound → convexMeasureDef_696 w.D N) {o o' : towerBound} (h : Z o = Z o') :
    artinGaloisDef_854 p Z o = artinGaloisDef_854 p Z o' := by
  have e : w.artinGaloisDef_1058 1 Z o = w.artinGaloisDef_1058 1 Z o' := by
    show core_arithmetic_iff_lem_206 _ (Z o) = core_arithmetic_iff_lem_206 _ (Z o')
    rw [h]
  unfold artinGaloisDef_854
  rw [e]

theorem artin_galois_eq_lem_6532 {Γ Δ : Type} {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (h : IsConvexMeasureEqPred184 Z' Z) : Loc Z' := by
  obtain ⟨I, hI⟩ := IsConvexMeasureExistsPred82
  exact ⟨I, fun o o' h_supp_eq_hyp_58 => h o o' (hI h_supp_eq_hyp_58)⟩

theorem artin_galois_prop_of_inj_lem_26 (w : CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) {sc : CoreArithmeticNs3364} {ν : Type} [Fintype ν] [DecidableEq ν] {AlgebraicNumbers : ν → ℕ}
    [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ} (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834)
    (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (hX : MatrixLinearNs1134 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (h_step_hyp_38010 : artinGaloisDef_310 p ∣ AlgebraicNumbers y)
    {κ : Type} [Fintype κ] [DecidableEq κ] (pos : κ → ν) (hpos : Function.Injective pos) (α₀ : κ)
    (hα₀ : pos α₀ = x) (hy : y ∉ Set.range pos) (s : κ → ℝ≥0) :
    (w.norm_iff_lem p).b (Λ.IsConvexMeasureExistsPred2 X) ((w.norm_iff_lem p).nu_2 (coreArithmeticDef_1216 w.W (Function.update (fun α => artinGaloisDef_854 p (X (pos α))) α₀
        (fun o => artinGaloisDef_854 p (X x) o - artinGaloisDef_854 p (X y) o)) s)) ≤
      (w.norm_iff_lem p).b (Λ.IsConvexMeasureExistsPred2 X) (artinGaloisDef_612 w p X (Function.update pos α₀ y) s) := by
  classical
  haveI : w.W.IsDense := AnalyticZeroFree.Field.Ext.artin_galois_eq_lem_1964 w.toExt
  obtain ⟨h_det_hyp_82, -⟩ := convex_measure_iff_lem_316.1 hX
  have hcg : ∀ γ γ' : ν, γ = γ' → artinGaloisDef_854 p (X γ) = artinGaloisDef_854 p (X γ') := by rintro γ _ rfl; rfl
  have hpx : ∀ α, α ≠ α₀ → pos α ≠ x := fun α hα h => hα (hpos (h.trans hα₀.symm))
  have hpy : ∀ α, pos α ≠ y := fun α h => hy ⟨α, h⟩
  have hsub : ∀ (S : Finset ν) (γ : ν) (hγ : γ ∈ S) {o o' : towerBound},
      (fun (δ : S) => X δ o) = (fun (δ : S) => X δ o') → X γ o = X γ o' :=
    fun S γ hγ o o' h => congrFun h ⟨γ, hγ⟩
  set D : towerBound → PrimeZmodPrimeStruct p.1.P := fun o => artinGaloisDef_854 p (X x) o - artinGaloisDef_854 p (X y) o with hD
  set Z₁ : κ → towerBound → PrimeZmodPrimeStruct p.1.P := Function.update (fun α => artinGaloisDef_854 p (X (pos α))) α₀ D with h_step_hyp_40950
  set Z₂ : κ → towerBound → PrimeZmodPrimeStruct p.1.P := Function.update (fun α => artinGaloisDef_854 p (X (pos α))) α₀ (artinGaloisDef_854 p (X y)) with h_step_hyp_23534
  set Z' : κ → towerBound → Option (convexMeasureDef_696 w.D (AlgebraicNumbers x)) := fun α o => if α = α₀ then some (X x o) else none with hZ'
  let S : κ → Finset ν := fun α => if α = α₀ then {x, y} else {pos α}
  have hS : Pairwise fun α β => Disjoint (S α) (S β) := by
    intro α β hαβ
    by_cases hα : α = α₀
    · have hβ : β ≠ α₀ := fun h => hαβ (hα.trans h.symm)
      simp only [S, if_pos hα, if_neg hβ, Finset.disjoint_singleton_right, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨hpx β hβ, hpy β⟩
    · by_cases hβ : β = α₀
      · simp only [S, if_neg hα, if_pos hβ, Finset.disjoint_singleton_left, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        exact ⟨hpx α hα, hpy α⟩
      · simp only [S, if_neg hα, if_neg hβ, Finset.disjoint_singleton_left, Finset.mem_singleton]
        exact hpos.ne hαβ
  have hxS : x ∈ S α₀ := by simp [S]
  have hyS : y ∈ S α₀ := by simp [S]
  have hpS : ∀ α, α ≠ α₀ → pos α ∈ S α := fun α hα => by simp [S, hα]
  have hf₁ : ∀ α, IsConvexMeasureEqPred184 (fun o => (Z₁ α o, Z' α o)) (fun o (γ : S α) => X γ o) := by
    intro α o o' h
    by_cases hα : α = α₀
    · subst hα
      have hx' : X x o = X x o' := hsub _ x hxS h
      have hy' : X y o = X y o' := hsub _ y hyS h
      simp only [h_step_hyp_40950, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, hD, artin_galois_eq_lem_4176 p (X x) hx',
        artin_galois_eq_lem_4176 p (X y) hy', hx']
    · have hp' : X (pos α) o = X (pos α) o' := hsub _ (pos α) (hpS α hα) h
      simp only [h_step_hyp_40950, hZ', Function.update_of_ne hα, if_neg hα, artin_galois_eq_lem_4176 p (X (pos α)) hp']
  have hf₂ : ∀ α, IsConvexMeasureEqPred184 (fun o => (Z₂ α o, Z' α o)) (fun o (γ : S α) => X γ o) := by
    intro α o o' h
    by_cases hα : α = α₀
    · subst hα
      have hx' : X x o = X x o' := hsub _ x hxS h
      have hy' : X y o = X y o' := hsub _ y hyS h
      simp only [h_step_hyp_23534, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, artin_galois_eq_lem_4176 p (X y) hy', hx']
    · have hp' : X (pos α) o = X (pos α) o' := hsub _ (pos α) (hpS α hα) h
      simp only [h_step_hyp_23534, hZ', Function.update_of_ne hα, if_neg hα, artin_galois_eq_lem_4176 p (X (pos α)) hp']
  have h_step_hyp_50570 : ∀ α, IsConvexMeasureEqPred184 (Z₁ α) (fun o (γ : S α) => X γ o) :=
    fun α o o' h => congrArg Prod.fst (hf₁ α o o' h)
  have h_step_hyp_19810 : ∀ α, IsConvexMeasureEqPred184 (Z₂ α) (fun o (γ : S α) => X γ o) :=
    fun α o o' h => congrArg Prod.fst (hf₂ α o o' h)
  have hP₁ : CombinatoricsGraphNs454 fun α => mvpoly_poly_eq_lem_28 (Z₁ α) (Z' α) := convex_measure_prop_of_disjoint_lem_20 hX _ S hS hf₁
  have hP₂ : CombinatoricsGraphNs454 fun α => mvpoly_poly_eq_lem_28 (Z₂ α) (Z' α) := convex_measure_prop_of_disjoint_lem_20 hX _ S hS hf₂
  have hxy' : Indep (X x) (X y) :=
    convex_measure_prop_of_disjoint_lem_16 hX (S := {x}) (S' := {y}) (by simp [hxy]) (fun o o' h => hsub _ x (by simp) h)
      (fun o o' h => hsub _ y (by simp) h)
  have h_step_hyp_43990 : IsConvexMeasureEqPred184 (Z' α₀) (X x) := fun o o' h => by simp only [hZ', if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, h]
  have hi₁ : ∀ α, Indep (Z₁ α) (Z' α) := by
    intro α
    by_cases hα : α = α₀
    · subst hα
      have h0 : Indep D (X x) := artin_galois_eq_lem_7752 w p (convex_measure_iff_lem_102.2 ⟨h_det_hyp_82 x, h_det_hyp_82 y, hxy'⟩) h_step_hyp_38010
      refine h0.mono ?_ h_step_hyp_43990
      intro o o' h
      simp only [h_step_hyp_40950, Function.update_self]
      exact h
    · refine convex_measure_prop_of_disjoint_lem_16 hX (S := {pos α}) (S' := ∅) (by simp) ?_ ?_
      · intro o o' h
        simp only [h_step_hyp_40950, Function.update_of_ne hα]
        exact artin_galois_eq_lem_4176 p _ (hsub _ (pos α) (by simp) h)
      · intro o o' _
        simp only [hZ', if_neg hα]
  have hi₂ : ∀ α, Indep (Z₂ α) (Z' α) := by
    intro α
    by_cases hα : α = α₀
    · subst hα
      refine (hxy'.symm.mono ?_ h_step_hyp_43990)
      intro o o' h
      simp only [h_step_hyp_23534, Function.update_self]
      exact artin_galois_eq_lem_4176 p _ h
    · refine convex_measure_prop_of_disjoint_lem_16 hX (S := {pos α}) (S' := ∅) (by simp) ?_ ?_
      · intro o o' h
        simp only [h_step_hyp_23534, Function.update_of_ne hα]
        exact artin_galois_eq_lem_4176 p _ (hsub _ (pos α) (by simp) h)
      · intro o o' _
        simp only [hZ', if_neg hα]
  obtain ⟨B, hB, h_mem_hyp_3366⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 (h_det_hyp_82 x)
    (convex_measure_prop_of_disjoint_lem_16 hX (S := {x}) (S' := Finset.univ.erase x)
      (Z' := fun o (γ : (Finset.univ.erase x : Finset ν)) => X γ o) (by simp)
      (fun o o' h => hsub _ x (by simp) h) (fun o o' h => h))
  have htop : B.top w.W = IsMvpolyPolyIdealEqZeroPred12 w.W (X x) := by
    show w.W.F (ConvexMeasureNs406.F B.polynomialRingsDef_42) = w.W.F (ConvexMeasureNs406.F (Setoid.ker (X x)))
    rw [hB]
  have h_le_hyp_6198 : coreArithmeticDef_1216 w.W Z' s = s α₀ • B.top w.W := by
    rw [htop]
    unfold coreArithmeticDef_1216
    rw [convex_measure_eq_lem_1656 (Finset.mem_univ α₀) (fun i _ hi => by simp only [hZ', if_neg hi, convex_measure_eq_zero_lem_312, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2])]
    simp only [hZ', if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte]
    congr 1
    exact convex_measure_eq_lem_5488 (fun o o' h => congrArg some h) (fun o o' h => Option.some_injective _ h)
  have he : coreArithmeticDef_1216 w.W Z₁ s ⊞₂ s α₀ • B.top w.W = coreArithmeticDef_1216 w.W Z₂ s ⊞₂ s α₀ • B.top w.W := by
    rw [← h_le_hyp_6198, ← AnalyticZeroFree.Field.Quantitative.artin_galois_eq_lem_10226 (h := w.toConvexMeasureReductionNs) Z₁ Z' hP₁ hi₁ s,
      ← AnalyticZeroFree.Field.Quantitative.artin_galois_eq_lem_10226 (h := w.toConvexMeasureReductionNs) Z₂ Z' hP₂ hi₂ s]
    unfold coreArithmeticDef_1216
    refine ConvexMeasureNs878.convex_measure_eq_lem_5068 fun j _ => ?_
    by_cases hj : j = α₀
    · subst hj
      congr 1
      refine convex_measure_eq_lem_5488 ?_ ?_
      · intro o o' h
        simp only [h_step_hyp_40950, h_step_hyp_23534, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h ⊢
        obtain ⟨h1, h2⟩ := h
        refine ⟨?_, h2⟩
        simp only [hD, artin_galois_eq_lem_4176 p (X x) h2, h1]
      · intro o o' h
        simp only [h_step_hyp_40950, h_step_hyp_23534, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h ⊢
        obtain ⟨h1, h2⟩ := h
        refine ⟨?_, h2⟩
        simp only [hD, artin_galois_eq_lem_4176 p (X x) h2] at h1
        exact sub_right_inj.1 h1
    · simp only [h_step_hyp_40950, h_step_hyp_23534, Function.update_of_ne hj]
  have hR : artinGaloisDef_612 w p X (Function.update pos α₀ y) s = (w.norm_iff_lem p).nu_2 (coreArithmeticDef_1216 w.W Z₂ s) := by
    unfold artinGaloisDef_612
    congr 2
    funext α
    by_cases hα : α = α₀
    · subst hα
      rw [hcg _ _ (Function.update_self _ y pos)]
      simp only [h_step_hyp_23534, Function.update_self]
    · rw [hcg _ _ (Function.update_of_ne hα y pos)]
      simp only [h_step_hyp_23534, Function.update_of_ne hα]
  rw [hR]
  rcases eq_or_ne (s α₀) 0 with hs0 | hs0
  · have h12 : coreArithmeticDef_1216 w.W Z₁ s = coreArithmeticDef_1216 w.W Z₂ s := by
      unfold coreArithmeticDef_1216
      refine ConvexMeasureNs878.convex_measure_eq_lem_5068 fun j _ => ?_
      by_cases hj : j = α₀
      · subst hj
        rw [hs0, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
      · simp only [h_step_hyp_40950, h_step_hyp_23534, Function.update_of_ne hj]
    rw [h12]
  have h_ne_hyp_118 : ∀ γ, γ ≠ x → B.IsConvexMeasureLePred66 (X γ) := by
    intro γ hγ
    refine ⟨(h_det_hyp_82 γ).1, le_trans h_mem_hyp_3366.2 (convex_measure_le_lem_230 ?_)⟩
    exact fun o o' h => hsub _ γ (by simp [hγ]) h
  have h_ne_hyp_50 : ∀ γ, γ ≠ x → B.MatrixLinearNs2764 w.W (IsMvpolyPolyIdealEqZeroPred12 w.W (artinGaloisDef_854 p (X γ))) := by
    intro γ hγ
    have hf : IsConvexMeasureEqPred184 (artinGaloisDef_854 p (X γ)) (X γ) := fun o o' h => artin_galois_eq_lem_4176 p _ h
    have hl : Loc (artinGaloisDef_854 p (X γ)) := artin_galois_eq_lem_6532 (h_det_hyp_82 γ).1 hf
    exact ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (convex_measure_eq_lem_6708 hl) ⟨hl, le_trans (h_ne_hyp_118 γ hγ).2 (convex_measure_le_lem_230 hf)⟩
  have hcone : ConvexMeasureConeNs22 {u : w.W.M.F | B.MatrixLinearNs2764 w.W u} := (WittSubspaceNs122.closed_abs_eq_lem_18 B).1
  have hkx : FilteredRingGrading.WittSubspacePointsNs4 (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) (coreArithmeticDef_1216 w.W Z₂ s) := by
    refine WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 ?_
    show core_arithmetic_prop_lem_1546 Finset.univ (fun j => s j • IsMvpolyPolyIdealEqZeroPred12 w.W (Z₂ j)) ∈ {u : w.W.M.F | B.MatrixLinearNs2764 w.W u}
    refine hcone.core_arithmetic_prop_lem_1546 fun j _ => hcone.smul _ _ ?_
    by_cases hj : j = α₀
    · subst hj
      simp only [h_step_hyp_23534, Function.update_self]
      exact h_ne_hyp_50 y (Ne.symm hxy)
    · simp only [h_step_hyp_23534, Function.update_of_ne hj]
      exact h_ne_hyp_50 (pos j) (hpx j hj)
  have hkp : ∀ γ, FilteredRingGrading.WittSubspacePointsNs4 (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) (Λ.part γ (X γ)) := by
    intro γ
    by_cases hγ : γ = x
    · subst hγ
      exact WittSubspaceNs122.convex_measure_eq_lem_4804 (convex_measure_eq_lem_4428 hB (Λ.fix _ _ (h_det_hyp_82 _)))
    · exact WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (Λ.fix γ (X γ) (h_det_hyp_82 γ)) (h_ne_hyp_118 γ hγ))
  have h_step_hyp_28702 : FilteredRingGrading.WittSubspacePointsNs4 (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) (Λ.IsConvexMeasureExistsPred2 X) := by
    have linear_recurrence_eq_lem_476 : FilteredRingGrading.WittSubspacePointsNs4 (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) (0 : w.W.M.F) := WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 hcone.zero
    show FilteredRingGrading.WittSubspacePointsNs4 _ _ (core_arithmetic_prop_lem_1546 Finset.univ fun γ => Λ.part γ (X γ))
    unfold core_arithmetic_prop_lem_1546
    generalize (Finset.univ : Finset ν).toList = l
    induction l with
    | nil => exact linear_recurrence_eq_lem_476
    | cons a l ih => exact artin_galois_prop_lem_1184 w.toConvexMeasureReductionNs B (hkp a) ih
  have h_le_hyp_6862 : (Λ.IsConvexMeasureExistsPred2 X).integrable_integral_eq_of_tendsto_lem = 0 :=
    ConvexMeasureConeNs14.integrable_integral_eq_of_tendsto_lem (artin_galois_prop_lem_2560 (h := w.toConvexMeasureReductionNs) (fun γ => Λ.part γ (X γ)) (fun γ => Λ.coreArithmeticDef_824 γ (X γ) (h_det_hyp_82 γ))
      (Finset.univ : Finset ν).toList)
  obtain ⟨h_eq_hyp_3362, h_step_hyp_58190⟩ := artin_galois_prop_lem_1426 w.toConvexMeasureReductionNs B hs0 hkx
  have h_eq_hyp_6920 := (artin_galois_prop_lem_1426 w.toConvexMeasureReductionNs B hs0 h_step_hyp_28702).2
  have hx : AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3832 w.toConvexMeasureReductionNs (coreArithmeticDef_1216 w.W Z₁ s) :=
    AnalyticZeroFree.Field.Quantitative.artin_galois_prop_lem_1130 Z₁ (convex_measure_prop_of_disjoint_lem_20 hX Z₁ S hS h_step_hyp_50570) s
  have hx' : AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3832 w.toConvexMeasureReductionNs (coreArithmeticDef_1216 w.W Z₂ s) :=
    AnalyticZeroFree.Field.Quantitative.artin_galois_prop_lem_1130 Z₂ (convex_measure_prop_of_disjoint_lem_20 hX Z₂ S hS h_step_hyp_19810) s
  have hT : AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3832 w.toConvexMeasureReductionNs (s α₀ • B.top w.W) := by
    rw [htop]
    exact (AnalyticZeroFree.Field.Quantitative.core_arithmetic_eq_lem_18084 (h_det_hyp_82 x).1).smul _
  have hT' : AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3832 w.toConvexMeasureReductionNs (s α₀ • B.mvpoly_poly_eq_lem_14 w.W) := (AnalyticZeroFree.Field.Quantitative.core_arithmetic_eq_lem_6630 B).smul _
  exact AnalyticZeroFree.Field.Quantitative.artin_galois_le_lem_258 p hx hx' hT hT' h_eq_hyp_3362 he h_step_hyp_58190 h_eq_hyp_6920 h_le_hyp_6862

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1592
