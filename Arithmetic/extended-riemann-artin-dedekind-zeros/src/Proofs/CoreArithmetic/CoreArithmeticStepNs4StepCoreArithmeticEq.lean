module

public import Proofs.CoreArithmetic.CoreArithmeticNs3632GenCoreArithmetic936
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart10
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogAbsLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart11

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632.CoreArithmeticStepNs4

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

section ConvexMeasureNs240
variable {σ Pl h_step_hyp_49496 : Type} (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

theorem core_arithmetic_eq_lem_4142 (π : Pl) : e.symm (e.lo π) = Sum.inl (π, 1) := by
  simp [CombinatoricsGraphPairNs.lo]

theorem core_arithmetic_eq_lem_8126 (π : Pl) : e.symm (e.up π) = Sum.inl (π, 0) := by
  simp [CombinatoricsGraphPairNs.up]

theorem core_arithmetic_eq_lem_14260 (π : Pl) : ¬ e.IsCoreArithmeticExistsPred238 (e.up π) := by
  rintro ⟨π', h⟩
  have := congrArg e.symm h
  simp [CombinatoricsGraphPairNs.lo, CombinatoricsGraphPairNs.up] at this

theorem core_arithmetic_eq_lem_1708 {π π' : Pl} (h : e.lo π' = e.lo π) : π' = π := by
  have := congrArg e.symm h
  simpa [CombinatoricsGraphPairNs.lo] using this

variable {M : σ → ℕ}

theorem core_arithmetic_eq_lem_7076 (c : Pl → ℤ) (b : Box M) (π : Pl) :
    mvpolyPolyDef_248 e 1 c b (e.lo π) = b (e.lo π) + ((c π : ℤ) : ZMod (M (e.lo π))) := by
  simp [mvpolyPolyDef_248, core_arithmetic_eq_lem_4142]

theorem abs_eq_lem_952 (c : Pl → ℤ) (b : Box M) {α : σ} (hα : ¬ e.IsCoreArithmeticExistsPred238 α) : mvpolyPolyDef_248 e 1 c b α = b α := by
  unfold mvpolyPolyDef_248
  rcases h : e.symm α with ⟨π, j⟩ | i
  · simp only
    split_ifs with hj
    · subst hj
      exact absurd ⟨π, by rw [CombinatoricsGraphPairNs.lo, ← h, Equiv.apply_symm_apply]⟩ hα
    · rfl
  · rfl

theorem core_arithmetic_eq_lem_12464 (c : Pl → ℤ) (b : Box M) : e.convexMeasureDef_64 (mvpolyPolyDef_248 e 1 c b) = e.convexMeasureDef_64 b := by
  funext α
  unfold CombinatoricsGraphPairNs.convexMeasureDef_64
  split_ifs with hα
  · rfl
  · exact abs_eq_lem_952 e c b hα

theorem zmod_eq_lem_154 (c : Pl → ℤ) (b : Box M) (π : Pl) : mvpolyPolyDef_248 e 1 c b (e.up π) = b (e.up π) :=
  abs_eq_lem_952 e c b (core_arithmetic_eq_lem_14260 e π)

theorem bij_lt_lem (b : Box M) : mvpolyPolyDef_248 e 1 (0 : Pl → ℤ) b = b := by
  funext α
  unfold mvpolyPolyDef_248
  rcases e.symm α with ⟨π, j⟩ | i
  · simp
  · rfl

theorem core_arithmetic_eq_lem_11986 (c c' : Pl → ℤ) (b : Box M) :
    mvpolyPolyDef_248 e 1 c' (mvpolyPolyDef_248 e 1 c b) = mvpolyPolyDef_248 e 1 (c + c') b := by
  funext α
  unfold mvpolyPolyDef_248
  rcases e.symm α with ⟨π, j⟩ | i
  · simp only
    split_ifs <;> simp [add_assoc]
  · rfl

end ConvexMeasureNs240

section Step
variable {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
  {M m : σ → ℕ}

def coreArithmeticDef_450 (π : Pl) (inf_place_fld_8 : Box M × Box m → ℤ) (b : Box M) (d : Box m) : Box M :=
  mvpolyPolyDef_248 e 1 (fun π' => if π' = π then inf_place_fld_8 (e.convexMeasureDef_64 b, e.convexMeasureDef_64 d) else 0) b

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem core_arithmetic_eq_lem_19670 (π : Pl) (inf_place_fld_8 : Box M × Box m → ℤ) (b : Box M) (d : Box m) :
    coreArithmeticDef_450 e π (fun c => -inf_place_fld_8 c) (coreArithmeticDef_450 e π inf_place_fld_8 b d) d = b := by
  unfold coreArithmeticDef_450
  rw [core_arithmetic_eq_lem_12464, core_arithmetic_eq_lem_11986]
  convert bij_lt_lem e b using 2
  funext π'
  simp only [Pi.add_apply, Pi.zero_apply]
  split_ifs <;> simp

def coreArithmeticDef_564 (π : Pl) (inf_place_fld_8 : Box M × Box m → ℤ) : Box M × Box m ≃ Box M × Box m where
  toFun c := (coreArithmeticDef_450 e π inf_place_fld_8 c.1 c.2, c.2)
  invFun c := (coreArithmeticDef_450 e π (fun c' => -inf_place_fld_8 c') c.1 c.2, c.2)
  left_inv c := by simp only [core_arithmetic_eq_lem_19670]
  right_inv c := by
    have := core_arithmetic_eq_lem_19670 e π (fun c' => -inf_place_fld_8 c') c.1 c.2
    simp only [neg_neg] at this
    simp only [this]

theorem core_arithmetic_eq_lem_14146 [∀ α, NeZero (M α)] [∀ α, NeZero (m α)] {B : towerBound → Box M} {X : towerBound → Box m} (hBX : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X)) (π : Pl)
    (inf_place_fld_8 : Box M × Box m → ℤ) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => coreArithmeticDef_450 e π inf_place_fld_8 (B o) (X o)) X) :=
  MatrixLinearNs1134.comp hBX (PolynomialRingsNs52.convex_measure_eq_lem_4216 (coreArithmeticDef_564 e π inf_place_fld_8))

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem zmod_eq_lem_276 (π : Pl) (inf_place_fld_8 : Box M × Box m → ℤ) (b : Box M) (d : Box m) :
    coreArithmeticDef_450 e π inf_place_fld_8 b d (e.lo π) = b (e.lo π) + ((inf_place_fld_8 (e.convexMeasureDef_64 b, e.convexMeasureDef_64 d) : ℤ) : ZMod (M (e.lo π))) := by
  simp [coreArithmeticDef_450, core_arithmetic_eq_lem_7076]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem core_arithmetic_eq_lem_15842 (π : Pl) (inf_place_fld_8 : Box M × Box m → ℤ) (b : Box M) (d : Box m) {α : σ} (hα : α ≠ e.lo π) :
    coreArithmeticDef_450 e π inf_place_fld_8 b d α = b α := by
  by_cases h : e.IsCoreArithmeticExistsPred238 α
  · obtain ⟨π', rfl⟩ := h
    have hπ : π' ≠ π := fun h' => hα (h' ▸ rfl)
    simp [coreArithmeticDef_450, core_arithmetic_eq_lem_7076, hπ]
  · exact abs_eq_lem_952 e _ b h

end Step

section SumStruct62
variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ₁ h_step_hyp_20474 h_step_hyp_61108 : Type}

theorem core_arithmetic_prop_lem_3562 {Z₁ : towerBound → Γ₁} {MvpolyPolyStruct30 : towerBound → h_step_hyp_20474} {IsArtinGaloisExistsPred224 : towerBound → h_step_hyp_61108} (hind : Indep Z₁ (mvpoly_poly_eq_lem_28 MvpolyPolyStruct30 IsArtinGaloisExistsPred224))
    (hbx : Indep MvpolyPolyStruct30 IsArtinGaloisExistsPred224) {L submoduleAbsDef_18 CoreArithmeticNs1898 y SchemesCurvesNs450 : w.A.M.F} (idealDef_218 : ConvexMeasureConeNs14 L) (fL : MatrixLinearNs370.ConvexMeasureConeNs2 Z₁ L) (h_step_hyp_8036 : ConvexMeasureConeNs14 submoduleAbsDef_18)
    (h_step_hyp_59320 : ConvexMeasureConeNs14 CoreArithmeticNs1898) (h_step_hyp_23888 : ConvexMeasureConeNs14 (submoduleAbsDef_18 ⊞₂ CoreArithmeticNs1898)) (h_step_hyp_39766 : MatrixLinearNs370.ConvexMeasureConeNs2 MvpolyPolyStruct30 submoduleAbsDef_18) (h_step_hyp_49000 : MatrixLinearNs370.ConvexMeasureConeNs2 MvpolyPolyStruct30 CoreArithmeticNs1898)
    (polynomial_rings_eq_lem_7266 : MatrixLinearNs370.ConvexMeasureConeNs2 IsArtinGaloisExistsPred224 y) (h_step_hyp_58702 : MatrixLinearNs370.ConvexMeasureConeNs2 IsArtinGaloisExistsPred224 SchemesCurvesNs450) :
    L ⊞₂ submoduleAbsDef_18 ⊞₂ CoreArithmeticNs1898 ⊞₂ (y ⊞₂ SchemesCurvesNs450) = L ⊞₂ (CoreArithmeticNs1898 ⊞₂ SchemesCurvesNs450) ⊞₂ (submoduleAbsDef_18 ⊞₂ y) := by
  have fb : ∀ {v : w.A.M.F}, MatrixLinearNs370.ConvexMeasureConeNs2 MvpolyPolyStruct30 v → MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 MvpolyPolyStruct30 IsArtinGaloisExistsPred224) v := fun h =>
    ConvexMeasureConeNs2.mono h fun _ _ hh => congrArg Prod.fst hh
  have fx : ∀ {v : w.A.M.F}, MatrixLinearNs370.ConvexMeasureConeNs2 IsArtinGaloisExistsPred224 v → MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 MvpolyPolyStruct30 IsArtinGaloisExistsPred224) v := fun h =>
    ConvexMeasureConeNs2.mono h fun _ _ hh => congrArg Prod.snd hh
  have IsCoreArithmeticLtPred24 := (closed_abs_eq_lem_2 (X := w.A.M.F) (mvpoly_poly_eq_lem_28 MvpolyPolyStruct30 IsArtinGaloisExistsPred224)).1
  rw [← (convex_measure_eq_lem_3186 hind idealDef_218 fL (fb h_step_hyp_39766) (fb h_step_hyp_49000)).2,
    ← (convex_measure_eq_lem_3186 hind idealDef_218 fL (IsCoreArithmeticLtPred24.box _ (fb h_step_hyp_39766) _ (fb h_step_hyp_49000)) (IsCoreArithmeticLtPred24.box _ (fx polynomial_rings_eq_lem_7266) _ (fx h_step_hyp_58702))).2,
    ← (convex_measure_eq_lem_7626 hbx h_step_hyp_8036 h_step_hyp_59320 h_step_hyp_23888 h_step_hyp_39766 h_step_hyp_49000 polynomial_rings_eq_lem_7266 h_step_hyp_58702).2.2, convex_measure_eq_lem_5090 (submoduleAbsDef_18 ⊞₂ y),
    (convex_measure_eq_lem_3186 hind idealDef_218 fL (IsCoreArithmeticLtPred24.box _ (fb h_step_hyp_49000) _ (fx h_step_hyp_58702)) (IsCoreArithmeticLtPred24.box _ (fb h_step_hyp_39766) _ (fx polynomial_rings_eq_lem_7266))).2]

end SumStruct62

section h_step_hyp_57726
variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {M m : σ → ℕ} [∀ α, NeZero (M α)] [∀ α, NeZero (m α)]

theorem core_arithmetic_eq_of_abs_lem_60 {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.ConvexMeasureNs1206 sc (M α) (st' α)) (y₀ : ConvexMeasureNs1988 w (Box m))
    {B : towerBound → Box M} {X : towerBound → Box m} (hBX : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X)) (π : Pl) (inf_place_fld_8 : Box M × Box m → ℤ)
    (hκ : ∀ c, |(inf_place_fld_8 c : ℝ)| ≤ 1) (hM : 4 ≤ M (e.lo π))
    (hH : H (mvpoly_poly_eq_lem_28 (fun o => e.convexMeasureDef_64 (B o)) (fun o => e.convexMeasureDef_64 (X o))) ≤ sc.G) :
    dist ((convex_measure_prop_lem_130 1 e.convexMeasureDef_64 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y B ⊞₂ (convex_measure_prop_lem_130 1 e.convexMeasureDef_64 y₀).Y X)
      ((convex_measure_prop_lem_130 1 e.convexMeasureDef_64 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => coreArithmeticDef_450 e π inf_place_fld_8 (B o) (X o)) ⊞₂
        (convex_measure_prop_lem_130 1 e.convexMeasureDef_64 y₀).Y X) ≤
      50 * sc.e + 20 * coreArithmeticDef_620 (2 * (1 / (M (e.lo π) : ℝ)) + 2 * sc.τ) sc.T := by
  classical
  set β := e.lo π with hβ
  set B' : towerBound → Box M := fun o => coreArithmeticDef_450 e π inf_place_fld_8 (B o) (X o) with hB'
  have hB'X : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' X) := core_arithmetic_eq_lem_14146 e hBX π inf_place_fld_8
  have hB : MatrixLinearNs1134 B := hBX.computable_eq_lem_10
  have hX : MatrixLinearNs1134 X := hBX.snd
  have hB' : MatrixLinearNs1134 B' := hB'X.computable_eq_lem_10
  let h_step_hyp_45136 : towerBound → (∀ γ : {γ // γ ≠ β}, ZMod (M γ)) × Box m := fun o => (fun γ => B o γ, X o)
  let h_step_hyp_59412 : towerBound → ∀ γ : {γ // γ ≠ β}, ZMod (M γ) := fun o γ => B o γ
  let sp : Box M × Box m ≃ ZMod (M β) × ((∀ γ : {γ // γ ≠ β}, ZMod (M γ)) × Box m) :=
    ((Equiv.piSplitAt β fun α => ZMod (M α)).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  have mvpoly_poly_submodule_exists_lem_6 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => B o β) h_step_hyp_45136) := MatrixLinearNs1134.comp hBX (PolynomialRingsNs52.convex_measure_eq_lem_4216 sp)
  have h_step_hyp_63286 : (fun o => ((fun γ : {γ // γ ≠ β} => B' o γ), X o)) = h_step_hyp_45136 := by
    funext o
    refine Prod.ext ?_ rfl
    funext γ
    exact core_arithmetic_eq_lem_15842 e π inf_place_fld_8 (B o) (X o) γ.2
  have h_step_hyp_37802 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => B' o β) h_step_hyp_45136) := by
    have := MatrixLinearNs1134.comp hB'X (PolynomialRingsNs52.convex_measure_eq_lem_4216 sp)
    rw [← h_step_hyp_63286]
    exact this
  have hind : Indep (fun o => B o β) h_step_hyp_45136 := mvpoly_poly_submodule_exists_lem_6.mvpoly_poly_val_le_lem
  have h_inj_hyp_40 : Indep (fun o => B' o β) h_step_hyp_45136 := h_step_hyp_37802.mvpoly_poly_val_le_lem
  have h_le_hyp_1734 : MatrixLinearNs1134 (fun o => B o β) := mvpoly_poly_submodule_exists_lem_6.computable_eq_lem_10
  have h_step_hyp_3522 : MatrixLinearNs1134 (fun o => B' o β) := h_step_hyp_37802.computable_eq_lem_10
  have hBc := (convex_measure_iff_lem_316 (E := fun α o => B o α)).1 hB
  have h_val_hyp_114 := (convex_measure_iff_lem_316 (E := fun α o => B' o α)).1 hB'
  have hbx : Indep h_step_hyp_59412 X := Indep.mono hBX.mvpoly_poly_val_le_lem (fun ω ω' h => by simp only [h_step_hyp_59412, h]) fun _ _ h => h
  have h_step_hyp_42380 : IsConvexMeasureEqPred184 (fun o => e.convexMeasureDef_64 (B o)) h_step_hyp_59412 := by
    intro ω ω' h
    funext α
    unfold CombinatoricsGraphPairNs.convexMeasureDef_64
    dsimp only
    split_ifs with hα
    · rfl
    · exact congrFun h ⟨α, fun h' => hα ⟨π, h'.symm⟩⟩
  have h_step_hyp_57254 : IsConvexMeasureEqPred184 (fun o => e.convexMeasureDef_64 (X o)) X := fun _ _ h => by simp only [h]
  have h_step_hyp_5462 : Loc (fun o => e.convexMeasureDef_64 (B o)) := hB.1.comp e.convexMeasureDef_64
  have val_fld_108 : Loc (fun o => e.convexMeasureDef_64 (X o)) := hX.1.comp e.convexMeasureDef_64
  have h_step_hyp_51360 : Indep (fun o => e.convexMeasureDef_64 (B o)) (fun o => e.convexMeasureDef_64 (X o)) :=
    Indep.mono hBX.mvpoly_poly_val_le_lem (fun _ _ h => by simp only [h]) h_step_hyp_57254
  have hW' : (fun o => e.convexMeasureDef_64 (B' o)) = fun o => e.convexMeasureDef_64 (B o) := funext fun o => core_arithmetic_eq_lem_12464 e _ _
  have val_fld_4384 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (fun o => e.convexMeasureDef_64 (B o)) (fun o => e.convexMeasureDef_64 (X o))) h_step_hyp_45136 := by
    intro ω ω' h
    have h1 : h_step_hyp_59412 ω = h_step_hyp_59412 ω' := congrArg Prod.fst h
    have h2 : X ω = X ω' := congrArg Prod.snd h
    exact Prod.ext (h_step_hyp_42380 ω ω' h1) (h_step_hyp_57254 ω ω' h2)
  have matrix_linear_eq_zero_lem_1428 : ∀ α (hα : α ≠ β), MatrixLinearNs370.ConvexMeasureConeNs2 h_step_hyp_59412 ((J' α).Y fun o => B o α) := fun α hα =>
    ConvexMeasureConeNs2.mono ((J' α).toArtinGaloisNs814.fix _ (hBc.1 α)) fun _ _ h => congrFun h ⟨α, hα⟩
  have h_step_hyp_38272 : core_arithmetic_prop_lem_1546 (Finset.univ.erase β) (fun α => (J' α).Y fun o => B' o α) =
      core_arithmetic_prop_lem_1546 (Finset.univ.erase β) (fun α => (J' α).Y fun o => B o α) := by
    unfold core_arithmetic_prop_lem_1546
    congr 1
    refine List.map_congr_left fun α hα => ?_
    have hαβ : α ≠ β := Finset.ne_of_mem_erase (Finset.mem_toList.1 hα)
    have : (fun o => B' o α) = fun o => B o α := funext fun o => core_arithmetic_eq_lem_15842 e π inf_place_fld_8 (B o) (X o) hαβ
    rw [this]
  have split : ∀ (B₀ : towerBound → Box M), MatrixLinearNs1134 B₀ → core_arithmetic_prop_lem_1546 Finset.univ (fun α => (J' α).Y fun o => B₀ o α) =
      (J' β).Y (fun o => B₀ o β) ⊞₂ core_arithmetic_prop_lem_1546 (Finset.univ.erase β) (fun α => (J' α).Y fun o => B₀ o α) := by
    intro B₀ hB₀
    have hc := (convex_measure_iff_lem_316 (E := fun α o => B₀ o α)).1 hB₀
    obtain ⟨K, hK, hxK, -⟩ := convex_measure_mem_lem_294 (W := w.A.toConvexMeasureNs210) hc.2
      (x := fun α => (J' α).Y fun o => B₀ o α) fun α =>
        ⟨(J' α).toArtinGaloisNs814.coreArithmeticDef_824 w (hc.1 α), (J' α).toArtinGaloisNs814.fix _ (hc.1 α)⟩
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ β)]
    exact convex_measure_eq_lem_5106 hK (Finset.notMem_erase β _) fun i _ => hxK i
  set submoduleAbsDef_18 := core_arithmetic_prop_lem_1546 (Finset.univ.erase β) (fun α => (J' α).Y fun o => B o α) with h_step_hyp_41818
  have h_step_hyp_39766 : MatrixLinearNs370.ConvexMeasureConeNs2 h_step_hyp_59412 submoduleAbsDef_18 := (closed_abs_eq_lem_2 h_step_hyp_59412).1.core_arithmetic_prop_lem_1546 fun α hα => matrix_linear_eq_zero_lem_1428 α (Finset.ne_of_mem_erase hα)
  have h_step_hyp_60630 : FilteredRingGrading.integrable_integral_eq_of_tendsto_lem submoduleAbsDef_18 = 0 :=
    convex_measure_eq_zero_lem_466 _ _ fun α _ => (J' α).toArtinGaloisNs814.mean _ (hBc.1 α)
  have h_step_hyp_59320 := convex_measure_eq_lem_3042 (W := w.A.toConvexMeasureNs210) h_step_hyp_5462
  have h_eq_hyp_1238 := convex_measure_eq_lem_3042 (W := w.A.toConvexMeasureNs210) val_fld_108
  have h_step_hyp_23888 : ConvexMeasureConeNs14 (submoduleAbsDef_18 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => e.convexMeasureDef_64 (B o)) :=
    convex_measure_eq_lem_3976 (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, h_step_hyp_60630, h_step_hyp_59320.integrable_integral_eq_of_tendsto_lem, add_zero])
  have h_step_hyp_49000 : MatrixLinearNs370.ConvexMeasureConeNs2 h_step_hyp_59412 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => e.convexMeasureDef_64 (B o)) := ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 h_step_hyp_5462) h_step_hyp_42380
  have h_step_hyp_58702 : MatrixLinearNs370.ConvexMeasureConeNs2 X (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => e.convexMeasureDef_64 (X o)) := ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 val_fld_108) h_step_hyp_57254
  have polynomial_rings_eq_lem_7266 : MatrixLinearNs370.ConvexMeasureConeNs2 X (y₀.Y X) := y₀.fix X hX
  have matrix_linear_le_lem_506 := core_arithmetic_prop_lem_3562 (MvpolyPolyStruct30 := h_step_hyp_59412) (IsArtinGaloisExistsPred224 := X) hind hbx ((J' β).toArtinGaloisNs814.coreArithmeticDef_824 w h_le_hyp_1734)
    ((J' β).toArtinGaloisNs814.fix _ h_le_hyp_1734) (convex_measure_eq_lem_3976 h_step_hyp_60630) h_step_hyp_59320 h_step_hyp_23888 h_step_hyp_39766 h_step_hyp_49000 polynomial_rings_eq_lem_7266 h_step_hyp_58702
  have matrixLinearDef_1088 := core_arithmetic_prop_lem_3562 (MvpolyPolyStruct30 := h_step_hyp_59412) (IsArtinGaloisExistsPred224 := X) h_inj_hyp_40 hbx ((J' β).toArtinGaloisNs814.coreArithmeticDef_824 w h_step_hyp_3522)
    ((J' β).toArtinGaloisNs814.fix _ h_step_hyp_3522) (convex_measure_eq_lem_3976 h_step_hyp_60630) h_step_hyp_59320 h_step_hyp_23888 h_step_hyp_39766 h_step_hyp_49000 polynomial_rings_eq_lem_7266 h_step_hyp_58702
  rw [← (convex_measure_eq_zero_lem_1022 h_step_hyp_51360).1] at matrix_linear_le_lem_506 matrixLinearDef_1088
  have hshift : (fun o => B' o β) = mvpolyPolyDef_12 (fun o => B o β)
      (inf_place_fld_8 ∘ mvpoly_poly_eq_lem_28 (fun o => e.convexMeasureDef_64 (B o)) (fun o => e.convexMeasureDef_64 (X o))) := by
    funext o
    exact zmod_eq_lem_276 e π inf_place_fld_8 (B o) (X o)
  show dist ((core_arithmetic_prop_lem_1546 Finset.univ (fun α => (J' α).Y fun o => B o α) ⊞₂
        (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => e.convexMeasureDef_64 (B o)) ⊞₂
      (y₀.Y X ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => e.convexMeasureDef_64 (X o)))
    ((core_arithmetic_prop_lem_1546 Finset.univ (fun α => (J' α).Y fun o => B' o α) ⊞₂
        (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => e.convexMeasureDef_64 (B' o)) ⊞₂
      (y₀.Y X ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => e.convexMeasureDef_64 (X o))) ≤ _
  simp only [one_smul]
  rw [split B hB, split B' hB', h_step_hyp_38272, hW', matrix_linear_le_lem_506, matrixLinearDef_1088]
  refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
  rw [dist_self, add_zero, dist_comm, hshift]
  refine CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_abs_zmod_lem_6 w (J' β) h_le_hyp_1734 (h_step_hyp_5462.mvpoly_poly_eq_lem_28 val_fld_108)
    (Indep.mono hind (fun _ _ h => h) val_fld_4384) hH inf_place_fld_8 ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ M β := by exact_mod_cast hM
    linarith
  · intro c
    have h4 : (4 : ℝ) ≤ M β := by exact_mod_cast hM
    have prop_fld_1538 : (0 : ℝ) < M β := by linarith
    rw [one_div, inv_mul_cancel₀ prop_fld_1538.ne']
    exact hκ c


end h_step_hyp_57726
end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632.CoreArithmeticStepNs4
