import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290
import Proofs.ConvexMeasure.ConvexMeasureNs878ProdConvexMeasure624
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExists

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

private theorem core_arithmetic_eq_lem_16544 {x : ConvexMeasureNs1340 W j} (hx : ConvexMeasureStruct116 x) : ConvexMeasureStruct116 (x.up (j + 1)) :=
  ⟨hx.eqv.comp (inj_zmod_eq_lem_18 (Nat.le_succ j)), fun _ hE => hx.coreArithmeticDef_824 _ (hE.comp (inj_zmod_eq_lem_18 (Nat.le_succ j)))⟩

private theorem core_arithmetic_eq_lem_25438 (x : ConvexMeasureNs1340 W j) : convexMeasureDef_394 x = pre 1 x := funext fun L => by simp [convexMeasureDef_394, pre]

private theorem core_arithmetic_eq_lem_14786 (x : ConvexMeasureNs1340 W j) : (convexMeasureDef_394 x).up (j + 1 + 1) = convexMeasureDef_394 (x.up (j + 1)) := funext fun L => by
  have low : zmodZmodDef_58 p 0 ∘ zmodZmodDef p (j + 1) ∘ L = zmodZmodDef_58 p 0 ∘ L := funext fun ω => zmod_eq_lem_558 (by omega) (by omega) _
  have high : zmodZmodDef_138 p j ∘ zmodZmodDef p (j + 1) ∘ L = zmodZmodDef p j ∘ zmodZmodDef_138 p (j + 1) ∘ L :=
    funext fun ω => (CombinatoricsGraphVarNs.combinatorics_graph_eq_of_zmod_lem_108 (Nat.le_succ j) _).symm
  simp only [ConvexMeasureNs1340.up, convexMeasureDef_394, low, high]

theorem core_arithmetic_eq_lem_17272 (h_step_hyp_36384 : IsPrimeEqPred74) (h_step_hyp_8612 : IsPrimeEqPred72) : IsPrimeLePred72 := by
  intro p _ _ W _ j l θ R t x q x' hp hsum h
  obtain ⟨⟨IsCombinatoricsGraphLePred60, h_step_hyp_55462, euclid_norm_eq_lem_8⟩, ⟨lx, h_step_hyp_3560, lq⟩, split⟩ := h
  have one : ∀ {k} {y : ConvexMeasureNs1340 W k}, Le y (IsMvpolyPolyIdealEqZeroPred12 W) → Le y fun E => (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W E := fun hy => by simpa using hy
  have h_step_hyp_9448 := h_step_hyp_8612 IsCombinatoricsGraphLePred60 (one lx)
  have h_eq_hyp_6840 := h_step_hyp_8612 h_step_hyp_55462 (one h_step_hyp_3560)
  have convex_measure_prop_of_zmod_lem_244 := h_step_hyp_8612 euclid_norm_eq_lem_8 lq
  have nu := core_arithmetic_eq_lem_16544 h_step_hyp_55462
  refine ⟨⟨core_arithmetic_eq_lem_25438 x ▸ h_step_hyp_9448.1, core_arithmetic_eq_lem_25438 x' ▸ h_eq_hyp_6840.1, convex_measure_prop_of_zmod_lem_244.1⟩, ⟨?_, ?_, convex_measure_prop_of_zmod_lem_244.2.1⟩, ?_⟩
  · rw [core_arithmetic_eq_lem_25438]
    simpa using h_step_hyp_9448.2.1
  · rw [core_arithmetic_eq_lem_25438]
    simpa using h_eq_hyp_6840.2.1
  intro Δ A₁ A₂ Z c hA hi hc
  have all : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ A₁) (zmodZmodDef_58 p 0 ∘ A₂)) (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂))) :=
    (CombinatoricsGraphVarNs.convex_measure_prop_of_bij_lem_18 hA ((zmod_exists_of_bij_lem (j + 1)).prodMap (zmod_exists_of_bij_lem (j + 1)))).comp
      (convex_measure_eq_lem_4216 (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨hN, hB, hNB⟩ := convex_measure_iff_lem_102.1 all
  have h_step_hyp_48534 : Indep (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ A₁) (zmodZmodDef_58 p 0 ∘ A₂)) (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂))) Z :=
    hi.mono (CombinatoricsGraphVarNs.convex_measure_exists_lem_434 (fun a : ZMod (p ^ (j + 1 + 1)) × ZMod (p ^ (j + 1 + 1)) =>
      ((zmodZmodDef_58 p 0 a.1, zmodZmodDef_58 p 0 a.2), (zmodZmodDef_138 p (j + 1) a.1, zmodZmodDef_138 p (j + 1) a.2))) (mvpoly_poly_eq_lem_28 A₁ A₂)) fun _ _ e => e
  have h_step_hyp_28710 := convex_measure_ne_lem_56 hNB h_step_hyp_48534
  have h_step_hyp_11636 := ConvexMeasureNs506.convex_measure_eq_lem_6492 h_step_hyp_48534 (ConvexMeasureNs506.inj_eq_lem_156 _ _)
  have h_step_hyp_44072 : IsConvexMeasureEqPred184 (zmodZmodDef_138 p (j + 1) ∘ A₁) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.fst (congrArg Prod.fst e)
  have h_step_hyp_63404 : IsConvexMeasureEqPred184 (zmodZmodDef_138 p (j + 1) ∘ A₂) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.snd (congrArg Prod.fst e)
  have h_step_hyp_41990 : ∀ (y : ConvexMeasureNs1340 W (j + 1)), ConvexMeasureStruct116 y → ∀ s : ℤ,
      ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂)) Z) (y (mvpolyPolyDef_42 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂) s)) :=
    fun y hy s => (hy.eqv.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hB s)).1).mono (convex_measure_eq_lem_2946 h_step_hyp_44072 h_step_hyp_63404 s)
  have h_eq_hyp_6576 := (nu.eqv.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 hB).2.1).mono h_step_hyp_63404
  have complex_analytic_mem_lem_166 : ∀ v, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂)) Z) (c v) :=
    fun v => (hc v).mono (ConvexMeasureNs506.inj_eq_lem_156 _ _)
  have h_step_hyp_1862 : ∀ v : Fin 3, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂)) Z)
      ((l • x (mvpolyPolyDef_42 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂) (convexMeasureDef_106 v)) ⊞₂ l • x'.up (j + 1) (zmodZmodDef_138 p (j + 1) ∘ A₂)) ⊞₂ c v) :=
    fun v => convex_measure_eq_lem_178 (convex_measure_eq_lem_178 (convex_measure_eq_lem_7566 (h_step_hyp_41990 x IsCombinatoricsGraphLePred60 _) l) (convex_measure_eq_lem_7566 h_eq_hyp_6576 l)) (complex_analytic_mem_lem_166 v)
  have label : ∀ v : Fin 3, (l • convexMeasureDef_394 x (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ l • (convexMeasureDef_394 x').up (j + 1 + 1) A₂) ⊞₂ c v =
      l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ A₁) (zmodZmodDef_58 p 0 ∘ A₂)) ⊞₂
        ((l • x (mvpolyPolyDef_42 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂) (convexMeasureDef_106 v)) ⊞₂ l • x'.up (j + 1) (zmodZmodDef_138 p (j + 1) ∘ A₂)) ⊞₂ c v) := by
    intro v
    rw [core_arithmetic_eq_lem_14786, core_arithmetic_eq_lem_25438, core_arithmetic_eq_lem_25438, ← convex_measure_eq_lem_5054, h_step_hyp_36384 IsCombinatoricsGraphLePred60 (one lx) nu A₁ A₂ hA, one_smul, convex_measure_eq_lem_5054, convex_measure_eq_lem_5054]
    exact (convex_measure_eq_lem_3186 h_step_hyp_28710 ((convex_measure_eq_lem_3042 hN.1).smul l) (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 hN.1) l)
      (convex_measure_eq_lem_178 (convex_measure_eq_lem_7566 (h_step_hyp_41990 x IsCombinatoricsGraphLePred60 _) l) (convex_measure_eq_lem_7566 h_eq_hyp_6576 l)) (complex_analytic_mem_lem_166 v)).2.symm
  have h_eq_hyp_8614 : (IsConvexMeasureLePred26 θ fun v => (l • convexMeasureDef_394 x (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ l • (convexMeasureDef_394 x').up (j + 1 + 1) A₂) ⊞₂ c v) =
      R • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ A₁) (zmodZmodDef_58 p 0 ∘ A₂)) ⊞₂ IsConvexMeasureLePred26 θ fun v =>
        (l • x (mvpolyPolyDef_42 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂) (convexMeasureDef_106 v)) ⊞₂ l • x'.up (j + 1) (zmodZmodDef_138 p (j + 1) ∘ A₂)) ⊞₂ c v := by
    have weight : θ ≤ 3 * l := hsum ▸ le_self_add
    have IsCombinatoricsGraphLtPred14 : 3 * l - θ = R := by rw [← hsum, add_tsub_cancel_left]
    simp only [label]
    rw [IsConvexMeasureLePred26, convex_measure_eq_of_inj_zmod_lem_14 (inj_zmod_mem_lem hp) hN h_step_hyp_28710 h_step_hyp_1862 l 6, Nat.cast_ofNat,
      convex_measure_eq_lem_570 hN h_step_hyp_28710 (convex_measure_prop_of_inj_zmod_lem (inj_zmod_mem_lem hp) h_step_hyp_1862 6) weight, IsCombinatoricsGraphLtPred14]
  have h_step_hyp_58914 : (pre R q (mvpolyPolyDef_42 A₁ A₂ 6) ⊞₂ R • (convexMeasureDef_394 x').up (j + 1 + 1) A₂) ⊞₂ IsConvexMeasureLePred26 θ c =
      R • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ A₁) (zmodZmodDef_58 p 0 ∘ A₂)) ⊞₂
        ((q (mvpolyPolyDef_42 (zmodZmodDef_138 p (j + 1) ∘ A₁) (zmodZmodDef_138 p (j + 1) ∘ A₂) 6) ⊞₂ R • x'.up (j + 1) (zmodZmodDef_138 p (j + 1) ∘ A₂)) ⊞₂ IsConvexMeasureLePred26 θ c) := by
    have matrixDef_808 : R • convexMeasureDef_394 (x'.up (j + 1)) A₂ = pre R (fun E => R • x'.up (j + 1) E) A₂ := by
      simp only [convexMeasureDef_394, pre, convex_measure_eq_lem_5054]
    rw [core_arithmetic_eq_lem_14786, matrixDef_808, h_step_hyp_36384 euclid_norm_eq_lem_8 lq (ConvexMeasureNs878.core_arithmetic_eq_lem_6528 nu R) A₁ A₂ hA 6]
    exact (convex_measure_eq_lem_3186 h_step_hyp_28710 ((convex_measure_eq_lem_3042 hN.1).smul R) (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 hN.1) R)
      (convex_measure_eq_lem_178 (h_step_hyp_41990 q euclid_norm_eq_lem_8 6) (convex_measure_eq_lem_7566 h_eq_hyp_6576 R)) (convex_measure_prop_lem_1080 hp h_step_hyp_28710.2.1 complex_analytic_mem_lem_166 θ)).2.symm
  rw [h_eq_hyp_8614, h_step_hyp_58914]
  exact (pow_le_pow_left₀ dist_nonneg (ConvexMeasureNs1908.core_arithmetic_ne_zero_lem_660 _ _ _) 2).trans (split _ _ Z c hB h_step_hyp_11636 hc)

end Arithmetic2.E.CoreArithmeticNs4020
