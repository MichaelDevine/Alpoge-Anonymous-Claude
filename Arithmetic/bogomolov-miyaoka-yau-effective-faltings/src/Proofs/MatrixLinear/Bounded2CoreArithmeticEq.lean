import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13
import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIff

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs370
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

namespace CoreArithmeticNs2218

private theorem core_arithmetic_eq_lem_1788 {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    tac_step_4 S (absDef_178 a a) 0 = √2 * tac_step_4 S a 0 := by
  unfold tac_step_4 polynomialRingsDef_1168
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, absDef_178, matrixMatrixDef_4]
  ring

private theorem combinatorics_graph_eq_lem_2310 {τ : Type} [Fintype τ] (Z : τ → convexMeasureDef_52) : MatrixLinearNs2764 Z Z 0 := by
  simp [MatrixLinearNs2764, MatrixLinearNs370.card_abs_prod_le_lem]

private theorem core_arithmetic_prop_lem_3040 {A : ConvexMeasureReductionNs} {𝒜 𝒜' σ σ' : Type} (P : A.CoreArithmeticInjNs2) (w : σ → 𝒜 → A.CoreArithmeticNs16)
    (w' : σ' → 𝒜' → A.CoreArithmeticNs16) (hw : ConvexMeasureNs2250 P w) (hw' : ConvexMeasureNs2250 P w') : ConvexMeasureNs2250 P (absDef_190 w w') := by
  unfold ConvexMeasureNs2250 IsFrame at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (MatrixLinearNs370.AlgClosureLoc6 (P.1 : ℕ))
    (MatrixLinearNs370.AlgClosureLoc6 (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, absDef_190]

private theorem matrix_linear_eq_lem_9544 {R 𝒮 𝒜 σ : Type} [Zero R] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    (fun α => IsAbsPropPred24 w α ∘ Sum.inr) =
      absDef_190 (fun α => w α ∘ Sum.inr) (fun α => w α ∘ Sum.inr) := by
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> rfl

private theorem matrix_linear_eq_lem_2544 {A : ConvexMeasureReductionNs} {𝒮 𝒜 σ : Type} (P : A.CoreArithmeticInjNs2) (w : σ → 𝒮 ⊕ 𝒜 → A.CoreArithmeticNs16)
    (h : ConvexMeasureNs2250 P fun α => w α ∘ Sum.inr) : ConvexMeasureNs2250 P fun α => IsAbsPropPred24 w α ∘ Sum.inr := by
  rw [matrix_linear_eq_lem_9544]
  exact core_arithmetic_prop_lem_3040 P _ _ h h

private theorem matrix_linear_prop_lem_134 {A : ConvexMeasureReductionNs} {𝒮 𝒜 σ : Type} (P : A.CoreArithmeticInjNs2) (w : σ → 𝒮 ⊕ 𝒜 → A.CoreArithmeticNs16)
    (h : ConvexMeasureNs2250 P fun α => w α ∘ Sum.inr) : ConvexMeasureNs2250 P (IsAbsPropPred24 w) := by
  have h2 := matrix_linear_eq_lem_2544 P w h
  unfold ConvexMeasureNs2250 IsFrame at h2 ⊢
  exact LinearIndependent.of_comp
    (LinearMap.funLeft (MatrixLinearNs370.AlgClosureLoc6 (P.1 : ℕ)) (MatrixLinearNs370.AlgClosureLoc6 (P.1 : ℕ)) (Sum.inr : 𝒜 ⊕ 𝒜 → 𝒮 ⊕ 𝒜 ⊕ 𝒜)) h2

private theorem core_arithmetic_eq_lem_9634 {R 𝒮 𝒜 σ : Type} [CommRing R] [Fintype 𝒮] [Fintype 𝒜] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    IsCoreArithmeticPropPred62 (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inl α))))
      w (IsAbsPropPred24 w ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => ?_, fun u => ⟨Sum.elim (fun s => u (.inl s)) (Sum.elim (fun α => u (.inr α)) 0), ?_⟩⟩,
    fun α v => ?_⟩
  · funext l; rcases l with l | l <;> rfl
  · funext l; rcases l with l | l <;> rfl
  · simp [sum_eq_lem_32, Fintype.sum_sum_type, IsAbsPropPred24]

private theorem core_arithmetic_eq_lem_16926 {R 𝒮 𝒜 σ : Type} [CommRing R] [Fintype 𝒮] [Fintype 𝒜] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    IsCoreArithmeticPropPred62 (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
      w (IsAbsPropPred24 w ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => ?_, fun u => ⟨Sum.elim (fun s => u (.inl s)) (Sum.elim 0 (fun α => u (.inr α))), ?_⟩⟩,
    fun α v => ?_⟩
  · funext l; rcases l with l | l <;> rfl
  · funext l; rcases l with l | l <;> rfl
  · simp [sum_eq_lem_32, Fintype.sum_sum_type, IsAbsPropPred24]

end CoreArithmeticNs2218

theorem core_arithmetic_eq_lem_13394 : IsCoreArithmeticEqPred1628 := by
  intro val_fld_2900 transfer val_fld_4502 val_fld_6316 core_arithmetic_eq_lem_6156 A n K hK 𝒮 𝒜 σ _ _ _ _ _ _ Z₀ Z z₀ z I₀ I w a y e i c
    IsConvexMeasureExistsPred82 h_step_hyp_47430 h_le_hyp_14048 h_step_hyp_47868 h_step_hyp_39358 hy hc
  obtain ⟨h_step_hyp_18200, hrep⟩ := hy
  obtain ⟨hComp, -, -, -, -, -, -, h_step_hyp_1422, h_step_hyp_22618, -, -, h_step_hyp_56690, -⟩ := Arithmetic2.E.core_arithmetic_eq_lem_19060
  obtain ⟨V, I'', h_step_hyp_59892, hV⟩ := h_step_hyp_1422 (I₀ ∪ I) z
  have h_lin_indep_not_hyp : ∀ β, DependsOn (Sum.elim Z₀ Z β) ((I₀ ∪ I : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := by
    rintro (s | α)
    · exact (h_le_hyp_14048 s).mono (Finset.coe_subset.2 Finset.subset_union_left)
    · exact (h_step_hyp_47868 α).mono (Finset.coe_subset.2 Finset.subset_union_right)
  have h_step_hyp_41566 : ConvexMeasureNs2086 (Sum.elim Z₀ (Sum.elim Z V)) (Sum.elim z₀ (Sum.elim z z)) 0 := by
    have h := h_step_hyp_22618 (Sum.elim Z₀ Z) (Sum.elim z₀ z) 0 0 V (fun _ _ => 0) z (fun _ => 0) (I₀ ∪ I) I''
      hV h_step_hyp_59892 (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _)) h_lin_indep_not_hyp IsConvexMeasureExistsPred82 (fun _ => le_rfl)
      (by simp [card_abs_prod_le_lem])
    have h2 : ConvexMeasureNs2086 (Sum.elim (Sum.elim Z₀ Z) V) (Sum.elim (Sum.elim z₀ z) z) 0 := by simpa using h
    have h3 := hComp _ _ _ h2 (Equiv.sumAssoc 𝒮 𝒜 𝒜).symm.toEmbedding
    convert h3 using 1 <;> funext x <;> rcases x with s | α | α <;> first | rfl | simp [Equiv.sumAssoc]
  have hZc : ConvexMeasureNs2086 Z z 0 := hComp _ _ _ IsConvexMeasureExistsPred82 Function.Embedding.inr
  obtain ⟨g, h_eq_hyp_9790, hoff⟩ := h_step_hyp_56690 Z V (I ∪ I'') 0
    (fun α => (h_step_hyp_47868 α).mono (Finset.coe_subset.2 Finset.subset_union_left))
    (fun α => (hV.1 α).mono (Finset.coe_subset.2 Finset.subset_union_right))
    (by rw [hV.2]; exact hZc.2)
  have h_step_hyp_22872 : Disjoint I₀ (I ∪ I'') :=
    Finset.disjoint_union_right.2 ⟨h_step_hyp_47430, h_step_hyp_59892.mono_left Finset.subset_union_left⟩
  have h_witt_le_hyp : WittSubspacePointsNs4 I₀ g :=
    MatrixLinearNs370.Renaming.combinatorics_graph_eq_of_disjoint_lem_20 h_eq_hyp_9790 h_step_hyp_22872.symm (MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6710 I₀)
  have core_arithmetic_exists_lem_758 : ∀ s, convex_measure_eq_lem_1760 g (Z₀ s) = Z₀ s := fun s => MatrixLinearNs370.Renaming.combinatorics_graph_eq_of_disjoint_lem_20 h_eq_hyp_9790 h_step_hyp_22872.symm (h_le_hyp_14048 s)
  have h_step_hyp_51354 : ∀ α, DependsOn (Sum.elim Z V α) ((I ∪ I'' : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := by
    rintro (α | α)
    · exact (h_step_hyp_47868 α).mono (Finset.coe_subset.2 Finset.subset_union_left)
    · exact (hV.1 α).mono (Finset.coe_subset.2 Finset.subset_union_right)
  have matrix_linear_exists_of_finrank_matrix_lem : ∀ {τ : Type} [Fintype τ] (X : τ → convexMeasureDef_52), convexMeasureDef_90 1 X = X :=
    fun X => funext fun _ => MatrixLinearNs370.ConvexMeasureNs182.combinatorics_graph_eq_lem_4530 _
  have hQ : c ≤ K.Q ^ 200 := by
    have h_le_hyp_4054 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.prop_fld_278]) (by norm_num)
    omega
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := core_arithmetic_eq_lem_6156 K hK
  have h_step_hyp_13232 : K.ConvexMeasureNs408 c (g • y) := (witt_subspace_eq_of_mvpoly_poly_lem_350.mv g y h_step_hyp_18200.1).2.2.1 c h_step_hyp_18200
  have ht := transfer K.S y (g • y) (witt_subspace_eq_of_mvpoly_poly_lem_350.low c y h_step_hyp_18200 hQ) (witt_subspace_eq_of_mvpoly_poly_lem_350.low c (g • y) h_step_hyp_13232 hQ)
  refine ⟨g, V, I ∪ I'', h_witt_le_hyp, h_step_hyp_22872, h_step_hyp_51354, fun P => CoreArithmeticNs2218.matrix_linear_eq_lem_2544 P w (h_step_hyp_39358 P), h_step_hyp_41566, ⟨?_, ?_⟩,
    CoreArithmeticNs2218.core_arithmetic_eq_lem_1788 K.S a⟩
  · have h := witt_subspace_eq_of_mvpoly_poly_lem_350.box c c y (g • y) h_step_hyp_18200 h_step_hyp_13232 (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (val_fld_2900 K.S).mono ((val_fld_2900 K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.core_arithmetic_le_lem_1576, hK.core_arithmetic_le_lem_5734]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hF := CoreArithmeticNs2218.matrix_linear_prop_lem_134 P w (h_step_hyp_39358 P)
      have mk := val_fld_6316 K.S P (Sum.elim Z₀ Z) w a y e (i * K.π) hP hR
      have hl : K.S.AbelianHeightsLogDerivNs P (Sum.elim Z₀ (Sum.elim Z V)) (IsAbsPropPred24 w ∘ Sum.inl) a y e (i * K.π) := by
        have happ : matrix_linear_exists_lem_20 (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inl α))))
            (Sum.elim Z₀ (Sum.elim Z V)) = Sum.elim Z₀ Z := by
          funext β ω; rcases β with s | α <;> rfl
        have := mk.carry (Sum.elim Z₀ (Sum.elim Z V)) _ _ 1 0 IsConvexMeasureExistsPred82.1
          (by rw [matrix_linear_exists_of_finrank_matrix_lem, happ]; exact CoreArithmeticNs2218.combinatorics_graph_eq_lem_2310 _) (CoreArithmeticNs2218.core_arithmetic_eq_lem_9634 w)
        simpa only [one_smul, sub_zero] using this
      have hr : K.S.AbelianHeightsLogDerivNs P (Sum.elim Z₀ (Sum.elim Z V)) (IsAbsPropPred24 w ∘ Sum.inr) a (g • y) e (i * K.π) := by
        have h_step_hyp_20590 : MatrixLinearNs2764 (convexMeasureDef_90 g (Sum.elim Z₀ Z))
            (matrix_linear_exists_lem_20 (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
              (Sum.elim Z₀ (Sum.elim Z V))) 0 := by
          have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun ω => ∃ β, convexMeasureDef_90 g (Sum.elim Z₀ Z) β ω ≠
              matrix_linear_exists_lem_20 (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
                (Sum.elim Z₀ (Sum.elim Z V)) β ω) = fun ω => ∃ α, convexMeasureDef_90 g Z α ω ≠ V α ω := by
            funext ω
            apply propext
            constructor
            · rintro ⟨s | α, h⟩
              · exact (h (congrFun (core_arithmetic_exists_lem_758 s) ω)).elim
              · exact ⟨α, h⟩
            · rintro ⟨α, h⟩
              exact ⟨.inr α, h⟩
          unfold MatrixLinearNs2764
          rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
          exact hoff
        have := mk.carry (Sum.elim Z₀ (Sum.elim Z V)) _ _ g 0 IsConvexMeasureExistsPred82.1 h_step_hyp_20590 (CoreArithmeticNs2218.core_arithmetic_eq_lem_16926 w)
        simpa only [sub_zero] using this
      have hL : K.S.AbelianHeightsLogDerivNs P (Sum.elim Z₀ (Sum.elim Z V)) (IsAbsPropPred24 w)
          (absDef_178 a (0 : σ × Fin n → ℝ≥0)) y e (i * K.π) := by
        refine ⟨hF, fun E hE => ?_⟩
        rw [((val_fld_4502 K.S P (IsAbsPropPred24 w) E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
          (fun _ _ => rfl) ?_).2]
        · exact hl.2 E hE
        · rintro ⟨α | α, j⟩ hx
          · exact absurd ⟨α, rfl⟩ hx
          · rfl
      have hR' : K.S.AbelianHeightsLogDerivNs P (Sum.elim Z₀ (Sum.elim Z V)) (IsAbsPropPred24 w)
          (absDef_178 (0 : σ × Fin n → ℝ≥0) a) (g • y) e (i * K.π) := by
        refine ⟨hF, fun E hE => ?_⟩
        rw [((val_fld_4502 K.S P (IsAbsPropPred24 w) E hP hF hE.1).sub Sum.inr _ a Sum.inr_injective
          (fun _ _ => rfl) ?_).2]
        · exact hr.2 E hE
        · rintro ⟨α | α, j⟩ hx
          · rfl
          · exact absurd ⟨α, rfl⟩ hx
      have hsum := (val_fld_6316 K.S P _ _ _ y e (i * K.π) hP hL).box _ (g • y) e K.S.mvpoly_poly_eq_lem_4 hR' hd
      have hw : absDef_178 a (0 : σ × Fin n → ℝ≥0) + absDef_178 0 a = absDef_178 a a := by
        funext x
        rcases x with ⟨α | α, j⟩ <;> simp [absDef_178]
      rw [hw] at hsum
      exact (val_fld_6316 K.S P _ _ _ _ _ _ hP hsum).sum_ne_zero_of_abs_lem _ _ _
        (by rw [dist_self]; linarith [hK.core_arithmetic_le_lem_2354]) le_rfl

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
