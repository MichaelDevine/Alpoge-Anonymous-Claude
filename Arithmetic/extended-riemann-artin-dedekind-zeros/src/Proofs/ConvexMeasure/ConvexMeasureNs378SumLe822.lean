module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.ConvexMeasureNs1388MatrixLinearNs708
public import Proofs.ConvexMeasure.ConvexMeasureNs1570MatrixLinearExists
public import Proofs.ConvexMeasure.PolynomialRingsNs50ExpExistsPrimePart2
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasure86
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureExp
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs476
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureLt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs378

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188


private theorem sum_le_lem_822 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

private def IsConvexMeasurePropPred20 {σ : Type} {Γ Δ : σ → Type} : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem convex_measure_prop_of_exp_zmod_lem (w : AnalyticZeroFree.CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {Q Q₂ : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (Q₂ α)] {s : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (s α)) (J₂ : ∀ α, w.ConvexMeasureNs1206 sc (Q₂ α) (s α))
    (hQ₂ : ∀ α, 4 * (Q α : ℝ) ≤ sc.τ * Q₂ α) (hcard : ∀ α, (Q₂ α : ℝ) ≤ Real.exp sc.T)
    {Γ : Type} [Fintype Γ] {B : towerBound → ∀ α, ZMod (Q α)} {X : towerBound → Γ} {D : towerBound → ∀ α, ZMod (Q₂ α)}
    (hU : MatrixLinearNs1134 fun ω => (B ω, X ω, D ω)) (ν : Γ → σ → ℤ) {IsMatrixLinearNePred4 : ℝ} (hR : ∀ x α, |(ν x α : ℝ)| ≤ IsMatrixLinearNePred4)
    (val_fld_3994 : ∀ α, IsMatrixLinearNePred4 / Q α ≤ 1 / 8) :
    dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun ω α => B ω α + ((ν (X ω) α : ℤ) : ZMod (Q α))) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D)
      ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₂ α).toArtinGaloisNs814.toConvexMeasureNs1988).Y
          (fun ω α => D ω α + ((((B ω α).val : ℤ) + ν (X ω) α : ℤ) : ZMod (Q₂ α))) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) ≤
      ∑ α, (70 * sc.e + 20 * coreArithmeticDef_620 (2 * (IsMatrixLinearNePred4 / Q α) + 2 * sc.τ) sc.T) := by
  classical
  set A := w.A with hA
  set V : towerBound → ∀ α, ZMod (Q α) := fun ω α => B ω α + ((ν (X ω) α : ℤ) : ZMod (Q α)) with h_step_hyp_56340
  have h_step_hyp_48646 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B (mvpoly_poly_eq_lem_28 X D)) := hU
  have h_step_hyp_18258 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 V (mvpoly_poly_eq_lem_28 X D)) := by
    have := MatrixLinearNs1134.matrix_linear_eq_lem_2346 h_step_hyp_48646 (fun p : Γ × (∀ α, ZMod (Q₂ α)) => fun α => ((ν p.1 α : ℤ) : ZMod (Q α)))
    exact this
  obtain ⟨hV, hXD, h_step_hyp_12288⟩ := (convex_measure_iff_lem_102).1 h_step_hyp_18258
  obtain ⟨hX, hD, h_step_hyp_5424⟩ := (convex_measure_iff_lem_102).1 hXD
  have h_step_hyp_1132 : Indep V D := h_step_hyp_12288.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h; exact h.2)
  have h_step_hyp_26468 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 V D) := (convex_measure_iff_lem_102).2 ⟨hV, hD, h_step_hyp_1132⟩
  have h_eq_hyp_4536 : MatrixLinearNs1134 fun ω α => (V ω α, D ω α) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_26468 (IsConvexMeasurePropPred20 (Γ := fun α => ZMod (Q α)) (Δ := fun α => ZMod (Q₂ α)))
  obtain ⟨h_step_hyp_60642, h_step_hyp_19524⟩ := (convex_measure_iff_lem_316 (E := fun α ω => (V ω α, D ω α))).1 h_eq_hyp_4536
  have h_step_hyp_53682 : ∀ α, MatrixLinearNs1134 fun ω => V ω α := fun α => ((convex_measure_iff_lem_102).1 (h_step_hyp_60642 α)).1
  have h_step_hyp_12852 : ∀ α, MatrixLinearNs1134 fun ω => D ω α := fun α => ((convex_measure_iff_lem_102).1 (h_step_hyp_60642 α)).2.1
  have h_step_hyp_37252 : ∀ α, Indep (fun ω => V ω α) (fun ω => D ω α) := fun α => ((convex_measure_iff_lem_102).1 (h_step_hyp_60642 α)).2.2
  have h_step_hyp_37252 : ∀ α, Indep (fun ω => V ω α) (fun ω => D ω α) := fun α => ((convex_measure_iff_lem_102).1 (h_step_hyp_60642 α)).2.2
  have h_eq_hyp_4562 : CombinatoricsGraphNs454 fun α ω => D ω α := ((convex_measure_iff_lem_316 (E := fun α ω => D ω α)).1 hD).2
  have hB : MatrixLinearNs1134 B := ((convex_measure_iff_lem_102).1 h_step_hyp_48646).1
  have h_eq_hyp_1406 : ∀ α, MatrixLinearNs1134 fun ω => B ω α := fun α => ((convex_measure_iff_lem_316 (E := fun α ω => B ω α)).1 hB).1 α
  have h_step_hyp_6012 : Indep B (mvpoly_poly_eq_lem_28 X D) := ((convex_measure_iff_lem_102).1 h_step_hyp_48646).2.2
  set h_zmod_hyp_12 : ∀ α, towerBound → ZMod (Q₂ α) := fun α ω => D ω α + ((((V ω α).val : ℤ)) : ZMod (Q₂ α)) with h_step_hyp_20666
  set h_zmod_hyp_16 : ∀ α, towerBound → ZMod (Q₂ α) := fun α ω => D ω α + ((((B ω α).val : ℤ) + ν (X ω) α : ℤ) : ZMod (Q₂ α))
    with h_step_hyp_24376
  have h_step_hyp_53648 : ∀ α, MatrixLinearNs1134 (h_zmod_hyp_12 α) := by
    intro α
    have hp : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => D ω α) (fun ω => V ω α)) := (convex_measure_iff_lem_102).2 ⟨h_step_hyp_12852 α, h_step_hyp_53682 α, (h_step_hyp_37252 α).symm⟩
    exact MatrixLinearNs1134.computable_eq_lem_10 (MatrixLinearNs1134.matrix_linear_eq_lem_2346 hp (fun v : ZMod (Q α) => (((v.val : ℤ)) : ZMod (Q₂ α))))
  have h_step_hyp_32504 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 D (mvpoly_poly_eq_lem_28 B X)) := by
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_48646
      (Equiv.mk (fun p => (p.2.2, (p.1, p.2.1))) (fun p => (p.2.1, (p.2.2, p.1))) (fun _ => rfl) (fun _ => rfl) :
        ((∀ α, ZMod (Q α)) × Γ × (∀ α, ZMod (Q₂ α))) ≃ ((∀ α, ZMod (Q₂ α)) × (∀ α, ZMod (Q α)) × Γ))
  have h_step_hyp_1736 : ∀ α, MatrixLinearNs1134 (h_zmod_hyp_16 α) := by
    have h1 := MatrixLinearNs1134.computable_eq_lem_10 (MatrixLinearNs1134.matrix_linear_eq_lem_2346 h_step_hyp_32504 (fun p : (∀ α, ZMod (Q α)) × Γ =>
      fun α => ((((p.1 α).val : ℤ) + ν p.2 α : ℤ) : ZMod (Q₂ α))))
    exact fun α => ((convex_measure_iff_lem_316 (E := fun α ω => h_zmod_hyp_16 α ω)).1 h1).1 α
  have hunit : ∀ α, dist ((J₂ α).Y (h_zmod_hyp_12 α) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (fun ω => D ω α))
      ((J α).Y (fun ω => V ω α) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (fun ω => D ω α)) ≤ 50 * sc.e := by
    intro α
    have h_step_hyp_9514 : Indep (fun ω => D ω α) (fun ω => V ω α) := (h_step_hyp_37252 α).symm
    have h_step_hyp_6612 : Indep (fun ω => D ω α) (core_arithmetic_iff_lem_206 fun ω => V ω α) :=
      h_step_hyp_9514.mono (fun _ _ h => h) (fun ω ω' h => by simp only [core_arithmetic_iff_lem_206, h])
    have h_step_hyp_11076 : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    refine ArtinDedekindLSeries.PolynomialRingsNs50.convex_measure_prop_of_exp_coprime_lem w (J₂ α) (J α) (CoreArithmeticNs3504 := 1) le_rfl (fun P _ => Nat.coprime_one_left _)
      (h_step_hyp_12852 α).1 (by simpa [ZMod.card] using hcard α) (h_step_hyp_53682 α) (h_step_hyp_37252 α)
      (fun d : ZMod (Q₂ α) => ((d.val : ℕ) : ℤ)) (h_step_hyp_53648 α) ?_
    have h_eq_hyp_636 := convex_measure_ne_lem_50 (X := fun ω => D ω α) (V := core_arithmetic_iff_lem_206 fun ω => V ω α) (h_step_hyp_12852 α) h_step_hyp_6612 (m := Q α) (fun ω => by
      have h1 : (((V ω α).val : ℕ) : ℝ) < Q α := by exact_mod_cast ZMod.val_lt (V ω α)
      simp only [core_arithmetic_iff_lem_206]
      rw [abs_of_nonneg (by positivity)]
      push_cast
      exact h1.le)
    have hle : (Q α : ℝ) / Q₂ α ≤ sc.τ / 4 := by
      rw [div_le_div_iff₀ h_step_hyp_11076 (by norm_num)]
      linarith [hQ₂ α]
    refine le_trans (le_of_eq ?_) (h_eq_hyp_636.trans hle)
    simp [core_arithmetic_iff_lem_206, h_zmod_hyp_12, mvpolyPolyDef_12]
  have h_step_hyp_30140 : ∀ α, dist ((J₂ α).Y (h_zmod_hyp_12 α)) ((J₂ α).Y (h_zmod_hyp_16 α)) ≤
      20 * sc.e + 20 * coreArithmeticDef_620 (2 * (IsMatrixLinearNePred4 / Q α) + 2 * sc.τ) sc.T := by
    intro α
    refine CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_176 w (J₂ α) (J₂ α) (h_step_hyp_53648 α) (h_step_hyp_1736 α) (by linarith [val_fld_3994 α]) ?_
    have h_le_hyp_8808 : Indep (fun ω => B ω α) (fun ω => ν (X ω) α) :=
      h_step_hyp_6012.mono (fun ω ω' h => by rw [h]) (fun ω ω' h => by
        simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h; rw [h.1])
    have h_eq_hyp_636 := convex_measure_ne_lem_50 (X := fun ω => B ω α) (V := fun ω => ν (X ω) α) (h_eq_hyp_1406 α) h_le_hyp_8808 (m := IsMatrixLinearNePred4)
      (fun ω => hR (X ω) α)
    refine le_trans ?_ h_eq_hyp_636
    unfold card_abs_prod_le_lem
    refine measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro coeff_ne_zero_of_val_lem
    apply hω
    have hne' : (((mvpolyPolyDef_12 (fun ω => B ω α) (fun ω => ν (X ω) α) ω).val : ℤ)) = ((B ω α).val : ℤ) + ν (X ω) α := coeff_ne_zero_of_val_lem
    have h_step_hyp_848 : h_zmod_hyp_12 α ω = h_zmod_hyp_16 α ω := by
      show D ω α + ((((V ω α).val : ℤ)) : ZMod (Q₂ α)) =
        D ω α + ((((B ω α).val : ℤ) + ν (X ω) α : ℤ) : ZMod (Q₂ α))
      rw [← hne']
      rfl
    show (((h_zmod_hyp_12 α ω).val : ℤ)) = ((h_zmod_hyp_16 α ω).val : ℤ)
    rw [h_step_hyp_848]
  have h_step_hyp_26700 : ∀ α, (J α).Y (fun ω => V ω α) ∈ AnalyticZeroFree.absDef_476 A (fun ω => (V ω α, D ω α)) := fun α =>
    ⟨ConvexMeasureConeNs2.mono ((J α).fix _ (h_step_hyp_53682 α)) (fun ω ω' h => congrArg Prod.fst h), (J α).mean _ (h_step_hyp_53682 α)⟩
  have h_step_hyp_24150 : ∀ α, (J₂ α).Y (h_zmod_hyp_12 α) ∈ AnalyticZeroFree.absDef_476 A (fun ω => (V ω α, D ω α)) := fun α =>
    ⟨ConvexMeasureConeNs2.mono ((J₂ α).fix _ (h_step_hyp_53648 α)) (fun ω ω' h => by
      have h1 : V ω α = V ω' α := congrArg Prod.fst h
      have h2 : D ω α = D ω' α := congrArg Prod.snd h
      simp only [h_zmod_hyp_12, h1, h2]), (J₂ α).mean _ (h_step_hyp_53648 α)⟩
  have h_step_hyp_31140 : ∀ α, IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (fun ω => D ω α) ∈ AnalyticZeroFree.absDef_476 A (fun ω => (V ω α, D ω α)) := fun α =>
    ⟨ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (h_step_hyp_12852 α).1) (fun ω ω' h => congrArg Prod.snd h),
      ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_eq_zero_lem_636 (w := w) _ (h_step_hyp_12852 α).1⟩
  have h_finite_hyp_38 : IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D = core_arithmetic_prop_lem_1546 Finset.univ fun α => IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 fun ω => D ω α :=
    (AnalyticZeroFree.artin_galois_eq_lem_10080 A h_eq_hyp_4562 (fun α => (h_step_hyp_12852 α).1)).symm
  have h_step_hyp_15146 := (AnalyticZeroFree.sum_eq_lem_1954 A h_step_hyp_19524 h_step_hyp_26700 h_step_hyp_31140).2
  have h_step_hyp_3286 := (AnalyticZeroFree.sum_eq_lem_1954 A h_step_hyp_19524 h_step_hyp_24150 h_step_hyp_31140).2
  change dist (core_arithmetic_prop_lem_1546 Finset.univ (fun α => (J α).Y fun ω => V ω α) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D)
    (core_arithmetic_prop_lem_1546 Finset.univ (fun α => (J₂ α).Y (h_zmod_hyp_16 α)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) ≤ _
  have h1 : dist (core_arithmetic_prop_lem_1546 Finset.univ (fun α => (J α).Y fun ω => V ω α) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D)
      (core_arithmetic_prop_lem_1546 Finset.univ (fun α => (J₂ α).Y (h_zmod_hyp_12 α)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) ≤ ∑ α : σ, 50 * sc.e := by
    rw [h_finite_hyp_38, h_step_hyp_15146, h_step_hyp_3286]
    refine (sum_le_lem_822 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [dist_comm]
    exact hunit α
  have h2 : dist (core_arithmetic_prop_lem_1546 Finset.univ (fun α => (J₂ α).Y (h_zmod_hyp_12 α)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D)
      (core_arithmetic_prop_lem_1546 Finset.univ (fun α => (J₂ α).Y (h_zmod_hyp_16 α)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 D) ≤
      ∑ α, (20 * sc.e + 20 * coreArithmeticDef_620 (2 * (IsMatrixLinearNePred4 / Q α) + 2 * sc.τ) sc.T) := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact (sum_le_lem_822 _ _ _).trans (Finset.sum_le_sum fun α _ => h_step_hyp_30140 α)
  calc _ ≤ _ := dist_triangle _ _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      ring


private theorem convex_measure_eq_zero_lem_462 {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] {Γ Δ : Type} {Z : towerBound → Γ}
    {Z' : towerBound → Δ} (h : Indep Z Z') {N u : W.M.F} (hN : ConvexMeasureConeNs14 N) (h_step_hyp_60142 : ConvexMeasureConeNs2 Z N) (hu : ConvexMeasureConeNs2 Z' u) : tensorLiouvilleDef_126 N u = 0 := by
  have e := CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 h hN h_step_hyp_60142 (PlacedTensorLiouville.MatrixLinearNs370.Chain2.zmod_eventually_lem_12 Z') hu
  rwa [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_578] at e

private theorem sum_eq_lem_1196 (A : MatrixLinearNs110) {κ : Type} [Fintype κ] {Γ : κ → Type} {h_eq_hyp_9606 : ∀ k, towerBound → Γ k}
    (hX : CombinatoricsGraphNs454 h_eq_hyp_9606) {x : κ → A.M.F} (hx : ∀ k, x k ∈ AnalyticZeroFree.absDef_476 A (h_eq_hyp_9606 k)) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ x) ^ 2 = ∑ k, norm_integral_eq_of_measurable_lem (x k) ^ 2 := by
  have h0 : ∀ k, (0 : A.M.F) ∈ AnalyticZeroFree.absDef_476 A (h_eq_hyp_9606 k) := fun k => ⟨PlacedTensorLiouville.MatrixLinearNs370.Chain2.zmod_eventually_lem_12 _, FilteredRingGrading.convex_measure_eq_zero_lem_854⟩
  have e := (AnalyticZeroFree.sum_eq_lem_1954 A hX hx h0).1
  rw [PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878.convex_measure_eq_zero_lem_176 (fun _ _ => rfl)] at e
  exact e

private theorem sum_mem_lem_946 (A : MatrixLinearNs110) {κ : Type} [Fintype κ] {Γ : κ → Type} {h_eq_hyp_9606 : ∀ k, towerBound → Γ k}
    (hX : CombinatoricsGraphNs454 h_eq_hyp_9606) {x f : κ → A.M.F} (hx : ∀ k, x k ∈ AnalyticZeroFree.absDef_476 A (h_eq_hyp_9606 k))
    (hf : ∀ k, f k ∈ AnalyticZeroFree.absDef_476 A (h_eq_hyp_9606 k)) :
    tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ f) = ∑ k, tensorLiouvilleDef_126 (x k) (f k) := by
  have hxf : ∀ k, x k ⊞₂ f k ∈ AnalyticZeroFree.absDef_476 A (h_eq_hyp_9606 k) :=
    fun k => (AnalyticZeroFree.core_arithmetic_mem_lem_642 A (h_eq_hyp_9606 k)).box (x k) (hx k) (f k) (hf k)
  have e1 := convex_measure_le_lem_3988 (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ f)
  rw [(AnalyticZeroFree.sum_eq_lem_1954 A hX hx hf).2, sum_eq_lem_1196 A hX hxf, sum_eq_lem_1196 A hX hx, sum_eq_lem_1196 A hX hf] at e1
  have e2 : ∀ k, norm_integral_eq_of_measurable_lem (x k ⊞₂ f k) ^ 2 = norm_integral_eq_of_measurable_lem (x k) ^ 2 + norm_integral_eq_of_measurable_lem (f k) ^ 2 + 2 * tensorLiouvilleDef_126 (x k) (f k) :=
    fun k => convex_measure_le_lem_3988 _ _
  simp only [e2, Finset.sum_add_distrib, ← Finset.mul_sum] at e1
  linarith

theorem convex_measure_prop_of_zmod_lem_72 (w : AnalyticZeroFree.CombinatoricsGraphNs232) {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {N : ℕ} [NeZero N] (F : ∀ α, ConvexMeasureNs1988 w (ZMod (Q α))) {Γ : Type} [Fintype Γ]
    {B : towerBound → ∀ α, ZMod (Q α)} {E : towerBound → Γ} {Ξ : towerBound → σ → ZMod N} (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B (mvpoly_poly_eq_lem_28 E Ξ)))
    (ν : Γ → σ → ℤ) {o : ℝ}
    (h_step_hyp_22042 : ∀ α (B₀ : towerBound → ZMod (Q α)) (X₀ : towerBound → ZMod N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B₀ X₀) →
      tensorLiouvilleDef_126 ((F α).Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X₀))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀) ≤ o) :
    tensorLiouvilleDef_126 ((ConvexMeasureNs1988.coreArithmeticDef_34 F).Y (fun ω α => B ω α + ((ν (E ω) α + ((Ξ ω α).val : ℤ) : ℤ) : ZMod (Q α))))
      (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤ Fintype.card σ * o := by
  classical
  set constantZero : towerBound → ∀ α, ZMod (Q α) := fun ω α => B ω α + ((ν (E ω) α : ℤ) : ZMod (Q α)) with h_step_hyp_1038
  have h_step_hyp_30892 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 constantZero (mvpoly_poly_eq_lem_28 E Ξ)) :=
    MatrixLinearNs1134.matrix_linear_eq_lem_2346 hU (fun p : Γ × (σ → ZMod N) => fun α => ((ν p.1 α : ℤ) : ZMod (Q α)))
  obtain ⟨hB0, h_step_hyp_32244, h_step_hyp_46896⟩ := (convex_measure_iff_lem_102).1 h_step_hyp_30892
  obtain ⟨hE, h_step_hyp_60028, h_step_hyp_15396⟩ := (convex_measure_iff_lem_102).1 h_step_hyp_32244
  obtain ⟨hB, -, hBi⟩ := (convex_measure_iff_lem_102).1 hU
  have h_step_hyp_35208 : Indep B E := hBi.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h; exact h.1)
  have h_step_hyp_36470 : Indep constantZero E := h_step_hyp_46896.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h; exact h.1)
  have h_step_hyp_4408 : Indep E (mvpoly_poly_eq_lem_28 constantZero Ξ) := (Indep.convex_measure_eq_lem_18 h_step_hyp_46896 h_step_hyp_15396).2
  have h_step_hyp_2870 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 constantZero Ξ) := (convex_measure_iff_lem_102).2 ⟨hB0, h_step_hyp_60028, h_step_hyp_46896.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h; exact h.2)⟩
  let e : (∀ α, ZMod (Q α)) × (σ → ZMod N) ≃ ∀ α, ZMod (Q α) × ZMod N :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hZU : MatrixLinearNs1134 (fun ω α => ((fun α ω => (constantZero ω α, Ξ ω α)) : ∀ α, towerBound → ZMod (Q α) × ZMod N) α ω) :=
    PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_2870 e
  obtain ⟨h_step_hyp_26140, h_step_hyp_47868⟩ := convex_measure_iff_lem_316.1 hZU
  obtain ⟨h_step_hyp_39784, h_step_hyp_51872⟩ := convex_measure_iff_lem_316.1 (show MatrixLinearNs1134 (fun ω α => ((fun α ω => constantZero ω α) : ∀ α, towerBound → ZMod (Q α)) α ω)
    from hB0)
  set V : towerBound → ∀ α, ZMod (Q α) := fun ω α => B ω α + ((ν (E ω) α + ((Ξ ω α).val : ℤ) : ℤ) : ZMod (Q α)) with h_step_hyp_56340
  set x : σ → w.A.M.F := fun α => (F α).Y (mvpolyPolyDef_12 (fun ω => constantZero ω α) (core_arithmetic_iff_lem_206 (fun ω => Ξ ω α))) with h_step_hyp_6264
  set f : σ → w.A.M.F := fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => constantZero ω α) with h_step_hyp_24744
  have h_step_hyp_53082 : V = fun ω => constantZero ω + (fun α => (((Ξ ω α).val : ℤ) : ZMod (Q α))) := by
    funext ω α
    simp only [h_step_hyp_56340, h_step_hyp_1038, Pi.add_apply]
    push_cast
    ring
  have hVU : MatrixLinearNs1134 V := by
    rw [h_step_hyp_53082]
    exact MatrixLinearNs1134.computable_eq_lem_10 (MatrixLinearNs1134.matrix_linear_eq_lem_2346 h_step_hyp_2870 (fun ξ : σ → ZMod N => fun α => (((ξ α).val : ℤ) : ZMod (Q α))))
  have matrix_linear_exists_lem_288 : (ConvexMeasureNs1988.coreArithmeticDef_34 F).Y V = core_arithmetic_prop_lem_1546 Finset.univ x := by
    show ConvexMeasureNs1988.IsConvexMeasureEqPred134 F V = _
    unfold ConvexMeasureNs1988.IsConvexMeasureEqPred134
    refine convex_measure_eq_lem_5068 (fun α _ => ?_)
    simp only [h_step_hyp_6264]
    congr 1
    funext ω
    simp only [h_step_hyp_56340, h_step_hyp_1038, mvpolyPolyDef_12, core_arithmetic_iff_lem_206]
    push_cast
    ring
  have h_coeff_eq_hyp_48 : ∀ α, MatrixLinearNs1134 (mvpolyPolyDef_12 (fun ω => constantZero ω α) (core_arithmetic_iff_lem_206 (fun ω => Ξ ω α))) := fun α =>
    MatrixLinearNs1134.computable_eq_lem_10 (MatrixLinearNs1134.matrix_linear_eq_lem_2346 (h_step_hyp_26140 α) (fun ξ : ZMod N => ((ξ.val : ℤ) : ZMod (Q α))))
  have hx : ∀ α, x α ∈ AnalyticZeroFree.absDef_476 w.A (fun ω => (constantZero ω α, Ξ ω α)) := fun α =>
    ⟨ConvexMeasureConeNs2.mono ((F α).fix _ (h_coeff_eq_hyp_48 α)) (fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      simp only [mvpolyPolyDef_12, core_arithmetic_iff_lem_206, h.1, h.2]), (F α).mean _ (h_coeff_eq_hyp_48 α)⟩
  have hf : ∀ α, f α ∈ AnalyticZeroFree.absDef_476 w.A (fun ω => (constantZero ω α, Ξ ω α)) := fun α =>
    ⟨ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (h_step_hyp_39784 α).1) (fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      exact h.1), ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_eq_zero_lem_636 _ (h_step_hyp_39784 α).1⟩
  have h_ne_zero_hyp_592 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 constantZero = core_arithmetic_prop_lem_1546 Finset.univ f :=
    (AnalyticZeroFree.artin_galois_eq_lem_10080 w.A h_step_hyp_51872 (fun α => (h_step_hyp_39784 α).1)).symm
  have h_step_hyp_61296 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 constantZero Ξ) ((ConvexMeasureNs1988.coreArithmeticDef_34 F).Y V) := ConvexMeasureConeNs2.mono ((ConvexMeasureNs1988.coreArithmeticDef_34 F).fix V hVU) (fun ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    simp only [h_step_hyp_53082, h.1, h.2])
  have h1 : tensorLiouvilleDef_126 ((ConvexMeasureNs1988.coreArithmeticDef_34 F).Y V) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) + tensorLiouvilleDef_126 ((ConvexMeasureNs1988.coreArithmeticDef_34 F).Y V) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 E) ≤
      tensorLiouvilleDef_126 ((ConvexMeasureNs1988.coreArithmeticDef_34 F).Y V) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B E)) := by
    rw [(convex_measure_eq_zero_lem_1022 h_step_hyp_35208).1]
    exact CoreArithmeticNs3666.convex_measure_le_lem_3684 _ _ _
  have h2 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B E) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 constantZero E) := by
    refine convex_measure_eq_lem_5488 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
      refine ⟨?_, h.2⟩
      funext α
      have h' := congrFun h.1 α
      simp only [h_step_hyp_1038, h.2] at h'
      exact add_right_cancel h'
    · simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
      refine ⟨?_, h.2⟩
      funext α
      simp only [h_step_hyp_1038, h.1, h.2]
  have h3 : tensorLiouvilleDef_126 ((ConvexMeasureNs1988.coreArithmeticDef_34 F).Y V) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 constantZero E)) =
      tensorLiouvilleDef_126 ((ConvexMeasureNs1988.coreArithmeticDef_34 F).Y V) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 constantZero) := by
    rw [(convex_measure_eq_zero_lem_1022 h_step_hyp_36470).1, convex_measure_eq_lem_500, convex_measure_eq_lem_5090, convex_measure_eq_lem_500 ((ConvexMeasureNs1988.coreArithmeticDef_34 F).Y V)]
    exact CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 h_step_hyp_4408 (convex_measure_eq_lem_3042 hE.1) (convex_measure_eq_lem_6708 hE.1)
      (ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 hB0.1) (fun ω ω' h => by simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h; exact h.1)) h_step_hyp_61296
  have h4 : tensorLiouvilleDef_126 ((ConvexMeasureNs1988.coreArithmeticDef_34 F).Y V) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 E) = 0 := by
    rw [convex_measure_eq_lem_500]
    exact convex_measure_eq_zero_lem_462 h_step_hyp_4408 (convex_measure_eq_lem_3042 hE.1) (convex_measure_eq_lem_6708 hE.1) h_step_hyp_61296
  have h5 : tensorLiouvilleDef_126 ((ConvexMeasureNs1988.coreArithmeticDef_34 F).Y V) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 constantZero) = ∑ α, tensorLiouvilleDef_126 (x α) (f α) := by
    rw [matrix_linear_exists_lem_288, h_ne_zero_hyp_592]
    exact sum_mem_lem_946 w.A h_step_hyp_47868 hx hf
  have core_arithmetic_eq_lem_23628 : ∑ α, tensorLiouvilleDef_126 (x α) (f α) ≤ ∑ _α : σ, o :=
    Finset.sum_le_sum fun α _ => h_step_hyp_22042 α (fun ω => constantZero ω α) (fun ω => Ξ ω α) (h_step_hyp_26140 α)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at core_arithmetic_eq_lem_23628
  show tensorLiouvilleDef_126 ((ConvexMeasureNs1988.coreArithmeticDef_34 F).Y V) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤ _
  rw [h2, h3, h4] at h1
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs378
