module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureNs1776
public import Proofs.ConvexMeasure.ConvexMeasureNs766ConvexMeasureEq
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs476
public import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
public import Proofs.ConvexMeasure.Chain2ConvexMeasureConePart5
public import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.PolynomialRingsNs52

theorem convex_measure_eq_lem_1276 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {A : towerBound → ∀ α, Γ α} {X : towerBound → ∀ α, Δ α} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X)) :
    (∀ α, MatrixLinearNs1134 fun o => (A o α, X o α)) ∧ CombinatoricsGraphNs454 fun α o => (A o α, X o α) := by
  have hu : MatrixLinearNs1134 (fun o (α : σ) => (A o α, X o α)) :=
    PolynomialRingsNs52.convex_measure_eq_lem_5558 (f := fun p α => (p.1 α, p.2 α))
      (PolynomialRingsNs52.convex_measure_eq_lem_4216
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }) _ h
  exact convex_measure_iff_lem_316.1 hu

theorem convex_measure_eq_of_log_zmod_lem_2 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {N Q : σ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0}
    (hQ : ∀ α, (N α : ℝ) * sc.T ^ 10 ≤ Q α) (h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T / 2)
    (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (ζ : ∀ α, ZmodLogZmodStruct w sc (N α) (st α))
    {B : towerBound → ∀ α, ZMod (Q α)} {W : towerBound → ∀ α, ZMod (N α)} (h_mem_hyp_3230 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B W)) :
    dist (ConvexMeasureNs1988.IsConvexMeasureEqPred134 (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun o => IsZmodZmodEqPred20 (B o) (W o)) ⊞₂
        (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B)
      (ConvexMeasureNs1988.IsConvexMeasureEqPred134 (fun α => (ζ α).toConvexMeasureNs1988) W ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤
      1 / sc.T * √(Fintype.card σ) := by
  obtain ⟨hcu, hci⟩ := convex_measure_eq_lem_1276 h_mem_hyp_3230
  have hB : MatrixLinearNs1134 B := (convex_measure_iff_lem_102.1 h_mem_hyp_3230).1
  have hW : MatrixLinearNs1134 W := (convex_measure_iff_lem_102.1 h_mem_hyp_3230).2.1
  have hWs := (convex_measure_iff_lem_316 (E := fun α o => W o α)).1 hW
  have hBs := (convex_measure_iff_lem_316 (E := fun α o => B o α)).1 hB
  have hF : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B = core_arithmetic_prop_lem_1546 Finset.univ fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => B o α :=
    (artin_galois_eq_lem_10080 w.A hBs.2 fun α => (hBs.1 α).1).symm
  rw [one_smul, hF]
  set h_eq_hyp_9606 : ∀ α, towerBound → ZMod (Q α) × ZMod (N α) := fun α o => (B o α, W o α) with h_step_hyp_7792
  set x : σ → w.A.M.F := fun α => (J α).Y (mvpolyPolyDef_12 (fun o => B o α) (core_arithmetic_iff_lem_206 fun o => W o α)) with hx
  set x' : σ → w.A.M.F := fun α => (ζ α).Y fun o => W o α with hx'
  set f : σ → w.A.M.F := fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => B o α with hf
  have hS : ∀ α, (fun o => IsZmodZmodEqPred20 (B o) (W o) α) = mvpolyPolyDef_12 (fun o => B o α) (core_arithmetic_iff_lem_206 fun o => W o α) := by
    intro α
    funext o
    simp [IsZmodZmodEqPred20, mvpolyPolyDef_12, core_arithmetic_iff_lem_206]
  have matrix_eq_zero_lem_168 : ConvexMeasureNs1988.IsConvexMeasureEqPred134 (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun o => IsZmodZmodEqPred20 (B o) (W o)) = core_arithmetic_prop_lem_1546 Finset.univ x := by
    unfold ConvexMeasureNs1988.IsConvexMeasureEqPred134
    refine congrArg _ (funext fun α => ?_)
    show (J α).Y _ = _
    rw [hS α]
  have IsConvexMeasureExistsPred82 : ConvexMeasureNs1988.IsConvexMeasureEqPred134 (fun α => (ζ α).toConvexMeasureNs1988) W = core_arithmetic_prop_lem_1546 Finset.univ x' := rfl
  rw [matrix_eq_zero_lem_168, IsConvexMeasureExistsPred82]
  have hmem : ∀ α, x α ∈ absDef_476 w.A (h_eq_hyp_9606 α) ∧ x' α ∈ absDef_476 w.A (h_eq_hyp_9606 α) ∧
      f α ∈ absDef_476 w.A (h_eq_hyp_9606 α) := by
    intro α
    have h_eq_hyp_1406 : MatrixLinearNs1134 fun o => B o α := hBs.1 α
    have h_step_hyp_53648 : MatrixLinearNs1134 fun o => W o α := hWs.1 α
    have hind : Indep (fun o => B o α) (core_arithmetic_iff_lem_206 fun o => W o α) :=
      ((convex_measure_iff_lem_102 (E := fun o => B o α) (E' := fun o => W o α)).1 (hcu α)).2.2.mono
        (fun o o' h => h) (fun o o' h => by simp only [core_arithmetic_iff_lem_206, h])
    have h_mvpoly_poly_hyp_42 : MatrixLinearNs1134 (mvpolyPolyDef_12 (fun o => B o α) (core_arithmetic_iff_lem_206 fun o => W o α)) := PlacedTensorLiouville.MatrixLinearNs370.Chain2.zmod_eq_lem_600 h_eq_hyp_1406 hind
    have h_finite_hyp_88 : IsConvexMeasureEqPred184 (mvpolyPolyDef_12 (fun o => B o α) (core_arithmetic_iff_lem_206 fun o => W o α)) (h_eq_hyp_9606 α) := fun o o' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [mvpolyPolyDef_12, core_arithmetic_iff_lem_206]
      rw [h1, h2]
    refine ⟨⟨((J α).fix _ h_mvpoly_poly_hyp_42).mono h_finite_hyp_88, (J α).mean _ h_mvpoly_poly_hyp_42⟩,
      ⟨((ζ α).fix _ h_step_hyp_53648).mono fun o o' h => (Prod.mk.inj h).2, (ζ α).mean _ h_step_hyp_53648⟩,
      ⟨(convex_measure_eq_lem_6708 h_eq_hyp_1406.1).mono fun o o' h => (Prod.mk.inj h).1, ?_⟩⟩
    simpa using ConvexMeasureNs1988.convex_measure_eq_zero_lem_238 (w := w) (1 : ℝ≥0) _ h_eq_hyp_1406
  have hxf : ∀ α, x α ⊞₂ f α ∈ absDef_476 w.A (h_eq_hyp_9606 α) := fun α =>
    ⟨PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506.convex_measure_eq_lem_178 (hmem α).1.1 (hmem α).2.2.1, by
      rw [FilteredRingGrading.convex_measure_eq_lem_1062, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have h_step_hyp_24848 : ∀ α, x' α ⊞₂ f α ∈ absDef_476 w.A (h_eq_hyp_9606 α) := fun α =>
    ⟨PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506.convex_measure_eq_lem_178 (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [FilteredRingGrading.convex_measure_eq_lem_1062, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  rw [(sum_eq_lem_1954 w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    (sum_eq_lem_1954 w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2]
  have hsq := (sum_eq_lem_1954 w.A hci hxf h_step_hyp_24848).1
  have hcell : ∀ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ≤ 1 / sc.T := fun α =>
    (ζ α).cell (Q α) (hQ α) (h_step_hyp_55370 α) (J α) (fun o => B o α) (fun o => W o α) (hcu α)
  have val_fld_2864 : 0 < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have has_deriv_eq_lem_62 : dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => x α ⊞₂ f α) (core_arithmetic_prop_lem_1546 Finset.univ fun α => x' α ⊞₂ f α) ^ 2 ≤
      (1 / sc.T * √(Fintype.card σ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hsq]
    calc ∑ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ^ 2 ≤ ∑ _α : σ, (1 / sc.T) ^ 2 :=
          Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (hcell α) 2
      _ = (1 / sc.T) ^ 2 * Fintype.card σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have h := Real.sqrt_le_sqrt has_deriv_eq_lem_62
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h

theorem convex_measure_le_lem_2108 (hS : IsExpGaloisExistsPred) :
    ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (ζ : ∀ α, ZmodLogZmodStruct w sc (N α) (st α)) (CoreArithmeticNs2996 : ℝ), 2 ≤ CoreArithmeticNs2996 →
      IsConvexMeasureLePred28 e N (|u| * CoreArithmeticNs2996) 1 →
      PolynomialRingsNs52.MatrixLinearExpansionNs (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N) (IsZmodZmodEqPred6 e (fun α => (ζ α).toConvexMeasureNs1988) u)
        (√(Fintype.card σ) * (5 * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + 10 / sc.T)) := by
  refine ⟨10, ?_⟩
  intro w sc g _ _ Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_closed_hyp_32 J u _ ζ CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Z IsConvexMeasureExistsPred82
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_le_hyp_9270 : ∀ α, (N α : ℝ) * sc.T ^ 10 ≤ Q α := h_closed_hyp_32.prop_fld_278
  have h_le_hyp_7574 : ∀ α, (N α : ℝ) * sc.T ^ 8 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) (Nat.cast_nonneg _)) (h_le_hyp_9270 α)
  have h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T / 2 := fun α => (h_closed_hyp_32.log_fld_2 α).trans (by linarith)
  obtain ⟨B', hB', h_step_hyp_62732⟩ := sum_eq_zero_of_submodule_card_lem (∀ α, ZMod (Q α)) IsConvexMeasureExistsPred82.1
  have h_step_hyp_11636 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) := convex_measure_iff_lem_102.2 ⟨hB', IsConvexMeasureExistsPred82, h_step_hyp_62732⟩
  obtain ⟨B, h_mem_hyp_3230, hrel, h_diff_hyp_104⟩ := ConvexMeasureNs766.convex_measure_eq_of_abs_lem_10 w e u h_le_hyp_9586 hT val_fld_2332 h_le_hyp_7574 B' Z h_step_hyp_11636
  have hB : MatrixLinearNs1134 B := (convex_measure_iff_lem_102.1 h_mem_hyp_3230).1
  have h_disjoint_hyp_40 : Indep Z B :=
    ((convex_measure_iff_lem_102.1 h_mem_hyp_3230).2.2.mono (fun o o' h => h) (fun o o' h => (e.wittSubspaceDef_454 u).injective h)).symm
  have hcell : (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z =
      absDef_484 Z (ConvexMeasureNs1988.IsConvexMeasureEqPred134 (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun o => IsZmodZmodEqPred20 (B o) (e.wittSubspaceDef_454 u (Z o))) ⊞₂
        (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') := by
    rw [matrixLinearDef_1364, ConvexMeasureNs1988.convex_measure_eq_lem_4878 _ B' Z h_step_hyp_11636]
    have matrix_linear_exists_lem_288 : (fun o => e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (B' o) (Z o))) = fun o => IsZmodZmodEqPred20 (B o) (e.wittSubspaceDef_454 u (Z o)) :=
      funext hrel
    show absDef_484 Z (ConvexMeasureNs1988.IsConvexMeasureEqPred134 (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun o => e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (B' o) (Z o))) ⊞₂
      (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => B' o) = _
    rw [matrix_linear_exists_lem_288]
  have h_step_hyp_22076 : ConvexMeasureConeNs14 ((IsZmodZmodEqPred6 e (fun α => (ζ α).toConvexMeasureNs1988) u).Y Z) :=
    convex_measure_eq_lem_3976 ((IsZmodZmodEqPred6 e (fun α => (ζ α).toConvexMeasureNs1988) u).mean Z IsConvexMeasureExistsPred82)
  have h_step_hyp_41612 : absDef_484 Z (ConvexMeasureNs1988.IsConvexMeasureEqPred134 (fun α => (ζ α).toConvexMeasureNs1988) (fun o => e.wittSubspaceDef_454 u (Z o)) ⊞₂
      (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) = ConvexMeasureNs1988.IsConvexMeasureEqPred134 (fun α => (ζ α).toConvexMeasureNs1988) (fun o => e.wittSubspaceDef_454 u (Z o)) :=
    ArtinDedekindLSeries.PolynomialRingsNs50.convex_measure_eq_lem_3932 w.A.toConvexMeasureNs210 IsConvexMeasureExistsPred82.1 hB.1 h_disjoint_hyp_40 h_step_hyp_22076 ((IsZmodZmodEqPred6 e (fun α => (ζ α).toConvexMeasureNs1988) u).fix Z IsConvexMeasureExistsPred82) 1
  show dist ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z) ((IsZmodZmodEqPred6 e (fun α => (ζ α).toConvexMeasureNs1988) u).Y Z) ≤ _
  rw [hcell]
  change dist _ (ConvexMeasureNs1988.IsConvexMeasureEqPred134 (fun α => (ζ α).toConvexMeasureNs1988) (fun o => e.wittSubspaceDef_454 u (Z o))) ≤ _
  rw [← h_step_hyp_41612]
  refine (CoreArithmeticNs24.core_arithmetic_le_lem_4532 Z _ _).trans ?_
  have h1 : ∀ P : w.A.M.F, dist (P ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') (P ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤
      dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) := fun P => by
    rw [one_smul, one_smul]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (by rw [dist_self, zero_add])
  have h2 := convex_measure_eq_of_log_zmod_lem_2 h_le_hyp_9270 h_step_hyp_55370 J ζ h_mem_hyp_3230
  refine (dist_triangle _ (ConvexMeasureNs1988.IsConvexMeasureEqPred134 (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun o => IsZmodZmodEqPred20 (B o) (e.wittSubspaceDef_454 u (Z o))) ⊞₂
    (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) _).trans ?_
  refine (add_le_add (h1 _) h2).trans ?_
  have hM := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  have hϖ := Real.sqrt_nonneg (10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996)
  have h5 : 5 / sc.T ≤ 10 / sc.T := div_le_div_of_nonneg_right (by norm_num) val_fld_2864.le
  calc dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) + 1 / sc.T * √(Fintype.card σ)
      ≤ √(Fintype.card σ) * (4 * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + 4 / sc.T) + 1 / sc.T * √(Fintype.card σ) := by
        linarith
    _ = √(Fintype.card σ) * (4 * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + 5 / sc.T) := by ring
    _ ≤ √(Fintype.card σ) * (5 * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + 10 / sc.T) :=
        mul_le_mul_of_nonneg_left (by linarith) hM

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720
