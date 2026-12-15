module

public import Proofs.ConvexMeasure.MatrixLinearNs370Zmod30
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart18
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart15

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p}

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
theorem convex_measure_eq_of_matrix_zmod_lem_4 {n : ℕ} {E : σ → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ n))) (hg : IsUnit g) : zmodDef_30 W n (fun α => matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E) = zmodDef_30 W n E ∧
      zmodDef_30 W n E = core_arithmetic_prop_lem_1546 (Finset.range n) fun i => IsMvpolyPolyIdealEqZeroPred12 W fun ω α => zmodZmodDef p i (E α ω) :=
  ⟨(convex_measure_eq_of_matrix_zmod_lem E hg).mvpolyPolyDef_418 hE, convex_measure_eq_lem_4892 hE⟩
theorem convex_measure_exists_of_zmod_lem_10 {n : ℕ} {E : σ → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω) {B : WittSubspaceNs122}
    (hB : B.Is fun ω α => E α ω) : ∃ h_step_hyp_16826, FilteredRingGrading.ConvexMeasureShiftNs (zmodDef_30 W n E) h_step_hyp_16826 ∧ (ConvexMeasureConeNs14 (zmodDef_30 W n E) ∧ B.ArtinGaloisNs2186 (zmodDef_30 W n E)) ∧
      (ConvexMeasureConeNs14 h_step_hyp_16826 ∧ B.ArtinGaloisNs2186 h_step_hyp_16826) ∧ (∀ y, B.MatrixLinearNs2764 W y → FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W n E) h_step_hyp_16826 y) ∧
      ∀ i < n, ∀ y, ConvexMeasureConeNs2 (fun ω α => zmodZmodDef_58 p i (E α ω)) y → FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W n E) h_step_hyp_16826 y :=
  convex_measure_exists_lem_414 hE hB
theorem artin_galois_eq_lem_7100 {n : ℕ} {E : σ → towerBound → ZMod (p ^ (n + 1))} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (γ : σ → ℕ → ℝ → ℝ≥0) (hγ : ∀ α i, ConvexMeasureNs1140 p (γ α i))
    (x : σ → W.M.F) (hx : ∀ α, ConvexMeasureConeNs2 (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E) (x α))
    (h : ∀ α, MatrixLinearExpansionNs (matrixDerivDef_4 W (n + 1) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E)) (x α) (convexMeasureDef_818 D (n + 1) (γ α) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E))) (hp : 3 ≤ p) :
    MatrixLinearExpansionNs (zmodDef_30 W (n + 1) E) (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ fun α =>
      core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) fun i => D.zmod_eq_of_measurable_lem_2 (γ α i) (zmodZmodDef_18 i (g α) E)) := by
  have e : ∀ α, (core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) fun i => D.zmod_eq_of_measurable_lem_2 (γ α i) (zmodZmodDef_18 i (g α) E)) =
      convexMeasureDef_818 D (n + 1) (γ α) (IsBijZmodZmodLtPred (g α) E) :=
    fun α => convex_measure_eq_lem_5068 fun i hi => by rw [convex_measure_eq_of_zmod_lem_206 _ _ (Finset.mem_range.1 hi)]
  simpa only [e] using convex_measure_eq_of_matrix_zmod_lem_12 hE hg hγ hx h hp
theorem convex_measure_iff_of_zmod_lem_4 {n : ℕ} {E : σ → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : ConvexMeasureConeNs2 (fun ω β => E (i β) ω) x) (hy : ConvexMeasureConeNs2 (fun ω β => E (i β) ω) y) :
    MatrixLinearExpansionNs (zmodDef_30 W n E) x y ↔ MatrixLinearExpansionNs (zmodDef_30 W n (E ∘ i)) x y := by
  rw [MatrixLinearExpansionNs, MatrixLinearExpansionNs, convex_measure_eq_of_zmod_lem_624 hE i hx hy]
theorem card_integral_le_of_zmod_lem (h : ConvexMeasureNs1122 p η l) {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : ConvexMeasureNs1140 p γ) {q y : ConvexMeasureNs1340 W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (euclid_norm_eq_lem_8 : ∀ L, MatrixLinearNs1134 L → MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) L) (q L) (matrix_linear_le_lem_12 D η l j ϱ γ L))
    (ny : ∀ L, MatrixLinearNs1134 L → MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) L) (y L) (matrix_linear_le_lem_12 D η l j ϱ 0 L)) {E₁ E₂ : towerBound → ZMod (p ^ (j + 1))}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (C : Finset (OnePoint (ZMod p))) (s) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p C (convexMeasureDef_462 q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * absDef_16 η) + ∫ μ, (integrable_lin_indep_eq_zero_of_zmod_lem C).choose μ (γ μ) ∂zmodDef_38 p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * absDef_16 η) + ∫ μ, (integrable_lin_indep_eq_zero_of_zmod_lem C).choose μ (γ μ) ∂zmodDef_38 p ≤
        norm_integral_eq_of_measurable_lem (zmodDef_6 p C (convexMeasureDef_462 q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      MatrixLinearExpansionNs (zmodDef_30 W (j + 1) ![E₁, E₂]) (zmodDef_6 p C (convexMeasureDef_462 q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • zmodZmodDef_196 D η l j E₁ E₂ ⊞₂ zmodDef_230 D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, ConvexMeasureConeNs14 (zmodDef_6 p C (convexMeasureDef_462 q y E₁ E₂) s ⊞₂ t • zmodDef_30 W (j + 1) ![E₁, E₂])) :=
  card_integral_le_of_zmod_lem_2 hE h hγ hq hy euclid_norm_eq_lem_8 ny C s
theorem CoreArithmeticNs3170.convex_measure_eq_of_zmod_lem_534 (h : ConvexMeasureNs1122 p η l) {j : ℕ} {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G) {c ϱ : ℝ≥0} (h_lt_hyp_82 : c ≤ ϱ)
    {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) : exp_le_of_measurable_lem W c (fun E => ϱ • G E) E = c • G E := by
  obtain ⟨E', h₂, ind⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ j)) hE.1
  have h_exp_le_hyp_114 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') := convex_measure_iff_lem_102.2 ⟨hE, h₂, ind.symm⟩
  obtain ⟨hL, h_step_hyp_13374⟩ := ind.symm.wittSubspaceDef_454 hE fun a => Equiv.addRight a
  change MatrixLinearNs1134 fun ω => E ω + E' ω at hL
  change Indep (fun ω => E ω + E' ω) E' at h_step_hyp_13374
  have eqv : Eqv fun E => ϱ • G E := fun g E hE => by rw [smul_comm, hG.convex_measure_eq_lem_1910.eqv g E hE]
  have fix := fun L hL => hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem (E := L) hL
  rw [convex_measure_eq_lem_2370 eqv c h_exp_le_hyp_114]
  obtain ⟨mem, sq, -, -, close⟩ := convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 E).1 (closed_abs_eq_lem_2 E).2 (ϱ • G E' ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω + E' ω)
  have upper : norm_integral_eq_of_measurable_lem (absDef_484 E (ϱ • G E' ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω + E' ω)) ^ 2 ≤
      norm_integral_eq_of_measurable_lem (c • G E) * norm_integral_eq_of_measurable_lem (absDef_484 E (ϱ • G E' ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω + E' ω)) := by
    refine sq.symm.trans_le ?_
    cases j with
    | succ n =>
      have := hG.convex_measure_le_lem_4298 h_exp_le_hyp_114 h h_lt_hyp_82 mem
      rwa [convex_measure_eq_lem_5090 (c • _)] at this
    | zero =>
      have zero : ∀ L, MatrixLinearNs1134 L → G L = 0 := fun L hL => convex_measure_iff_lem_82.1 (by simpa using hG.finrank_abs_zmod_eq_lem h hL)
      have zero' : IsMvpolyPolyIdealEqZeroPred12 W (fun ω => E ω + E' ω) = 0 := by rw [← convex_measure_eq_of_zmod_lem_620 (D := D) hL]; exact convex_measure_eq_zero_lem_830 _
      rw [zero E' h₂, zero E hE, zero', CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_578, convex_measure_iff_lem_362, zero_mul]
  have lower : norm_integral_eq_of_measurable_lem (c • G E) ^ 2 ≤ tensorLiouvilleDef_126 (ϱ • G E' ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω + E' ω) (c • G E) := by
    have matrix_linear_le_lem_2276 : ConvexMeasureStruct116 (MatrixLinearNs1998 D η l j) := convex_measure_eq_lem_2480 fun _ => (ConvexMeasureNs1140.const 1).core_arithmetic_prop_lem_12 (convex_measure_eq_lem_6614 (p := p) η l).1
    have polynomial_rings_eq_lem_3538 := (closed_abs_eq_lem_2 _).1.smul c _ (matrix_linear_le_lem_2276.eqv.polynomial_rings_exists_lem hL)
    have flat : c • G (fun ω => E ω + E' ω) ⊞₂ ϱ • G E' = c • G E ⊞₂ ϱ • G E' := by
      rw [← add_tsub_cancel_of_le h_lt_hyp_82, ← convex_measure_eq_zero_lem_602, ← convex_measure_eq_zero_lem_602, ← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, hG.flat E E' h_exp_le_hyp_114]
    rw [← (hG.convex_measure_eq_of_measurable_lem_2 h hL).1, convex_measure_eq_lem_5054, (convex_measure_eq_lem_3186 h_step_hyp_13374.symm ((hG.convex_measure_eq_lem_1910.coreArithmeticDef_824 _ h₂).smul ϱ)
      ((closed_abs_eq_lem_2 _).1.smul ϱ _ (fix _ h₂)) ((closed_abs_eq_lem_2 _).1.smul c _ (fix _ hL)) polynomial_rings_eq_lem_3538).2, convex_measure_eq_lem_5090 (ϱ • _), flat, convex_measure_eq_lem_500]
    have pos : ∀ u, ConvexMeasureNs956 u → 0 ≤ tensorLiouvilleDef_126 (c • G E) u := fun u hu => by
      rw [convex_measure_eq_lem_1146]
      exact mul_nonneg c.2 (convex_measure_le_lem_1746 hG.convex_measure_eq_lem_1910 hG.flat hE hu)
    have e₁ := convex_measure_le_lem_3684 (c • G E) (c • G E ⊞₂ ϱ • G E') (c • MatrixLinearNs1998 D η l j fun ω => E ω + E' ω)
    have e₂ := convex_measure_le_lem_3684 (c • G E) (c • G E) (ϱ • G E')
    rw [convex_measure_eq_zero_lem_266] at e₂
    linarith [pos _ (polynomial_rings_eq_lem_3538.convex_measure_eq_lem_7594 hL.1), pos _ (((closed_abs_eq_lem_2 _).1.smul ϱ _ (fix _ h₂)).convex_measure_eq_lem_7594 h₂.1)]
  have := close _ ((closed_abs_eq_lem_2 E).1.smul c _ (fix E hE))
  rw [absDef_484] at upper ⊢
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem (c • G E) - norm_integral_eq_of_measurable_lem (proj {y | ConvexMeasureConeNs2 E y} (ϱ • G E' ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω + E' ω)))]
theorem CoreArithmeticNs3170.convex_measure_eq_of_zmod_lem_64 (h : ConvexMeasureNs1122 p η l) {j : ℕ} {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G) {c ϱ : ℝ≥0} (h_lt_hyp_82 : c ≤ ϱ)
    {E : towerBound → ZMod (p ^ (j + 1))} {E' : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    absDef_484 E (c • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => E ω + up p j (E' ω)) ⊞₂ ϱ • G E') = c • convexMeasureDef_394 G E := by
  obtain ⟨h₁, h₂, h₁₂⟩ := convex_measure_iff_lem_102.1 hE
  have split : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ E) (zmodZmodDef_138 p j ∘ E)) :=
    h₁.comp (convex_measure_eq_lem_4216 (Equiv.ofBijective _ (zmod_exists_of_bij_lem j)))
  obtain ⟨u₀, u₁, ind⟩ := convex_measure_iff_lem_102.1 split
  have back : IsConvexMeasureEqPred184 E (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ E) (zmodZmodDef_138 p j ∘ E)) := fun _ _ e => (zmod_exists_of_bij_lem j).1 e
  have polynomial_rings_le_lem_1864 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ E) (zmodZmodDef_138 p j ∘ E)) E := fun _ _ e => by simp [e]
  have h_step_hyp_22402 : Indep (zmodZmodDef_58 p 0 ∘ E) (mvpoly_poly_eq_lem_28 E' (zmodZmodDef_138 p j ∘ E)) :=
    ((h₁₂.symm.mono (fun _ _ e => e) polynomial_rings_le_lem_1864).convex_measure_eq_lem_18 ind).2
  have h_eq_hyp_4506 : Indep (zmodZmodDef_138 p j ∘ E) E' := h₁₂.mono (fun _ _ => congrArg _) fun _ _ e => e
  have hL := (h_eq_hyp_4506.wittSubspaceDef_454 u₁ fun a => Equiv.addRight a).1
  change MatrixLinearNs1134 fun ω => (zmodZmodDef_138 p j ∘ E) ω + E' ω at hL
  have low : IsConvexMeasureEqPred184 (fun ω => (zmodZmodDef_138 p j ∘ E) ω + E' ω) (mvpoly_poly_eq_lem_28 E' (zmodZmodDef_138 p j ∘ E)) := fun _ _ e =>
    congrArg (fun a => a.2 + a.1) e
  have IsArtinGaloisLtPred82 : IsMvpolyPolyIdealEqZeroPred12 W (fun ω => E ω + up p j (E' ω)) = IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ E) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W fun ω => (zmodZmodDef_138 p j ∘ E) ω + E' ω := by
    rw [← (convex_measure_eq_zero_lem_1022 (h_step_hyp_22402.mono (fun _ _ e => e) low)).1]
    refine convex_measure_eq_lem_5488 (fun ω ω' e => (zmod_exists_of_bij_lem j).1 ?_) fun ω ω' e => ?_
    · simp only [matrix_linear_eq_of_zmod_lem_42]
      exact e
    · have := congrArg (fun a => (zmodZmodDef_58 p 0 a, zmodZmodDef_138 p j a)) e
      simp only [matrix_linear_eq_of_zmod_lem_42] at this
      exact this
  have n₀ := (convex_measure_eq_lem_3042 (W := W) u₀.1).smul c
  have f₀ := (closed_abs_eq_lem_2 _).1.smul c _ (convex_measure_eq_lem_6708 (W := W) u₀.1)
  have fL := (closed_abs_eq_lem_2 _).1.smul c _ ((convex_measure_eq_lem_6708 (W := W) hL.1).mono low)
  have mvpolyPolyAbsDef_50 := (closed_abs_eq_lem_2 (mvpoly_poly_eq_lem_28 E' (zmodZmodDef_138 p j ∘ E))).1.smul ϱ _ ((hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem h₂).mono fun _ _ => congrArg Prod.fst)
  have eqv : Eqv fun E => ϱ • G E := fun g E hE => by rw [smul_comm, hG.convex_measure_eq_lem_1910.eqv g E hE]
  rw [IsArtinGaloisLtPred82, convex_measure_eq_lem_5054, ← (convex_measure_eq_lem_3186 h_step_hyp_22402 n₀ f₀ fL mvpolyPolyAbsDef_50).2, convex_measure_eq_lem_4194 back polynomial_rings_le_lem_1864,
    convex_measure_eq_lem_5218 h_step_hyp_22402 (fun _ _ => congrArg Prod.snd) n₀ f₀ ((closed_abs_eq_lem_2 _).1.box _ fL _ mvpolyPolyAbsDef_50), convex_measure_eq_lem_5090 _ (ϱ • _),
    ← convex_measure_eq_lem_2370 eqv c (convex_measure_iff_lem_102.2 ⟨u₁, h₂, h_eq_hyp_4506⟩), hG.convex_measure_eq_of_zmod_lem_534 h h_lt_hyp_82 u₁, convexMeasureDef_394, convex_measure_eq_lem_5054]

end PlacedTensorLiouville.MatrixLinearNs370
