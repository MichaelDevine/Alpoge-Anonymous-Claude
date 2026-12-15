module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs440Zmod364
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyArtinGalois72
public import Proofs.ConvexMeasure.AnalyticZeroFreeAbsZmod8
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart23
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs152CombinatoricsGraphLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1962IntegrableMeasurableAbs
public import Proofs.ConvexMeasure.ConvexMeasureNs2200ConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1890

open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs440

private theorem convex_measure_le_lem_3416 {A B : towerBound → Prop} (h : ∀ o, A o → B o) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B :=
  measureReal_mono fun o ho => h o ho

private theorem sum_exists_lem_286 {ι : Type} [Fintype ι] (A : ι → towerBound → Prop) :
    card_abs_prod_le_lem (fun o => ∃ i, A i o) ≤ ∑ i, card_abs_prod_le_lem (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold card_abs_prod_le_lem
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem inj_eq_lem_284 {Γ Δ : Type} (f : Γ → Δ) (Z : towerBound → Γ) : IsConvexMeasureEqPred184 (fun o => f (Z o)) Z :=
  fun ω ω' h => by simp only [h]

private theorem inj_abs_lt_lem_4 {Pl h_step_hyp_49496 σ : Type} (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) : Function.Injective (IsZmodEqPred30 e) := by
  rintro (a | a) (b | b) h <;> simp only [IsZmodEqPred30, Sum.elim_inl, Sum.elim_inr, CombinatoricsGraphPairNs.lo] at h
  · have := e.injective h; simp only [Sum.inl.injEq, Prod.mk.injEq] at this; rw [this.1]
  · exact absurd (e.injective h) (by simp)
  · exact absurd (e.injective h) (by simp)
  · have := e.injective h; simp only [Sum.inr.injEq] at this; rw [this]

private theorem convex_measure_prop_of_matrix_sum_lem {T : ℝ} (hT : 100 ≤ T) {k c : ℕ} (h_cont_hyp_248 : k + 2 ≤ c) :
    2 * T * (T ^ c)⁻¹ ≤ (T ^ k)⁻¹ := by
  have val_fld_5822 : 1 ≤ T := by linarith
  have h_lt_hyp_112 : 0 < T ^ c := by positivity
  have h_le_hyp_9752 : 0 < T ^ k := by positivity
  have hk : T ^ k * T ^ 2 ≤ T ^ c := by rw [← pow_add]; exact pow_le_pow_right₀ val_fld_5822 h_cont_hyp_248
  rw [← div_eq_mul_inv, div_le_iff₀ h_lt_hyp_112]
  calc 2 * T ≤ T ^ 2 := by nlinarith
    _ = (T ^ k)⁻¹ * (T ^ k * T ^ 2) := by field_simp
    _ ≤ (T ^ k)⁻¹ * T ^ c := mul_le_mul_of_nonneg_left hk (by positivity)

private theorem convex_measure_eq_of_zmod_lem_192 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} [NeZero m] {MatrixLinearNs2678 : towerBound → ι → ZMod m} (h_step_hyp_4898 : MatrixLinearNs1134 MatrixLinearNs2678) :
    IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs2678 = core_arithmetic_prop_lem_1546 Finset.univ fun x => IsMvpolyPolyIdealEqZeroPred12 W (fun o => MatrixLinearNs2678 o x) := by
  obtain ⟨hu, hI⟩ := (convex_measure_iff_lem_316 (E := fun x o => MatrixLinearNs2678 o x)).1 h_step_hyp_4898
  have h := zmod_exists_lem_20 W hI fun x => (hu x).1
  simp only [AnalyticZeroFree.coreArithmeticDef_1216, Pi.one_apply, one_smul] at h
  exact h.symm

private theorem convex_measure_prop_of_sum_zmod_lem {K : Type} [Field K] (W : ConvexMeasureNs210 K) {ι : Type} [Fintype ι] [DecidableEq ι]
    {N' q : ι → ℕ} [∀ x, NeZero (N' x)] [∀ x, NeZero (q x)] {m : ℕ} [NeZero m]
    {PolynomialRingsNs1146 : towerBound → ∀ x, ZMod (N' x)} {IsCoreArithmeticEqPred2670 : towerBound → ∀ x, ZMod (q x)} (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 PolynomialRingsNs1146 IsCoreArithmeticEqPred2670))
    {MatrixLinearNs2678 : towerBound → ι → ZMod m} (h_step_hyp_4898 : MatrixLinearNs1134 MatrixLinearNs2678) {τ : ℝ}
    (hE : ∀ x, card_abs_prod_le_lem (fun o => MatrixLinearNs2678 o x ≠ ((IsCoreArithmeticEqPred2670 o x).val : ZMod m)) ≤ τ) (hm : ∀ x, m ≤ q x)
    (h₁ : ∑ x, (m : ℝ) / q x ≤ 1) (h₂ : ∑ x, (τ + (m : ℝ) / q x) ≤ 1) :
    ∃ matrixLinearDef_166 : W.M.F, ConvexMeasureNs956 matrixLinearDef_166 ∧ dist (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 PolynomialRingsNs1146 IsCoreArithmeticEqPred2670)) (IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs2678 ⊞₂ matrixLinearDef_166) ≤
      2 * artinGaloisDef_72 (∑ x, (m : ℝ) / q x) (Real.log (Fintype.card (∀ x, ZMod (q x)))) +
      2 * artinGaloisDef_72 (∑ x, (τ + (m : ℝ) / q x)) (Real.log (Fintype.card (ι → ZMod m))) := by
  obtain ⟨h_step_hyp_21332, h_ne_zero_hyp_2002, h_disjoint_hyp_40⟩ := convex_measure_iff_lem_102.1 hU
  obtain ⟨h_mvpoly_poly_hyp_118, Qh, h_le_hyp_1350, h_step_hyp_26658, h_coeff_eq_hyp_48⟩ := zmod_exists_lem_30 (X := fun x o => IsCoreArithmeticEqPred2670 o x) h_ne_zero_hyp_2002 h_step_hyp_21332.1 h_disjoint_hyp_40.symm hm
  set F : towerBound → ι → ZMod m := fun o x => h_mvpoly_poly_hyp_118 x o with h_step_hyp_33128
  set MatrixLinearNs972 : towerBound → ∀ x, Fin (q x / m) := fun o x => Qh x o with h_step_hyp_32120
  let artin_galois_eq_of_mvpoly_poly_lem_324 : (∀ x, ZMod m × Fin (q x / m)) ≃ (ι → ZMod m) × (∀ x, Fin (q x / m)) :=
    { toFun := fun f => (fun x => (f x).1, fun x => (f x).2)
      invFun := fun p x => (p.1 x, p.2 x)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_eq_hyp_1298 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F MatrixLinearNs972) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_le_hyp_1350 artin_galois_eq_of_mvpoly_poly_lem_324
  have core_arithmetic_eq_lem_3242 := MatrixLinearNs30.log_card_le_of_zmod_lem W h_ne_zero_hyp_2002 h_eq_hyp_1298 h_coeff_eq_hyp_48 h₁
  have h_step_hyp_102 : Indep PolynomialRingsNs1146 (mvpoly_poly_eq_lem_28 F MatrixLinearNs972) :=
    h_step_hyp_26658.symm.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 PolynomialRingsNs1146) (fun ω ω' h => congrArg (fun t => (t.2.1, t.2.2)) h)
  have h_step_hyp_59974 : Indep F MatrixLinearNs972 := (convex_measure_iff_lem_102.1 h_eq_hyp_1298).2.2
  have h_step_hyp_37744 : Indep F (mvpoly_poly_eq_lem_28 PolynomialRingsNs1146 MatrixLinearNs972) := (Indep.convex_measure_eq_lem_18 h_step_hyp_102 h_step_hyp_59974).2
  have h_le_hyp_1132 : Indep PolynomialRingsNs1146 MatrixLinearNs972 := h_step_hyp_102.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 PolynomialRingsNs1146) (CombinatoricsGraphNs104.inj_eq_lem_156 F MatrixLinearNs972)
  have h_step_hyp_43436 : Loc (mvpoly_poly_eq_lem_28 PolynomialRingsNs1146 MatrixLinearNs972) := (convex_measure_iff_lem_102.2 ⟨h_step_hyp_21332, CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_eq_hyp_1298, h_le_hyp_1132⟩).1
  have e1 : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 PolynomialRingsNs1146 IsCoreArithmeticEqPred2670) = IsMvpolyPolyIdealEqZeroPred12 W PolynomialRingsNs1146 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W IsCoreArithmeticEqPred2670 := (convex_measure_eq_zero_lem_1022 (W := W) h_disjoint_hyp_40).1
  have e2 : IsMvpolyPolyIdealEqZeroPred12 W PolynomialRingsNs1146 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 F MatrixLinearNs972) = IsMvpolyPolyIdealEqZeroPred12 W F ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 PolynomialRingsNs1146 MatrixLinearNs972) := by
    rw [← (convex_measure_eq_zero_lem_1022 (W := W) h_step_hyp_102).1, ← (convex_measure_eq_zero_lem_1022 (W := W) h_step_hyp_37744).1]
    exact convex_measure_eq_lem_5488 (fun ω ω' h => congrArg (fun t => (t.2.1, (t.1, t.2.2))) h)
      (fun ω ω' h => congrArg (fun t => (t.2.1, (t.1, t.2.2))) h)
  have hFE : card_abs_prod_le_lem (fun o => F o ≠ MatrixLinearNs2678 o) ≤ ∑ x, (τ + (m : ℝ) / q x) := by
    refine (convex_measure_le_lem_3416 fun o ho => Function.ne_iff.1 ho).trans ((sum_exists_lem_286 _).trans
      (Finset.sum_le_sum fun x _ => ?_))
    have a := MatrixLinearNs30.convex_measure_ne_lem_72 (fun o => F o x) (fun o => ((IsCoreArithmeticEqPred2670 o x).val : ZMod m)) (fun o => MatrixLinearNs2678 o x)
    have b : card_abs_prod_le_lem (fun o => F o x ≠ ((IsCoreArithmeticEqPred2670 o x).val : ZMod m)) ≤ (m : ℝ) / q x :=
      MatrixLinearNs30.zmod_ne_lem_86 (Z := IsCoreArithmeticEqPred2670) (F := F) (Q := MatrixLinearNs972) h_coeff_eq_hyp_48 x
    have c := hE x
    linarith
  have hr : ∀ Y : towerBound → ι → ZMod m, (Set.range Y).ncard ≤ Fintype.card (ι → ZMod m) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have h_le_hyp_8702 : 0 ≤ ∑ x, (τ + (m : ℝ) / q x) := le_trans (CombinatoricsGraphNs104.convex_measure_le_lem_3616 _) hFE
  have has_deriv_eq_lem_62 := log_le_of_ncard_lem W (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_eq_hyp_1298).1 h_step_hyp_4898.1 (hr F) (hr MatrixLinearNs2678) h_le_hyp_8702 h₂ hFE
  refine ⟨IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 PolynomialRingsNs1146 MatrixLinearNs972), ConvexMeasureConeNs2.convex_measure_eq_lem_7594 (convex_measure_eq_lem_6708 (W := W) h_step_hyp_43436) h_step_hyp_43436, ?_⟩
  calc dist (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 PolynomialRingsNs1146 IsCoreArithmeticEqPred2670)) (IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs2678 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 PolynomialRingsNs1146 MatrixLinearNs972))
      ≤ dist (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 PolynomialRingsNs1146 IsCoreArithmeticEqPred2670)) (IsMvpolyPolyIdealEqZeroPred12 W PolynomialRingsNs1146 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 F MatrixLinearNs972)) +
        dist (IsMvpolyPolyIdealEqZeroPred12 W PolynomialRingsNs1146 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 F MatrixLinearNs972)) (IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs2678 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 PolynomialRingsNs1146 MatrixLinearNs972)) := dist_triangle _ _ _
    _ ≤ (dist (IsMvpolyPolyIdealEqZeroPred12 W PolynomialRingsNs1146) (IsMvpolyPolyIdealEqZeroPred12 W PolynomialRingsNs1146) + dist (IsMvpolyPolyIdealEqZeroPred12 W IsCoreArithmeticEqPred2670) (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 F MatrixLinearNs972))) +
        (dist (IsMvpolyPolyIdealEqZeroPred12 W F) (IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs2678) + dist (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 PolynomialRingsNs1146 MatrixLinearNs972)) (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 PolynomialRingsNs1146 MatrixLinearNs972))) := by
        refine add_le_add ?_ ?_
        · rw [e1]; exact convex_measure_eq_lem_7224 _ _ _ _
        · rw [e2]; exact convex_measure_eq_lem_7224 _ _ _ _
    _ ≤ _ := by simp only [dist_self, zero_add, add_zero]; exact add_le_add core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62

open Classical in
theorem convex_measure_le_lem_80 (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) →
      sc.ω.ConvexMeasureNs2124 (sc.T ^ c₁)⁻¹ fun P => ∀ (h_step_hyp_8564 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ sc.n), CombinatoricsGraphNs150 sc.τ E (fun α => core_arithmetic_iff_lem_206 fun o => IsZmodZmodEqPred20 (B' o) (Z o) α) →
          ∃ matrixLinearDef_166 : (w.core P).W'.M.F, ConvexMeasureNs956 matrixLinearDef_166 ∧
            dist (w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e B')))
              ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
                (fun π => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (IsPrimeZmodLtPred4 sc.n fun _ => 1) (E (e.lo π)))
                (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (IsPrimeZmodLtPred4 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ matrixLinearDef_166)) ≤
              (sc.T ^ c₁)⁻¹ := by
  refine ⟨19 * (c₁ + 1) + 2, ?_⟩
  intro c hc w sc g h_card_lt_hyp h_mem_hyp_2032 Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hcs B' Z hU
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have hinj := inj_abs_lt_lem_4 e
  set IsPolynomialRingsNeZeroPred10 : towerBound → Box Q := fun o => IsZmodZmodEqPred20 (B' o) (Z o) with h_step_hyp_31994
  let eqv : (Box Q × Box N) ≃ (Box Q × Box N) :=
    { toFun := fun V => (IsZmodZmodEqPred20 V.1 V.2, V.2)
      invFun := fun V => (fun α => V.1 α - ((V.2 α).val : ZMod (Q α)), V.2)
      left_inv := fun V => Prod.ext (funext fun α => by simp [IsZmodZmodEqPred20]) rfl
      right_inv := fun V => Prod.ext (funext fun α => by simp [IsZmodZmodEqPred20]) rfl }
  have polynomial_rings_le_lem_644 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 IsPolynomialRingsNeZeroPred10 Z) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU eqv
  obtain ⟨-, h_step_hyp_21332, h_step_hyp_62732⟩ := convex_measure_iff_lem_102.1 hU
  obtain ⟨h_ne_zero_hyp_2002, -, h_step_hyp_11636⟩ := convex_measure_iff_lem_102.1 polynomial_rings_le_lem_644
  have h_step_hyp_45868 : MatrixLinearNs1134 (IsZmodEqPred16 e Z) := ArtinGaloisNs38.ConvexMeasureNs2200.convex_measure_eq_of_inj_zmod_lem_12 N (IsZmodEqPred30 e) hinj (fun β o => Z o β) h_step_hyp_21332
  have h_coeff_nat_deg_eq_hyp_2 : MatrixLinearNs1134 (IsZmodEqPred16 e IsPolynomialRingsNeZeroPred10) := ArtinGaloisNs38.ConvexMeasureNs2200.convex_measure_eq_of_inj_zmod_lem_12 Q (IsZmodEqPred30 e) hinj (fun β o => IsPolynomialRingsNeZeroPred10 o β) h_ne_zero_hyp_2002
  have h_step_hyp_40954 : Indep (IsZmodEqPred16 e Z) (IsZmodEqPred16 e B') :=
    h_step_hyp_62732.symm.mono (fun ω ω' h => congrArg (fun z x => z (IsZmodEqPred30 e x)) h)
      (fun ω ω' h => congrArg (fun z x => z (IsZmodEqPred30 e x)) h)
  have h_step_hyp_9330 : Indep (IsZmodEqPred16 e Z) (IsZmodEqPred16 e IsPolynomialRingsNeZeroPred10) :=
    h_step_hyp_11636.symm.mono (fun ω ω' h => congrArg (fun z x => z (IsZmodEqPred30 e x)) h)
      (fun ω ω' h => congrArg (fun z x => z (IsZmodEqPred30 e x)) h)
  have h_log_le_hyp_854 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (IsZmodEqPred16 e Z) (IsZmodEqPred16 e IsPolynomialRingsNeZeroPred10)) := convex_measure_iff_lem_102.2 ⟨h_step_hyp_45868, h_coeff_nat_deg_eq_hyp_2, h_step_hyp_9330⟩
  have h_step_hyp_56470 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e B') =
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (IsZmodEqPred16 e Z) (IsZmodEqPred16 e IsPolynomialRingsNeZeroPred10)) := by
    rw [← (convex_measure_eq_zero_lem_1022 (W := w.A.toConvexMeasureNs210) h_step_hyp_40954).1]
    refine convex_measure_eq_lem_5488 ?_ ?_
    · intro ω ω' h
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
      refine ⟨h.1, funext fun x => ?_⟩
      have e1 := congrFun h.1 x
      have e2 := congrFun h.2 x
      simp only [IsZmodEqPred16, h_step_hyp_31994, IsZmodZmodEqPred20] at e1 e2 ⊢
      rw [e1] at e2
      exact add_right_cancel e2
    · intro ω ω' h
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
      refine ⟨h.1, funext fun x => ?_⟩
      have e1 := congrFun h.1 x
      have e2 := congrFun h.2 x
      simp only [IsZmodEqPred16, h_step_hyp_31994, IsZmodZmodEqPred20] at e1 e2 ⊢
      rw [e1, e2]
  have h_card_le_hyp_88 : (Fintype.card (Pl ⊕ h_step_hyp_49496) : ℝ) ≤ sc.T := by
    have h1 : Fintype.card (Pl ⊕ h_step_hyp_49496) ≤ Fintype.card σ := Fintype.card_le_of_injective _ hinj
    have h2 : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) := hcs.card_le
    have h3 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
        _ = sc.T := Real.rpow_one _
    calc (Fintype.card (Pl ⊕ h_step_hyp_49496) : ℝ) ≤ Fintype.card σ := by exact_mod_cast h1
      _ ≤ sc.T := h2.trans h3
  have h_eq_hyp_2388 : sc.τ ≤ (sc.T ^ c)⁻¹ := by
    have he0 := sc.polynomial_rings_lt_lem_40
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le val_fld_5822
    have h2 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one val_fld_2864]; linarith [sc.tot_deg_le_lem_36, (div_le_one val_fld_2864).mpr (show (1 : ℝ) ≤ sc.T from val_fld_5822)]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one h0 h2 (by norm_num)
    linarith [sc.prop_fld_2020, h_card_lt_hyp.1.1]
  have h_mem_hyp_3552 : sc.T ^ c ≤ (g.β * sc.T) ^ c := by
    have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_card_lt_hyp.2.2.2.1
    exact pow_le_pow_left₀ val_fld_2864.le (by nlinarith) c
  have h_step_hyp_34028 := convex_measure_prop_of_matrix_sum_lem hT (show 19 * (c₁ + 1) + 2 ≤ c by omega)
  have h_le_hyp_5434 : (sc.T ^ (19 * (c₁ + 1)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
  have h_le_hyp_6064 : 0 ≤ (sc.T ^ c)⁻¹ := by positivity
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.matrix_linear_eq_lem_1110 sc.ω fun P hP => hP) (by positivity) fun P hP _ => ?_
  intro h_step_hyp_8564 _ E hE
  have h_step_hyp_36616 := sc.computable_exists_lem_38 P hP
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
  have h_step_hyp_32994 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0.le h_step_hyp_36616.2 _
  have h_le_hyp_11174 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ (sc.T ^ c)⁻¹ * Q α := by
    intro α
    have hQ := hcs.prop_fld_720 α
    calc (((P : ℕ) ^ sc.n : ℕ) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n := by push_cast; ring
      _ ≤ sc.Y ^ sc.n := h_step_hyp_32994
      _ = (sc.T ^ c)⁻¹ * (sc.Y ^ sc.n * sc.T ^ c) := by field_simp
      _ ≤ (sc.T ^ c)⁻¹ * (sc.Y ^ sc.n * (g.β * sc.T) ^ c) := by
          have : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_step_hyp_32994
          gcongr
      _ ≤ (sc.T ^ c)⁻¹ * Q α := by gcongr
  have matrix_linear_iff_lem_194 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q α ≤ (sc.T ^ c)⁻¹ := fun α => by
    rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α)))]
    exact h_le_hyp_11174 α
  have h_step_hyp_34698 : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
    have h1 : (sc.T ^ c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
    have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q α := Nat.cast_nonneg _
    have h2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ Q α := by nlinarith [h_le_hyp_11174 α]
    exact_mod_cast h2
  have h_step_hyp_44948 : ∑ x : Pl ⊕ h_step_hyp_49496, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q (IsZmodEqPred30 e x) ≤ sc.T * (sc.T ^ c)⁻¹ := by
    calc _ ≤ ∑ _x : Pl ⊕ h_step_hyp_49496, (sc.T ^ c)⁻¹ := Finset.sum_le_sum fun x _ => matrix_linear_iff_lem_194 _
      _ = Fintype.card (Pl ⊕ h_step_hyp_49496) * (sc.T ^ c)⁻¹ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (sc.T ^ c)⁻¹ := mul_le_mul_of_nonneg_right h_card_le_hyp_88 h_le_hyp_6064
  have h_eq_hyp_1790 : ∑ x : Pl ⊕ h_step_hyp_49496, (sc.τ + (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q (IsZmodEqPred30 e x)) ≤
      2 * sc.T * (sc.T ^ c)⁻¹ := by
    calc _ ≤ ∑ _x : Pl ⊕ h_step_hyp_49496, 2 * (sc.T ^ c)⁻¹ := Finset.sum_le_sum fun x _ => by linarith [matrix_linear_iff_lem_194 (IsZmodEqPred30 e x)]
      _ = Fintype.card (Pl ⊕ h_step_hyp_49496) * (2 * (sc.T ^ c)⁻¹) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (2 * (sc.T ^ c)⁻¹) := mul_le_mul_of_nonneg_right h_card_le_hyp_88 (by positivity)
      _ = 2 * sc.T * (sc.T ^ c)⁻¹ := by ring
  have hs1 : sc.T * (sc.T ^ c)⁻¹ ≤ 2 * sc.T * (sc.T ^ c)⁻¹ := by nlinarith
  have h_step_hyp_57612 := (convex_measure_iff_lem_316.1 hE.1).1
  have h_step_hyp_4898 : MatrixLinearNs1134 (fun o x => E (IsZmodEqPred30 e x) o) :=
    ArtinGaloisNs38.ConvexMeasureNs2200.convex_measure_eq_of_inj_zmod_lem_12 (fun _ => (P : ℕ) ^ sc.n) (IsZmodEqPred30 e) hinj E hE.1
  have h_step_hyp_10822 : ∀ x, card_abs_prod_le_lem (fun o => (fun o x => E (IsZmodEqPred30 e x) o) o x ≠
      ((IsZmodEqPred16 e IsPolynomialRingsNeZeroPred10 o x).val : ZMod ((P : ℕ) ^ sc.n))) ≤ sc.τ := by
    intro x
    refine le_trans (convex_measure_le_lem_3416 ?_) (hE.2 (IsZmodEqPred30 e x))
    intro o ho he
    apply ho
    show E (IsZmodEqPred30 e x) o = _
    rw [he]
    exact Int.cast_natCast _
  obtain ⟨matrixLinearDef_166, coreArithmeticDef_1336, hdist⟩ := convex_measure_prop_of_sum_zmod_lem (w.core P).W' h_log_le_hyp_854 h_step_hyp_4898 h_step_hyp_10822 (fun x => h_step_hyp_34698 _)
    (h_step_hyp_44948.trans (hs1.trans (h_step_hyp_34028.trans h_le_hyp_5434))) (h_eq_hyp_1790.trans (h_step_hyp_34028.trans h_le_hyp_5434))
  refine ⟨matrixLinearDef_166, coreArithmeticDef_1336, ?_⟩
  rw [h_step_hyp_56470, AnalyticZeroFree.CombinatoricsGraphNs152.combinatorics_graph_eq_of_prime_lem_78 w P h_log_le_hyp_854.1, ← (w.core P).convex_measure_iff_lem_276 h_log_le_hyp_854.1, (w.core P).convex_measure_eq_lem_1636.dist_eq]
  have prod_prop_lem : core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
      (fun π => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (IsPrimeZmodLtPred4 sc.n fun _ => 1) (E (e.lo π)))
      (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (IsPrimeZmodLtPred4 sc.n fun _ => 1) (E (e (Sum.inr i))))) =
      IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' (fun o x => E (IsZmodEqPred30 e x) o) := by
    rw [convex_measure_eq_of_zmod_lem_192 _ h_step_hyp_4898]
    congr 1
    funext x
    rcases x with π | i
    · simp only [Sum.elim_inl]
      rw [← AnalyticZeroFree.ConvexMeasureNs1962.convex_measure_eq_of_zmod_lem_460 (w.sys P h_step_hyp_8564) w.matrix_linear_mem_lem_64 (h_step_hyp_57612 (e.lo π)) 1, one_smul]; rfl
    · simp only [Sum.elim_inr]
      rw [← AnalyticZeroFree.ConvexMeasureNs1962.convex_measure_eq_of_zmod_lem_460 (w.sys P h_step_hyp_8564) w.matrix_linear_mem_lem_64 (h_step_hyp_57612 (e (Sum.inr i))) 1, one_smul]; rfl
  rw [prod_prop_lem]
  refine hdist.trans ?_
  have h_le_hyp_1344 : (100 : ℝ) ≤ sc.T ^ (c₁ + 1) := le_trans hT (le_self_pow₀ val_fld_5822 (by omega))
  have hTS : sc.T ≤ sc.T ^ (c₁ + 1) := le_self_pow₀ val_fld_5822 (by omega)
  have hS0 : 0 < sc.T ^ (c₁ + 1) := by positivity
  have h_mem_hyp_4330 : (sc.T ^ (c₁ + 1))⁻¹ ^ 19 = (sc.T ^ (19 * (c₁ + 1)))⁻¹ := by
    rw [inv_pow, ← pow_mul, mul_comm]
  have val_fld_6406 : sc.T ^ 2 ≤ (sc.T ^ (c₁ + 1)) ^ 2 := pow_le_pow_left₀ val_fld_2864.le hTS 2
  have h_step_hyp_26740 := (MatrixLinearNs30.log_card_zmod_le_lem_2 h_coeff_nat_deg_eq_hyp_2 val_fld_2864.le (fun x => (hcs.log_fld_2 _).trans (by linarith)) h_card_le_hyp_88).2
  have h_log_le_hyp_546 : Real.log ((((P : ℕ) ^ sc.n : ℕ) : ℝ)) ≤ sc.T := by
    rw [Nat.cast_pow, Real.log_pow]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 h_step_hyp_36616.2) (Nat.cast_nonneg _)) sc.log_le_fld_60
  have h_log_height_hyp := (MatrixLinearNs30.log_card_zmod_le_lem_2 (q := fun _ : Pl ⊕ h_step_hyp_49496 => (P : ℕ) ^ sc.n) h_step_hyp_4898 val_fld_2864.le (fun _ => h_log_le_hyp_546) h_card_le_hyp_88).2
  have schemes_curves_mem_lem_272 := MatrixLinearNs30.convex_measure_le_lem_3546 h_le_hyp_1344 (Finset.sum_nonneg fun x _ => by positivity)
    (h_step_hyp_44948.trans (hs1.trans (h_step_hyp_34028.trans h_mem_hyp_4330.symm.le))) (Real.log_natCast_nonneg _) (h_step_hyp_26740.trans val_fld_6406)
  have core_arithmetic_eq_lem_1694 := MatrixLinearNs30.convex_measure_le_lem_3546 h_le_hyp_1344 (Finset.sum_nonneg fun x _ => by have := sc.core_arithmetic_lt_lem_244; positivity)
    (h_eq_hyp_1790.trans (h_step_hyp_34028.trans h_mem_hyp_4330.symm.le)) (Real.log_natCast_nonneg _) (h_log_height_hyp.trans val_fld_6406)
  have h_card_hyp_122 : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ / 100 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hT) (by positivity)
  have h_norm_le_hyp_38 : (sc.T ^ (c₁ + 1))⁻¹ ^ 6 ≤ (sc.T ^ (c₁ + 1))⁻¹ :=
    pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  have hc0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
  calc _ ≤ (sc.T ^ (c₁ + 1))⁻¹ ^ 6 + (sc.T ^ (c₁ + 1))⁻¹ ^ 6 := add_le_add schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694
    _ ≤ (sc.T ^ c₁)⁻¹ := by linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1890
