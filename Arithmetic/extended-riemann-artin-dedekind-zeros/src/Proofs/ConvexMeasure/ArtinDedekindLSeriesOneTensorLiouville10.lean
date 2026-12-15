module

public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
import Proofs.ConvexMeasure.AnalyticZeroFreeMvpolyPolySum
import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

namespace PolynomialRingsNs52

section One

variable {Γ Γ' Φ Θ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ] [Fintype Θ]

theorem MatrixLinearExpansionNs.tensorLiouvilleDef_10 {f : Γ' → Γ} (hf : CoreArithmeticNs118 f) {y y' : ConvexMeasureNs1988 w Γ} {e : ℝ} (h : MatrixLinearExpansionNs y y' e) :
    MatrixLinearExpansionNs (tensorLiouvilleDef_10 f hf y) (tensorLiouvilleDef_10 f hf y') e := by
  intro X hX
  exact h _ (convex_measure_eq_lem_5558 hf X hX)

theorem MatrixLinearExpansionNs.add {y y' z z' : ConvexMeasureNs1988 w Γ} {e e' : ℝ} (h : MatrixLinearExpansionNs y y' e) (h' : MatrixLinearExpansionNs z z' e') :
    MatrixLinearExpansionNs (add y z) (add y' z') (e + e') := by
  intro X hX
  show dist (y.Y X ⊞₂ z.Y X) (y'.Y X ⊞₂ z'.Y X) ≤ e + e'
  exact (PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem MatrixLinearExpansionNs.smul (c : ℝ≥0) {y y' : ConvexMeasureNs1988 w Γ} {e : ℝ} (h : MatrixLinearExpansionNs y y' e) :
    MatrixLinearExpansionNs (y.smul c) (y'.smul c) (c * e) := by
  intro X hX
  show dist (c • y.Y X) (c • y'.Y X) ≤ c * e
  rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  exact mul_le_mul_of_nonneg_left (h X hX) c.2

theorem MatrixLinearExpansionNs.convex_measure_prop_lem_130 (ρ : ℝ≥0) (φ : Γ → Θ) {y y' : ConvexMeasureNs1988 w Γ} {e : ℝ} (h : MatrixLinearExpansionNs y y' e) :
    MatrixLinearExpansionNs (convex_measure_prop_lem_130 ρ φ y) (convex_measure_prop_lem_130 ρ φ y') e := by
  intro X hX
  show dist (y.Y X ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o))
    (y'.Y X ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o)) ≤ e
  refine (PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h X hX

theorem MatrixLinearExpansionNs.push [Nonempty Φ] {y y' : ConvexMeasureNs1988 w (Γ × Φ)} {e : ℝ} (h : MatrixLinearExpansionNs y y' e) : MatrixLinearExpansionNs (push y) (push y') e := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := PlacedTensorLiouville.MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem Φ hX.1
  have hex : ∃ U : towerBound → Φ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U) := ⟨U, convex_measure_iff_lem_102.2 ⟨hX, hU, hind.symm⟩⟩
  show dist (IsConvexMeasureExistsPred14 y X) (IsConvexMeasureExistsPred14 y' X) ≤ e
  simp only [IsConvexMeasureExistsPred14, dif_pos hex]
  exact (ConvexMeasureNs506.convex_measure_le_lem_992 X _ _).trans (h _ hex.choose_spec)

theorem MatrixLinearExpansionNs.card_prop_lem_8 (θ : ℝ≥0) {y y' : ConvexMeasureNs1988 w Γ} {e : ℝ} (h : MatrixLinearExpansionNs y y' e) :
    MatrixLinearExpansionNs (card_prop_lem_8 θ y) (card_prop_lem_8 θ y') e := by
  intro X hX
  exact (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_le_lem_2350 ((y.fix X hX).convex_measure_eq_lem_7594 hX.1) ((y'.fix X hX).convex_measure_eq_lem_7594 hX.1) θ).trans (h X hX)

theorem MatrixLinearExpansionNs.ideal_exists_lem (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → Φ) {y y' : ConvexMeasureNs1988 w Γ} {e : ℝ} (h : MatrixLinearExpansionNs y y' e) :
    MatrixLinearExpansionNs (ideal_exists_lem ρ φ ψ y) (ideal_exists_lem ρ φ ψ y') e :=
  MatrixLinearExpansionNs.card_prop_lem_8 ρ (MatrixLinearExpansionNs.convex_measure_prop_lem_130 ρ ψ (MatrixLinearExpansionNs.convex_measure_prop_lem_130 ρ φ h))

end One

section MatrixLinearNs726

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem zmod_eq_lem_224 {q' : σ → ℕ} [∀ α, NeZero (q' α)] :
    CoreArithmeticNs118 fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => IsZmodZmodEqPred20 a.1 a.2 := by
  intro c
  have e : {a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) // IsZmodZmodEqPred20 a.1 a.2 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (q α)), d), by
        funext α; simp only [IsZmodZmodEqPred20]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨x, d⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext α
        have h' := congrFun h α
        simp only [IsZmodZmodEqPred20] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

private theorem zmod_eq_lem_142 {q' : σ → ℕ} [∀ α, NeZero (q' α)] :
    CoreArithmeticNs118 fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => IsZmodZmodEqPred20 a.2 a.1 := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // IsZmodZmodEqPred20 a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((d α).val : ZMod (q α))), by
        funext α; simp only [IsZmodZmodEqPred20]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [IsZmodZmodEqPred20] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

private theorem convex_measure_prop_of_zmod_lem_160 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : ConvexMeasureNs1988 w (∀ α, ZMod (q α))}
    {e : ℝ} (h : MatrixLinearExpansionNs y y' e) : MatrixLinearExpansionNs (IsZmodZmodPropPred26 θ q' y) (IsZmodZmodPropPred26 θ q' y') e := by
  intro V hV
  have hu : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (V o).1 (V o).2 := hV.comp zmod_eq_lem_224
  show dist (y.Y (fun o => IsZmodZmodEqPred20 (V o).1 (V o).2) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).2)
    (y'.Y (fun o => IsZmodZmodEqPred20 (V o).1 (V o).2) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).2) ≤ e
  refine (PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h _ hu

private theorem convex_measure_prop_of_zmod_lem_186 (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : ConvexMeasureNs1988 w (∀ α, ZMod (q α))}
    {e : ℝ} (h : MatrixLinearExpansionNs y y' e) : MatrixLinearExpansionNs (IsZmodZmodPropPred32 ρ q' y) (IsZmodZmodPropPred32 ρ q' y') e := by
  intro V hV
  have hu : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (V o).2 (V o).1 := hV.comp zmod_eq_lem_142
  show dist (y.Y (fun o => IsZmodZmodEqPred20 (V o).2 (V o).1) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).2)
    (y'.Y (fun o => IsZmodZmodEqPred20 (V o).2 (V o).1) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).2) ≤ e
  refine (PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h _ hu

theorem MatrixLinearExpansionNs.IsZmodZmodPropPred38 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} {e : ℝ}
    (h : MatrixLinearExpansionNs y y' e) : MatrixLinearExpansionNs (IsZmodZmodPropPred38 θ q' y) (IsZmodZmodPropPred38 θ q' y') e :=
  MatrixLinearExpansionNs.push (MatrixLinearExpansionNs.ideal_exists_lem 2 Prod.fst Prod.snd (convex_measure_prop_of_zmod_lem_160 θ q' h))

theorem MatrixLinearExpansionNs.core_arithmetic_prop_of_inj_lem (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : ConvexMeasureNs1988 w (∀ α, ZMod (q α))}
    {e : ℝ} (h : MatrixLinearExpansionNs y y' e) : MatrixLinearExpansionNs (core_arithmetic_prop_of_inj_lem ρ q' y) (core_arithmetic_prop_of_inj_lem ρ q' y') e :=
  MatrixLinearExpansionNs.push (convex_measure_prop_of_zmod_lem_186 ρ q' h)

end MatrixLinearNs726

section CoreArithmeticNs2430

variable {Γ : Type} [Fintype Γ] {k : ℕ}

private theorem convex_measure_le_lem_440 (y y' : w.A.M.F) (t : ℝ≥0) (R : ℕ) :
    dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • y)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • y')) ≤ t * dist y y' + 2 := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have coreArithmeticDef_1016 : ∀ u : w.A.M.F, dist (u.convex_measure_le_lem_8 (R : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R u) ≤ 1 := by
    intro u
    have h1 := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos (u.convex_measure_le_lem_8 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c : dist ((t • y).convex_measure_le_lem_8 (R : ℝ≥0)) ((t • y').convex_measure_le_lem_8 (R : ℝ≥0)) ≤ t * dist y y' := by
    have h := (FilteredRingGrading.abs_integral_eq_lem_10 (R : ℝ≥0)).dist_le_mul (t • y) (t • y')
    simp only [NNReal.coe_one, one_mul] at h
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem] at h
    exact h
  have h4 := dist_triangle4 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • y)) ((t • y).convex_measure_le_lem_8 (R : ℝ≥0)) ((t • y').convex_measure_le_lem_8 (R : ℝ≥0))
    (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • y'))
  linarith [dist_comm (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • y)) ((t • y).convex_measure_le_lem_8 (R : ℝ≥0)), coreArithmeticDef_1016 (t • y), coreArithmeticDef_1016 (t • y')]

theorem MatrixLinearExpansionNs.polynomial_rings_mem_of_has_deriv_deriv_lem {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) (R : ℕ) {z z' : Fin k → ConvexMeasureNs1988 w Γ} {e : ℝ} (h : ∀ v, MatrixLinearExpansionNs (z v) (z' v) e) :
    MatrixLinearExpansionNs (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z) (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z') (e + 2 / t) := by
  classical
  intro X hX
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by exact_mod_cast ht
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast hk
  have core_arithmetic_eq_lem_17526 : (0 : ℝ) < k * t := mul_pos core_arithmetic_exists_lem_758 matrix_linear_exists_lem_1318
  have val_fld_5684 : ∀ v, dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (z v).Y X)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (z' v).Y X)) ≤ t * e + 2 :=
    fun v => (convex_measure_le_lem_440 _ _ t R).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (h v X hX) t.2) 2)
  obtain ⟨hg, -⟩ := matrix_linear_exists_lem_288
  have polynomial_rings_eq_lem_1442 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h0
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h0
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h0
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  obtain ⟨D, hD⟩ : ∃ D, D = injDef_34 hν t R z X := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = injDef_34 hν t R z' X := ⟨_, rfl⟩
  have hgg : D.g = D'.g := by rw [hD, hD']; rfl
  have h_step_hyp_12788 : ∀ v, D.z v = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (z v).Y X) := fun v => by rw [hD]; rfl
  have h_step_hyp_47062 : ∀ v, D'.z v = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (z' v).Y X) := fun v => by rw [hD']; rfl
  have core_arithmetic_eq_lem_3242 := ConvexMeasureNs2026.sum_le_lem_754 D D' hgg _ polynomial_rings_eq_lem_1442
  have has_deriv_eq_lem_62 : ∑ v, dist (D.z v) (D'.z v) ≤ k * (t * e + 2) := by
    calc _ ≤ ∑ _v : Fin k, ((t : ℝ) * e + 2) :=
          Finset.sum_le_sum fun v _ => by rw [h_step_hyp_12788, h_step_hyp_47062]; exact val_fld_5684 v
      _ = k * (t * e + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_poly_hyp_102 := FilteredRingGrading.abs_le_lem_1176 hm (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))) (D'.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)))
  have hY : ∀ (polynomial_rings_eq_lem_4492 : Fin k → ConvexMeasureNs1988 w Γ) (derivCoeffNatDegDef : ConvexMeasureNs2026.Data2 w.A.M k), derivCoeffNatDegDef = injDef_34 hν t R polynomial_rings_eq_lem_4492 X →
      (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R polynomial_rings_eq_lem_4492).Y X = ((k : ℝ≥0) * t)⁻¹ • (derivCoeffNatDegDef.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))).matrix_linear_eq_lem_3254 := by
    intro polynomial_rings_eq_lem_4492 derivCoeffNatDegDef hx
    rw [hx]
    rfl
  rw [hY z D hD, hY z' D' hD', PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  have h_mem_hyp_2520 : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by
    push_cast
    ring
  have h5 : ((k : ℝ) * t)⁻¹ * (k * (t * e + 2)) = e + 2 / t := by
    field_simp
  rw [h_mem_hyp_2520]
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (t * e + 2)) :=
        mul_le_mul_of_nonneg_left (h_poly_hyp_102.trans (core_arithmetic_eq_lem_3242.trans has_deriv_eq_lem_62)) (inv_nonneg.mpr core_arithmetic_eq_lem_17526.le)
    _ = e + 2 / t := h5

end CoreArithmeticNs2430

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]

theorem MatrixLinearExpansionNs.coreArithmeticDef_34 {F F' : ∀ α, ConvexMeasureNs1988 w (Γ α)} {e : σ → ℝ} (h : ∀ α, MatrixLinearExpansionNs (F α) (F' α) (e α)) :
    MatrixLinearExpansionNs (ConvexMeasureNs1988.coreArithmeticDef_34 F) (ConvexMeasureNs1988.coreArithmeticDef_34 F') (Real.sqrt (∑ α, e α ^ 2)) := by
  intro X hX
  have h_card_eq_hyp_30 : (∀ α, MatrixLinearNs1134 fun o => X o α) ∧ CombinatoricsGraphNs454 fun α o => X o α :=
    (convex_measure_iff_lem_316 (E := fun α o => X o α)).mp hX
  have hsq := AnalyticZeroFree.sum_eq_lem_2044 w.A h_card_eq_hyp_30.2 (fun α => (F α).Y fun o => X o α) (fun α => (F' α).Y fun o => X o α)
    (fun α => ⟨(F α).fix _ (h_card_eq_hyp_30.1 α), (F α).mean _ (h_card_eq_hyp_30.1 α)⟩)
    (fun α => ⟨(F' α).fix _ (h_card_eq_hyp_30.1 α), (F' α).mean _ (h_card_eq_hyp_30.1 α)⟩)
  show dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => (F α).Y fun o => X o α)
    (core_arithmetic_prop_lem_1546 Finset.univ fun α => (F' α).Y fun o => X o α) ≤ Real.sqrt (∑ α, e α ^ 2)
  calc dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => (F α).Y fun o => X o α)
        (core_arithmetic_prop_lem_1546 Finset.univ fun α => (F' α).Y fun o => X o α)
      = Real.sqrt (dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => (F α).Y fun o => X o α)
          (core_arithmetic_prop_lem_1546 Finset.univ fun α => (F' α).Y fun o => X o α) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ = Real.sqrt (∑ α, dist ((F α).Y fun o => X o α) ((F' α).Y fun o => X o α) ^ 2) := by rw [hsq]
    _ ≤ Real.sqrt (∑ α, e α ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (h α _ (h_card_eq_hyp_30.1 α)) 2)

end Pi

end PolynomialRingsNs52

end ArtinDedekindLSeries
