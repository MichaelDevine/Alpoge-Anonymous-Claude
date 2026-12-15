module

public import Proofs.CoreArithmetic.CoreArithmeticNs3614AbsEqPred48
public import Proofs.CoreArithmetic.CoreArithmeticNs3614WittSubspaceMain

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : ConvexMeasureNs2180 B} (t : CoreArithmeticNs3194 D Z W) (T : ConvexMeasureNs1988 B Z W V X) (T₀ : ConvexMeasureNs1988 B Z₀ W₀ V X₀)

def coreArithmeticDef_8 : (∀ p, matrix_linear_mem_lem_2650 (fun v => X v × X₀ v) (fun _ : Q D => towerBound Z₀ W₀ t) p) → ℚ :=
  mvpoly_poly_lin_indep_le_lem (wt t T T₀ fun _ => univ) (IsAbsPropPred52 t (fun _ => True) (IsCoreArithmeticExistsPred314 univ) fun q z => z (polynomial_rings_dvd_of_mvpoly_poly_lem D q))

def IsMvpolyPolyEqPred34 : (((∀ v, X₀ v) × (B → Z₀) × (B → W₀)) × (∀ v, X v) × ComplexAnalyticNs196 t) × (Z₀ → ComplexAnalyticNs196 t) ≃
    CoreArithmeticNs2198 Z₀ W₀ X X₀ t × ComplexAnalyticNs196 t where
  toFun h := (((fun v => (h.1.2.1 v, h.1.1.1 v), h.1.1.2), h.2), h.1.2.2)
  invFun h := (((fun v => (h.1.1.1 v).2, h.1.1.2), fun v => (h.1.1.1 v).1, h.2), h.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem core_arithmetic_prop_of_surj_lem_12 :
    TensorRestricts (tensorKronecker (tensorKronecker (IsSumEqPred T₀ fun _ => True) (arithmeticAction t T)) (sum_eq_lem_390 (X := fun (_ : Z₀) _ => MatrixLinearNs1814 t × CoreArithmeticNs96 t) fun _ => wittSubspaceDef_20 t V ∅))
      (tensorKronecker (wittSubspaceDef_20 t V ∅) (coreArithmeticDef_8 t T T₀)) := by
  simp only [IsSumEqPred, arithmeticAction, wittSubspaceDef_20, coreArithmeticDef_8, prod_eq_lem_188, core_arithmetic_eq_lem_5604]
  refine core_arithmetic_prop_lem_2024 ((IsMvpolyPolyEqPred34 t).trans (coreArithmeticDef_1226 t fun g b => some (g.2.1 b))) (fun h => ?_) ?_
  · simp [wt, coreArithmeticDef_1226, matrixLinearDef_956, IsMvpolyPolyEqPred34]
  rintro (v | q)
  · refine Loc.core_arithmetic_eq_lem_20506 (fun x => (Classical.arbitrary _, x.1.2, x.1.1)) fun h _ x => ?_
    simp [IsAbsEqPred48, IsAbsEqPred26, coreArithmeticDef_866, IsAbsPropPred52, coreArithmeticDef_1226, IsMvpolyPolyEqPred34, prod_eq_lem_524, mul_comm]
  refine Loc.core_arithmetic_eq_lem_20506 (fun x : ((Z₀ × W₀) × MatrixLinearNs1814 t × CoreArithmeticNs96 t) × (Z₀ → MatrixLinearNs1814 t × CoreArithmeticNs96 t) => (x.2 x.1.1.1, x.1.1,
    Function.update (fun ι => (x.2 ι).1) x.1.1.1 x.1.2.1, x.1.2.2)) fun h _ x => ?_
  simp only [IsAbsEqPred48, IsAbsEqPred26, coreArithmeticDef_866, IsAbsPropPred52, gen, core_arithmetic_le_lem_12, Sum.elim_inr, Equiv.trans_apply, coreArithmeticDef_1226, IsMvpolyPolyEqPred34,
    Equiv.coe_fn_mk, core_arithmetic_eq_lem_1386, Option.elim_some, core_arithmetic_eq_lem_25608 t (core_arithmetic_iff_lem_848 q), prod_eq_lem_438, forall_true_left]
  by_cases e : x.1.1.1 = h.1.1.2.1 (polynomial_rings_dvd_of_mvpoly_poly_lem D q)
  · have hk := core_arithmetic_eq_lem_22814 t (fun b => some (h.1.1.2.1 b)) (h.1.2.2, h.2) q rfl
    have core_arithmetic_eq_lem_7230 : propIndicator (∀ ι, (x.2 ι).1 = core_arithmetic_eq_lem_13762 t q (h.2 ι)) =
        propIndicator ((x.2 x.1.1.1).1 = core_arithmetic_eq_lem_13762 t q (h.2 x.1.1.1)) *
          propIndicator (∀ ι, ι ≠ x.1.1.1 → (x.2 ι).1 = core_arithmetic_eq_lem_13762 t q (h.2 ι)) := by
      rw [← prod_eq_lem_524]
      refine core_arithmetic_eq_lem_7614 ⟨fun k => ⟨k _, fun ι _ => k ι⟩, fun k ι => ?_⟩
      by_cases hι : ι = x.1.1.1
      exacts [hι ▸ k.1, k.2 ι hι]
    simp only [congrFun hk, ← e, Function.update_self, core_arithmetic_eq_lem_7230]
    rw [core_arithmetic_ne_lem_130 t (fun ι => (x.2 ι).1) fun ι => core_arithmetic_eq_lem_13762 t q (h.2 ι)]
    ring
  · simp [core_arithmetic_eq_zero_lem_742 e]

def IsAbsMemPred36 {Y : V → Type} (ι : Z₀) : ∀ p : V ⊕ Q D, matrix_linear_mem_lem_2650 Y (fun _ : Q D => towerBound Z₀ W₀ t) p → Z₀
  | .inl _, _ => ι
  | .inr _, x => x.1.1

theorem core_arithmetic_mem_lem_62 (z₀ : B → Z₀) : coreArithmeticDef_8 t T T₀ = mvpoly_poly_lin_indep_le_lem (wt t T T₀ fun _ => univ) fun p h x =>
    IsAbsPropPred52 t (MatrixLinearNs622 univ) (IsCoreArithmeticExistsPred314 univ) (fun q z => z (polynomial_rings_dvd_of_mvpoly_poly_lem D q)) p h x *
      propIndicator (∀ b, p ∈ IsAbsExistsPred304 V (fun q => polynomial_rings_dvd_of_mvpoly_poly_lem D q = b) → IsAbsMemPred36 t (z₀ b) p x = h.1.2.1 b) := by
  rw [coreArithmeticDef_8]
  congr 1
  funext p h x
  rcases p with v | q
  · simp [IsAbsPropPred52]
  · by_cases e : x.1.1 = h.1.2.1 (polynomial_rings_dvd_of_mvpoly_poly_lem D q) <;> simp [IsAbsPropPred52, gen, IsAbsMemPred36, e]

omit [Fintype B] [DecidableEq B] in
theorem core_arithmetic_eq_lem_4446 {a : D.A} (ha : D.IsConvexMeasureNePred2 a) : MatrixLinearNs622 univ (.inl a : Q D) :=
  ha.imp (fun h => let ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h; ⟨i, mem_univ i, hi⟩) fun h => ⟨rfl, h⟩

variable {ε γ₀ : ℝ} (hD : D.CoreArithmeticNs3170 ε γ₀) (F : Flat) (y : V → EuclideanPlaneR2)
include hD

omit [Fintype B] [DecidableEq V] in
theorem core_arithmetic_eq_lem_22250 (b : B) : (IsAbsExistsPred304 V fun q : Q D => MatrixLinearNs622 univ q ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b).Nonempty :=
  let ⟨a, ha, h⟩ := (hD.IsCoreArithmeticNeZeroPred34 b).1
  ⟨.inr (.inl a), core_arithmetic_iff_lem_92.2 ⟨core_arithmetic_eq_lem_4446 h, ha⟩⟩

theorem abs_le_lem_484 (b : B) : integralDef_36 (coreArithmeticDef_2916 D '' {q | polynomial_rings_dvd_of_mvpoly_poly_lem D q = b}) - integralDef_36 (coreArithmeticDef_2916 D '' {q | MatrixLinearNs622 univ q ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b}) ≤ ε := by
  have h : integralDef_36 (D.pos '' {a | D.node a = b ∧ D.IsConvexMeasureNePred2 a}) ≤ integralDef_36 (coreArithmeticDef_2916 D '' {q | MatrixLinearNs622 univ q ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b}) := by
    refine abs_le_lem_514 ?_ (abs_eq_lem_870 _)
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨core_arithmetic_eq_lem_4446 ha.2, ha.1⟩, rfl⟩
  linarith [(hD.IsCoreArithmeticNeZeroPred34 b).2, abs_le_lem_916 (r := fun q => polynomial_rings_dvd_of_mvpoly_poly_lem D q = b) hD fun _ h => h]

theorem log_card_ne_zero_lem_4 (z₀ : B → Z₀) (h0 : coreArithmeticDef_8 t T T₀ ≠ 0) : IsCoreArithmeticEqPred1650 t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_8 t T T₀) (D.coreArithmeticDef_1124 y)) ≤ F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticEqPred1650 t T T₀ (fun _ => univ) univ) (D.coreArithmeticDef_1124 y)) +
      Fintype.card B * ε * Real.log (Fintype.card Z₀) := by
  have hsub : ∀ b, (IsAbsExistsPred304 V fun q : Q D => MatrixLinearNs622 univ q ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b) ⊆ IsAbsExistsPred304 V fun q => polynomial_rings_dvd_of_mvpoly_poly_lem D q = b :=
    fun b => abs_subset_lem_28 fun _ h => h.2
  have h_mem_hyp_2456 : ∀ b, ∀ u ∈ IsAbsExistsPred304 V fun q : Q D => MatrixLinearNs622 univ q ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b, ∀ (h : CoreArithmeticNs2198 Z₀ W₀ X X₀ t) x,
      IsAbsPropPred52 t (MatrixLinearNs622 univ) (IsCoreArithmeticExistsPred314 univ) (fun q z => z (polynomial_rings_dvd_of_mvpoly_poly_lem D q)) u h x ≠ 0 → IsAbsMemPred36 t (z₀ b) u x = h.1.2.1 b := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (core_arithmetic_iff_lem_814 v)
    · obtain ⟨hq, rfl⟩ := core_arithmetic_iff_lem_92.1 hu
      exact core_arithmetic_eq_lem_4918 (right_ne_zero_of_mul (left_ne_zero_of_mul hx)) hq
  have v1 := log_card_sum_le_lem_74 F (D.coreArithmeticDef_1124 y) (wt t T T₀ fun _ => univ) (fun b => IsAbsMemPred36 t (z₀ b)) (fun b h => h.1.2.1 b)
    (core_arithmetic_eq_lem_22250 hD) hsub h_mem_hyp_2456
  have v2 := mul_le_mul_of_nonneg_right (sum_le_card_nsmul univ _ ε fun b _ => abs_le_lem_484 hD b)
    (Real.log_natCast_nonneg (Fintype.card Z₀))
  rw [← core_arithmetic_mem_lem_62 t T T₀ z₀, ← IsCoreArithmeticEqPred1650] at v1
  simp only [abs_eq_lem_1288] at v1
  rw [card_univ, nsmul_eq_mul] at v2
  exact ⟨core_arithmetic_ne_zero_lem_698 (core_arithmetic_eq_lem_22250 hD) hsub h_mem_hyp_2456 (core_arithmetic_mem_lem_62 t T T₀ z₀ ▸ h0), by linarith⟩

theorem log_card_sum_ne_zero_lem_6 (h0 : T₀ ≠ 0) (hact : t.coreArithmeticDef_350 T ≠ 0) : IsCoreArithmeticEqPred1650 t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (core_arithmetic_eq_lem_4396 (T₀.coreArithmeticDef_24 D.node) (Sum.elim y D.pos)) + F.val (core_arithmetic_eq_lem_4396 (t.coreArithmeticDef_350 T) (D.coreArithmeticDef_1124 y)) ≤
      F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticEqPred1650 t T T₀ (fun _ => univ) univ) (D.coreArithmeticDef_1124 y)) +
        Fintype.card B * ε * Real.log (Fintype.card Z₀) + (1 - Fintype.card Z₀) * ∑ b, t.core_arithmetic_eq_lem_36 b := by
  have hc := (core_arithmetic_eq_lem_882 T₀).matrix_linear_ne_zero_lem_18 (core_arithmetic_ne_zero_lem_100 (core_arithmetic_ne_zero_of_surj_lem T₀ hD.combinatorics_graph_eq_lem_462 h0) _)
  have ha := (core_arithmetic_eq_lem_20540 t T).matrix_linear_ne_zero_lem_18 hact
  have he := sum_ne_zero_lem_84 (V := V) t
  have hp : sum_eq_lem_390 (X := fun (_ : Z₀) _ => MatrixLinearNs1814 t × CoreArithmeticNs96 t) (fun _ => wittSubspaceDef_20 t V ∅) ≠ 0 := core_arithmetic_ne_zero_lem_310 fun _ => he
  have hres := core_arithmetic_prop_of_surj_lem_12 t T T₀
  have h_step_hyp_31388 : coreArithmeticDef_8 t T T₀ ≠ 0 := fun h => hres.matrix_linear_ne_zero_lem_18 (core_arithmetic_ne_zero_lem_108 (core_arithmetic_ne_zero_lem_108 hc ha) hp)
    (by rw [h]; exact funext fun _ => mul_zero _)
  obtain ⟨hN, v1⟩ := log_card_ne_zero_lem_4 t T T₀ hD F y (Function.ne_iff.1 h0).choose h_step_hyp_31388
  refine ⟨hN, ?_⟩
  have v2 := F.tensor_liouville_le_lem_2 hres (D.coreArithmeticDef_1124 y)
  rw [F.mul _ _ _ (core_arithmetic_ne_zero_lem_108 hc ha) hp, F.mul _ _ _ hc ha, F.mul _ _ _ he h_step_hyp_31388, F.sum_eq_lem_390 _ fun _ => he,
    le_antisymm (sum_le_lem_1306 t hD F y) (sum_le_lem_1182 t F y), sum_const, card_univ, nsmul_eq_mul] at v2
  have v3 := F.tensor_liouville_le_lem_2 (core_arithmetic_eq_lem_882 T₀) (D.coreArithmeticDef_1124 y)
  rw [F.push', show D.coreArithmeticDef_1124 y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from funext fun p => by cases p <;> rfl]
    at v3
  linarith [F.tensor_liouville_le_lem_2 (core_arithmetic_eq_lem_20540 t T) (D.coreArithmeticDef_1124 y)]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
