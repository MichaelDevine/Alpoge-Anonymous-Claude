module

public import Proofs.CoreArithmetic.CoreArithmeticNs3614AbsEqPred48Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3614WittSubspaceMainPart2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀]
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
    TensorRestricts (tensorKronecker (tensorKronecker (IsSumEqPred T₀ fun _ => True) (arithmeticAction t T))
            (sum_eq_lem_390 (X := fun (_ : Z₀) _ => MatrixLinearNs1814 t × CoreArithmeticNs96 t) fun _ => wittSubspaceDef_20 t V ∅))
      (tensorKronecker (wittSubspaceDef_20 t V ∅) (coreArithmeticDef_8 t T T₀)) := by
  unfold IsSumEqPred arithmeticAction wittSubspaceDef_20 coreArithmeticDef_8
  rw [prod_eq_lem_188 (fun (_ : Z₀) => coreArithmeticDef_866 t V ∅)]
  simp only [core_arithmetic_eq_lem_5604]
  refine core_arithmetic_prop_lem_2024 ((IsMvpolyPolyEqPred34 t).trans (coreArithmeticDef_1226 t
    fun (g : (∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) b => some (g.2.1 b))) (fun h => ?_) ?_
  · simp [wt, IsMvpolyPolyEqPred34, coreArithmeticDef_1226, matrixLinearDef_956]
  rintro (v | q)
  · refine Loc.core_arithmetic_eq_lem_20506 (fun y => (Classical.arbitrary _, y.1.2, y.1.1)) fun h _ y => ?_
    simp [IsAbsEqPred48, IsAbsEqPred26, coreArithmeticDef_866, IsAbsPropPred52, IsMvpolyPolyEqPred34, coreArithmeticDef_1226, prod_eq_lem_524, mul_comm]
  refine Loc.core_arithmetic_eq_lem_20506 (fun y => (y.2 y.1.1.1, y.1.1,
    Function.update (fun ι => (y.2 ι).1) y.1.1.1 y.1.2.1, y.1.2.2)) fun h _ y => ?_
  obtain ⟨⟨⟨x₀, z, w⟩, convexMeasureDef_152, en⟩, σ⟩ := h
  obtain ⟨⟨⟨ι, w'⟩, k, o⟩, κ⟩ := y
  simp only [IsAbsEqPred48, IsAbsEqPred26, coreArithmeticDef_866, IsAbsPropPred52, gen, Sum.elim_inr, Equiv.trans_apply, IsMvpolyPolyEqPred34, coreArithmeticDef_1226,
    Equiv.coe_fn_mk, core_arithmetic_eq_lem_25608 t (core_arithmetic_iff_lem_848 q), core_arithmetic_eq_lem_1386, Option.elim_some]
  rw [core_arithmetic_eq_lem_22814 t (fun b => some (z b)) (en, σ) q rfl]
  by_cases hι : ι = z (polynomial_rings_dvd_of_mvpoly_poly_lem D q)
  · subst hι
    rw [core_arithmetic_le_lem_12, core_arithmetic_ne_lem_130, prod_eq_lem_438, Function.update_self, Function.update_self]
    have : propIndicator (∀ i, (κ i).1 = core_arithmetic_eq_lem_13762 t q (σ i)) = propIndicator (_ ∧ _) :=
      core_arithmetic_eq_lem_7614 ⟨fun h => ⟨h (z (polynomial_rings_dvd_of_mvpoly_poly_lem D q)), fun i (_ : i ≠ _) => h i⟩, fun h i => by
        by_cases hi : i = z (polynomial_rings_dvd_of_mvpoly_poly_lem D q); exacts [hi ▸ h.1, h.2 i hi]⟩
    rw [this, prod_eq_lem_524]
    ring
  · simp [hι]

def IsAbsMemPred36 {Y : V → Type} (ι : Z₀) : ∀ p : V ⊕ Q D, matrix_linear_mem_lem_2650 Y (fun _ : Q D => towerBound Z₀ W₀ t) p → Z₀
  | .inl _, _ => ι
  | .inr _, x => x.1.1

theorem core_arithmetic_mem_lem_62 (z₀ : B → Z₀) : coreArithmeticDef_8 t T T₀ = mvpoly_poly_lin_indep_le_lem (wt t T T₀ fun _ => univ) fun p h x =>
    IsAbsPropPred52 t (MatrixLinearNs622 univ) (IsCoreArithmeticExistsPred314 univ) (fun q z => z (polynomial_rings_dvd_of_mvpoly_poly_lem D q)) p h x *
      propIndicator (∀ b, p ∈ IsAbsExistsPred304 V (fun q => polynomial_rings_dvd_of_mvpoly_poly_lem D q = b) → IsAbsMemPred36 t (z₀ b) p x = h.1.2.1 b) := by
  unfold coreArithmeticDef_8
  congr 1
  funext p h x
  rcases p with v | q
  · simp [IsAbsPropPred52]
  · by_cases hq : x.1.1 = h.1.2.1 (polynomial_rings_dvd_of_mvpoly_poly_lem D q) <;> simp [IsAbsPropPred52, gen, IsAbsMemPred36, hq]

omit [Fintype B] [DecidableEq B] in
theorem core_arithmetic_eq_lem_4446 {a : D.A} (ha : D.IsConvexMeasureNePred2 a) : MatrixLinearNs622 univ (.inl a : Q D) := by
  rcases ha with h | h
  exacts [.inl ⟨_, mem_univ _, (Option.ne_none_iff_exists'.1 h).choose_spec⟩, .inr ⟨rfl, h⟩]

variable {ε γ₀ : ℝ} (hD : D.CoreArithmeticNs3170 ε γ₀) (F : Flat) (y : V → EuclideanPlaneR2)
include hD

omit [Fintype B] [DecidableEq V] in
theorem core_arithmetic_eq_lem_22250 (b : B) : (IsAbsExistsPred304 V fun q : Q D => MatrixLinearNs622 univ q ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b).Nonempty := by
  obtain ⟨a, rfl, ha⟩ := (hD.IsCoreArithmeticNeZeroPred34 b).1
  exact ⟨.inr (.inl a), core_arithmetic_iff_lem_92.2 ⟨core_arithmetic_eq_lem_4446 ha, rfl⟩⟩

theorem abs_le_lem_484 (b : B) :
    integralDef_36 (coreArithmeticDef_2916 D '' {q | polynomial_rings_dvd_of_mvpoly_poly_lem D q = b}) - integralDef_36 (coreArithmeticDef_2916 D '' {q | MatrixLinearNs622 univ q ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b}) ≤ ε := by
  have h2 : integralDef_36 (D.pos '' {a | D.node a = b ∧ D.IsConvexMeasureNePred2 a}) ≤
      integralDef_36 (coreArithmeticDef_2916 D '' {q | MatrixLinearNs622 univ q ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b}) :=
    abs_le_lem_514 (by rintro _ ⟨a, ⟨rfl, ha⟩, rfl⟩; exact ⟨.inl a, ⟨core_arithmetic_eq_lem_4446 ha, rfl⟩, rfl⟩)
      (abs_eq_lem_870 _)
  linarith [(hD.IsCoreArithmeticNeZeroPred34 b).2, abs_le_lem_916 hD (r := (polynomial_rings_dvd_of_mvpoly_poly_lem D · = b)) fun _ => id]

theorem log_card_ne_zero_lem_4 (z₀ : B → Z₀) (h0 : coreArithmeticDef_8 t T T₀ ≠ 0) : IsCoreArithmeticEqPred1650 t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_8 t T T₀) (D.coreArithmeticDef_1124 y)) ≤
      F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticEqPred1650 t T T₀ (fun _ => univ) univ) (D.coreArithmeticDef_1124 y)) +
      Fintype.card B * ε * Real.log (Fintype.card Z₀) := by
  have hS := core_arithmetic_eq_lem_22250 (V := V) hD
  have val_fld_6544 : ∀ b, IsAbsExistsPred304 V (fun q : Q D => MatrixLinearNs622 univ q ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b) ⊆ IsAbsExistsPred304 V fun q => polynomial_rings_dvd_of_mvpoly_poly_lem D q = b :=
    fun b => abs_subset_lem_28 fun _ h => h.2
  have hf : ∀ b, ∀ u ∈ IsAbsExistsPred304 V (fun q : Q D => MatrixLinearNs622 univ q ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b), ∀ (h : CoreArithmeticNs2198 Z₀ W₀ X X₀ t) x,
      IsAbsPropPred52 t (MatrixLinearNs622 univ) (IsCoreArithmeticExistsPred314 univ) (fun q z => z (polynomial_rings_dvd_of_mvpoly_poly_lem D q)) u h x ≠ 0 →
        IsAbsMemPred36 t (z₀ b) u x = h.1.2.1 b := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (core_arithmetic_iff_lem_814 v)
    obtain ⟨hq, rfl⟩ := core_arithmetic_iff_lem_92.1 hu
    exact core_arithmetic_eq_lem_4918 (right_ne_zero_of_mul (left_ne_zero_of_mul hx)) hq
  rw [core_arithmetic_mem_lem_62 t T T₀ z₀] at h0 ⊢
  have key := log_card_sum_le_lem_74 F (D.coreArithmeticDef_1124 y) (wt t T T₀ fun _ => univ) (fun b => IsAbsMemPred36 t (z₀ b))
    (fun b (h : CoreArithmeticNs2198 Z₀ W₀ X X₀ t) => h.1.2.1 b) hS val_fld_6544 hf
  refine ⟨core_arithmetic_ne_zero_lem_698 hS val_fld_6544 hf h0, key.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)))⟩
  simp only [abs_eq_lem_1288]
  simpa using sum_le_card_nsmul univ _ ε fun b _ => abs_le_lem_484 hD b

theorem log_card_sum_ne_zero_lem_6 (h0 : T₀ ≠ 0) (hact : t.coreArithmeticDef_350 T ≠ 0) : IsCoreArithmeticEqPred1650 t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (core_arithmetic_eq_lem_4396 (T₀.coreArithmeticDef_24 D.node) (Sum.elim y D.pos)) + F.val (core_arithmetic_eq_lem_4396 (t.coreArithmeticDef_350 T) (D.coreArithmeticDef_1124 y)) ≤
      F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticEqPred1650 t T T₀ (fun _ => univ) univ) (D.coreArithmeticDef_1124 y)) +
        Fintype.card B * ε * Real.log (Fintype.card Z₀) +
          (1 - Fintype.card Z₀) * ∑ b, t.core_arithmetic_eq_lem_36 b := by
  obtain ⟨z₀, -⟩ := Function.ne_iff.1 h0
  have hc := (core_arithmetic_eq_lem_882 (D := D) T₀).matrix_linear_ne_zero_lem_18 (core_arithmetic_ne_zero_lem_100 (core_arithmetic_ne_zero_of_surj_lem T₀ hD.combinatorics_graph_eq_lem_462 h0) _)
  have ha := (core_arithmetic_eq_lem_20540 t T).matrix_linear_ne_zero_lem_18 hact
  have he := sum_ne_zero_lem_84 (V := V) t
  have hR := (core_arithmetic_prop_of_surj_lem_12 t T T₀).matrix_linear_ne_zero_lem_18 (core_arithmetic_ne_zero_lem_108 (core_arithmetic_ne_zero_lem_108 hc ha) (core_arithmetic_ne_zero_lem_310 fun _ => he))
  have hf : coreArithmeticDef_8 t T T₀ ≠ 0 := fun h => hR (by funext x; simp [tensorKronecker, h])
  obtain ⟨hn, core_arithmetic_eq_lem_15176⟩ := log_card_ne_zero_lem_4 t T T₀ hD F y z₀ hf
  have h1 := F.tensor_liouville_le_lem_2 (core_arithmetic_prop_of_surj_lem_12 t T T₀) (D.coreArithmeticDef_1124 y)
  rw [F.mul _ _ _ (core_arithmetic_ne_zero_lem_108 hc ha) (core_arithmetic_ne_zero_lem_310 fun _ => he), F.mul _ _ _ hc ha,
    F.sum_eq_lem_390 _ (fun _ => he),
    F.mul _ _ _ he hf, le_antisymm (sum_le_lem_1306 t hD F y) (sum_le_lem_1182 t F y)] at h1
  have h2 := F.tensor_liouville_le_lem_2 (core_arithmetic_eq_lem_882 (D := D) T₀) (D.coreArithmeticDef_1124 y)
  rw [F.push', show D.coreArithmeticDef_1124 y ∘ Sum.map id Sum.inl = Sum.elim y D.pos by
    funext p; rcases p with v | a <;> rfl] at h2
  simp only [sum_const, card_univ, nsmul_eq_mul] at h1
  exact ⟨hn, by linarith [F.tensor_liouville_le_lem_2 (core_arithmetic_eq_lem_20540 t T) (D.coreArithmeticDef_1124 y)]⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
