module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart17
import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEq

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74
open CoreArithmeticNs3666 MatrixLinearNs370 CoreArithmeticNs3634
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def IsCoreArithmeticEqPred2 (x : (towerBound → Γ) → W.M.F) (y : (towerBound → Δ) → W.M.F) (E : towerBound → Γ × Δ) : W.M.F :=
  x (fun ω => (E ω).1) ⊞₂ y fun ω => (E ω).2

theorem core_arithmetic_prop_lem_3102 {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {A : towerBound → Γ} {B : towerBound → Δ} {A' : towerBound → Γ'} {B' : towerBound → Δ'}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) (mvpoly_poly_eq_lem_28 A' B'))) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A A') (mvpoly_poly_eq_lem_28 B B')) := h.comp (convex_measure_eq_lem_4216 (Equiv.prodProdProdComm _ _ _ _))

variable {x x' : (towerBound → Γ) → W.M.F} {y y' : (towerBound → Δ) → W.M.F}
theorem core_arithmetic_eq_lem_12078 (hx : Eqv x) (hy : Eqv y) : Eqv (IsCoreArithmeticEqPred2 x y) := fun g E hE => by
  have u : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => (E ω).1) fun ω => (E ω).2) := hE
  rw [IsCoreArithmeticEqPred2, convex_measure_eq_lem_3814, hx g _ u.computable_eq_lem_10, hy g _ u.snd]
  rfl

section Limits
variable [AddCommGroup Γ]
theorem core_arithmetic_prop_of_tendsto_lem {xs : ℕ → (towerBound → Γ) → W.M.F} (h : ∀ n, Le (xs n) x')
    (lim : ∀ E, MatrixLinearNs1134 E → Tendsto (fun n => xs n E) atTop (𝓝 (x E))) : Le x x' := fun E E' hE => by
  have box : ∀ L, MatrixLinearNs1134 L → Tendsto (fun n => xs n L ⊞₂ x' E') atTop (𝓝 (x L ⊞₂ x' E')) := fun L hL => by
    simpa only [Function.comp_def] using
      (convex_measure_le_of_cont_lem_2.tendsto (x L, x' E')).comp ((lim L hL).prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique (box _ (hE.matrix_linear_eq_lem_2346 id).computable_eq_lem_10) ((box E hE.computable_eq_lem_10).congr fun n => (h n E E' hE).symm)
theorem core_arithmetic_eq_lem_6978 {c : ℝ≥0} (hc : c ≠ 0) (h : Le (fun E => c • x E) fun E => c • x' E) : Le x x' := by
  simpa only [inv_smul_smul₀ hc] using h.smul c⁻¹
theorem core_arithmetic_eq_lem_2206 {x'' : (towerBound → Γ) → W.M.F} (h : Le x x') (e : ∀ E, MatrixLinearNs1134 E → x' E = x'' E) : Le x x'' :=
  fun E E' hE => e E' hE.snd ▸ h E E' hE
variable [AddCommGroup Δ]
theorem core_arithmetic_eq_lem_6892 (e : Δ ≃+ Γ) (h : Le x x') : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E) := fun E E' hE => by
  simpa only [Function.comp_def, map_add] using
    h (e ∘ E) (e ∘ E') (hE.comp (convex_measure_eq_lem_4216 (e.toEquiv.prodCongr e.toEquiv)))
theorem core_arithmetic_eq_lem_5446 (e : Δ ≃+ Γ) (h : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E)) : Le x x' := by
  simpa only [Function.comp_def, AddEquiv.apply_symm_apply] using core_arithmetic_eq_lem_6892 e.symm h
end Limits

variable [W.IsDense]
theorem core_arithmetic_eq_lem_20798 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) {A : towerBound → Γ} {B : towerBound → Δ} (u : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B)) : ConvexMeasureConeNs14 (x A ⊞₂ y B) :=
  (convex_measure_eq_lem_350 u.mvpoly_poly_val_le_lem (hx.coreArithmeticDef_824 _ u.computable_eq_lem_10) (hx.eqv.polynomial_rings_exists_lem u.computable_eq_lem_10) (hy.eqv.polynomial_rings_exists_lem u.snd)).2 (hy.coreArithmeticDef_824 _ u.snd)
theorem core_arithmetic_eq_lem_7752 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) : ConvexMeasureStruct116 (IsCoreArithmeticEqPred2 x y) :=
  ⟨core_arithmetic_eq_lem_12078 hx.eqv hy.eqv, fun E hE => core_arithmetic_eq_lem_20798 hx hy (A := fun ω => (E ω).1) (B := fun ω => (E ω).2) hE⟩

theorem core_arithmetic_eq_lem_5274 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) (hx' : Eqv x') (hy' : Eqv y') {A A' : towerBound → Γ} {B B' : towerBound → Δ}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) (mvpoly_poly_eq_lem_28 A' B'))) :
    (x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B') = (x A ⊞₂ x' A') ⊞₂ (y B ⊞₂ y' B') := by
  obtain ⟨u, u', ind⟩ := convex_measure_iff_lem_102.1 h
  exact (convex_measure_eq_lem_7626 ind (hx.coreArithmeticDef_824 _ u.computable_eq_lem_10) (hy.coreArithmeticDef_824 _ u.snd) (core_arithmetic_eq_lem_20798 hx hy u)
    ((hx.eqv.polynomial_rings_exists_lem u.computable_eq_lem_10).mono (convex_measure_eq_lem_7102 A B)) ((hy.eqv.polynomial_rings_exists_lem u.snd).mono (inj_eq_lem_156 A B))
    ((hx'.polynomial_rings_exists_lem u'.computable_eq_lem_10).mono (convex_measure_eq_lem_7102 A' B')) ((hy'.polynomial_rings_exists_lem u'.snd).mono (inj_eq_lem_156 A' B'))).2.2.symm

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem core_arithmetic_prop_lem_540 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x') (h₂ : Le y y') :
    Le (IsCoreArithmeticEqPred2 x y) (IsCoreArithmeticEqPred2 x' y') := fun E E' hE => by
  have cross := core_arithmetic_prop_lem_3102 (A := fun ω => (E ω).1) (B := fun ω => (E ω).2) hE
  refine (core_arithmetic_eq_lem_5274 hx hy hx' hy' (hE.matrix_linear_eq_lem_2346 id)).trans (.trans ?_ (core_arithmetic_eq_lem_5274 hx hy hx' hy' hE).symm)
  exact congrArg₂ (· ⊞₂ ·) (h₁ _ _ cross.computable_eq_lem_10) (h₂ _ _ cross.snd)

omit [AddCommGroup Γ] [AddCommGroup Δ] in
theorem core_arithmetic_eq_lem_6276 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) (hx' : Eqv x') (hy' : ConvexMeasureStruct116 y') {A A' : towerBound → Γ} {B B' : towerBound → Δ}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) (mvpoly_poly_eq_lem_28 A' B'))) :
    absDef_484 (mvpoly_poly_eq_lem_28 A A') ((x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B')) = x A ⊞₂ x' A' := by
  have cross := core_arithmetic_prop_lem_3102 h
  have fix : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A A') (x A ⊞₂ x' A') := (core_arithmetic_eq_lem_12078 hx.eqv hx').polynomial_rings_exists_lem cross.computable_eq_lem_10
  have fix' : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B B') (y B ⊞₂ y' B') := (core_arithmetic_eq_lem_12078 hy.eqv hy'.eqv).polynomial_rings_exists_lem cross.snd
  rw [core_arithmetic_eq_lem_5274 hx hy hx' hy'.eqv h, convex_measure_eq_lem_5090,
    convex_measure_eq_lem_982 cross.mvpoly_poly_val_le_lem.symm (core_arithmetic_eq_lem_17244 _) (core_arithmetic_eq_lem_20798 hy hy' cross.snd) fix' fix]
  exact CoreArithmeticNs176.convex_measure_mem_lem_500 ((closed_abs_eq_lem_2 _).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 _).2) fix

omit [Fintype Γ] [W.IsDense] in
theorem core_arithmetic_eq_lem_6370 (A A' : towerBound → Γ) (u : W.M.F) : absDef_484 (mvpoly_poly_eq_lem_28 (fun ω => A ω + A' ω) A') u = absDef_484 (mvpoly_poly_eq_lem_28 A A') u :=
  convex_measure_eq_lem_4194 (convex_measure_exists_lem_434 (fun c : Γ × Γ => (c.1 + c.2, c.2)) (mvpoly_poly_eq_lem_28 A A')) (fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ e₂.symm))) e₂) u

theorem core_arithmetic_prop_lem_3542 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) (hx' : Eqv x') (hy' : ConvexMeasureStruct116 y') (h : Le (IsCoreArithmeticEqPred2 x y) (IsCoreArithmeticEqPred2 x' y')) :
    Le x x' := fun A A' hA => by
  obtain ⟨B, hB, ind⟩ := sum_eq_zero_of_submodule_card_lem (Δ × Δ) hA.1
  have all : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A fun ω => (B ω).1) (mvpoly_poly_eq_lem_28 A' fun ω => (B ω).2)) :=
    core_arithmetic_prop_lem_3102 (convex_measure_iff_lem_102.2 ⟨hA, (hB :), ind.symm⟩ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A A') B))
  have IsSumEqZeroPred6 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (fun ω => A ω + A' ω) fun ω => (B ω).1 + (B ω).2) (mvpoly_poly_eq_lem_28 A' fun ω => (B ω).2)) :=
    all.matrix_linear_eq_lem_2346 id
  rw [← core_arithmetic_eq_lem_6276 hx hy hx' hy' all, ← core_arithmetic_eq_lem_6276 hx hy hx' hy' IsSumEqZeroPred6, core_arithmetic_eq_lem_6370]
  have fixed := h _ _ all
  exact congrArg (absDef_484 (mvpoly_poly_eq_lem_28 A A')) fixed

end PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74
