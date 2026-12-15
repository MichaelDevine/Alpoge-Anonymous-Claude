module

public import Proofs.ConvexMeasure.ConvexMeasureConeNs2ConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74
open _root_.PlacedTensorLiouville
open CoreArithmeticNs3666 MatrixLinearNs370 CoreArithmeticNs3634
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def IsCoreArithmeticEqPred2 (x : (towerBound → Γ) → W.M.F) (y : (towerBound → Δ) → W.M.F) (E : towerBound → Γ × Δ) : W.M.F :=
  x (fun ω => (E ω).1) ⊞₂ y fun ω => (E ω).2

theorem core_arithmetic_prop_lem_3102 {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {A : towerBound → Γ} {B : towerBound → Δ}
    {A' : towerBound → Γ'} {B' : towerBound → Δ'} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) (mvpoly_poly_eq_lem_28 A' B'))) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A A') (mvpoly_poly_eq_lem_28 B B')) :=
  h.comp (convex_measure_eq_lem_4216 (Equiv.prodProdProdComm Γ Δ Γ' Δ'))

variable {x x' : (towerBound → Γ) → W.M.F} {y y' : (towerBound → Δ) → W.M.F}
theorem core_arithmetic_eq_lem_12078 (hx : Eqv x) (hy : Eqv y) : Eqv (IsCoreArithmeticEqPred2 x y) := fun g E hE => by
  obtain ⟨a, b, -⟩ := convex_measure_iff_lem_102.1 hE
  rw [IsCoreArithmeticEqPred2, convex_measure_eq_lem_3814, hx g _ a, hy g _ b]
  rfl

section Limits
variable [AddCommGroup Γ]
theorem core_arithmetic_prop_of_tendsto_lem {xs : ℕ → (towerBound → Γ) → W.M.F} (h : ∀ n, Le (xs n) x')
    (lim : ∀ E, MatrixLinearNs1134 E → Tendsto (fun n => xs n E) atTop (𝓝 (x E))) :
    Le x x' := fun E E' hE => by
  obtain ⟨u, -, i⟩ := convex_measure_iff_lem_102.1 hE
  have t := fun (D : towerBound → Γ) (hD : MatrixLinearNs1134 D) =>
    (convex_measure_le_of_cont_lem_2.tendsto (x D, x' E')).comp ((lim D hD).prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique ((t _ (shift u i fun c => c).1).congr fun n => h n E E' hE) (t E u)

theorem core_arithmetic_eq_lem_6978 {c : ℝ≥0} (hc : c ≠ 0) (h : Le (fun E => c • x E) fun E => c • x' E) :
    Le x x' := by
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h.smul c⁻¹

theorem core_arithmetic_eq_lem_2206 {x'' : (towerBound → Γ) → W.M.F} (h : Le x x')
    (e : ∀ E, MatrixLinearNs1134 E → x' E = x'' E) : Le x x'' :=
  fun E E' hE => e E' (convex_measure_iff_lem_102.1 hE).2.1 ▸ h E E' hE

variable [AddCommGroup Δ]
theorem core_arithmetic_eq_lem_6892 (e : Δ ≃+ Γ) (h : Le x x') : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E) :=
  fun E E' hE => by
    simpa only [Function.comp_def, map_add] using
      h (e ∘ E) (e ∘ E') (hE.comp (convex_measure_eq_lem_4216 (e.toEquiv.prodCongr e.toEquiv)))

theorem core_arithmetic_eq_lem_5446 (e : Δ ≃+ Γ) (h : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E)) :
    Le x x' := by
  simpa only [Function.comp_def, AddEquiv.apply_symm_apply] using core_arithmetic_eq_lem_6892 e.symm h

end Limits

variable [W.IsDense]
theorem core_arithmetic_eq_lem_20798 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) {A : towerBound → Γ} {B : towerBound → Δ} (u : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B)) :
    ConvexMeasureConeNs14 (x A ⊞₂ y B) :=
  let ⟨a, b, i⟩ := convex_measure_iff_lem_102.1 u
  (convex_measure_eq_lem_350 i (hx.coreArithmeticDef_824 A a) (hx.eqv.polynomial_rings_exists_lem a) (hy.eqv.polynomial_rings_exists_lem b)).2 (hy.coreArithmeticDef_824 B b)

theorem core_arithmetic_eq_lem_7752 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) : ConvexMeasureStruct116 (IsCoreArithmeticEqPred2 x y) :=
  ⟨core_arithmetic_eq_lem_12078 hx.eqv hy.eqv, fun _ hE => core_arithmetic_eq_lem_20798 hx hy hE⟩

theorem core_arithmetic_eq_lem_5274 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) (hx' : Eqv x') (hy' : Eqv y') {A A' : towerBound → Γ}
    {B B' : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) (mvpoly_poly_eq_lem_28 A' B'))) :
    (x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B') = (x A ⊞₂ x' A') ⊞₂ (y B ⊞₂ y' B') := by
  obtain ⟨u, u', i⟩ := convex_measure_iff_lem_102.1 h
  obtain ⟨⟨a, b, -⟩, a', b', -⟩ := And.intro (convex_measure_iff_lem_102.1 u) (convex_measure_iff_lem_102.1 u')
  exact (convex_measure_eq_lem_7626 i (hx.coreArithmeticDef_824 A a) (hy.coreArithmeticDef_824 B b) (core_arithmetic_eq_lem_20798 hx hy u)
    ((hx.eqv.polynomial_rings_exists_lem a).mono (convex_measure_eq_lem_7102 _ _)) ((hy.eqv.polynomial_rings_exists_lem b).mono (inj_eq_lem_156 _ _))
    ((hx'.polynomial_rings_exists_lem a').mono (convex_measure_eq_lem_7102 _ _)) ((hy'.polynomial_rings_exists_lem b').mono (inj_eq_lem_156 _ _))).2.2.symm

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem core_arithmetic_prop_lem_540 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x')
    (h₂ : Le y y') : Le (IsCoreArithmeticEqPred2 x y) (IsCoreArithmeticEqPred2 x' y') := fun E E' hE => by
  obtain ⟨u, u', i⟩ := convex_measure_iff_lem_102.1 hE
  have s := shift u i fun c => c
  obtain ⟨p, q, -⟩ := convex_measure_iff_lem_102.1 (core_arithmetic_prop_lem_3102 hE)
  simp only [IsCoreArithmeticEqPred2, Prod.fst_add, Prod.snd_add]
  rw [core_arithmetic_eq_lem_5274 hx hy hx' hy' (convex_measure_iff_lem_102.2 ⟨s.1, u', s.2⟩), h₁ _ _ p, h₂ _ _ q,
    core_arithmetic_eq_lem_5274 hx hy hx' hy' hE]

omit [AddCommGroup Γ] [AddCommGroup Δ] in
theorem core_arithmetic_eq_lem_6276 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) (hx' : Eqv x') (hy' : ConvexMeasureStruct116 y') {A A' : towerBound → Γ}
    {B B' : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A B) (mvpoly_poly_eq_lem_28 A' B'))) :
    absDef_484 (mvpoly_poly_eq_lem_28 A A') ((x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B')) = x A ⊞₂ x' A' := by
  obtain ⟨u, u', i⟩ := convex_measure_iff_lem_102.1 (core_arithmetic_prop_lem_3102 h)
  obtain ⟨⟨a, a', -⟩, b, b', -⟩ := And.intro (convex_measure_iff_lem_102.1 u) (convex_measure_iff_lem_102.1 u')
  have coreArithmeticDef_1330 := (closed_abs_eq_lem_2 (mvpoly_poly_eq_lem_28 A A')).1.box _
    ((hx.eqv.polynomial_rings_exists_lem a).mono (convex_measure_eq_lem_7102 _ _)) _ ((hx'.polynomial_rings_exists_lem a').mono (inj_eq_lem_156 _ _))
  have schemesCurvesDef_832 := (closed_abs_eq_lem_2 (mvpoly_poly_eq_lem_28 B B')).1.box _
    ((hy.eqv.polynomial_rings_exists_lem b).mono (convex_measure_eq_lem_7102 _ _)) _ ((hy'.eqv.polynomial_rings_exists_lem b').mono (inj_eq_lem_156 _ _))
  rw [core_arithmetic_eq_lem_5274 hx hy hx' hy'.eqv h, convex_measure_eq_lem_5090, convex_measure_eq_lem_982 i.symm (fun _ _ e => e)
    (core_arithmetic_eq_lem_20798 hy hy' u') schemesCurvesDef_832 coreArithmeticDef_1330, absDef_484]
  exact CoreArithmeticNs176.convex_measure_mem_lem_500 ((closed_abs_eq_lem_2 _).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 _).2) coreArithmeticDef_1330

omit [Fintype Γ] [W.IsDense] in
theorem core_arithmetic_eq_lem_6370 (A A' : towerBound → Γ) (u : W.M.F) :
    absDef_484 (mvpoly_poly_eq_lem_28 (fun ω => A ω + A' ω) A') u = absDef_484 (mvpoly_poly_eq_lem_28 A A') u :=
  convex_measure_eq_lem_4194 (fun _ _ e => by simp_all) (fun _ _ e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e; simp_all) u

theorem core_arithmetic_prop_lem_3542 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) (hx' : Eqv x') (hy' : ConvexMeasureStruct116 y')
    (h : Le (IsCoreArithmeticEqPred2 x y) (IsCoreArithmeticEqPred2 x' y')) : Le x x' := fun A A' hA => by
  obtain ⟨F, hF, i⟩ := sum_eq_zero_of_submodule_card_lem (Δ × Δ) hA.1
  have u : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A fun ω => (F ω).1) (mvpoly_poly_eq_lem_28 A' fun ω => (F ω).2)) :=
    core_arithmetic_prop_lem_3102 (convex_measure_iff_lem_102.2 ⟨hA, hF, i.symm⟩)
  obtain ⟨v, w, j⟩ := convex_measure_iff_lem_102.1 u
  have s := shift v j fun c => c
  have e := congrArg (absDef_484 (mvpoly_poly_eq_lem_28 (fun ω => A ω + A' ω) A')) (h _ _ u)
  simp only [IsCoreArithmeticEqPred2, Prod.fst_add, Prod.snd_add] at e
  rwa [core_arithmetic_eq_lem_6276 hx hy hx' hy' (convex_measure_iff_lem_102.2 ⟨s.1, w, s.2⟩), core_arithmetic_eq_lem_6370,
    core_arithmetic_eq_lem_6276 hx hy hx' hy' u] at e

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74
