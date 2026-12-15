module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SubmoduleLe94
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
import Proofs.ConvexMeasure.IndepFramesSurjective
import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3
import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2
import Proofs.ConvexMeasure.ConvexMeasureNs2046ConvexMeasureEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart55

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : towerBound → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A B : σ → ℕ → ℝ → ℝ≥0} {F : towerBound → σ → ZMod (p ^ n)}

private theorem convex_measure_eq_zero_lem_482 (hF : MatrixLinearNs1134 F) : ∃ ℒ : Set W.M.F, CoreArithmeticNs488 ℒ ∧
    (∀ α x, Cone (S.complex_analytic_eq_lem_98 n (fun ω => F ω α)) x → x ∈ ℒ) ∧ (∀ x ∈ ℒ, ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 F x) ∧
    ∀ α α' x x', α ≠ α' → Cone (S.complex_analytic_eq_lem_98 n (fun ω => F ω α)) x → Cone (S.complex_analytic_eq_lem_98 n (fun ω => F ω α')) x' →
      tensorLiouvilleDef_126 x x' = 0 :=
  S.convex_measure_eq_zero_of_zmod_lem_32 (E := fun α ω => F ω α) hF

omit [W.IsDense] in
private theorem convex_measure_eq_lem_5760 (hF : MatrixLinearNs1134 F) (α : σ) : MatrixLinearNs1134 fun ω => F ω α :=
  ((convex_measure_iff_lem_316 (E := fun α ω => F ω α)).1 hF).1 α

omit [W.IsDense] in
private theorem zmod_eq_lem_1086 (x y : W.M.F) : dist x y ^ 2 = tensorLiouvilleDef_126 x x + tensorLiouvilleDef_126 y y - 2 * tensorLiouvilleDef_126 x y := by
  simp only [tensorLiouvilleDef_126, dist_self]
  ring

private def mvpolyPolyDef_60 : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) where
  toFun q := Sum.elim (q.1 + q.2) q.2
  invFun f := (fun α => f (Sum.inl α) - f (Sum.inr α), fun α => f (Sum.inr α))
  left_inv q := by ext <;> simp
  right_inv f := by ext (_ | _) <;> simp

private def zmodDef_56 : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) :=
  (Equiv.sumArrowEquivProdArrow σ σ (ZMod (p ^ n))).symm

private theorem convex_measure_eq_of_zmod_lem_430 {E E' : towerBound → σ → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) (α : σ) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => E ω α) fun ω => E' ω α) :=
  h.comp (convex_measure_prop_of_surj_lem_8 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α)) fun q => ⟨(fun _ => q.1, fun _ => q.2), rfl⟩)

private theorem convex_measure_eq_lem_4666 (hF : MatrixLinearNs1134 F) {α γ : σ} (hαγ : α ≠ γ) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => F ω α) fun ω => F ω γ) :=
  hF.comp (convex_measure_prop_of_surj_lem_8 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prod
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) γ)) fun q =>
      ⟨Function.update (fun _ => q.2) α q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hαγ.symm])⟩)

private def convexMeasureDef_306 {α γ : σ} (hαγ : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (c : ZMod (p ^ n)) :
    (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) where
  toFun x := Function.update x α (β * x α + c * x γ)
  invFun x := Function.update x α ((β⁻¹ : (ZMod (p ^ n))ˣ) * (x α - c * x γ))
  left_inv x := by
    funext j
    rcases eq_or_ne j α with rfl | hj
    · simp [Function.update_of_ne hαγ.symm]
    · simp [Function.update_of_ne hj]
  right_inv x := by
    funext j
    rcases eq_or_ne j α with rfl | hj
    · simp [Function.update_of_ne hαγ.symm]
    · simp [Function.update_of_ne hj]

omit [W.IsDense] in
private theorem convex_measure_eq_zero_lem_266 (x : W.M.F) : tensorLiouvilleDef_126 x x = norm_integral_eq_of_measurable_lem x ^ 2 := by
  simp only [tensorLiouvilleDef_126, dist_self]
  ring

private theorem log_eq_lem_228 : (zmodDef_38 p).real Set.univ = Real.log p := by
  have h1 : (zmodDef_38 p).real Set.univ = ((zmodDef_38 p).map Real.log).real Set.univ := by
    rw [measureReal_def, measureReal_def, Measure.map_apply Real.measurable_log MeasurableSet.univ,
      Set.preimage_univ]
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [h1, ConvexMeasureNs2046.measurable_log_eq_lem, measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ico, zero_add, sub_zero, ENNReal.toReal_ofReal diff_on_diff_exists_lem_8]

theorem convex_measure_eq_lem_2708 (hA : ∀ α, ConvexMeasureNs1910 n (A α)) : ConvexMeasureStruct116 (ideal_mem_of_mvpoly_poly_lem S n A) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · simp only [ideal_mem_of_mvpoly_poly_lem, abs_eq_lem_178]
    exact convex_measure_eq_lem_5068 fun α _ => (convex_measure_eq_lem_180 S (hA α)).eqv g _ (convex_measure_eq_lem_5760 hE α)
  · obtain ⟨ℒ, h_step_hyp_57356, hmem, hN, -⟩ := convex_measure_eq_zero_lem_482 S hE
    exact (hN _ (h_step_hyp_57356.core_arithmetic_mem_lem_430 fun α _ => hmem α _ (abs_mem_lem_258 S (hA α)))).1

theorem convex_measure_eq_lem_2588 (hA : ∀ α, ConvexMeasureNs1910 n (A α)) (hF : MatrixLinearNs1134 F) : ConvexMeasureConeNs2 F (ideal_mem_of_mvpoly_poly_lem S n A F) := by
  obtain ⟨ℒ, h_step_hyp_57356, hmem, hN, -⟩ := convex_measure_eq_zero_lem_482 S hF
  exact (hN _ (h_step_hyp_57356.core_arithmetic_mem_lem_430 fun α _ => hmem α _ (abs_mem_lem_258 S (hA α)))).2

theorem convex_measure_eq_lem_3290 (hA : ∀ α, ConvexMeasureNs1910 n (A α)) (hB : ∀ α, ConvexMeasureNs1910 n (B α)) (hF : MatrixLinearNs1134 F) :
    ideal_mem_of_mvpoly_poly_lem S n (A + B) F = ideal_mem_of_mvpoly_poly_lem S n A F ⊞₂ ideal_mem_of_mvpoly_poly_lem S n B F := by
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -, -⟩ := convex_measure_eq_zero_lem_482 S hF
  refine Eq.trans ?_ (h_step_hyp_57356.convex_measure_eq_lem_5844 (fun α _ => hmem α _ (abs_mem_lem_258 S (hA α))) fun α _ => hmem α _ (abs_mem_lem_258 S (hB α)))
  exact convex_measure_eq_lem_5068 fun α _ => convex_measure_eq_lem_6886 S (hA α) (hB α) (convex_measure_eq_lem_5760 hF α)

theorem convex_measure_eq_of_zmod_lem_190 (hA : ∀ α, ConvexMeasureNs1910 n (A α)) (t : ℝ≥0) (hF : MatrixLinearNs1134 F) :
    ideal_mem_of_mvpoly_poly_lem S n (t • A) F = t • ideal_mem_of_mvpoly_poly_lem S n A F := by
  simp only [ideal_mem_of_mvpoly_poly_lem, convex_measure_eq_lem_336]
  exact convex_measure_eq_lem_5068 fun α _ => artin_galois_mem_lem_746 S (hA α) t (convex_measure_eq_lem_5760 hF α)

theorem sum_eq_lem_664 (hA : ∀ α, ConvexMeasureNs1910 n (A α)) (hB : ∀ α, ConvexMeasureNs1910 n (B α)) (hF : MatrixLinearNs1134 F) :
    tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n A F) (ideal_mem_of_mvpoly_poly_lem S n B F) = ∑ α, matrixMatrixDef_4 p n (A α) (B α) := by
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -, h_step_hyp_7524⟩ := convex_measure_eq_zero_lem_482 S hF
  simp only [ideal_mem_of_mvpoly_poly_lem]
  rw [h_step_hyp_57356.sum_mem_lem_946 (fun α _ => hmem α _ (abs_mem_lem_258 S (hA α))) fun α _ => hmem α _ (abs_mem_lem_258 S (hB α))]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single α (fun β _ hβ => h_step_hyp_7524 α β _ _ (Ne.symm hβ) (abs_mem_lem_258 S (hA α)) (abs_mem_lem_258 S (hB β)))
    (by simp)]
  exact convex_measure_eq_lem_6076 S (hA α) (hB α) (convex_measure_eq_lem_5760 hF α)

theorem sum_eq_lem_2412 (hA : ∀ α, ConvexMeasureNs1910 n (A α)) (hB : ∀ α, ConvexMeasureNs1910 n (B α)) (hF : MatrixLinearNs1134 F) :
    dist (ideal_mem_of_mvpoly_poly_lem S n A F) (ideal_mem_of_mvpoly_poly_lem S n B F) ^ 2 = ∑ α, finrankSubmoduleLogDef p n (A α) (B α) := by
  rw [zmod_eq_lem_1086, sum_eq_lem_664 S hA hA hF, sum_eq_lem_664 S hB hB hF, sum_eq_lem_664 S hA hB hF, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hα := convex_measure_eq_lem_5760 hF α
  rw [← convex_measure_eq_lem_4504 S (hA α) (hB α) hα, zmod_eq_lem_1086, convex_measure_eq_lem_6076 S (hA α) (hA α) hα, convex_measure_eq_lem_6076 S (hB α) (hB α) hα,
    convex_measure_eq_lem_6076 S (hA α) (hB α) hα]

theorem convex_measure_eq_of_zmod_lem_238 {τ : Type} [Fintype τ] [DecidableEq τ] {A : σ ⊕ τ → ℕ → ℝ → ℝ≥0}
    {F : towerBound → σ ⊕ τ → ZMod (p ^ n)} (hA : ∀ α, ConvexMeasureNs1910 n (A α)) (hF : MatrixLinearNs1134 F) :
    ideal_mem_of_mvpoly_poly_lem S n A F = ideal_mem_of_mvpoly_poly_lem S n (fun α => A (Sum.inl α)) (fun ω α => F ω (Sum.inl α)) ⊞₂
      ideal_mem_of_mvpoly_poly_lem S n (fun α => A (Sum.inr α)) (fun ω α => F ω (Sum.inr α)) := by
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -, -⟩ := convex_measure_eq_zero_lem_482 S hF
  have hu : ∀ α, primeZmodDef_20 S n (A α) (fun ω => F ω α) ∈ ℒ := fun α => hmem α _ (abs_mem_lem_258 S (hA α))
  have huniv : (Finset.univ : Finset (σ ⊕ τ)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  simp only [ideal_mem_of_mvpoly_poly_lem]
  rw [huniv, h_step_hyp_57356.core_arithmetic_eq_of_disjoint_lem_6 (Finset.disjoint_map_inl_map_inr _ _) (fun i _ => hu i),
    h_step_hyp_57356.core_arithmetic_eq_lem_5520 _ (fun i _ => hu _), h_step_hyp_57356.core_arithmetic_eq_lem_5520 _ (fun i _ => hu _)]
  rfl

theorem zmod_eq_lem_790 (hA : ∀ α, ConvexMeasureNs1910 n (A α)) {α γ : σ} (hαγ : α ≠ γ) (i : Fin 2)
    (h : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, A α (m + i) μ ≤ A γ m μ) (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) (hF : MatrixLinearNs1134 F) :
    ideal_mem_of_mvpoly_poly_lem S n A (fun ω => Function.update (F ω) α (β * F ω α + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * F ω γ)) =
      ideal_mem_of_mvpoly_poly_lem S n A F := by
  set c : ZMod (p ^ n) := (p : ZMod (p ^ n)) ^ (i : ℕ) * χ with hc
  have hF' : MatrixLinearNs1134 fun ω => convexMeasureDef_306 hαγ β c (F ω) := hF.comp (convex_measure_eq_lem_4216 _)
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -, -⟩ := convex_measure_eq_zero_lem_482 S hF
  obtain ⟨ℒ', h_step_hyp_19714, h_mem_hyp_2002, -, -⟩ := convex_measure_eq_zero_lem_482 S hF'
  have hγ' : (fun ω => convexMeasureDef_306 hαγ β c (F ω) γ) = fun ω => F ω γ :=
    funext fun ω => Function.update_of_ne hαγ.symm _ _
  have hα' : (fun ω => convexMeasureDef_306 hαγ β c (F ω) α) = fun ω => (β : ZMod (p ^ n)) * F ω α + c * F ω γ :=
    funext fun ω => Function.update_self _ _ _
  show core_arithmetic_prop_lem_1546 Finset.univ (fun j => primeZmodDef_20 S n (A j) fun ω => convexMeasureDef_306 hαγ β c (F ω) j) =
    core_arithmetic_prop_lem_1546 Finset.univ fun j => primeZmodDef_20 S n (A j) fun ω => F ω j
  rw [h_step_hyp_19714.convex_measure_eq_lem_4176 hαγ (fun j => h_mem_hyp_2002 j _ (abs_mem_lem_258 S (hA j))), h_step_hyp_57356.convex_measure_eq_lem_4176 hαγ (fun j => hmem j _ (abs_mem_lem_258 S (hA j)))]
  congr 1
  · rw [hα', hγ']
    exact zmod_eq_lem_432 S (hA α) (hA γ) i h β χ (convex_measure_eq_lem_4666 hF hαγ)
  · exact convex_measure_eq_lem_5068 fun j hj => by
      rw [show (fun ω => convexMeasureDef_306 hαγ β c (F ω) j) = fun ω => F ω j from
        funext fun ω => Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) _ _]

theorem core_arithmetic_le_lem_760 (hA : ∀ α, ConvexMeasureNs1910 n (A α)) (hB : ∀ α, ConvexMeasureNs1910 n (B α))
    (h : ∀ α i, ∀ μ ∈ matrix_linear_eq_lem_80 p, A α i μ ≤ B α i μ) : Le (ideal_mem_of_mvpoly_poly_lem S n A) (ideal_mem_of_mvpoly_poly_lem S n B) := by
  intro E E' h_step_hyp_336
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -, -⟩ := convex_measure_eq_zero_lem_482 S (F := fun ω => mvpolyPolyDef_60 (E ω, E' ω))
    (h_step_hyp_336.comp (convex_measure_eq_lem_4216 mvpolyPolyDef_60))
  obtain ⟨ℒ', h_step_hyp_19714, h_mem_hyp_2002, -, -⟩ := convex_measure_eq_zero_lem_482 S (F := fun ω => zmodDef_56 (E ω, E' ω))
    (h_step_hyp_336.comp (convex_measure_eq_lem_4216 zmodDef_56))
  refine (h_step_hyp_57356.convex_measure_eq_lem_5844 (s := Finset.univ) (u := fun α => primeZmodDef_20 S n (A α) fun ω => E ω α + E' ω α)
    (v := fun α => primeZmodDef_20 S n (B α) fun ω => E' ω α) (fun α _ => hmem (Sum.inl α) _ (abs_mem_lem_258 S (hA α)))
    (fun α _ => hmem (Sum.inr α) _ (abs_mem_lem_258 S (hB α)))).symm.trans (Eq.trans ?_ (h_step_hyp_19714.convex_measure_eq_lem_5844
    (u := fun α => primeZmodDef_20 S n (A α) fun ω => E ω α) (v := fun α => primeZmodDef_20 S n (B α) fun ω => E' ω α)
    (fun α _ => h_mem_hyp_2002 (Sum.inl α) _ (abs_mem_lem_258 S (hA α))) (fun α _ => h_mem_hyp_2002 (Sum.inr α) _ (abs_mem_lem_258 S (hB α)))))
  exact convex_measure_eq_lem_5068 fun α _ => submodule_le_lem_94 S (hA α) (hB α) (h α) _ _ (convex_measure_eq_of_zmod_lem_430 h_step_hyp_336 α)

theorem convex_measure_eq_lem_5502 (hA : ∀ α, ConvexMeasureNs1910 n (A α)) {ϱ : ℝ≥0} (h : ∀ α, ∀ μ ∈ matrix_linear_eq_lem_80 p, A α 0 μ ≤ ϱ) :
    Le (ideal_mem_of_mvpoly_poly_lem S n A) fun F => ϱ • IsMvpolyPolyIdealEqZeroPred12 W F := by
  intro E E' h_step_hyp_336
  have h_exp_le_hyp_114 : MatrixLinearNs1134 E' := by
    have := h_step_hyp_336.comp (convex_measure_prop_of_surj_lem_8 (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
      fun x => ⟨(0, x), rfl⟩)
    exact this
  have h_step_hyp_45158 : IsMvpolyPolyIdealEqZeroPred12 W E' = core_arithmetic_prop_lem_1546 Finset.univ fun α => IsMvpolyPolyIdealEqZeroPred12 W fun ω => E' ω α :=
    convex_measure_eq_lem_6542 (e := fun α ω => E' ω α) h_exp_le_hyp_114 Finset.univ fun ω ω' => by simp [funext_iff]
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -, -⟩ := convex_measure_eq_zero_lem_482 S (F := fun ω => mvpolyPolyDef_60 (E ω, E' ω))
    (h_step_hyp_336.comp (convex_measure_eq_lem_4216 mvpolyPolyDef_60))
  obtain ⟨ℒ', h_step_hyp_19714, h_mem_hyp_2002, -, -⟩ := convex_measure_eq_zero_lem_482 S (F := fun ω => zmodDef_56 (E ω, E' ω))
    (h_step_hyp_336.comp (convex_measure_eq_lem_4216 zmodDef_56))
  show ideal_mem_of_mvpoly_poly_lem S n A (fun ω => E ω + E' ω) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W E' = ideal_mem_of_mvpoly_poly_lem S n A E ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W E'
  rw [h_step_hyp_45158, convex_measure_eq_lem_336]
  refine (h_step_hyp_57356.convex_measure_eq_lem_5844 (s := Finset.univ) (u := fun α => primeZmodDef_20 S n (A α) fun ω => E ω α + E' ω α)
    (v := fun α => ϱ • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E' ω α) (fun α _ => hmem (Sum.inl α) _ (abs_mem_lem_258 S (hA α)))
    (fun α _ => h_step_hyp_57356.smul ϱ _ (hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))))).symm.trans
    (Eq.trans ?_ (h_step_hyp_19714.convex_measure_eq_lem_5844 (u := fun α => primeZmodDef_20 S n (A α) fun ω => E ω α)
    (v := fun α => ϱ • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E' ω α) (fun α _ => h_mem_hyp_2002 (Sum.inl α) _ (abs_mem_lem_258 S (hA α)))
    (fun α _ => h_step_hyp_19714.smul ϱ _ (h_mem_hyp_2002 (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))))))
  exact convex_measure_eq_lem_5068 fun α _ => convex_measure_eq_lem_1924 S (hA α) (h α) _ _ (convex_measure_eq_of_zmod_lem_430 h_step_hyp_336 α)

theorem convex_measure_le_of_zmod_lem_174 (hA : ∀ α, ConvexMeasureNs1910 n (A α)) {ϱ : ℝ≥0} (h : ∀ α, ∀ μ ∈ matrix_linear_eq_lem_80 p, A α 0 μ ≤ ϱ)
    {F₁ F₂ : towerBound → σ → ZMod (p ^ n)} (h₁ : MatrixLinearNs1134 F₁) (h₂ : MatrixLinearNs1134 F₂) :
    dist (ideal_mem_of_mvpoly_poly_lem S n A F₁) (ideal_mem_of_mvpoly_poly_lem S n A F₂) ≤ 4 * ϱ * √(H fun ω => F₁ ω - F₂ ω) := by
  simpa using TensorLiouvilleNs16 (convex_measure_eq_lem_2708 S hA).eqv (val_iff_lem.1 (convex_measure_eq_lem_5502 S hA h)) h₁ h₂

theorem log_card_le_lem_150 (hA : ∀ α, ConvexMeasureNs1910 n (A α)) {ϱ : ℝ≥0} (h : ∀ α, ∀ μ ∈ matrix_linear_eq_lem_80 p, A α 0 μ ≤ ϱ) (hF : MatrixLinearNs1134 F) :
    norm_integral_eq_of_measurable_lem (ideal_mem_of_mvpoly_poly_lem S n A F) ≤ ϱ * √(Fintype.card σ * n * Real.log p) := by
  have hL := log_eq_lem_228 (p := p)
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hb : ∀ α i μ, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A α i) μ : ℝ) ≤ ϱ := by
    intro α i μ
    have hanti : Antitone fun m => A α m μ := antitone_nat_of_succ_le fun m => (hA α).2.2.1 m μ
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator, hμ, if_true]
      exact NNReal.coe_le_coe.2 ((hanti (Nat.zero_le i)).trans (h α μ hμ))
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator, hμ]
  have hg : ∀ α, matrixMatrixDef_4 p n (A α) (A α) ≤ n * ((ϱ : ℝ) ^ 2 * Real.log p) := by
    intro α
    have hi : ∀ i, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A α i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A α i)) ≤ (ϱ : ℝ) ^ 2 * Real.log p := by
      intro i
      have hc : ∫ _μ, ((ϱ : ℝ) ^ 2) ∂zmodDef_38 p = (ϱ : ℝ) ^ 2 * Real.log p := by
        simp only [integral_const, smul_eq_mul, ← measureReal_def, hL]
        ring
      rw [← hc]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
        (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
      have := hb α i μ
      have h0 := NNReal.coe_nonneg (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A α i) μ)
      dsimp only
      nlinarith
    calc matrixMatrixDef_4 p n (A α) (A α) ≤ ∑ _i ∈ Finset.range n, (ϱ : ℝ) ^ 2 * Real.log p :=
          Finset.sum_le_sum fun i _ => hi i
      _ = n * ((ϱ : ℝ) ^ 2 * Real.log p) := by simp
  have hpos : 0 ≤ (Fintype.card σ : ℝ) * n * Real.log p := by positivity
  have hsq : norm_integral_eq_of_measurable_lem (ideal_mem_of_mvpoly_poly_lem S n A F) ^ 2 ≤ ((ϱ : ℝ) * √(Fintype.card σ * n * Real.log p)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hpos, ← convex_measure_eq_zero_lem_266, sum_eq_lem_664 S hA hA hF]
    calc ∑ α, matrixMatrixDef_4 p n (A α) (A α) ≤ ∑ _α : σ, n * ((ϱ : ℝ) ^ 2 * Real.log p) :=
          Finset.sum_le_sum fun α _ => hg α
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  calc norm_integral_eq_of_measurable_lem (ideal_mem_of_mvpoly_poly_lem S n A F) = √(norm_integral_eq_of_measurable_lem (ideal_mem_of_mvpoly_poly_lem S n A F) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √(((ϱ : ℝ) * √(Fintype.card σ * n * Real.log p)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_sq (by positivity)

end AnalyticZeroFree.Cone
