module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLeZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs2250
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart58
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegralMemPart4
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod182
public import Proofs.MatrixLinear.CombinatoricsGraphNs104FramesAbsZmodNe
public import Proofs.CombinatoricsGraph.MatrixLinearNs370CardLeZmod
public import Proofs.ConvexMeasure.WittSubspaceNs122ZmodZmodLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.MatrixLinear.LeMatrixLinearEq
public import Proofs.ConvexMeasure.CoreArithmeticNs488ProdConvexMeasure624
public import Proofs.CombinatoricsGraph.MatrixLinearNs370CombinatoricsGraphMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ConvexMeasureNs218

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}

omit [W.IsDense] in
private theorem matrix_linear_prop_lem_314 {Ξ h_step_hyp_16826 : W.M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs Ξ h_step_hyp_16826) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (u i)) : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (core_arithmetic_prop_lem_1546 s u) := by
  unfold core_arithmetic_prop_lem_1546
  have hl : ∀ i ∈ s.toList, FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.convex_measure_eq_lem_7012 0
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.convex_measure_eq_lem_6714 (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

omit [W.IsDense] in
private theorem log_card_le_lem_100 {Γ : Type} (Z : towerBound → Γ) : MatrixLinearNs370.ConvexMeasureConeNs2 Z (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]

omit [W.IsDense] in
private theorem artin_galois_eq_lem_2052 {Γ : Type} {Z : towerBound → Γ} {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, MatrixLinearNs370.ConvexMeasureConeNs2 Z (u i)) : MatrixLinearNs370.ConvexMeasureConeNs2 Z (core_arithmetic_prop_lem_1546 s u) := by
  unfold core_arithmetic_prop_lem_1546
  have hl : ∀ i ∈ s.toList, MatrixLinearNs370.ConvexMeasureConeNs2 Z (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact log_card_le_lem_100 Z
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact ConvexMeasureNs1908.convex_measure_eq_lem_178 (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

private theorem convex_measure_eq_lem_1032 {Γ Δ : Type} {Z₁ : towerBound → Γ} {Z₂ : towerBound → Δ} (hi : MatrixLinearNs370.Indep Z₁ Z₂)
    {x x' y : W.M.F} (hx : ConvexMeasureConeNs14 x) (hx' : ConvexMeasureConeNs14 x') (hxx : ConvexMeasureConeNs14 (x ⊞₂ x')) (fx : MatrixLinearNs370.ConvexMeasureConeNs2 Z₁ x)
    (fx' : MatrixLinearNs370.ConvexMeasureConeNs2 Z₁ x') (hy : MatrixLinearNs370.ConvexMeasureConeNs2 Z₂ y) : (x ⊞₂ x') ⊞₂ y = x ⊞₂ (x' ⊞₂ y) := by
  have h := (convex_measure_eq_lem_7626 hi hx hx' hxx fx fx' (log_card_le_lem_100 Z₂) hy).2.2
  rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438] at h
  exact h.symm

omit [W.IsDense] in
private theorem witt_subspace_eq_lem_3474 (Ξ x : W.M.F) : MatrixLinearNs370.MatrixLinearExpansionNs Ξ x x :=
  le_antisymm ((convex_measure_le_lem_3152 Ξ x x).trans (by simp)) (convex_measure_le_lem_3508 Ξ x x)

omit [Fact p.Prime] [W.IsDense] in
private theorem convex_measure_eq_lem_156 {α β : ℝ → ℝ≥0} (hα : ConvexMeasureNs1140 p α) (hβ : ConvexMeasureNs1140 p β) : ConvexMeasureNs1140 p (α - β) := by
  refine ⟨hα.1.sub hβ.1, ?_⟩
  obtain ⟨B, hB⟩ := hα.2
  refine ⟨B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact tsub_le_self.trans (hB ⟨μ, hμ, rfl⟩)

private theorem convex_measure_lt_of_zmod_lem_22 (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : OnePoint (ZMod p)) :
    ∃ 𝒦 : Set W.M.F, CoreArithmeticNs488 𝒦 ∧
      (∀ γ i, ConvexMeasureNs1140 p γ → i < n → D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_14 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v) ∈ 𝒦 ∧
        D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_26 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v) ∈ 𝒦) ∧
      ∀ x ∈ 𝒦, ConvexMeasureConeNs14 x ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) x := by
  have hd := MatrixLinearNs1134.matrix_linear_eq_of_zmod_lem_200 hE
  set G : towerBound → Fin 2 × Fin n → ZMod p := fun ω a => (zmodZmodDef_58 p ↑a.2 ∘ ![E₁, E₂] a.1) ω with hG
  obtain ⟨T, val_fld_2864, val_fld_5822⟩ : ∃ T : (Fin 2 × Fin n → ZMod p) ≃ (Fin 2 × Fin n → ZMod p),
      (∀ x (i : Fin n), T x (0, i) = absZmodDef_14 (fun _ : Unit => x (0, i)) (fun _ => x (1, i)) v ()) ∧
      (∀ x (i : Fin n), T x (1, i) = absZmodDef_26 (fun _ : Unit => x (0, i)) (fun _ => x (1, i)) v ()) := by
    cases v with
    | infty =>
      refine ⟨⟨fun x a => x (Fin.rev a.1, a.2), fun x a => x (Fin.rev a.1, a.2), ?_, ?_⟩, ?_, ?_⟩
      · intro x; funext a; simp
      · intro x; funext a; simp
      · intro x i; rfl
      · intro x i; rfl
    | coe s =>
      refine ⟨⟨fun x a => if a.1 = 0 then x (0, a.2) + (s.val : ZMod p) * x (1, a.2) else x a,
        fun x a => if a.1 = 0 then x (0, a.2) - (s.val : ZMod p) * x (1, a.2) else x a, fun x => ?_, fun x => ?_⟩,
        ?_, ?_⟩
      · funext ⟨α, i⟩; fin_cases α <;> simp
      · funext ⟨α, i⟩; fin_cases α <;> simp
      · intro x i; simp [absZmodDef_14]
      · intro x i; simp [absZmodDef_26]
  have hU : MatrixLinearNs1134 fun ω => T (G ω) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hd T
  obtain ⟨𝒦, matrix_linear_exists_of_mvpoly_poly_lem_80, h_step_hyp_50300, hfix, -⟩ := D.flat (E := fun a ω => T (G ω) a) hU
  refine ⟨𝒦, matrix_linear_exists_of_mvpoly_poly_lem_80, fun γ i hγ hi => ⟨?_, ?_⟩, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono ?_⟩⟩
  · have h : absZmodDef_14 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v = fun ω => T (G ω) (0, ⟨i, hi⟩) := by
      funext ω; rw [val_fld_2864]; cases v <;> simp [absZmodDef_14, hG]
    rw [h]; exact h_step_hyp_50300 γ _ hγ
  · have h : absZmodDef_26 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v = fun ω => T (G ω) (1, ⟨i, hi⟩) := by
      funext ω; rw [val_fld_5822]; cases v <;> simp [absZmodDef_26, hG]
    rw [h]; exact h_step_hyp_50300 γ _ hγ
  · intro ω ω' h
    simp only [Prod.mk.injEq] at h
    have h_eq_hyp_4558 : G ω = G ω' := by
      funext ⟨α, i⟩; fin_cases α <;> simp [hG, h.1, h.2]
    funext a; simp only [h_eq_hyp_4558]

private theorem convex_measure_eq_of_zmod_lem_56 {e e' : towerBound → ZMod p} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e')) {α β : ℝ → ℝ≥0} (hα : ConvexMeasureNs1140 p α)
    (hβ : ConvexMeasureNs1140 p β) (hle : β ≤ α) (v : OnePoint (ZMod p)) :
    D.zmod_eq_of_measurable_lem_2 α (absZmodDef_14 e e' v) ⊞₂ D.zmod_eq_of_measurable_lem_2 β (absZmodDef_26 e e' v) =
      D.zmod_eq_of_measurable_lem_2 (α - β) (absZmodDef_14 e e' v) ⊞₂ (D.zmod_eq_of_measurable_lem_2 β e ⊞₂ D.zmod_eq_of_measurable_lem_2 β e') := by
  have hd : ConvexMeasureNs1140 p (α - β) := by
    refine ⟨hα.1.sub hβ.1, ?_⟩
    obtain ⟨B, hB⟩ := hα.2
    refine ⟨B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    exact tsub_le_self.trans (hB ⟨μ, hμ, rfl⟩)
  have hl := matrix_linear_prop_of_zmod_lem_22 (p := p) he v
  have h_step_hyp_45128 : MatrixLinearNs1134 (absZmodDef_14 e e' v) := (convex_measure_iff_lem_102.mp hl.1).1
  obtain ⟨𝒦, hK, hmem, -⟩ := D.flat (E := ![absZmodDef_14 e e' v, absZmodDef_26 e e' v]) (MatrixLinearNs1134.matrix_linear_exists_lem_356 hl.1)
  have h1 : D.zmod_eq_of_measurable_lem_2 (α - β) (absZmodDef_14 e e' v) ∈ 𝒦 := by simpa using hmem _ 0 hd
  have h2 : D.zmod_eq_of_measurable_lem_2 β (absZmodDef_14 e e' v) ∈ 𝒦 := by simpa using hmem _ 0 hβ
  have h3 : D.zmod_eq_of_measurable_lem_2 β (absZmodDef_26 e e' v) ∈ 𝒦 := by simpa using hmem _ 1 hβ
  have hsplit : D.zmod_eq_of_measurable_lem_2 α (absZmodDef_14 e e' v) = D.zmod_eq_of_measurable_lem_2 (α - β) (absZmodDef_14 e e' v) ⊞₂ D.zmod_eq_of_measurable_lem_2 β (absZmodDef_14 e e' v) := by
    rw [← D.add hd hβ h_step_hyp_45128, tsub_add_cancel_of_le hle]
  rw [hsplit, hK.convex_measure_eq_lem_18 h1 h2 h3, abs_zmod_eq_lem_10 D he hβ v]

private theorem sum_integral_mem_of_zmod_lem_4 (hp : 3 ≤ p) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}
    (hca : ∀ v i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c v i μ ≤ a v i μ) (i : ℕ) :
    ∫ μ, (2 * (∑ v ∈ N, (((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v i) - AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v i)) μ : ℝ) / 2 + AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v i) μ)) ^ 2 +
        ((μ.toNNReal * zmodZmodDef_106 N (fun v => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v i) - AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v i)) μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 /
          2) ∂D.m =
      ∫ μ in matrix_linear_eq_lem_80 p, ((1 / 2) * (∑ v ∈ N, ((a v i μ : ℝ) + c v i μ)) ^ 2 +
        (1 / 2) * (zmodZmodDef_270 N (a - c) i μ : ℝ) ^ 2) ∂zmodDef_38 p := by
  have h_step_hyp_47430 : MeasurableSet (matrix_linear_eq_lem_80 p) := measurableSet_Ioo
  rw [D.convex_measure_eq_lem_2316 hp, ← integral_indicator h_step_hyp_47430]
  congr 1
  funext μ
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · rw [Set.indicator_of_mem hμ]
    simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Pi.sub_apply, Set.indicator_of_mem hμ, zmodZmodDef_270]
    have hs : ∑ v ∈ N, (((a v i μ - c v i μ : ℝ≥0) : ℝ) / 2 + (c v i μ : ℝ)) =
        (∑ v ∈ N, ((a v i μ : ℝ) + c v i μ)) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [NNReal.coe_sub (hca v i μ hμ)]
      ring
    rw [hs]
    ring
  · rw [Set.indicator_of_notMem hμ]
    have h0 : zmodZmodDef_106 N (fun _ => (0 : ℝ≥0)) = 0 := le_antisymm ((sum_le_lem_710 N _).trans (by simp)) bot_le
    simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, h0]

omit [W.IsDense] in
private theorem convex_measure_prop_of_zmod_lem_302 {e e' : towerBound → ZMod p} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e')) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ)
    (v : OnePoint (ZMod p)) : MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 e e') (D.zmod_eq_of_measurable_lem_2 γ (absZmodDef_26 e e' v)) := by
  cases v with
  | infty =>
    have h := matrix_linear_eq_of_zmod_lem_78 D he hγ ((0 : ZMod p) : OnePoint (ZMod p))
    have hl : absZmodDef_14 e e' ((0 : ZMod p) : OnePoint (ZMod p)) = e := by funext ω; simp [absZmodDef_14]
    rw [hl] at h
    simpa [absZmodDef_26] using h
  | coe s => simpa [absZmodDef_26, absZmodDef_14] using matrix_linear_eq_of_zmod_lem_78 D he hγ OnePoint.infty

omit [W.IsDense] in
private theorem convex_measure_prop_lem_608 {Δ : Type} (Z : towerBound → Δ) {i k : ℕ} (hik : i < k) (matrix_linear_eq_lem_14132 : k ≤ n) :
    IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂)) (mvpoly_poly_eq_lem_28 Z (IsZmodZmodLePred k ![E₁, E₂])) := by
  intro ω ω' h
  have hL := congrArg Prod.snd h
  have h0 := congrFun hL 0
  have h1 := congrFun hL 1
  simp only [IsZmodZmodLePred, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  simp only [mvpoly_poly_eq_lem_28, Function.comp]
  rw [← zmod_eq_lem_558 hik matrix_linear_eq_lem_14132 (E₁ ω), ← zmod_eq_lem_558 hik matrix_linear_eq_lem_14132 (E₂ ω), h0, h1, zmod_eq_lem_558 hik matrix_linear_eq_lem_14132, zmod_eq_lem_558 hik matrix_linear_eq_lem_14132]

private theorem zmod_mem_lem_46 (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {Δ : Type} {Z : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs370.Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z) {α β : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (hα : ∀ v i, ConvexMeasureNs1140 p (α v i))
    (hβ : ∀ v i, ConvexMeasureNs1140 p (β v i)) (hle : ∀ v i, β v i ≤ α v i) (s : OnePoint (ZMod p)) (k : ℕ) (hk : k ≤ n) :
    ∀ {y : OnePoint (ZMod p) → W.M.F}, (∀ v ∈ N, MatrixLinearNs370.ConvexMeasureConeNs2 Z (y v)) →
      norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => core_arithmetic_prop_lem_1546 (Finset.range k) (fun i => D.zmod_eq_of_measurable_lem_2 (α v i) (absZmodDef_14 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v) ⊞₂
              D.zmod_eq_of_measurable_lem_2 (β v i) (absZmodDef_26 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v)) ⊞₂ y v) s) ^ 2 =
        ∑ i ∈ Finset.range k, ∫ μ, (2 * (∑ v ∈ N, (((α v i - β v i) μ : ℝ) / 2 + β v i μ)) ^ 2 +
          ((μ.toNNReal * zmodZmodDef_106 N (fun v => (α v i - β v i) μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2) ∂D.m +
        norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2 := by
  induction k with
  | zero =>
    intro y hy
    simp [core_arithmetic_prop_lem_1546, convex_measure_eq_lem_2438]
  | succ k ih =>
    intro y hy
    have matrix_linear_eq_lem_14132 : k < n := hk
    have he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p k ∘ E₁) (zmodZmodDef_58 p k ∘ E₂)) := ConvexMeasureNs878.combinatorics_graph_subset_lem_4 hE matrix_linear_eq_lem_14132
    have h_step_hyp_61088 : MatrixLinearNs1134 fun ω α => ![E₁, E₂] α ω := MatrixLinearNs1134.matrix_linear_exists_lem_356 hE
    have h_step_hyp_14410 := convex_measure_le_lem_2128 h_step_hyp_61088 (i := k) matrix_linear_eq_lem_14132.le
    have hf1 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p k ∘ E₁) (zmodZmodDef_58 p k ∘ E₂)) (IsZmodZmodLePred12 k ![E₁, E₂]) := by
      intro ω ω' h
      have h0 := congrFun h ⟨((0 : Fin 2), ⟨k, matrix_linear_eq_lem_14132⟩), le_rfl⟩
      have h1 := congrFun h ⟨((1 : Fin 2), ⟨k, matrix_linear_eq_lem_14132⟩), le_rfl⟩
      simp only [IsZmodZmodLePred12, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      simp only [mvpoly_poly_eq_lem_28, Function.comp, h0, h1]
    have hi1 : MatrixLinearNs370.Indep (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p k ∘ E₁) (zmodZmodDef_58 p k ∘ E₂)) (IsZmodZmodLePred k ![E₁, E₂]) :=
      h_step_hyp_14410.symm.mono hf1 (fun _ _ h => h)
    have h_ne_zero_hyp_1314 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p k ∘ E₁) (zmodZmodDef_58 p k ∘ E₂)) (IsZmodZmodLePred k ![E₁, E₂])) (mvpoly_poly_eq_lem_28 E₁ E₂) := by
      intro ω ω' h
      have h1 : E₁ ω = E₁ ω' := congrArg Prod.fst h
      have h2 : E₂ ω = E₂ ω' := congrArg Prod.snd h
      refine Prod.ext (Prod.ext (by simp [h1]) (by simp [h2])) (funext fun α => ?_)
      fin_cases α <;> simp [IsZmodZmodLePred, h1, h2]
    have norm_le_lem_352 := IsConvexMeasureExistsPred82.mono h_ne_zero_hyp_1314 (fun _ _ h => h)
    have hind := (Indep.convex_measure_eq_lem_18 norm_le_lem_352.symm hi1).2
    have h_mem_hyp_2922 : ∀ v, ∀ i < k, MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z (IsZmodZmodLePred k ![E₁, E₂]))
        (D.zmod_eq_of_measurable_lem_2 (α v i) (absZmodDef_14 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v) ⊞₂
          D.zmod_eq_of_measurable_lem_2 (β v i) (absZmodDef_26 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v)) := by
      intro v i hi
      have coreArithmeticDef_1336 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂)) := ConvexMeasureNs878.combinatorics_graph_subset_lem_4 hE (by omega)
      exact (ConvexMeasureNs1908.convex_measure_eq_lem_178 (matrix_linear_eq_of_zmod_lem_78 D coreArithmeticDef_1336 (hα v i) v) (convex_measure_prop_of_zmod_lem_302 coreArithmeticDef_1336 (hβ v i) v)).mono
        (convex_measure_prop_lem_608 Z hi matrix_linear_eq_lem_14132.le)
    have h_mem_hyp_876 : ∀ v ∈ N, MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z (IsZmodZmodLePred k ![E₁, E₂]))
        (core_arithmetic_prop_lem_1546 (Finset.range k) (fun i => D.zmod_eq_of_measurable_lem_2 (α v i) (absZmodDef_14 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v) ⊞₂
          D.zmod_eq_of_measurable_lem_2 (β v i) (absZmodDef_26 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v)) ⊞₂ y v) := by
      intro v core_arithmetic_eq_lem_15176
      exact ConvexMeasureNs1908.convex_measure_eq_lem_178 (artin_galois_eq_lem_2052 _ _ fun i hi => h_mem_hyp_2922 v i (Finset.mem_range.mp hi))
        ((hy v core_arithmetic_eq_lem_15176).mono (fun _ _ h => congrArg Prod.fst h))
    have hsplit : ∀ v ∈ N,
        core_arithmetic_prop_lem_1546 (Finset.range (k + 1)) (fun i => D.zmod_eq_of_measurable_lem_2 (α v i) (absZmodDef_14 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v) ⊞₂
          D.zmod_eq_of_measurable_lem_2 (β v i) (absZmodDef_26 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v)) ⊞₂ y v =
        (D.zmod_eq_of_measurable_lem_2 (α v k - β v k) (absZmodDef_14 (zmodZmodDef_58 p k ∘ E₁) (zmodZmodDef_58 p k ∘ E₂) v) ⊞₂
          (D.zmod_eq_of_measurable_lem_2 (β v k) (zmodZmodDef_58 p k ∘ E₁) ⊞₂ D.zmod_eq_of_measurable_lem_2 (β v k) (zmodZmodDef_58 p k ∘ E₂))) ⊞₂
          (core_arithmetic_prop_lem_1546 (Finset.range k) (fun i => D.zmod_eq_of_measurable_lem_2 (α v i) (absZmodDef_14 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v) ⊞₂
            D.zmod_eq_of_measurable_lem_2 (β v i) (absZmodDef_26 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v)) ⊞₂ y v) := by
      intro v core_arithmetic_eq_lem_15176
      obtain ⟨𝒦, h_step_hyp_13302, hmem, h_step_hyp_2004⟩ := convex_measure_lt_of_zmod_lem_22 (D := D) hE v
      have hP : ∀ i < n, (D.zmod_eq_of_measurable_lem_2 (α v i) (absZmodDef_14 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v) ⊞₂
          D.zmod_eq_of_measurable_lem_2 (β v i) (absZmodDef_26 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v)) ∈ 𝒦 := fun i hi =>
        h_step_hyp_13302.box _ (hmem _ i (hα v i) hi).1 _ (hmem _ i (hβ v i) hi).2
      have hR : core_arithmetic_prop_lem_1546 (Finset.range k) (fun i => D.zmod_eq_of_measurable_lem_2 (α v i) (absZmodDef_14 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v) ⊞₂
          D.zmod_eq_of_measurable_lem_2 (β v i) (absZmodDef_26 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v)) ∈ 𝒦 :=
        h_step_hyp_13302.core_arithmetic_mem_lem_430 fun i hi => hP i (by simp at hi; omega)
      rw [CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_2848 h_step_hyp_13302 (fun i hi => hP i (by omega)), convex_measure_eq_lem_5090 (core_arithmetic_prop_lem_1546 _ _)]
      rw [convex_measure_eq_lem_1032 IsConvexMeasureExistsPred82 (h_step_hyp_2004 _ (hP k matrix_linear_eq_lem_14132)).1 (h_step_hyp_2004 _ hR).1 (h_step_hyp_2004 _ (h_step_hyp_13302.box _ (hP k matrix_linear_eq_lem_14132) _ hR)).1
        (h_step_hyp_2004 _ (hP k matrix_linear_eq_lem_14132)).2 (h_step_hyp_2004 _ hR).2 (hy v core_arithmetic_eq_lem_15176)]
      rw [convex_measure_eq_of_zmod_lem_56 he (hα v k) (hβ v k) (hle v k) v]
    have h_step_hyp_8570 := sum_integral_mem_of_zmod_lem_8 D he hind N (fun v => α v k - β v k) (fun v => β v k)
      (fun v => convex_measure_eq_lem_156 (hα v k) (hβ v k)) (fun v => hβ v k) h_mem_hyp_876 s
    rw [convex_measure_eq_lem_7684 hsplit s, h_step_hyp_8570, ih (by omega) hy, Finset.sum_range_succ]
    ring

theorem sum_integral_le_of_zmod_lem {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, ConvexMeasureNs1910 n (a v)) (hc : ∀ v, ConvexMeasureNs1910 n (c v))
    (hca : ∀ v i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c v i μ ≤ a v i μ) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {Δ : Type} {Z : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z (y v)) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => zmodDef_164 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s) ^ 2 ≤
      ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (zmodZmodDef_270 N (a - c) m μ : ℝ) ^ 2) ∂zmodDef_38 p + norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2 := by

  rcases n with _ | j
  · have h0 : ∀ v, zmodDef_164 S 0 (a v) (c v) E₁ E₂ v ⊞₂ y v = y v := by
      intro v
      simp [zmodDef_164, convexMeasureDef_462, primeZmodDef_20, core_arithmetic_prop_lem_1546, convex_measure_eq_lem_2438]
    simp only [h0, Finset.range_zero, Finset.sum_empty, zero_add, le_refl]
  · have hp : 3 ≤ p := le_trans (by norm_num) S.val_fld_5902
    have h_step_hyp_61088 : MatrixLinearNs1134 fun ω α => ![E₁, E₂] α ω := MatrixLinearNs1134.matrix_linear_exists_lem_356 hE
    have h_mem_hyp_1520 : MatrixLinearNs370.Indep (fun ω α => ![E₁, E₂] α ω) Z := IsConvexMeasureExistsPred82.mono (by
      intro ω ω' h
      have h1 : E₁ ω = E₁ ω' := congrArg Prod.fst h
      have h2 : E₂ ω = E₂ ω' := congrArg Prod.snd h
      funext α
      fin_cases α <;> simp [h1, h2]) (fun _ _ h => h)
    obtain ⟨B, hB, h_step_hyp_11636⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 h_step_hyp_61088 h_mem_hyp_1520
    obtain ⟨h_step_hyp_16826, h_eq_hyp_3362, -, -, hoff, h_step_hyp_27402⟩ := convex_measure_exists_lem_414 (W := W) h_step_hyp_61088 hB
    have h_step_hyp_29766 : ∀ v i, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v i) ≤ AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v i) := by
      intro v i μ
      unfold AnalyticZeroFree.core_arithmetic_prop_lem_2
      by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
      · rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ]
        exact hca v i μ hμ
      · rw [Set.indicator_of_notMem hμ, Set.indicator_of_notMem hμ]
    have val_fld_5684 : ∀ v, zmodDef_182 D (j + 1) (a v) (c v) E₁ E₂ v = core_arithmetic_prop_lem_1546 (Finset.range (j + 1)) (fun i =>
        D.zmod_eq_of_measurable_lem_2 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v i)) (absZmodDef_14 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v) ⊞₂
          D.zmod_eq_of_measurable_lem_2 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v i)) (absZmodDef_26 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v)) := by
      intro v
      obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_lt_of_zmod_lem_22 (D := D) hE v
      rw [h_step_hyp_13302.convex_measure_eq_lem_5844 (fun i hi => (hmem _ i (convex_measure_eq_lem_7328 (ha v) i) (Finset.mem_range.mp hi)).1)
        (fun i hi => (hmem _ i (convex_measure_eq_lem_7328 (hc v) i) (Finset.mem_range.mp hi)).2)]
      rfl
    have hfd : ∀ i, IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂)) (fun ω α => zmodZmodDef_58 p i (![E₁, E₂] α ω)) := by
      intro i ω ω' h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      simp only [mvpoly_poly_eq_lem_28, Function.comp, h0, h1]
    have h_step_hyp_8142 : ∀ v, FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W (j + 1) ![E₁, E₂]) h_step_hyp_16826 (zmodDef_182 D (j + 1) (a v) (c v) E₁ E₂ v) := by
      intro v
      rw [val_fld_5684 v]
      refine matrix_linear_prop_lem_314 h_eq_hyp_3362 _ _ fun i hi => h_eq_hyp_3362.convex_measure_eq_lem_6714 ?_ ?_
      · exact h_step_hyp_27402 i (Finset.mem_range.mp hi) _
          ((matrix_linear_eq_of_zmod_lem_78 D (ConvexMeasureNs878.combinatorics_graph_subset_lem_4 hE (Finset.mem_range.mp hi)) (convex_measure_eq_lem_7328 (ha v) i) v).mono (hfd i))
      · exact h_step_hyp_27402 i (Finset.mem_range.mp hi) _
          ((convex_measure_prop_of_zmod_lem_302 (ConvexMeasureNs878.combinatorics_graph_subset_lem_4 hE (Finset.mem_range.mp hi)) (convex_measure_eq_lem_7328 (hc v) i) v).mono (hfd i))
    have h_witt_le_hyp : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W (j + 1) ![E₁, E₂]) h_step_hyp_16826 (zmodDef_182 D (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v) :=
      fun v core_arithmetic_eq_lem_15176 => h_eq_hyp_3362.convex_measure_eq_lem_6714 (h_step_hyp_8142 v) (hoff _ ((hy v core_arithmetic_eq_lem_15176).IsTensorLiouvilleLtPred h_step_hyp_11636))
    have h_step_hyp_47996 : ∀ v ∈ N, MatrixLinearNs370.MatrixLinearExpansionNs (zmodDef_30 W (j + 1) ![E₁, E₂]) (zmodDef_164 S (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v)
        (zmodDef_182 D (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v) := by
      intro v core_arithmetic_eq_lem_15176
      refine (convex_measure_le_lem_3902 h_eq_hyp_3362 (h_step_hyp_8142 v) (hoff _ ((hy v core_arithmetic_eq_lem_15176).IsTensorLiouvilleLtPred h_step_hyp_11636))
        (convex_measure_prop_of_zmod_lem_306 S (ha v) (hc v) hE v) (witt_subspace_eq_lem_3474 _ _)).2 ?_
      obtain ⟨𝒦, h_step_hyp_13302, hmem, h_step_hyp_2004⟩ := convex_measure_lt_of_zmod_lem_22 (D := D) hE v
      have hdl : zmodDef_182 D (j + 1) (a v) (c v) E₁ E₂ v ∈ 𝒦 := by
        rw [val_fld_5684 v]
        exact h_step_hyp_13302.core_arithmetic_mem_lem_430 fun i hi => h_step_hyp_13302.box _ (hmem _ i (convex_measure_eq_lem_7328 (ha v) i) (Finset.mem_range.mp hi)).1 _
          (hmem _ i (convex_measure_eq_lem_7328 (hc v) i) (Finset.mem_range.mp hi)).2
      have hl := matrix_linear_prop_of_zmod_lem_22 (p := p) hE v
      have matrixLinearDef_1242 : ConvexMeasureConeNs14 (zmodDef_164 S (j + 1) (a v) (c v) E₁ E₂ v) :=
        ConvexMeasureNs878.convex_measure_prop_lem_1776 (convex_measure_eq_lem_180 S (ha v)) (convex_measure_eq_lem_180 S (hc v)) hl.1
      have hfl : MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) (zmodDef_164 S (j + 1) (a v) (c v) E₁ E₂ v) :=
        ConvexMeasureNs1908.convex_measure_eq_lem_178 ((convex_measure_prop_of_zmod_lem_258 S (ha v) hl.1.computable_eq_lem_10).mono fun ω ω' h => congrArg Prod.fst (hl.2.1 ω ω' h))
          ((convex_measure_prop_of_zmod_lem_258 S (hc v) hl.1.snd).mono fun ω ω' h => congrArg Prod.snd (hl.2.1 ω ω' h))
      rw [convex_measure_eq_zero_lem_192 IsConvexMeasureExistsPred82 (h_step_hyp_2004 _ hdl).1 (h_step_hyp_2004 _ hdl).2 (hy v core_arithmetic_eq_lem_15176), convex_measure_eq_zero_lem_192 IsConvexMeasureExistsPred82 matrixLinearDef_1242 hfl (hy v core_arithmetic_eq_lem_15176)]
    have h1 := (card_le_of_zmod_lem_24 h_eq_hyp_3362 N h_witt_le_hyp h_step_hyp_47996 s).1
    have hcong : zmodDef_6 p N (fun v => zmodDef_182 D (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v) s =
        zmodDef_6 p N (fun v => core_arithmetic_prop_lem_1546 (Finset.range (j + 1)) (fun i =>
          D.zmod_eq_of_measurable_lem_2 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v i)) (absZmodDef_14 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v) ⊞₂
            D.zmod_eq_of_measurable_lem_2 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v i)) (absZmodDef_26 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v)) ⊞₂ y v) s :=
      convex_measure_eq_lem_7684 (fun v _ => by rw [val_fld_5684 v]) s
    rw [hcong] at h1
    have h2 := zmod_mem_lem_46 (D := D) (N := N) hE IsConvexMeasureExistsPred82 (α := fun v i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v i))
      (β := fun v i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v i)) (fun v i => convex_measure_eq_lem_7328 (ha v) i) (fun v i => convex_measure_eq_lem_7328 (hc v) i) h_step_hyp_29766 s
      (j + 1) le_rfl hy
    have h3 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) h1 2
    rw [h2] at h3
    refine h3.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun i _ => sum_integral_mem_of_zmod_lem_4 (D := D) hp hca i

end AnalyticZeroFree.Cone
