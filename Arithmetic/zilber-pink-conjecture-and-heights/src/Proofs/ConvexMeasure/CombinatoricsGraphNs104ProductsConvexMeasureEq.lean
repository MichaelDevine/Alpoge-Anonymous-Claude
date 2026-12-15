module

public import Proofs.ConvexMeasure.WittSubspaceNs122ZmodZmodLe

public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 (convex_measure_eq_lem_1278)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 (convex_measure_eq_lem_4508)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs14
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs14 (convex_measure_eq_zero_lem_634)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs14
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Loc
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Loc (coreArithmeticDef_34)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Loc
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134 (core_arithmetic_ne_zero_lem_424)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (sum_le_lem_206 convexMeasureDef_746 convex_measure_le_lem_3508 sum_zmod_eq_lem_44 abs_exists_lem_396 convex_measure_prop_lem_88)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_4232 convex_measure_eq_lem_336 tendsto_eq_lem_194)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

section Products

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] {σ : Type} [Fintype σ]
  {Γ : σ → Type} {Z : ∀ α, towerBound → Γ α} {x y V : σ → W.M.F}

theorem convex_measure_eq_lem_5348 (h : CombinatoricsGraphNs454 Z) (hx : ∀ α, ConvexMeasureConeNs14 (x α) ∧ ConvexMeasureConeNs2 (Z α) (x α))
    (hV : ∀ α, ConvexMeasureConeNs14 (V α) ∧ ConvexMeasureConeNs2 (Z α) (V α)) (hs : ∀ α, ConvexMeasureConeNs14 (x α ⊞₂ V α)) (t : ℝ≥0) :
    core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ t • core_arithmetic_prop_lem_1546 Finset.univ V = core_arithmetic_prop_lem_1546 Finset.univ fun α => x α ⊞₂ t • V α := by
  have hinv : ∀ α (q : W.M.F), ConvexMeasureConeNs18 q → tensorLiouvilleDef_126 (x α) q = 0 ∧ tensorLiouvilleDef_126 (V α) q = 0 := fun α q hq =>
    ⟨ConvexMeasureConeNs14.convex_measure_eq_zero_lem_634 (hx α).1 (ConvexMeasureConeNs2.convex_measure_eq_lem_4508 (hx α).2 (h.1 α)) hq,
      ConvexMeasureConeNs14.convex_measure_eq_zero_lem_634 (hV α).1 (ConvexMeasureConeNs2.convex_measure_eq_lem_4508 (hV α).2 (h.1 α)) hq⟩
  have hind : Indep (fun ω α => Z α ω) (fun _ : towerBound => ()) := by
    refine ⟨Loc.coreArithmeticDef_34 h.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    simp [CombinatoricsGraphNs104.convex_measure_eq_lem_1278 (fun _ => trivial : ∀ _ : towerBound, True)]
  let C : σ → Set W.M.F := fun α => {y | ∃ a b : NNReal, y = a • x α ⊞₂ b • V α}
  have hC : ∀ α, ∀ y ∈ C α, ConvexMeasureConeNs14 y ∧ ConvexMeasureConeNs2 (Z α) y := by
    rintro α y ⟨a, b, rfl⟩
    exact ⟨convex_measure_prop_lem_88 (hx α).1 (hV α).1 (hs α) (hinv α) a b,
      (closed_abs_eq_lem_2 _).1.box _ ((closed_abs_eq_lem_2 _).1.smul a _ (hx α).2) _ ((closed_abs_eq_lem_2 _).1.smul b _ (hV α).2)⟩
  rw [convex_measure_eq_lem_336]
  exact (sum_eq_lem_2354 h hind (fun α => let hf := abs_exists_lem_396 (x α) (V α); ⟨hf.zero, hf.smul, hf.box⟩) hC
    (fun α => ⟨1, 0, by rw [one_smul, CoreArithmeticNs3666.zero_smul', convex_measure_eq_lem_2852]⟩)
    (fun α => ⟨0, t, by rw [CoreArithmeticNs3666.zero_smul', convex_measure_eq_lem_2438]⟩) (closed_abs_eq_lem_2 _).1.zero
    (closed_abs_eq_lem_2 _).1.zero).2.2.2

theorem convex_measure_prop_lem_1748 (h : CombinatoricsGraphNs454 Z) (hx : ∀ α, ConvexMeasureConeNs14 (x α) ∧ ConvexMeasureConeNs2 (Z α) (x α))
    (hy : ∀ α, ConvexMeasureConeNs14 (y α) ∧ ConvexMeasureConeNs2 (Z α) (y α)) (hV : ∀ α, ConvexMeasureConeNs14 (V α) ∧ ConvexMeasureConeNs2 (Z α) (V α))
    (matrixLinearDef_1608 : ∀ α, ConvexMeasureConeNs14 (x α ⊞₂ V α)) (IsMatrixSumEqPred2 : ∀ α, ConvexMeasureConeNs14 (y α ⊞₂ V α)) (sum_ne_zero_of_abs_lem : ∀ α, MatrixLinearExpansionNs (V α) (x α) (y α)) :
    MatrixLinearExpansionNs (core_arithmetic_prop_lem_1546 Finset.univ V) (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ y) := by
  have hsum :
      Tendsto (fun t : NNReal => ∑ α, dist (x α ⊞₂ t • V α) (y α ⊞₂ t • V α)) atTop (𝓝 0) := by
    rw [← Finset.sum_eq_zero (s := Finset.univ) fun α _ => sum_ne_zero_of_abs_lem α]
    exact tendsto_finsetSum Finset.univ fun α _ => tendsto_eq_lem_194 (V α) (x α) (y α)
  refine le_antisymm (le_of_tendsto_of_tendsto' (tendsto_eq_lem_194 _ _ _) hsum fun t => ?_)
    (convex_measure_le_lem_3508 _ _ _)
  rw [convex_measure_eq_lem_5348 h hx hV matrixLinearDef_1608 t, convex_measure_eq_lem_5348 h hy hV IsMatrixSumEqPred2 t]
  exact sum_le_lem_206 _ _ _

theorem convex_measure_eq_lem_7576 {Δ Θ : Type} {Y : towerBound → Δ} {Y' : towerBound → Θ} (h : Indep Y Y') {V Ξ x y : W.M.F}
    (hN : ConvexMeasureConeNs14 V) (hV : ConvexMeasureConeNs2 Y V) (h_step_hyp_60028 : ConvexMeasureConeNs2 Y' Ξ) (hx : ConvexMeasureConeNs2 Y' x) (hy : ConvexMeasureConeNs2 Y' y) :
    convexMeasureDef_746 (V ⊞₂ Ξ) x y = convexMeasureDef_746 Ξ x y := by
  have hc := fun (t : ℝ≥0) {a b : W.M.F} (ha : ConvexMeasureConeNs2 Y' a) (hb : ConvexMeasureConeNs2 Y' b) =>
    convex_measure_eq_lem_3186 h (hN.smul t) ((closed_abs_eq_lem_2 Y).1.smul t _ hV) ha hb
  have key : ∀ t : ℝ≥0, ∀ z, ConvexMeasureConeNs2 Y' z → z ⊞₂ t • (V ⊞₂ Ξ) = t • V ⊞₂ (z ⊞₂ t • Ξ) :=
    fun t z hz => by
    rw [convex_measure_eq_lem_5054, convex_measure_eq_lem_5090 z, ← (hc t ((closed_abs_eq_lem_2 Y').1.smul t _ h_step_hyp_60028) hz).2, convex_measure_eq_lem_5090 (t • Ξ)]
  unfold convexMeasureDef_746
  refine iInf_congr fun t => ?_
  rw [key t x hx, key t y hy]
  exact (hc t ((closed_abs_eq_lem_2 Y').1.box _ hx _ ((closed_abs_eq_lem_2 Y').1.smul t _ h_step_hyp_60028))
    ((closed_abs_eq_lem_2 Y').1.box _ hy _ ((closed_abs_eq_lem_2 Y').1.smul t _ h_step_hyp_60028))).1

end Products

private theorem card_eq_lem_548 {K : Type} [Field K] {M : ConvexMeasureNs826 K} {σ : Type} [Fintype σ]
    {𝒦 : Set M.F} (h : CoreArithmeticNs488 𝒦) (s : Finset ℕ) {a : σ → ℕ → M.F} {F : ℕ → M.F}
    (ha : ∀ α, ∀ i ∈ s, a α i ∈ 𝒦) (hF : ∀ i ∈ s, F i ∈ 𝒦) (ϱ : ℝ≥0) :
    ((core_arithmetic_prop_lem_1546 Finset.univ fun α => core_arithmetic_prop_lem_1546 s (a α)) ⊞₂ ((Fintype.card σ * ϱ : ℝ≥0) • core_arithmetic_prop_lem_1546 s F)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => core_arithmetic_prop_lem_1546 s fun i => a α i ⊞₂ ϱ • F i := by
  have hS := h.smul ϱ _ (h.core_arithmetic_mem_lem_430 hF)
  simp only [h.convex_measure_eq_lem_5844 (ha _) fun i hi => h.smul ϱ _ (hF i hi), ← convex_measure_eq_lem_336]
  rw [h.convex_measure_eq_lem_5844 (fun α _ => h.core_arithmetic_mem_lem_430 (ha α)) fun _ _ => hS, card_eq_lem_654, Finset.card_univ,
    mul_smul]

private theorem convex_measure_eq_of_prime_zmod_lem_4 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}
    {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {E : σ → towerBound → ZMod (p ^ (n + 1))}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (a : σ → ZMod (p ^ (n + 1))) {i : ℕ} (hi : i < n + 1)
    {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) {ϱ : ℝ≥0} (h_lt_hyp_82 : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ ≤ ϱ)
    (hu : MatrixLinearNs1134 (zmodZmodDef_18 i a E)) :
    D.zmod_eq_of_measurable_lem_2 γ (zmodZmodDef_58 p i ∘ matrix_linear_prop_of_mvpoly_poly_lem_16 a E) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred i E) =
      D.zmod_eq_of_measurable_lem_2 γ (zmodZmodDef_18 i a E) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred i E) := by
  obtain ⟨κ, hκ⟩ := sum_zmod_eq_lem_44 hi a
  have e : zmodZmodDef_58 p i ∘ matrix_linear_prop_of_mvpoly_poly_lem_16 a E = fun ω => zmodZmodDef_18 i a E ω + κ (IsZmodZmodLePred i E ω) :=
    funext fun ω => hκ fun β => E β ω
  have hind : Indep (zmodZmodDef_18 i a E) (IsZmodZmodLePred i E) :=
    core_arithmetic_eq_of_zmod_lem_44 (combinatorics_graph_lt_lem_636 hE) (fun b => (b.2 : ℕ) = i)
      (fun ω ω' h => Finset.sum_congr rfl fun β _ => congrArg (_ * ·) (h (β, ⟨i, hi⟩) rfl))
      (fun ω ω' h => funext fun β =>
        (convex_measure_iff_of_zmod_lem_2 hi.le _ _).2 fun k hk => h (β, ⟨k, by omega⟩) (by simp only; omega))
  rw [e]
  exact convex_measure_eq_lem_4232 (D.eqv γ hγ) (ConvexMeasureNs90.abs_eq_lem_1510 D hγ h_lt_hyp_82) hu hind κ

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} {σ : Type} [Fintype σ]
  [DecidableEq σ] {n : ℕ}

theorem convex_measure_eq_of_zmod_lem_14 {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) : ConvexMeasureConeNs14 (matrixDerivDef_4 W n E) ∧ ConvexMeasureConeNs2 E (matrixDerivDef_4 W n E) := by
  obtain ⟨D⟩ := convex_measure_eq_lem_3700 (W := W)
  obtain ⟨I, hI⟩ := hE.1
  obtain ⟨B, hB, -⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 hE (convex_measure_prop_of_disjoint_lem_2 (Z' := fun _ : towerBound => ()) (I' := ∅) hI
    (fun _ _ _ => rfl) (Finset.disjoint_empty_right I))
  exact (convex_measure_prop_of_zmod_lem_252 (D := D) hE hB).2.1

theorem convex_measure_eq_of_zmod_lem_624 {E : σ → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω) {τ : Type} [Fintype τ]
    (i : τ ↪ σ) {x y : W.M.F} (hx : ConvexMeasureConeNs2 (fun ω β => E (i β) ω) x)
    (hy : ConvexMeasureConeNs2 (fun ω β => E (i β) ω) y) :
    convexMeasureDef_746 (zmodDef_30 W n E) x y = convexMeasureDef_746 (zmodDef_30 W n (E ∘ i)) x y := by
  classical
  have hu := (convex_measure_iff_lem_316.1 hE).1
  obtain ⟨𝒦, h_step_hyp_13302, hm, hN⟩ := convex_measure_mem_lem_294 (W := W) (convex_measure_iff_lem_316.1 hE).2 fun α => convex_measure_eq_of_zmod_lem_14 (hu α)
  set s := Finset.univ.filter fun α => α ∉ Set.range i
  set V := core_arithmetic_prop_lem_1546 s fun α => matrixDerivDef_4 W n (E α)
  have hV : V ∈ 𝒦 := h_step_hyp_13302.core_arithmetic_mem_lem_430 fun α _ => hm α
  have h_step_hyp_60028 : zmodDef_30 W n (E ∘ i) ∈ 𝒦 := h_step_hyp_13302.core_arithmetic_mem_lem_430 fun β _ => hm (i β)
  have hsplit : zmodDef_30 W n E = V ⊞₂ zmodDef_30 W n (E ∘ i) := by
    have hu : Finset.univ = s ∪ Finset.univ.map i := by
      ext α; by_cases h : α ∈ Set.range i <;> simp_all [s]
    rw [zmodDef_30, zmodDef_30, hu, h_step_hyp_13302.core_arithmetic_eq_of_disjoint_lem_6 (Finset.disjoint_left.2 fun α (h1 : α ∈ s) h2 =>
      (Finset.mem_filter.1 h1).2 (by simpa using h2))
      fun α _ => hm α, h_step_hyp_13302.core_arithmetic_eq_lem_5520 i fun β _ => hm (i β)]
    rfl
  let Y := fun ω (α : {α // α ∉ Set.range i}) => E α ω
  rw [hsplit, convex_measure_eq_lem_7576 (Y := Y) (core_arithmetic_eq_of_zmod_lem_44 hE (fun α => α ∉ Set.range i)
      (fun ω ω' e => funext fun a => e a a.2) fun ω ω' e => funext fun β => e (i β) (by simp))
      (hN _ hV) ?_ ?_ hx hy]
  · exact (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun α hα =>
      ConvexMeasureConeNs2.mono (convex_measure_eq_of_zmod_lem_14 (hu α)).2 fun _ _ e => congrFun e ⟨α, (Finset.mem_filter.1 hα).2⟩
  · exact (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun β _ => ConvexMeasureConeNs2.mono (convex_measure_eq_of_zmod_lem_14 (hu (i β))).2 fun _ _ e => congrFun e β

theorem convex_measure_eq_of_matrix_zmod_lem_14 {E : σ → towerBound → ZMod (p ^ (n + 1))} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0}
    (hγ : ∀ α i, ConvexMeasureNs1140 p (γ α i)) :
    MatrixLinearExpansionNs (zmodDef_30 W (n + 1) E) (core_arithmetic_prop_lem_1546 Finset.univ fun α => convexMeasureDef_818 D (n + 1) (γ α) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E))
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => convexMeasureDef_818 D (n + 1) (γ α) (IsBijZmodZmodLtPred (g α) E)) := by
  choose ρ hρ using fun α i => let ⟨b, hb⟩ := (hγ α i).2
    (⟨b, fun μ hμ => hb ⟨μ, hμ, rfl⟩⟩ : ∃ ϱ : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ α i μ ≤ ϱ)
  set ϱ : ℝ≥0 := ∑ x ∈ Finset.univ ×ˢ Finset.range (n + 1), ρ x.1 x.2
  have h_lt_hyp_82 : ∀ α, ∀ i ∈ Finset.range (n + 1), ∀ μ ∈ Set.Ico 1 (p : ℝ), γ α i μ ≤ ϱ :=
    fun α i hi μ hμ => (hρ α i μ hμ).trans
      (Finset.single_le_sum (f := fun x => ρ x.1 x.2) (a := (α, i)) (fun _ _ => zero_le)
        (Finset.mem_product.2 ⟨Finset.mem_univ α, hi⟩))
  have mk : ∀ L : σ → towerBound → ZMod (p ^ (n + 1)), ConvexMeasureFramesNs2 E L →
      ((core_arithmetic_prop_lem_1546 Finset.univ fun α => core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) fun i =>
          D.zmod_eq_of_measurable_lem_2 (γ α i) (zmodZmodDef_58 p i ∘ L α)) ⊞₂
        ((Fintype.card σ * ϱ : ℝ≥0) • core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) fun i => IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred i E))) =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) fun i =>
        D.zmod_eq_of_measurable_lem_2 (γ α i) (zmodZmodDef_58 p i ∘ L α) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred i E) := fun L hL => by
    obtain ⟨𝒦, h_step_hyp_13302⟩ := convex_measure_exists_lem_508 D (ConvexMeasureFramesNs2.deriv_norm_eventually_lem hL hE)
    exact card_eq_lem_548 h_step_hyp_13302.flat _ (F := fun i => IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred i E))
      (fun α i hi => h_step_hyp_13302.zmod_eq_of_measurable_lem_2 (hγ α i) α i (Finset.mem_range.1 hi)) (fun i hi => by
        rw [← hL.convex_measure_eq_lem_4638 (Finset.mem_range.1 hi).le]; exact h_step_hyp_13302.low (Finset.mem_range.1 hi).le) ϱ
  have hu' := combinatorics_graph_lt_lem_636 (ConvexMeasureFramesNs2.deriv_norm_eventually_lem (convex_measure_eq_of_matrix_zmod_lem_2 E hg) hE)
  refine convex_measure_iff_lem_332 (t := (Fintype.card σ * ϱ : ℝ≥0)) ?_
  rw [convex_measure_eq_lem_4892 hE]
  refine (mk _ (convex_measure_eq_of_matrix_zmod_lem E hg)).trans ((convex_measure_eq_lem_5068 fun α _ => convex_measure_eq_lem_5068 fun i hi => ?_).trans
    (mk _ (convex_measure_eq_of_matrix_zmod_lem_2 E hg)).symm)
  have hi' := Finset.mem_range.1 hi
  have hu : MatrixLinearNs1134 (zmodZmodDef_18 i (g α) E) := by
    rw [← convex_measure_eq_of_zmod_lem_206 (g α) E hi']; exact (convex_measure_iff_lem_316.1 hu').1 (α, ⟨i, hi'⟩)
  rw [convex_measure_eq_of_zmod_lem_206 (g α) E hi']
  exact convex_measure_eq_of_prime_zmod_lem_4 hE (g α) hi' (hγ α i) (h_lt_hyp_82 α i hi) hu

theorem convex_measure_eq_of_matrix_zmod_lem_12 {E : σ → towerBound → ZMod (p ^ (n + 1))} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0}
    (hγ : ∀ α i, ConvexMeasureNs1140 p (γ α i)) {x : σ → W.M.F} (hx : ∀ α, ConvexMeasureConeNs2 (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E) (x α))
    (h : ∀ α, MatrixLinearExpansionNs (matrixDerivDef_4 W (n + 1) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E)) (x α) (convexMeasureDef_818 D (n + 1) (γ α) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E)))
    (hp : 3 ≤ p) :
    MatrixLinearExpansionNs (zmodDef_30 W (n + 1) E) (core_arithmetic_prop_lem_1546 Finset.univ x)
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => convexMeasureDef_818 D (n + 1) (γ α) (IsBijZmodZmodLtPred (g α) E)) := by
  have hL : MatrixLinearNs1134 fun ω α => matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E ω := ConvexMeasureFramesNs2.deriv_norm_eventually_lem (convex_measure_eq_of_matrix_zmod_lem E hg) hE
  have h_eq_hyp_7582 := (convex_measure_iff_lem_316.1 hL).1
  have h_step_hyp_27402 := fun α => MatrixLinearExpansionNs.zmodZmodDef_58 (h_eq_hyp_7582 α) hp (hγ α) (h α)
  have ideal_mem_lem_130 := fun α => MatrixLinearExpansionNs.zmodZmodDef_58 (D := D) (h_eq_hyp_7582 α) hp (hγ α) (convex_measure_iff_lem_332 (t := 0) rfl)
  have hy : ∀ α, ConvexMeasureConeNs14 (convexMeasureDef_818 D (n + 1) (γ α) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E)) ∧
      ConvexMeasureConeNs2 (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E) (convexMeasureDef_818 D (n + 1) (γ α) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E)) := fun α => by
    obtain ⟨𝒦, h_step_hyp_13302⟩ := convex_measure_exists_lem_508 D (E := fun (_ : Unit) => matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E)
      (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (h_eq_hyp_7582 α) (Equiv.funUnique Unit _).symm)
    have hm := ConvexMeasureNs612.convexMeasureDef_818 h_step_hyp_13302 (hγ α) ()
    exact ⟨h_step_hyp_13302.coreArithmeticDef_824 _ hm, ConvexMeasureConeNs2.mono (h_step_hyp_13302.fix _ hm) fun _ _ e => funext fun _ => e⟩
  have hA := convex_measure_prop_lem_1748 (Z := fun α => matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E) (x := x)
    (y := fun α => convexMeasureDef_818 D (n + 1) (γ α) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E))
    (V := fun α => matrixDerivDef_4 W (n + 1) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E)) (convex_measure_iff_lem_316.1 hL).2
    (fun α => ⟨by simpa only [zero_smul', convex_measure_eq_lem_2852] using (h_step_hyp_27402 α).1 0, hx α⟩) hy
    (fun α => convex_measure_eq_of_zmod_lem_14 (h_eq_hyp_7582 α)) (fun α => by simpa only [one_smul] using (h_step_hyp_27402 α).1 1)
    (fun α => by simpa only [one_smul] using (ideal_mem_lem_130 α).1 1) h
  rw [show (core_arithmetic_prop_lem_1546 Finset.univ fun α => matrixDerivDef_4 W (n + 1) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E)) = zmodDef_30 W (n + 1) E from
    ConvexMeasureFramesNs2.mvpolyPolyDef_418 (convex_measure_eq_of_matrix_zmod_lem E hg) hE] at hA
  exact hA.trans (convex_measure_eq_of_matrix_zmod_lem_14 hE hg hγ)

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
