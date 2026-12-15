import Proofs.CoreArithmetic.GPrimeStruct62

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.G
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs WittSubspaceNs304 CoreArithmeticNs3364)

namespace CoreArithmeticAllNs
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem core_arithmetic_ne_zero_lem_424 {l : ι} (hl : 0 < dep l) : ∃ β : WittSubspaceNs122 dep, WittSubspaceNs122.core_arithmetic_mem_lem_6 β = l := ⟨⟨(l, 0), hl⟩, rfl⟩

theorem core_arithmetic_ne_zero_lem (β : WittSubspaceNs122 dep) : (Pi.single β 1 : WittSubspaceNs122 dep → ℝ≥0) ≠ 0 := by
  intro h
  have := congrFun h β
  simp at this

theorem core_arithmetic_ne_zero_lem_436 (hd : ∀ l, 0 < dep l) {ω : ι → ℝ≥0} {l : ι} (hl : ω l ≠ 0) :
    (fun β : WittSubspaceNs122 dep => ω (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) ≠ 0 := by
  obtain ⟨β, hβ⟩ := core_arithmetic_ne_zero_lem_424 (dep := dep) (hd l)
  intro h
  have := congrFun h β
  simp only [Pi.zero_apply] at this
  rw [hβ] at this
  exact hl this

theorem core_arithmetic_ne_lem_96 [Nonempty ι] (hd : ∀ l, 0 < dep l) : (Finset.univ : Finset (WittSubspaceNs122 dep)).toList ≠ [] := by
  obtain ⟨l⟩ := ‹Nonempty ι›
  obtain ⟨β, -⟩ := core_arithmetic_ne_zero_lem_424 (dep := dep) (hd l)
  intro h
  have : β ∈ (Finset.univ : Finset (WittSubspaceNs122 dep)).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  rw [h] at this
  simp at this

theorem convex_measure_eq_lem_3344 {R : ConvexMeasureNs2052} {τ : ι → ℝ≥0} (hτ : ∀ l, 0 < τ l) : MatrixLinearNs106 R τ 0 := by
  intro l
  refine ⟨⟨0, Filter.Eventually.of_forall fun i => by simp⟩, ?_⟩
  have e : (fun i => Real.log (max 1 |(((0 : ι → convexMeasureDef_58) l i : ℤ) : ℝ)|)) = fun _ => 0 := by
    funext i
    simp
  rw [e]
  have e' : R.matrix_linear_le_lem_4 (fun _ => (0 : ℝ)) = 0 := by
    simp only [ConvexMeasureNs2052.matrix_linear_le_lem_4, ConvexMeasureNs2052.convexMeasureDef_2, zero_div]
    exact tendsto_const_nhds.limUnder_eq
  rw [e']
  exact_mod_cast hτ l

section All
variable (s : CoreArithmeticNs3364) {R : ConvexMeasureNs2052} {τ : ι → ℝ≥0}

theorem core_arithmetic_prop_lem_3962 [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : MatrixLinearNs106 R τ 0) :
    (CoreArithmeticNs3364.M dep s (V := ι → convexMeasureDef_58)).CoreArithmeticNs186 fun a => MatrixLinearNs106 R τ a.y ∧ a.MatrixLinearProductsNs := by
  have coeff_ne_zero_of_val_lem := core_arithmetic_ne_lem_96 (dep := dep) hd
  unfold CoreArithmeticNs3364.M
  split
  · rename_i h
    exact absurd h coeff_ne_zero_of_val_lem
  · rename_i β l h
    refine (ArtinGaloisJoinNs.abs_iff_lem_158 _ _ _).2 ⟨⟨⟨h0, Or.inl (core_arithmetic_ne_zero_lem _)⟩, h0, Or.inr (core_arithmetic_ne_zero_lem _)⟩, ?_⟩
    refine List.forall_mem_map.2 fun β' _ => ?_
    exact ⟨⟨h0, Or.inl (core_arithmetic_ne_zero_lem β')⟩, h0, Or.inr (core_arithmetic_ne_zero_lem β')⟩

theorem core_arithmetic_prop_lem_1902 [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : MatrixLinearNs106 R τ 0) :
    (CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := ι → convexMeasureDef_58)).CoreArithmeticNs186 fun a => MatrixLinearNs106 R τ a.y ∧ a.MatrixLinearProductsNs := by
  obtain ⟨l⟩ := ‹Nonempty ι›
  refine ⟨core_arithmetic_prop_lem_3962 s hd h0, (ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem _ _ _).2 ⟨⟨h0, Or.inr ?_⟩, ?_⟩⟩
  · exact core_arithmetic_ne_zero_lem_436 (ω := 1) (l := l) hd one_ne_zero
  · exact List.forall_mem_map.2 fun β _ => ⟨h0, Or.inl (core_arithmetic_ne_zero_lem β)⟩

theorem core_arithmetic_eq_lem_22676 [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : MatrixLinearNs106 R τ 0) {V : Type} {Y : V → ι → convexMeasureDef_58}
    (hY : ∀ v, MatrixLinearNs106 R τ (Y v)) {k : ℕ} {a : CoreArithmeticNs2806 ι V} (ha : a.ConvexMeasureSitesNs2 k) :
    (CoreArithmeticNs3364.S dep s (absDef_576 Y a)).CoreArithmeticNs186 fun a => MatrixLinearNs106 R τ a.y ∧ a.MatrixLinearProductsNs := by
  cases a with
  | t z T θ =>
    obtain ⟨⟨l, hl⟩, -⟩ := ha
    refine ⟨⟨core_arithmetic_prop_lem_3962 s hd h0, hY z, Or.inl ?_⟩, core_arithmetic_prop_lem_1902 s hd h0⟩
    exact core_arithmetic_ne_zero_lem_436 (ω := fun l => if l ∈ T then 1 else 0) (l := l) hd (by simp [hl])
  | c ω γ =>
    obtain ⟨-, ⟨l, hl⟩, -⟩ := ha
    refine ⟨⟨core_arithmetic_prop_lem_3962 s hd h0, h0, Or.inr ?_⟩, core_arithmetic_prop_lem_1902 s hd h0⟩
    exact core_arithmetic_ne_zero_lem_436 (l := l) hd (lt_of_lt_of_le one_half_pos hl).ne'

end All

section Map
variable (s : CoreArithmeticNs3364) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
include hf

theorem abs_eq_lem_394 : (CoreArithmeticNs3364.M dep s (V := V)).map (CoreArithmeticModNs.map f) = CoreArithmeticNs3364.M dep s := by
  unfold CoreArithmeticNs3364.M
  generalize (Finset.univ : Finset (WittSubspaceNs122 dep)).toList = L
  cases L with
  | nil => simp only [ArtinGaloisJoinNs.map, ArtinGaloisJoinNs.core_arithmetic_eq_lem_24050, CoreArithmeticModNs.map, hf]
  | cons β l =>
    simp only [ArtinGaloisJoinNs.map, ArtinGaloisJoinNs.core_arithmetic_eq_lem_18496, List.map_map, Function.comp_def, ArtinGaloisJoinNs.core_arithmetic_eq_lem_5454, ArtinGaloisJoinNs.core_arithmetic_eq_lem_24050, CoreArithmeticModNs.map,
      CoreArithmeticNs3364.coreArithmeticDef_504, CoreArithmeticNs3364.convex_measure_eq_lem_7024, hf]
    rfl

theorem core_arithmetic_eq_lem_18718 : (CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := V)).map (CoreArithmeticModNs.map f) = CoreArithmeticNs3364.CoreArithmeticNs16 dep s := by
  have hM := abs_eq_lem_394 (dep := dep) s f hf
  simp only [ArtinGaloisJoinNs.map] at hM
  simp only [CoreArithmeticNs3364.CoreArithmeticNs16, ArtinGaloisJoinNs.map, ArtinGaloisJoinNs.core_arithmetic_eq_lem_5454, hM]
  simp only [ArtinGaloisJoinNs.core_arithmetic_eq_lem_9694, List.map_map, Function.comp_def, ArtinGaloisJoinNs.core_arithmetic_eq_lem_24050, CoreArithmeticModNs.map, CoreArithmeticNs3364.convex_measure_eq_lem_7024, CoreArithmeticNs3364.core_arithmetic_prop_lem_2, hf]

theorem core_arithmetic_eq_lem_2270 (b : CoreArithmeticNs2806 ι V) : (CoreArithmeticNs3364.S dep s b).map (CoreArithmeticModNs.map f) = CoreArithmeticNs3364.S dep s (absDef_576 f b) := by
  have hM := abs_eq_lem_394 (dep := dep) s f hf
  have hO := core_arithmetic_eq_lem_18718 (dep := dep) s f hf
  simp only [ArtinGaloisJoinNs.map] at hM hO
  cases b with
  | t z T θ =>
    simp only [CoreArithmeticNs3364.S, absDef_576, ArtinGaloisJoinNs.map, ArtinGaloisJoinNs.core_arithmetic_eq_lem_19058, ArtinGaloisJoinNs.core_arithmetic_eq_lem_5454, hM, hO]
    rfl
  | c ω γ =>
    simp only [CoreArithmeticNs3364.S, absDef_576, ArtinGaloisJoinNs.map, ArtinGaloisJoinNs.core_arithmetic_eq_lem_19058, ArtinGaloisJoinNs.core_arithmetic_eq_lem_5454, hM, hO]
    simp only [ArtinGaloisJoinNs.core_arithmetic_eq_lem_24050, CoreArithmeticModNs.map, CoreArithmeticNs3364.core_arithmetic_prop_lem_2, hf]

end Map

theorem core_arithmetic_eq_lem_122 (s : CoreArithmeticNs3364) {U V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) (Y : U → V)
    (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι U)) :
    (x.polynomial_rings_eq_lem_4 fun a => CoreArithmeticNs3364.S dep s (absDef_576 Y a)).map (CoreArithmeticModNs.map f) =
      x.polynomial_rings_eq_lem_4 fun a => CoreArithmeticNs3364.S dep s (absDef_576 (fun v => f (Y v)) a) := by
  rw [ArtinGaloisJoinNs.map, ArtinGaloisJoinNs.abs_eq_lem_692]
  refine congrArg (ArtinGaloisJoinNs.polynomial_rings_eq_lem_4 · x) (funext fun a => ?_)
  have e : absDef_576 (fun v => f (Y v)) a = absDef_576 f (absDef_576 Y a) := by cases a <;> rfl
  rw [e, ← core_arithmetic_eq_lem_2270 s f hf]
  rfl

theorem core_arithmetic_eventually_lem_10 (i m : ℕ) : IsMvpolyPolyValLePred2 i m (0 : ι → convexMeasureDef_58) = 0 := by
  funext l
  simp [IsMvpolyPolyValLePred2]

theorem abs_eventually_lem_46 {X : WittSubspaceNs304} {R : ConvexMeasureNs2052} {τ : ι → ℝ≥0} (W : CoreArithmeticModNs2 dep X R τ) (s : CoreArithmeticNs3364) [Nonempty ι]
    (hd : ∀ l, 0 < dep l) (h0 : MatrixLinearNs106 R τ 0) {V : Type} {Y : V → ι → convexMeasureDef_58} (hY : ∀ v, MatrixLinearNs106 R τ (Y v)) {k : ℕ}
    {q : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V) × ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)} (hq : q.1.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k) ∧ q.2.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ p in R.primeDef_32, |ConvexMeasureNs2062.rel (W.eval s Y q.1) (W.eval s Y q.2) -
      ConvexMeasureNs2062.rel (zmodDef_250 s (W.ζ p) (W.E p) (W.σ p) (fun v l => Y v l p.1) q.1)
        (zmodDef_250 s (W.ζ p) (W.E p) (W.σ p) (fun v l => Y v l p.1) q.2)| ≤ δ := by
  have h_step_hyp_26672 := W.red (q.1.polynomial_rings_eq_lem_4 fun a => CoreArithmeticNs3364.S dep s (absDef_576 Y a)) (q.2.polynomial_rings_eq_lem_4 fun a => CoreArithmeticNs3364.S dep s (absDef_576 Y a))
    (hq.1.polynomial_rings_eq_lem_4 fun _ ha => core_arithmetic_eq_lem_22676 s hd h0 hY ha) (hq.2.polynomial_rings_eq_lem_4 fun _ ha => core_arithmetic_eq_lem_22676 s hd h0 hY ha)
  filter_upwards [Metric.tendsto_nhds.1 h_step_hyp_26672 δ hδ] with p hp
  rw [core_arithmetic_eq_lem_122 s _ (core_arithmetic_eventually_lem_10 _ _), core_arithmetic_eq_lem_122 s _ (core_arithmetic_eventually_lem_10 _ _), Real.dist_eq, abs_sub_comm] at hp
  exact hp.le

end CoreArithmeticAllNs

open CoreArithmeticAllNs in
theorem core_arithmetic_lt_lem_702 (X : WittSubspaceNs304) : IsCoreArithmeticEqPred340 X := by
  intro hD R ι _ _ dep τ W k V Y 𝒲 η coeff_ne_zero_of_val_lem h_lin_indep_not_hyp hτ hY h_step_hyp_14136 hη
  have hd : ∀ l, 0 < dep l := fun l => (h_lin_indep_not_hyp l).1
  have h0 : MatrixLinearNs106 R τ 0 := convex_measure_eq_lem_3344 hτ
  obtain ⟨s, v₀, σ₀, hv₀, h_step_hyp_43110⟩ := hD dep R.n k 𝒲 (η / 2) coeff_ne_zero_of_val_lem h_lin_indep_not_hyp h_step_hyp_14136 (half_pos hη)
  refine ⟨s, ?_⟩
  have h_step_hyp_26672 := (eventually_all_finite 𝒲.finite_toSet).2 fun q hq =>
    abs_eventually_lem_46 W s hd h0 hY (h_step_hyp_14136 q hq) (mul_pos (half_pos hη) hv₀)
  filter_upwards [h_step_hyp_26672, W.ex, W.matrix_linear_mem_of_mvpoly_poly_lem_134.eventually_ge_atTop σ₀, W.small 1] with p hp hex h_eq_hyp_6070 h_step_hyp_47216
  obtain ⟨hℓ, h_eq_hyp_3334⟩ := h_step_hyp_43110 p.2 (W.W p.2) (W.ζ p) (W.σ p) (W.E p) (fun v l => Y v l p.1) hex.1 hex.2 h_eq_hyp_6070
    (by simpa using h_step_hyp_47216)
  refine ⟨_, hv₀.trans_le hℓ, fun q hq => ?_⟩
  refine (abs_sub_le _ _ _).trans ((add_le_add (hp q hq) (h_eq_hyp_3334 q hq)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hℓ (half_pos hη).le]
