import Proofs.ConvexMeasure.ExplicitBoundsConvexMeasure228
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIff
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart16
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory
noncomputable section
namespace ExplicitBounds
open PlacedTensorLiouville PlacedTensorLiouville.Heights

def ExpSumStruct2 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → convexMeasureDef_228) (z : σ → ℝ)
  (π : ℝ), IsConvexMeasureLePred44 Z z π → ∀ Q : σ → ℕ, (∀ α, 1 ≤ Q α) →
  IsConvexMeasureLePred36 Z Q (π + ∑ α, if Q α = 1 then 0 else 2 * (Q α : ℝ) / Real.exp (z α))

def ConvexMeasureStruct76 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → convexMeasureDef_228) (π : ℝ), (∀ α, Loc (Z α)) → IsConvexMeasureLePred36 Z (fun _ => q) π →
  ∃ E, ConvexMeasureNs634 q Z E π

def DisjointZmodStruct : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → convexMeasureDef_228) (I K : Finset CombinatoricsGraphNs16) (π : ℝ), (∀ α, DependsOn (Z α) (I : Set CombinatoricsGraphNs16)) →
  IsConvexMeasureLePred36 Z (fun _ => q) π →
  ∃ (E : σ → towerBound → ZMod q) (I' : Finset CombinatoricsGraphNs16), Disjoint K I' ∧
    (∀ α, DependsOn (E α) ((I : Set CombinatoricsGraphNs16) ∪ I')) ∧ ConvexMeasureNs634 q Z E π

def ZmodStruct44 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z Z' : σ → convexMeasureDef_228) (E : σ → towerBound → ZMod q) (p π : ℝ), ConvexMeasureNs634 q Z E p → IsConvexMeasureExistsPred96 Z Z' π →
  ConvexMeasureNs634 q Z' E (p + π)

def ZmodStruct : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → convexMeasureDef_228) (E : σ → towerBound → ZMod q) (p : ℝ), ConvexMeasureNs634 q Z E p → (∀ α, Loc (Z α)) →
  ∀ g : SchemesCurvesNs400, ConvexMeasureNs634 q (convexMeasureDef_894 g Z) (fun α => convex_measure_eq_lem_1760 g (E α)) p

def SurjZmodStruct : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] (q : ℕ) [NeZero q] (Z : σ → convexMeasureDef_228) (E : σ → towerBound → ZMod q) (p : ℝ)
  (Y : τ → convexMeasureDef_228) (Φ : (σ → ZMod q) →+ (τ → ZMod q)),
  ConvexMeasureNs634 q Z E p → Function.Surjective Φ →
  (∀ ω, Φ (fun α => (Z α ω : ZMod q)) = fun β => (Y β ω : ZMod q)) →
  ConvexMeasureNs634 q Y (fun β ω => Φ (fun α => E α ω) β) p

def ZmodStruct50 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → convexMeasureDef_228) (E : σ → towerBound → ZMod q) (p : ℝ) (α γ : σ) (β χ : ℤ),
  ConvexMeasureNs634 q Z E p → α ≠ γ → IsUnit (β : ZMod q) →
  ConvexMeasureNs634 q (convexMeasureDef_582 Z α γ β χ)
    (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) p

def ZmodStruct28 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → convexMeasureDef_228) (E' : σ → towerBound → ZMod q) (p : ℝ) (α γ : σ) (β χ : ℤ), α ≠ γ →
  IsUnit (β : ZMod q) → ConvexMeasureNs634 q (convexMeasureDef_582 Z α γ β χ) E' p →
  ∃ E, ConvexMeasureNs634 q Z E p ∧
    E' = Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω

def ZmodStruct20 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (q : ℕ) [NeZero q] (Z : σ → convexMeasureDef_228) (E : σ → towerBound → ZMod q) (p : ℝ), ConvexMeasureNs634 q Z E p →
  ∀ e : τ ↪ σ, ConvexMeasureNs634 q (Z ∘ e) (E ∘ e) p

def LogZmodStruct2 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → convexMeasureDef_228) (E E' : σ → towerBound → ZMod q) (p p' : ℝ), ConvexMeasureNs634 q Z E p → ConvexMeasureNs634 q Z E' p' →
  p + p' ≤ 1 / 2 → ∀ α,
  MatrixLinearNs370.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * Real.log q

theorem convex_measure_eq_lem_3054 : ExpSumStruct2 := by
  intro σ _ Z z π ⟨hl, ht⟩ Q hQ
  refine (ConvexMeasureIndexNs.convex_measure_le_lem_2346 hl (fun α => (Q α : ℤ)) (fun α => by exact_mod_cast hQ α)
    (Measure.pi fun α => expDef_50 (z α))).trans (add_le_add ht ?_)
  refine (sum_le_lem_110 z Q hQ).trans (Finset.sum_le_sum fun α _ => ?_)
  split_ifs with h1
  · simp only [h1, Nat.cast_one, convex_measure_eq_lem_286, abs_eq_zero_lem_432, le_refl]
  · exact exp_le_lem_552 (z α) (hQ α)

theorem convex_measure_eq_lem_300 : ConvexMeasureStruct76 := by
  intro σ _ _ q _ Z π hl hR
  obtain ⟨E, hU, hp⟩ := ConvexMeasureIndexNs.zmod_exists_lem_42 (q := q) hl
  exact ⟨E, hU, hp.trans hR⟩

theorem convex_measure_eq_lem_4276 : DisjointZmodStruct := by
  intro σ _ _ q _ Z I K π IsConvexMeasureExistsPred82 hR
  obtain ⟨E₀, J, hd, h_step_hyp_40588, matrix_eq_zero_lem_168⟩ := MatrixLinearNs370.disjoint_exists_lem_62 (σ → ZMod q) (I ∪ K)
  have h_step_hyp_5706 : DependsOn E₀ ((I ∪ J : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
    (MatrixLinearNs370.CombinatoricsGraphNs104.card_eq_lem_652 matrix_eq_zero_lem_168).mono (by simp)
  have hZc : DependsOn (fun ω α => (Z α ω : ZMod q)) ((I ∪ J : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
    fun ω ω' e => funext fun α =>
      congrArg (fun z : ℤ => (z : ZMod q)) (IsConvexMeasureExistsPred82 α fun i hi => e i (by simp [hi]))
  have primeDef_224 : Loc fun ω α => Z α ω % (q : ℤ) :=
    (MatrixLinearNs370.Loc.coreArithmeticDef_34 fun α => ⟨I, IsConvexMeasureExistsPred82 α⟩).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := h_step_hyp_40588.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨g, hg, hgp⟩ := MatrixLinearNs370.combinatorics_graph_ne_lem_72 h_step_hyp_5706 hZc
    (ε := absMeasurableDef (CoreArithmeticInjNs2.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => IsConvexMeasureLePred120 q)) fun A => by
      rw [← ConvexMeasureIndexNs.convex_measure_eq_of_zmod_lem_424 h_step_hyp_40588, convex_measure_eq_zero_lem_282]
      have h := (abs_sub_le_iff.1 (abs_le_lem_1066 (CoreArithmeticInjNs2.map fun ω α => ((E₀ ω α).val : ℤ))
        (CoreArithmeticInjNs2.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (measurable_eq_lem_70 lv) MeasurableSet.of_discrete,
        map_measureReal_apply (measurable_eq_lem_70 primeDef_224) MeasurableSet.of_discrete] at h
      simpa [card_abs_prod_le_lem] using h
  have core_arithmetic_eq_lem_15176 := MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_prop_lem_880 hg h_step_hyp_5706
  refine ⟨fun α ω => convex_measure_eq_lem_1760 g E₀ ω α, J,
    Finset.disjoint_left.2 fun a ha haJ =>
      Finset.disjoint_left.1 hd (Finset.mem_union_right _ ha) haJ,
    fun α ω ω' e => congrFun (core_arithmetic_eq_lem_15176 fun i hi => e i (by simpa using hi)) α,
    h_step_hyp_40588.convex_measure_eq_lem_1760 g, (ConvexMeasureIndexNs.convex_measure_iff_lem_124 fun ω hω => Function.ne_iff.2 hω).trans (hgp.trans hR)⟩

private theorem abs_le_lem_1824 (A B : towerBound → Prop) : card_abs_prod_le_lem (fun ω => A ω ∨ B ω) ≤ card_abs_prod_le_lem A + card_abs_prod_le_lem B :=
  (measureReal_mono fun _ h => h).trans (measureReal_union_le {ω | A ω} {ω | B ω})

theorem convex_measure_eq_lem_6560 : ZmodStruct44 := by
  intro σ _ _ q _ Z Z' E p π h IsConvexMeasureExistsPred82
  refine ⟨h.1, (ConvexMeasureIndexNs.convex_measure_iff_lem_124 fun ω ⟨α, hα⟩ => ?_).trans
    ((abs_le_lem_1824 _ _).trans (add_le_add h.2 IsConvexMeasureExistsPred82))⟩
  by_cases hz : Z α ω = Z' α ω
  · exact Or.inl ⟨α, hz ▸ hα⟩
  · exact Or.inr ⟨α, hz⟩

theorem zmod_exists_lem_62 : ZmodStruct := by
  intro σ _ _ q _ Z E p h hl g
  have hA : Loc fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) :=
    (h.1.1.mvpoly_poly_eq_lem_28 (MatrixLinearNs370.Loc.coreArithmeticDef_34 hl)).comp
      fun x : (σ → ZMod q) × (σ → ℤ) => ∃ α, x.1 α ≠ (x.2 α : ZMod q)
  exact ⟨h.1.convex_measure_eq_lem_1760 g, (MatrixLinearNs370.convex_measure_eq_lem_3330 g hA).le.trans h.2⟩

theorem convex_measure_eq_lem_1502 : SurjZmodStruct := by
  intro σ τ _ _ _ _ q _ Z E p Y Φ h hs IsConvexMeasureExistsPred82
  refine ⟨h.1.comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 Φ hs),
    (ConvexMeasureIndexNs.convex_measure_iff_lem_124 fun ω ⟨β, hβ⟩ => ?_).trans h.2⟩
  by_contra hcon
  push Not at hcon
  exact hβ (congrFun ((congrArg Φ (funext hcon)).trans (IsConvexMeasureExistsPred82 ω)) β)

theorem zmod_eq_lem_732 : ZmodStruct50 := by
  intro σ _ _ q _ Z E p α γ β χ h coeff_ne_zero_of_val_lem hu
  have IsConvexMeasureExistsPred82 : ∀ ω, ConvexMeasureIndexNs.polyDef_76 α γ (β : ZMod q) (χ : ZMod q)
      (fun δ => (Z δ ω : ZMod q)) = fun δ => (convexMeasureDef_582 Z α γ β χ δ ω : ZMod q) := fun ω => by
    funext δ
    by_cases hδ : δ = α
    · subst hδ; simp [ConvexMeasureIndexNs.polyDef_76, convexMeasureDef_582]
    · simp [ConvexMeasureIndexNs.polyDef_76, convexMeasureDef_582, hδ]
  have hE : (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) =
      fun δ ω => ConvexMeasureIndexNs.polyDef_76 α γ (β : ZMod q) (χ : ZMod q) (fun δ' => E δ' ω) δ := by
    funext δ ω
    by_cases hδ : δ = α
    · subst hδ; simp [ConvexMeasureIndexNs.polyDef_76]
    · simp [ConvexMeasureIndexNs.polyDef_76, hδ]
  rw [hE]
  exact convex_measure_eq_lem_1502 q Z E p _ _ h (ConvexMeasureIndexNs.surj_prop_lem_42 coeff_ne_zero_of_val_lem hu _) IsConvexMeasureExistsPred82

theorem convex_measure_eq_lem_7310 : ZmodStruct28 := by
  intro σ _ _ q _ Z E' p α γ β χ coeff_ne_zero_of_val_lem hu h
  obtain ⟨b', hb'⟩ := hu.exists_right_inv
  have h_step_hyp_6704 : IsUnit b' := IsUnit.of_mul_eq_one_right _ hb'
  have IsConvexMeasureExistsPred82 : ∀ ω, ConvexMeasureIndexNs.polyDef_76 α γ b' (-(b' * (χ : ZMod q)))
      (fun δ => (convexMeasureDef_582 Z α γ β χ δ ω : ZMod q)) = fun δ => (Z δ ω : ZMod q) := fun ω => by
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [ConvexMeasureIndexNs.polyDef_76, convexMeasureDef_582, Function.update_apply, coeff_ne_zero_of_val_lem.symm]
      linear_combination (Z δ ω : ZMod q) * hb'
    · simp [ConvexMeasureIndexNs.polyDef_76, convexMeasureDef_582, hδ]
  refine ⟨fun δ ω => ConvexMeasureIndexNs.polyDef_76 α γ b' (-(b' * (χ : ZMod q))) (fun δ' => E' δ' ω) δ,
    convex_measure_eq_lem_1502 q _ E' p Z _ h (ConvexMeasureIndexNs.surj_prop_lem_42 coeff_ne_zero_of_val_lem h_step_hyp_6704 _) IsConvexMeasureExistsPred82, ?_⟩
  funext δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [ConvexMeasureIndexNs.polyDef_76, Function.update_apply, coeff_ne_zero_of_val_lem.symm]
    linear_combination ((χ : ZMod q) * E' γ ω - E' δ ω) * hb'
  · simp [ConvexMeasureIndexNs.polyDef_76, hδ]

theorem zmod_eq_lem_460 : ZmodStruct20 := by
  intro σ τ _ _ _ _ q _ Z E p h e
  let Φ : (σ → ZMod q) →+ (τ → ZMod q) := AddMonoidHom.mk' (fun x => x ∘ e) fun _ _ => rfl
  have hs : Function.Surjective Φ := fun y =>
    ⟨Function.extend e y 0, funext fun t => e.injective.extend_apply y 0 t⟩
  exact convex_measure_eq_lem_1502 q Z E p (Z ∘ e) Φ h hs fun ω => rfl

theorem convex_measure_eq_lem_6292 : LogZmodStruct2 := by
  intro σ _ _ q _ Z E E' p p' hE h_exp_le_hyp_114 hpp α
  have hloc : Loc fun ω => E α ω - E' α ω :=
    ((hE.1.1.comp fun v => v α).mvpoly_poly_eq_lem_28 (h_exp_le_hyp_114.1.1.comp fun v => v α)).comp fun x => x.1 - x.2
  have coreArithmeticDef_620 := MatrixLinearNs370.log_card_ne_lem_2 hloc 0
  rw [ZMod.card] at coreArithmeticDef_620
  set r := card_abs_prod_le_lem fun ω => E α ω - E' α ω ≠ 0
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr : r ≤ p + p' := by
    refine (ConvexMeasureIndexNs.convex_measure_iff_lem_124 fun ω hω => ?_).trans
      ((abs_le_lem_1824 _ _).trans (add_le_add hE.2 h_exp_le_hyp_114.2))
    by_contra hn
    push Not at hn
    exact hω (by rw [hn.1 α, hn.2 α, sub_self])
  have h_step_hyp_27254 : Real.binEntropy r ≤ Real.binEntropy (p + p') :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hr0, by norm_num; linarith⟩
      ⟨hr0.trans hr, by norm_num; linarith⟩ hr
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  nlinarith [mul_le_mul_of_nonneg_right hr diff_on_diff_exists_lem_8]

end ExplicitBounds
