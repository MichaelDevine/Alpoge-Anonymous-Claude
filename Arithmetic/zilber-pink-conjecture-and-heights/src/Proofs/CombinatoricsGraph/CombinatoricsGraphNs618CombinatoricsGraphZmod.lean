module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Zmod344
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardLe786
public import Proofs.CoreArithmetic.AnalyticZeroFreeZmodAbsZmod
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
  [DecidableEq σ₁] (j : σ₁)

theorem combinatorics_graph_prop_of_zmod_lem_4 {τ : ℝ} {M : ℕ} [NeZero M] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [Fintype h_step_hyp_44734] (X : towerBound → ZMod M)
    (T₀ : towerBound → h_step_hyp_47426) (T₁ : towerBound → h_step_hyp_44734) (h_le_hyp_470 : MatrixLinearNs1134 fun ω => (X ω, T₀ ω, T₁ ω))
    (V : Option (σ₀ ⊕ σ₁) → towerBound → ℤ) (hV : V none = core_arithmetic_iff_lem_206 X)
    (h_step_hyp_53970 : ∀ a, Loc (V (some (.inl a))) ∧ IsConvexMeasureEqPred184 (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ IsConvexMeasureEqPred184 (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod (p ^ n)) (hE : CombinatoricsGraphNs150 τ E V) (v' : ℤ)
    (h_eq_hyp_636 : card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (fun ω => v' * V (some (.inr j)) ω)) ω ≠
      core_arithmetic_iff_lem_206 X ω + v' * V (some (.inr j)) ω) ≤ τ) :
    ∃ (R₀ : towerBound → σ₀ → ZMod (p ^ n)) (R₁ : towerBound → σ₁ → ZMod (p ^ n)) (R₂ : towerBound → ZMod (p ^ n))
      (E'' : Option (σ₀ ⊕ σ₁) → towerBound → ZMod (p ^ n)) (Z₀ : towerBound → h_step_hyp_47426) (Z₁ : towerBound → h_step_hyp_44734) (Z₂ : towerBound → ZMod M),
      MatrixLinearNs1134 (fun ω => (R₂ ω, R₀ ω, R₁ ω)) ∧
      Indep (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) (fun ω => (R₂ ω, R₀ ω, R₁ ω)) ∧
      MatrixLinearNs1134 (fun ω α => E'' α ω) ∧
      MatrixLinearNs1134 (fun ω => ((E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω),
        ((fun a => E'' (some (.inl a)) ω), Z₀ ω), ((fun b' => E'' (some (.inr b')) ω), Z₁ ω))) ∧
      (∀ (s : ZMod (p ^ n)) α, card_abs_prod_le_lem (fun ω => zmodZmodDef_24 E none (some (.inr j)) s α ω ≠
        zmodZmodDef_24 E'' none (some (.inr j)) s α ω) ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) ∧
      IsConvexMeasureEqPred184 (fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω)) (mvpoly_poly_eq_lem_28 T₁ R₁) ∧
      IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 T₁ R₁) (fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω)) ∧
      IsConvexMeasureEqPred184 (fun ω => (E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω,
          (fun a => E'' (some (.inl a)) ω), Z₀ ω))
        (fun ω => (mvpolyPolyDef_12 X (fun ω => v' * V (some (.inr j)) ω) ω, R₂ ω, T₀ ω, R₀ ω)) ∧
      IsConvexMeasureEqPred184 (fun ω => (mvpolyPolyDef_12 X (fun ω => v' * V (some (.inr j)) ω) ω, R₂ ω, T₀ ω, R₀ ω))
        (fun ω => (E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω,
          (fun a => E'' (some (.inl a)) ω), Z₀ ω)) := by
  classical
  have h_eq_hyp_9734 : ∀ {Γ : Type} {Z : towerBound → Γ} {V' : towerBound → ℤ}, IsConvexMeasureEqPred184 V' Z → ∃ g : Γ → ℤ, ∀ ω, V' ω = g (Z ω) := by
    intro Γ Z V' h
    refine ⟨fun c => if hc : ∃ ω, Z ω = c then V' hc.choose else 0, fun ω => ?_⟩
    have hc : ∃ ω', Z ω' = Z ω := ⟨ω, rfl⟩
    dsimp only
    rw [dite_cond_eq_true (eq_true hc)]
    exact h _ _ hc.choose_spec.symm
  choose g₀ hg₀ using fun a => h_eq_hyp_9734 (h_step_hyp_53970 a).2
  choose g₁ hg₁ using fun b' => h_eq_hyp_9734 (hV₁ b').2
  have h_le_hyp_8702 : 0 ≤ τ := le_trans (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_le_lem_3616 _) (hE.2 none)
  have matrix_eq_of_mvpoly_poly_lem_14 : ∀ B C : towerBound → Prop, card_abs_prod_le_lem (fun ω => B ω ∨ C ω) ≤ card_abs_prod_le_lem B + card_abs_prod_le_lem C :=
    fun B C => PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_le_lem_1206 fun ω hB hC h => h.elim hB hC
  have h_step_hyp_20658 : ∀ {A B C D : Type} {Z₁ : towerBound → A} {Z₂ : towerBound → B} {Y₁ : towerBound → C} {Y₂ : towerBound → D},
      IsConvexMeasureEqPred184 Z₁ Y₁ → IsConvexMeasureEqPred184 Z₂ Y₂ → IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 Z₁ Z₂) (mvpoly_poly_eq_lem_28 Y₁ Y₂) :=
    fun h₁ h₂ ω ω' h => Prod.ext (h₁ ω ω' (congrArg Prod.fst h)) (h₂ ω ω' (congrArg Prod.snd h))
  have h_step_hyp_482 : ∀ {A B C : Type} {Z₁ : towerBound → A} {Z₂ : towerBound → B} {Z₃ : towerBound → C},
      IsConvexMeasureEqPred184 Z₁ Z₂ → IsConvexMeasureEqPred184 Z₂ Z₃ → IsConvexMeasureEqPred184 Z₁ Z₃ := fun h h' ω ω' e => h ω ω' (h' ω ω' e)
  set CombinatoricsGraphNs270 := mvpolyPolyDef_12 X (fun ω => v' * V (some (.inr j)) ω) with hXs
  have h_step_hyp_62504 : ∀ ω, CombinatoricsGraphNs270 ω = X ω + ((v' * g₁ j (T₁ ω) : ℤ) : ZMod M) := by
    intro ω
    simp only [hXs, mvpolyPolyDef_12, hg₁ j ω]
  have h_mem_hyp_1758 : MatrixLinearNs1134 fun ω => (CombinatoricsGraphNs270 ω, T₀ ω, T₁ ω) := by
    let zmodDef_270 : ZMod M × h_step_hyp_47426 × h_step_hyp_44734 ≃ ZMod M × h_step_hyp_47426 × h_step_hyp_44734 :=
      { toFun := fun y => (y.1 + ((v' * g₁ j y.2.2 : ℤ) : ZMod M), y.2.1, y.2.2)
        invFun := fun y => (y.1 - ((v' * g₁ j y.2.2 : ℤ) : ZMod M), y.2.1, y.2.2)
        left_inv := fun y => by simp
        right_inv := fun y => by simp }
    have e : (fun ω => (CombinatoricsGraphNs270 ω, T₀ ω, T₁ ω)) = fun ω => zmodDef_270 (X ω, T₀ ω, T₁ ω) :=
      funext fun ω => by simp [zmodDef_270, h_step_hyp_62504 ω]
    rw [e]
    exact convex_measure_eq_lem_4042 h_le_hyp_470 zmodDef_270
  have h_step_hyp_52250 : Loc (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) := Loc.mvpoly_poly_eq_lem_28 hE.1.1 h_le_hyp_470.1
  obtain ⟨R, h_step_hyp_18228, h_integrable_hyp_56⟩ :=
    PlacedTensorLiouville.MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem (ZMod (p ^ n) × (σ₀ → ZMod (p ^ n)) × (σ₁ → ZMod (p ^ n))) h_step_hyp_52250
  have h_step_hyp_5020 : IsConvexMeasureEqPred184 (fun ω => (CombinatoricsGraphNs270 ω, T₀ ω, T₁ ω)) (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) := by
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, hX, h0, h1⟩ := h
    simp only [h_step_hyp_62504, hX, h0, h1]
  have h_step_hyp_18884 : Indep (fun ω => (CombinatoricsGraphNs270 ω, T₀ ω, T₁ ω)) R := Indep.mono h_integrable_hyp_56.symm h_step_hyp_5020 (core_arithmetic_eq_lem_17244 R)
  have hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => (CombinatoricsGraphNs270 ω, T₀ ω, T₁ ω)) R) := convex_measure_iff_lem_102.2 ⟨h_mem_hyp_1758, h_step_hyp_18228, h_step_hyp_18884⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : towerBound → ZMod (p ^ n), R₂ = fun ω => (R ω).1 := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : towerBound → σ₀ → ZMod (p ^ n), R₀ = fun ω => (R ω).2.1 := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : towerBound → σ₁ → ZMod (p ^ n), R₁ = fun ω => (R ω).2.2 := ⟨_, rfl⟩
  have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 CombinatoricsGraphNs270 R₂) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 T₀ R₀) (mvpoly_poly_eq_lem_28 T₁ R₁))) := by
    let coreArithmeticDef_660 : (ZMod M × h_step_hyp_47426 × h_step_hyp_44734) × (ZMod (p ^ n) × (σ₀ → ZMod (p ^ n)) × (σ₁ → ZMod (p ^ n))) ≃
        (ZMod M × ZMod (p ^ n)) × (h_step_hyp_47426 × (σ₀ → ZMod (p ^ n))) × (h_step_hyp_44734 × (σ₁ → ZMod (p ^ n))) :=
      { toFun := fun u => ((u.1.1, u.2.1), (u.1.2.1, u.2.2.1), (u.1.2.2, u.2.2.2))
        invFun := fun w => ((w.1.1, w.2.1.1, w.2.2.1), (w.1.2, w.2.1.2, w.2.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [hR₂, hR₀, hR₁]
    exact convex_measure_eq_lem_4042 hU coreArithmeticDef_660
  obtain ⟨hP₂, h_step_hyp_53438, hi₂⟩ := convex_measure_iff_lem_102.1 hP
  obtain ⟨hP₀, hP₁, hi₀₁⟩ := convex_measure_iff_lem_102.1 h_step_hyp_53438
  obtain ⟨h_step_hyp_11036, h_step_hyp_5280, h_step_hyp_25368⟩ := convex_measure_iff_lem_102.1 hP₂
  obtain ⟨h_step_hyp_57026, h_step_hyp_58314, hi₀'⟩ := convex_measure_iff_lem_102.1 hP₀
  obtain ⟨h_step_hyp_18556, h_step_hyp_9382, h_ne_zero_hyp_460⟩ := convex_measure_iff_lem_102.1 hP₁
  obtain ⟨E₀, h_step_hyp_40588⟩ : ∃ E₀ : towerBound → σ₀ → ZMod (p ^ n), E₀ = fun ω a => E (some (.inl a)) ω := ⟨_, rfl⟩
  obtain ⟨E₁, h_step_hyp_23638⟩ : ∃ E₁ : towerBound → σ₁ → ZMod (p ^ n), E₁ = fun ω b => E (some (.inr b)) ω := ⟨_, rfl⟩
  obtain ⟨IsIdealExistsPred70, h_finrank_le_hyp_168⟩ : ∃ IsIdealExistsPred70 : towerBound → ZMod (p ^ n),
      IsIdealExistsPred70 = fun ω => E none ω + (v' : ZMod (p ^ n)) * E (some (.inr j)) ω := ⟨_, rfl⟩
  obtain ⟨inf_place_fld_8, h_le_hyp_8596⟩ : ∃ inf_place_fld_8 : h_step_hyp_47426 → σ₀ → ZMod (p ^ n), inf_place_fld_8 = fun t a => ((g₀ a t : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : h_step_hyp_44734 → σ₁ → ZMod (p ^ n), κ₁ = fun t b => ((g₁ b t : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  obtain ⟨h_zmod_hyp_22, h_le_hyp_11166⟩ : ∃ h_zmod_hyp_22 : ZMod M → ZMod (p ^ n), h_zmod_hyp_22 = fun x => (((x.val : ℕ) : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  have h_step_hyp_6476 : MatrixLinearNs1134 E₀ := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ (σ₀ → ZMod (p ^ n)) :=
      { toFun := fun e a => e (some (.inl a)), map_zero' := rfl, map_add' := fun _ _ => rfl }
    rw [h_step_hyp_40588]
    exact hE.1.comp (convex_measure_prop_of_surj_lem_8 f fun c => ⟨fun α => Option.elim α 0 (Sum.elim c 0), rfl⟩)
  have h_step_hyp_31512 : MatrixLinearNs1134 E₁ := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ (σ₁ → ZMod (p ^ n)) :=
      { toFun := fun e b => e (some (.inr b)), map_zero' := rfl, map_add' := fun _ _ => rfl }
    rw [h_step_hyp_23638]
    exact hE.1.comp (convex_measure_prop_of_surj_lem_8 f fun c => ⟨fun α => Option.elim α 0 (Sum.elim 0 c), rfl⟩)
  have h_step_hyp_32946 : MatrixLinearNs1134 IsIdealExistsPred70 := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ ZMod (p ^ n) :=
      AddMonoidHom.mk' (fun e => e none + (v' : ZMod (p ^ n)) * e (some (.inr j)))
        (fun a b => by simp only [Pi.add_apply]; ring)
    rw [h_finrank_le_hyp_168]
    exact hE.1.comp (convex_measure_prop_of_surj_lem_8 f fun c => ⟨fun α => Option.elim α c 0, by simp [f]⟩)

  have h_step_hyp_15398 : card_abs_prod_le_lem (fun ω => E₀ ω ≠ inf_place_fld_8 (T₀ ω)) ≤ Fintype.card σ₀ * τ := by
    refine le_trans (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 fun ω h => ?_) (le_trans (sum_exists_lem_126 Finset.univ
      (fun a ω => E (some (.inl a)) ω ≠ matrixLinearDef_666 (p ^ n) (V (some (.inl a))) ω)) ?_)
    · by_contra hc
      push Not at hc
      exact h (funext fun a => by rw [h_step_hyp_40588, h_le_hyp_8596]; simp only [hc a (Finset.mem_univ a), matrixLinearDef_666, hg₀ a ω])
    · calc ∑ a ∈ Finset.univ, card_abs_prod_le_lem (fun ω => E (some (.inl a)) ω ≠ matrixLinearDef_666 (p ^ n) (V (some (.inl a))) ω)
          ≤ ∑ _a ∈ (Finset.univ : Finset σ₀), τ := Finset.sum_le_sum fun a _ => hE.2 _
        _ = Fintype.card σ₀ * τ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hτ₁ : card_abs_prod_le_lem (fun ω => E₁ ω ≠ κ₁ (T₁ ω)) ≤ Fintype.card σ₁ * τ := by
    refine le_trans (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 fun ω h => ?_) (le_trans (sum_exists_lem_126 Finset.univ
      (fun b ω => E (some (.inr b)) ω ≠ matrixLinearDef_666 (p ^ n) (V (some (.inr b))) ω)) ?_)
    · by_contra hc
      push Not at hc
      exact h (funext fun b => by rw [h_step_hyp_23638, hκ₁]; simp only [hc b (Finset.mem_univ b), matrixLinearDef_666, hg₁ b ω])
    · calc ∑ b ∈ Finset.univ, card_abs_prod_le_lem (fun ω => E (some (.inr b)) ω ≠ matrixLinearDef_666 (p ^ n) (V (some (.inr b))) ω)
          ≤ ∑ _b ∈ (Finset.univ : Finset σ₁), τ := Finset.sum_le_sum fun b _ => hE.2 _
        _ = Fintype.card σ₁ * τ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_mem_hyp_3380 : card_abs_prod_le_lem (fun ω => IsIdealExistsPred70 ω ≠ h_zmod_hyp_22 (CombinatoricsGraphNs270 ω)) ≤ 3 * τ := by
    refine le_trans (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 (B := fun ω => E none ω ≠ matrixLinearDef_666 (p ^ n) (V none) ω ∨
      (E (some (.inr j)) ω ≠ matrixLinearDef_666 (p ^ n) (V (some (.inr j))) ω ∨
        core_arithmetic_iff_lem_206 CombinatoricsGraphNs270 ω ≠ core_arithmetic_iff_lem_206 X ω + v' * V (some (.inr j)) ω)) fun ω h => ?_) ?_
    · by_contra hc
      simp only [not_or, not_not] at hc
      obtain ⟨h1, h2, h3⟩ := hc
      apply h
      have matrix_linear_eq_lem_9940 : (((CombinatoricsGraphNs270 ω).val : ℤ) : ZMod (p ^ n)) =
          ((core_arithmetic_iff_lem_206 X ω + v' * V (some (.inr j)) ω : ℤ) : ZMod (p ^ n)) := by
        rw [← h3]; rfl
      rw [h_finrank_le_hyp_168, h_le_hyp_11166]
      simp only
      rw [h1, h2, matrix_linear_eq_lem_9940, hV]
      simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206]
      push_cast
      ring
    · refine le_trans (matrix_eq_of_mvpoly_poly_lem_14 _ _) (le_trans (add_le_add le_rfl (matrix_eq_of_mvpoly_poly_lem_14 _ _)) ?_)
      have := hE.2 none
      have := hE.2 (some (.inr j))
      linarith
  obtain ⟨h_step_hyp_43288, Z₁, hu₁, hf₁, hb₁, hp₁⟩ := convex_measure_exists_lem_302 h_step_hyp_18556 h_step_hyp_9382 h_ne_zero_hyp_460 κ₁ h_step_hyp_31512 hτ₁
  obtain ⟨h_step_hyp_12480, Z₀, h_ne_zero_hyp_810, hf₀, hb₀, hp₀⟩ := convex_measure_exists_lem_302 h_step_hyp_57026 h_step_hyp_58314 hi₀' inf_place_fld_8 h_step_hyp_6476 h_step_hyp_15398
  obtain ⟨h_step_hyp_9456, Z₂, h_log_le_hyp_706, h_le_hyp_8228, hbL, hpL⟩ := convex_measure_exists_lem_302 h_step_hyp_11036 h_step_hyp_5280 h_step_hyp_25368 h_zmod_hyp_22 h_step_hyp_32946 h_mem_hyp_3380
  obtain ⟨E'', h_step_hyp_398⟩ : ∃ E'' : Option (σ₀ ⊕ σ₁) → towerBound → ZMod (p ^ n), E'' = fun α => Option.elim α
      (fun ω => h_step_hyp_9456 ω - (v' : ZMod (p ^ n)) * h_step_hyp_43288 ω j)
      (Sum.elim (fun a ω => h_step_hyp_12480 ω a) (fun b ω => h_step_hyp_43288 ω b)) := ⟨_, rfl⟩
  have h_le_hyp_810 : ∀ ω, E'' none ω = h_step_hyp_9456 ω - (v' : ZMod (p ^ n)) * h_step_hyp_43288 ω j := fun ω => by rw [h_step_hyp_398]; rfl
  have h_step_hyp_4904 : ∀ a ω, E'' (some (.inl a)) ω = h_step_hyp_12480 ω a := fun a ω => by rw [h_step_hyp_398]; rfl
  have val_fld_2826 : ∀ b ω, E'' (some (.inr b)) ω = h_step_hyp_43288 ω b := fun b ω => by rw [h_step_hyp_398]; rfl
  have h_eq_hyp_322 : ∀ ω, E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω = h_step_hyp_9456 ω := fun ω => by
    rw [h_le_hyp_810, val_fld_2826]; ring
  have h_step_hyp_31420 : Indep (mvpoly_poly_eq_lem_28 h_step_hyp_12480 Z₀) (mvpoly_poly_eq_lem_28 h_step_hyp_43288 Z₁) := Indep.mono hi₀₁ hf₀ hf₁
  have h_step_hyp_52462 : Indep (mvpoly_poly_eq_lem_28 h_step_hyp_9456 Z₂) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 h_step_hyp_12480 Z₀) (mvpoly_poly_eq_lem_28 h_step_hyp_43288 Z₁)) := Indep.mono hi₂ h_le_hyp_8228 (h_step_hyp_20658 hf₀ hf₁)
  refine ⟨R₀, R₁, R₂, E'', Z₀, Z₁, Z₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR₂, hR₀, hR₁]; exact h_step_hyp_18228
  · rw [hR₂, hR₀, hR₁]; exact h_integrable_hyp_56.symm
  · let g : ZMod (p ^ n) × (σ₀ → ZMod (p ^ n)) × (σ₁ → ZMod (p ^ n)) →+ (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) :=
      AddMonoidHom.mk' (fun w α => Option.elim α (w.1 - (v' : ZMod (p ^ n)) * w.2.2 j) (Sum.elim w.2.1 w.2.2))
        (fun a b => by
          funext α
          rcases α with _ | s
          · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Option.elim]; ring
          · rcases s with a' | b' <;> rfl)
    have hg : Function.Surjective g := fun e => ⟨(e none + (v' : ZMod (p ^ n)) * e (some (.inr j)),
      fun a => e (some (.inl a)), fun b => e (some (.inr b))), by
        funext α
        rcases α with _ | s
        · simp [g]
        · rcases s with a' | b' <;> rfl⟩
    have hW : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_9456 (mvpoly_poly_eq_lem_28 h_step_hyp_12480 h_step_hyp_43288)) :=
      convex_measure_iff_lem_102.2 ⟨convex_measure_eq_lem_6298 h_log_le_hyp_706, convex_measure_iff_lem_102.2 ⟨convex_measure_eq_lem_6298 h_ne_zero_hyp_810, convex_measure_eq_lem_6298 hu₁,
        Indep.mono h_step_hyp_31420 (convex_measure_eq_lem_7102 h_step_hyp_12480 Z₀) (convex_measure_eq_lem_7102 h_step_hyp_43288 Z₁)⟩,
        Indep.mono h_step_hyp_52462 (convex_measure_eq_lem_7102 h_step_hyp_9456 Z₂) (h_step_hyp_20658 (convex_measure_eq_lem_7102 h_step_hyp_12480 Z₀) (convex_measure_eq_lem_7102 h_step_hyp_43288 Z₁))⟩
    have e : (fun ω α => E'' α ω) = ⇑g ∘ mvpoly_poly_eq_lem_28 h_step_hyp_9456 (mvpoly_poly_eq_lem_28 h_step_hyp_12480 h_step_hyp_43288) := by
      funext ω α
      rcases α with _ | s
      · simp [g, h_le_hyp_810]
      · rcases s with a' | b'
        · simp [g, h_step_hyp_4904]
        · simp [g, val_fld_2826]
    rw [e]
    exact hW.comp (convex_measure_prop_of_surj_lem_8 g hg)
  · simp only [h_eq_hyp_322]
    simp only [h_step_hyp_4904, val_fld_2826]
    exact convex_measure_iff_lem_102.2 ⟨h_log_le_hyp_706, convex_measure_iff_lem_102.2 ⟨h_ne_zero_hyp_810, hu₁, h_step_hyp_31420⟩, h_step_hyp_52462⟩

  · intro s α
    have h_step_hyp_48690 : ∀ ω, IsIdealExistsPred70 ω = h_zmod_hyp_22 (CombinatoricsGraphNs270 ω) → h_step_hyp_9456 ω = h_zmod_hyp_22 (CombinatoricsGraphNs270 ω) → E₀ ω = inf_place_fld_8 (T₀ ω) → h_step_hyp_12480 ω = inf_place_fld_8 (T₀ ω) →
        E₁ ω = κ₁ (T₁ ω) → h_step_hyp_43288 ω = κ₁ (T₁ ω) → ∀ β, E'' β ω = E β ω := by
      intro ω h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 β
      rcases β with _ | a | b
      · rw [h_le_hyp_810, h2, ← h1, core_arithmetic_eq_lem_23628, ← h5, h_finrank_le_hyp_168, h_step_hyp_23638]
        ring
      · rw [h_step_hyp_4904, h4, ← h3, h_step_hyp_40588]
      · rw [val_fld_2826, core_arithmetic_eq_lem_23628, ← h5, h_step_hyp_23638]
    have h_coeff_eq_hyp_48 : ∀ ω, (∀ β, E'' β ω = E β ω) → zmodZmodDef_24 E none (some (.inr j)) s α ω =
        zmodZmodDef_24 E'' none (some (.inr j)) s α ω := by
      intro ω h
      simp only [zmodZmodDef_24, Function.update_apply]
      split_ifs <;> simp only [h]
    calc card_abs_prod_le_lem (fun ω => zmodZmodDef_24 E none (some (.inr j)) s α ω ≠ zmodZmodDef_24 E'' none (some (.inr j)) s α ω)
        ≤ card_abs_prod_le_lem (fun ω => IsIdealExistsPred70 ω ≠ h_zmod_hyp_22 (CombinatoricsGraphNs270 ω) ∨ h_step_hyp_9456 ω ≠ h_zmod_hyp_22 (CombinatoricsGraphNs270 ω) ∨ E₀ ω ≠ inf_place_fld_8 (T₀ ω) ∨
            h_step_hyp_12480 ω ≠ inf_place_fld_8 (T₀ ω) ∨ E₁ ω ≠ κ₁ (T₁ ω) ∨ h_step_hyp_43288 ω ≠ κ₁ (T₁ ω)) :=
          PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 fun ω h => by
            by_contra hc
            simp only [not_or, not_not] at hc
            exact h (h_coeff_eq_hyp_48 ω (h_step_hyp_48690 ω hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2))
      _ ≤ 3 * τ + (3 * τ + (Fintype.card σ₀ * τ + (Fintype.card σ₀ * τ +
            (Fintype.card σ₁ * τ + Fintype.card σ₁ * τ)))) := by
          refine le_trans (matrix_eq_of_mvpoly_poly_lem_14 _ _) (add_le_add h_mem_hyp_3380 (le_trans (matrix_eq_of_mvpoly_poly_lem_14 _ _) (add_le_add hpL
            (le_trans (matrix_eq_of_mvpoly_poly_lem_14 _ _) (add_le_add h_step_hyp_15398 (le_trans (matrix_eq_of_mvpoly_poly_lem_14 _ _) (add_le_add hp₀
              (le_trans (matrix_eq_of_mvpoly_poly_lem_14 _ _) (add_le_add hτ₁ hp₁)))))))))
      _ ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ := by
          rw [Fintype.card_option, Fintype.card_sum]
          push_cast
          have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card σ₀)) h_le_hyp_8702
          have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card σ₁)) h_le_hyp_8702
          nlinarith
  · simp only [val_fld_2826]
    exact hf₁
  · simp only [val_fld_2826]
    exact hb₁
  · simp only [h_eq_hyp_322, h_step_hyp_4904]
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have a := h_le_hyp_8228 ω ω' (by simp only [mvpoly_poly_eq_lem_28, h1, h2])
    have b := hf₀ ω ω' (by simp only [mvpoly_poly_eq_lem_28, h3, h4])
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at a b
    simp only [Prod.mk.injEq]
    exact ⟨a.1, a.2, b.1, b.2⟩
  · simp only [h_eq_hyp_322, h_step_hyp_4904]
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have a := hbL ω ω' (by simp only [mvpoly_poly_eq_lem_28, h1, h2])
    have b := hb₀ ω ω' (by simp only [mvpoly_poly_eq_lem_28, h3, h4])
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at a b
    simp only [Prod.mk.injEq]
    exact ⟨a.1, a.2, b.1, b.2⟩

end AnalyticZeroFree
