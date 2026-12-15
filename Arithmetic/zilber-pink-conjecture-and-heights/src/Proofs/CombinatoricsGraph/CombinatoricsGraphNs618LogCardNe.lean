module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyAbsLe1040
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {Γ Δ : Type}

theorem log_card_ne_lem_8 {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (hZ' : Loc Z') (f : Δ → Γ) (s : Finset Γ)
    (hs : ∀ o, Z o ∈ s) :
    H (mvpoly_poly_eq_lem_28 Z Z') - H Z' ≤ Real.binEntropy (card_abs_prod_le_lem fun o => Z o ≠ f (Z' o)) +
      (card_abs_prod_le_lem fun o => Z o ≠ f (Z' o)) * Real.log s.card := by
  obtain ⟨I, hI, hI'⟩ := ConvexMeasureNs72.CoreArithmeticStruct82 IsConvexMeasureExistsPred82 hZ'
  have hp := CombinatoricsGraphNs104.convex_measure_prop_lem_520 hI hI'
  have hpr : (card_abs_prod_le_lem fun o => Z o ≠ f (Z' o)) = ComplexAnalyticNs196.card_abs_prod_le_lem fun x => Z (extend_2 I x) ≠ f (Z' (extend_2 I x)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_3052 hp (fun q => q.1 ≠ f q.2)
  rw [CombinatoricsGraphNs104.convex_measure_eq_lem_3884 hp, CombinatoricsGraphNs104.convex_measure_eq_lem_3884 hI', hpr]
  exact ComplexAnalyticNs196.log_card_ne_lem_4 (fun x => Z (extend_2 I x)) (fun x => Z' (extend_2 I x)) f s (fun x => hs _)

theorem combinatorics_graph_eq_lem_4430 {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (hZ' : Loc Z') : H (mvpoly_poly_eq_lem_28 Z Z') = H (mvpoly_poly_eq_lem_28 Z' Z) := by
  have h₁ : Loc (mvpoly_poly_eq_lem_28 Z Z') := ConvexMeasureNs72.convex_measure_eq_lem_6678 IsConvexMeasureExistsPred82 hZ' Prod.mk
  have h₂ : Loc (mvpoly_poly_eq_lem_28 Z' Z) := ConvexMeasureNs72.convex_measure_eq_lem_6678 hZ' IsConvexMeasureExistsPred82 Prod.mk
  refine le_antisymm (log_card_sum_le_lem_82 h₂ ?_) (log_card_sum_le_lem_82 h₁ ?_)
  · intro o o' h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩
  · intro o o' h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩

theorem log_le_lem_746 {k M : ℕ} (hM : 1 ≤ M) (hk : k ≤ 3 * M * M) :
    Real.log k ≤ 2 * Real.log M + 2 := by
  have prop_fld_1538 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, Real.log_zero]
    linarith
  · have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have h1 : Real.log k ≤ Real.log ((3 * M * M : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hk)
    have h2 : Real.log ((3 * M * M : ℕ) : ℝ) = Real.log 3 + 2 * Real.log M := by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
      ring
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    linarith

theorem combinatorics_graph_le_of_log_card_lem {X : towerBound → Γ} {X' : towerBound → Δ} (hX : Loc X) (hX' : Loc X') (φ : Δ → Γ) (t : Finset Γ)
    (ht : ∀ o, X o ∈ t) {τ h : ℝ} (h_step_hyp_15398 : 0 ≤ τ) (hπ : (card_abs_prod_le_lem fun o => X o ≠ φ (X' o)) ≤ τ)
    (diff_on_diff_exists_lem_8 : Real.log t.card ≤ h) : H (mvpoly_poly_eq_lem_28 X X') - H X' ≤ artinGaloisDef_72 τ h ^ 2 := by
  have hF := log_card_ne_lem_8 hX hX' φ t ht
  have nat_deg_lt_fld_2 : 0 ≤ card_abs_prod_le_lem fun o => X o ≠ φ (X' o) := ConvexMeasureNs72.convex_measure_le_lem_3616 _
  have h_step_hyp_15080 : (card_abs_prod_le_lem fun o => X o ≠ φ (X' o)) ≤ 1 := ConvexMeasureNs72.convex_measure_le_lem_142 _
  have hb : Real.binEntropy (card_abs_prod_le_lem fun o => X o ≠ φ (X' o)) ≤ 3 * τ ^ ((3 : ℝ) / 4) :=
    (abs_le_lem_1040 nat_deg_lt_fld_2 h_step_hyp_15080).trans (by gcongr)
  have hcard : 0 ≤ Real.log t.card := by
    have h_eq_hyp_7248 : towerBound := fun _ => 0
    have : 1 ≤ t.card := Finset.card_pos.mpr ⟨_, ht h_eq_hyp_7248⟩
    exact Real.log_nonneg (by exact_mod_cast this)
  have hl : (card_abs_prod_le_lem fun o => X o ≠ φ (X' o)) * Real.log t.card ≤ τ * h := mul_le_mul hπ diff_on_diff_exists_lem_8 hcard h_step_hyp_15398
  have hk : artinGaloisDef_72 τ h ^ 2 = 3 * τ ^ ((3 : ℝ) / 4) + τ * h := by
    unfold artinGaloisDef_72
    have : 0 ≤ τ * h := mul_nonneg h_step_hyp_15398 (hcard.trans diff_on_diff_exists_lem_8)
    rw [Real.sq_sqrt (by positivity)]
  linarith

theorem combinatorics_graph_le_of_log_card_lem_2 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z)
    (hZ' : Loc Z') (f : Δ → Γ) (g : Γ → Δ) (s : Finset Γ) (s' : Finset Δ) (hs : ∀ o, Z o ∈ s)
    (hs' : ∀ o, Z' o ∈ s') {τ h : ℝ} (h_step_hyp_15398 : 0 ≤ τ) (hf : (card_abs_prod_le_lem fun o => Z o ≠ f (Z' o)) ≤ τ)
    (hg : (card_abs_prod_le_lem fun o => Z' o ≠ g (Z o)) ≤ τ) (hh : Real.log s.card ≤ h) (hh' : Real.log s'.card ≤ h) :
    dist (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W Z') ≤ 2 * artinGaloisDef_72 τ h := by
  have h1 := combinatorics_graph_le_of_log_card_lem IsConvexMeasureExistsPred82 hZ' f s hs h_step_hyp_15398 hf hh
  have h2 := combinatorics_graph_le_of_log_card_lem hZ' IsConvexMeasureExistsPred82 g s' hs' h_step_hyp_15398 hg hh'
  rw [← combinatorics_graph_eq_lem_4430 IsConvexMeasureExistsPred82 hZ'] at h2
  have core_arithmetic_exists_lem_758 : 0 ≤ artinGaloisDef_72 τ h := Real.sqrt_nonneg _
  have e1 : √(H (mvpoly_poly_eq_lem_28 Z Z') - H Z') ≤ artinGaloisDef_72 τ h :=
    (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq core_arithmetic_exists_lem_758)
  have e2 : √(H (mvpoly_poly_eq_lem_28 Z Z') - H Z) ≤ artinGaloisDef_72 τ h :=
    (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq core_arithmetic_exists_lem_758)
  have hd := convex_measure_le_lem_2762 (W := W) IsConvexMeasureExistsPred82 hZ'
  linarith

end AnalyticZeroFree
