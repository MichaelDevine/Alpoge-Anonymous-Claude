module

public import Proofs.ConvexMeasure.HeightsArtinGalois1548
import Proofs.ConvexMeasure.ConvexMeasureNs678Only
import Proofs.ConvexMeasure.ConvexMeasureNs438ConvexMeasure1012
import Proofs.CoreArithmetic.ConvexMeasureNs438SumLe1014

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights
open ConvexMeasureNs438

theorem convex_measure_le_lem_3828 {n : ℕ} (o : Fin n) (i : ℕ) : IsConvexMeasureLePred8 (IsConvexMeasureLtPred16 o (i + 1)) (IsConvexMeasureLtPred16 o i) := by
  have up : ∀ l, core_arithmetic_eq_of_matrix_lem_476 (IsConvexMeasureLtPred16 o (i + 1)) l ≤ core_arithmetic_eq_of_matrix_lem_476 (IsConvexMeasureLtPred16 o i) l + 1 := fun l => by
    rw [core_arithmetic_eq_zero_lem_498, convex_measure_eq_lem_2026, core_arithmetic_le_lem_6102]
    split_ifs <;> simp
  refine fun l => ⟨?_, up l, ?_⟩
  · rw [core_arithmetic_eq_zero_lem_498, convex_measure_eq_lem_2026]
    exact le_self_add
  · rcases lt_or_ge l o with h | h
    · have := abs_lt_lem_486 (IsConvexMeasureLtPred16 o i) ⟨l, by omega⟩
      rw [IsConvexMeasureLtPred16, ite_eq_right (Fin.ne_of_lt h), ite_eq_left (Fin.lt_def.2 h), add_comm] at this
      exact (up (l + 1)).trans this.ge
    · rw [abs_eq_zero_lem_50 o _ (by omega)]
      exact zero_le

theorem convex_measure_le_lem_3680 {n : ℕ} (o : Fin n) {t t' : ℝ≥0} (h : t ≤ t') (l : ℕ) : core_arithmetic_eq_of_matrix_lem_476 (artinGaloisDef_1548 o t) l ≤ core_arithmetic_eq_of_matrix_lem_476 (artinGaloisDef_1548 o t') l := by
  rw [core_arithmetic_le_lem_6102, core_arithmetic_le_lem_6102]
  split_ifs
  exacts [h, le_rfl]

namespace ConvexMeasureNs1562
open ConvexMeasureNs2052
variable {R : ConvexMeasureNs2052} (W : ConvexMeasureNs1562 R) {σ : Type} [Fintype σ] {o : Fin R.n}

theorem convex_measure_eq_lem_5432 {X z} (h : R.ConvexMeasureNs40 X z) (s t : ℝ≥0) : W.convexMeasureDef_824 o (s * t) X = s • W.convexMeasureDef_824 o t X := by
  rw [convexMeasureDef_824, convexMeasureDef_824, ← W.convex_measure_eq_lem_2714 (ConvexMeasureNs1988.convex_measure_eq_lem_6540 h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp [artinGaloisDef_1548]

theorem convex_measure_le_lem_1074 {X z} (h : R.ConvexMeasureNs40 X z) (t : ℝ≥0) : norm_integral_eq_of_measurable_lem (W.convexMeasureDef_824 o t X) ^ 2 = t ^ 2 * ((o + 1) * W.κ) := by
  rw [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, convexMeasureDef_824, W.convex_measure_prop_of_sum_lem_8 (ConvexMeasureNs1988.convex_measure_eq_lem_6540 h), Fintype.sum_unique]
  simp only [mul_assoc, ← Finset.mul_sum, sum_le_lem_1014, min_self]
  ring

theorem convex_measure_le_lem_2914 {X z} (h : R.ConvexMeasureNs40 X z) (t : ℝ≥0) : norm_integral_eq_of_measurable_lem (W.convexMeasureDef_824 o t X) ≤ t * √W.matrix_linear_ne_zero_lem_38 := by
  have hκ := W.val_fld_4552.le
  have ho : ((o : ℕ) : ℝ) + 1 ≤ R.n := by exact_mod_cast o.2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [W.convex_measure_le_lem_1074 h, mul_pow, Real.sq_sqrt (by unfold matrix_linear_ne_zero_lem_38; positivity), matrix_linear_ne_zero_lem_38]
  gcongr

theorem convex_measure_eq_zero_lem_148 {Z : σ → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z) (t : ℝ≥0) (α : σ) : W.convexMeasureDef_824 o t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, W.convex_measure_eq_lem_376 h α (artinGaloisDef_1548 o t)⟩

theorem convex_measure_eq_zero_lem_964 [DecidableEq σ] {Z : σ → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z) (a : σ × Fin R.n → ℝ≥0) (α : σ) {t : ℝ≥0}
    (ha : ∀ j, a (α, j) = artinGaloisDef_1548 o t j) :
    W.K Z a = W.convexMeasureDef_824 o t (Z α) ⊞ W.K Z (fun p => if p.1 = α then 0 else a p) ∧
      tensorLiouvilleDef_126 (W.convexMeasureDef_824 o t (Z α)) (W.K Z fun p => if p.1 = α then 0 else a p) = 0 := by
  have split : a = (fun p => if p.1 = α then artinGaloisDef_1548 o t p.2 else 0) + fun p => if p.1 = α then 0 else a p := by
    funext ⟨β, j⟩
    by_cases hβ : β = α <;> simp [hβ, ha]
  rw [convexMeasureDef_824, ← W.convex_measure_eq_lem_376 h α (artinGaloisDef_1548 o t), ← W.convex_measure_eq_lem_4970 h, ← split, W.convex_measure_prop_of_sum_lem_8 h]
  refine ⟨rfl, Finset.sum_eq_zero fun β _ => ?_⟩
  by_cases hβ : β = α <;> simp [hβ]

private theorem convex_measure_le_lem_1614 {X Y : convexMeasureDef_416} {x y} (h : R.ConvexMeasureNs52 ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (convexMeasureDef_622 (IsConvexMeasureLtPred16 o) r)) (W.convexMeasureDef_824 o r X) ≤ (o : ℕ) * √W.matrix_linear_ne_zero_lem_38 := by
  have hF := ConvexMeasureNs1988.convex_measure_eq_lem_6540 h
  have hζ : W.convexMeasureDef_824 o r X = W.K ![X, Y] fun p => artinGaloisDef_1548 o (![r, 0] p.1 : ℕ) p.2 := by
    refine (W.convex_measure_eq_lem_376 hF 0 (artinGaloisDef_1548 o r)).symm.trans (congrArg _ (funext fun ⟨α, j⟩ => ?_))
    fin_cases α <;> simp [artinGaloisDef_1548]
  have hκ := W.val_fld_4552.le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hζ, W.convex_measure_prop_of_sum_lem_40 hF, mul_pow, Real.sq_sqrt (by unfold matrix_linear_ne_zero_lem_38; positivity)]
  simp only [convexMeasureDef_622, ← mul_assoc, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => core_arithmetic_le_of_sum_lem_48 o _) hκ).trans_eq ?_
  rw [Fin.sum_univ_two, matrix_linear_ne_zero_lem_38]
  ring

theorem convex_measure_le_lem_2226 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {𝔖} (hc : W.ConvexMeasureStruct78 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z)
    {Z Y : convexMeasureDef_416} (h : R.ConvexMeasureNs52 ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.convexMeasureDef_824 o r Z)) (W.ν 𝔭 (W.convexMeasureDef_824 o r (Z + (𝔭.sumDef_10 ^ r) • Y))) ≤ 2 * (o : ℕ) * √W.matrix_linear_ne_zero_lem_38 := by
  obtain ⟨h', e⟩ := convex_measure_eq_lem_6980 (convex_measure_le_lem_3828 o) h_step_hyp_14842 hc hr hl h
  have d := (W.prop_fld_1490 𝔭 _ _ h_step_hyp_14842).trans (W.convex_measure_le_lem_1614 (o := o) h r)
  have d' := (W.prop_fld_1490 𝔭 _ _ h_step_hyp_14842).trans (W.convex_measure_le_lem_1614 (o := o) h' r)
  rw [← e] at d'
  linarith [dist_triangle_left (W.ν 𝔭 (W.convexMeasureDef_824 o r Z)) (W.ν 𝔭 (W.convexMeasureDef_824 o r (Z + (𝔭.sumDef_10 ^ r) • Y)))
    (W.ν 𝔭 (W.K ![Z, Y] (convexMeasureDef_622 (IsConvexMeasureLtPred16 o) r)))]

theorem convex_measure_le_of_exp_lem_12 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {𝔖} (hc : W.ConvexMeasureStruct78 𝔭 𝔖) {r z} (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) {Z Y : convexMeasureDef_416}
    (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs40 Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z i ω, Y i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (Y i))))
    (hb : R.Below Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.convexMeasureDef_824 o r Z)) (W.ν 𝔭 (W.convexMeasureDef_824 o r (Z + (𝔭.sumDef_10 ^ r) • Y))) ≤ 4 * (o : ℕ) * √W.matrix_linear_ne_zero_lem_38 := by
  have small : R.Below ((𝔭.sumDef_10 ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine ConvexMeasureNs1616.convex_measure_prop_of_abs_lem_28 hb _ ?_
    filter_upwards [ConvexMeasureNs1616.exp_le_lem_118 hl r le_rfl, ConvexMeasureIndexNs.exp_eventually_lem_2] with i h matrix_eq_zero_lem_168
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (ConvexMeasureNs1616.abs_eventually_lem_34 𝔭 i) r), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) matrix_eq_zero_lem_168.le
  have hZ' : R.ConvexMeasureNs40 (Z + (𝔭.sumDef_10 ^ r) • Y) (z 0) :=
    (convex_measure_eq_of_exp_lem_10 IsConvexMeasureExistsPred82 (fun _ => hY) (convex_measure_eq_lem_5544 (IsConvexMeasureExistsPred82.1 ()) hY hi) (fun i y => (𝔭.sumDef_10 ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [Nat.cast_zero, ← zero_mul 0, W.convex_measure_eq_lem_5432 IsConvexMeasureExistsPred82, W.convex_measure_eq_lem_5432 hZ', ConvexMeasureNs1358.zero_smul', ConvexMeasureNs1358.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [IsConvexMeasureExistsPred82.1 (), hY]
  obtain ⟨T, hT, hind⟩ := core_arithmetic_eq_lem_5888 l (hl.1 r le_rfl).2
  have hTi := convex_measure_prop_lem_768 (R := R) (hT.1 ()) l hind
  obtain ⟨hT', h_step_hyp_40334⟩ := convex_measure_eq_of_exp_lem_10 hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.ConvexMeasureNs52 ![Z, T + Y] ![z 0, z r] :=
    convex_measure_prop_lem_244 IsConvexMeasureExistsPred82 hT' (h_step_hyp_40334.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.ConvexMeasureNs52 ![Z + (𝔭.sumDef_10 ^ r) • Y, T] ![z 0, z r] :=
    convex_measure_prop_lem_244 hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.sumDef_10 ^ r) i * x 1)
  have d₁ := W.convex_measure_le_lem_2226 (o := o) h_step_hyp_14842 hc hr hl c₁
  have d₂ := W.convex_measure_le_lem_2226 (o := o) h_step_hyp_14842 hc hr hl c₂
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  linarith [dist_triangle_right (W.ν 𝔭 (W.convexMeasureDef_824 o r Z)) (W.ν 𝔭 (W.convexMeasureDef_824 o r (Z + (𝔭.sumDef_10 ^ r) • Y)))
    (W.ν 𝔭 (W.convexMeasureDef_824 o r (Z + (𝔭.sumDef_10 ^ r) • Y + (𝔭.sumDef_10 ^ r) • T)))]

theorem convex_measure_le_lem_4346 [DecidableEq σ] {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {𝔖} (hc : W.ConvexMeasureStruct78 𝔭 𝔖) {Z : σ → convexMeasureDef_416} {z}
    (hz : ∀ α, z α ∈ 𝔖) (α : σ) {Z' : convexMeasureDef_416} (h : R.ConvexMeasureNs52 Z z) (h' : R.ConvexMeasureNs52 (Function.update Z α Z') z)
    (a : σ × Fin R.n → ℝ≥0) {t : ℝ≥0} (ha : ∀ j, a (α, j) = artinGaloisDef_1548 o t j) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 (W.convexMeasureDef_824 o t (Z α))) (W.ν 𝔭 (W.convexMeasureDef_824 o t Z')) ≤ δ) :
    dist (W.ν 𝔭 (W.K Z a)) (W.ν 𝔭 (W.K (Function.update Z α Z') a)) ^ 2 ≤ 8 * δ * norm_integral_eq_of_measurable_lem (W.K Z a) + 4 * δ ^ 2 := by
  have hF := ConvexMeasureNs1988.convex_measure_eq_lem_6540 h
  have hF' := ConvexMeasureNs1988.convex_measure_eq_lem_6540 h'
  set IsCombinatoricsGraphLtPred14 : σ × Fin R.n → ℝ≥0 := fun p => if p.1 = α then 0 else a p with h_prod_mem_hyp_4
  have statement_type_bridge : W.K (Function.update Z α Z') IsCombinatoricsGraphLtPred14 = W.K Z IsCombinatoricsGraphLtPred14 := W.convex_measure_eq_lem_6172 hF' hF _ fun β ⟨j, hj⟩ =>
    Function.update_of_ne (fun e => hj (ite_eq_left e)) _ _
  obtain ⟨e, p⟩ := W.convex_measure_eq_zero_lem_964 hF a α ha
  obtain ⟨e', p'⟩ := W.convex_measure_eq_zero_lem_964 hF' a α ha
  rw [← h_prod_mem_hyp_4] at e p
  rw [← h_prod_mem_hyp_4, statement_type_bridge, Function.update_self] at e' p'
  have hcd : W.diff_deriv_eq_lem 𝔭 (W.K Z IsCombinatoricsGraphLtPred14) (W.convexMeasureDef_824 o t (Z α)) = 0 := hc Z z h hz _ (W.convex_measure_eq_zero_lem_148 hF t α) _ ⟨IsCombinatoricsGraphLtPred14, rfl⟩
  have h4 := ConvexMeasureNs678.convex_measure_le_lem_1996 W h_step_hyp_14842 (p.trans p'.symm).le hδ
  rw [hcd, mul_zero, add_zero, ← e, ← e'] at h4
  have hω : norm_integral_eq_of_measurable_lem (W.K Z IsCombinatoricsGraphLtPred14) ≤ norm_integral_eq_of_measurable_lem (W.K Z a) := by
    refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
    rw [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem (W.K Z a), e, ConvexMeasureNs1358.prop_fld_1570, p, ← ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ← ConvexMeasureNs1358.finrank_abs_zmod_eq_lem]
    linarith [sq_nonneg (norm_integral_eq_of_measurable_lem (W.convexMeasureDef_824 o t (Z α)))]
  have h0 : 0 ≤ δ := dist_nonneg.trans hδ
  refine h4.trans ?_
  gcongr

end ConvexMeasureNs1562
end PlacedTensorLiouville.Heights
