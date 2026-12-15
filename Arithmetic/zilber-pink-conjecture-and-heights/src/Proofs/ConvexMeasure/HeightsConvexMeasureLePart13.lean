module

public import Proofs.ConvexMeasure.HeightsArtinGalois1548Part2
import Proofs.ConvexMeasure.ConvexMeasureNs678OnlyPart2
import Proofs.ConvexMeasure.ConvexMeasureNs438ConvexMeasure1012Part2
import Proofs.CombinatoricsGraph.ConvexMeasureNs438SumLe1014

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights
open ConvexMeasureNs438

theorem convex_measure_le_lem_3828 {n : ℕ} (o : Fin n) (i : ℕ) : IsConvexMeasureLePred8 (IsConvexMeasureLtPred16 o (i + 1)) (IsConvexMeasureLtPred16 o i) :=
    fun l => by
  rw [core_arithmetic_eq_zero_lem_498, convex_measure_eq_lem_2026, convex_measure_eq_lem_2026, core_arithmetic_le_lem_6102, core_arithmetic_le_lem_6102]
  refine ⟨le_self_add, add_le_add le_rfl ?_, ?_⟩
  · split_ifs <;> simp
  split_ifs with h
  · have hn : l < n := by omega
    have hw : IsConvexMeasureLtPred16 o i ⟨l, hn⟩ = 1 := by
      simp [IsConvexMeasureLtPred16, Fin.ext_iff, Fin.lt_def, show l ≠ (o : ℕ) by omega, show l < (o : ℕ) by omega]
    have := abs_lt_lem_486 (IsConvexMeasureLtPred16 o i) ⟨l, hn⟩
    rw [Fin.val_mk, hw] at this
    rw [this, add_comm]
  · rw [abs_eq_zero_lem_50 o i (by omega)]
    simp

theorem convex_measure_le_lem_3680 {n : ℕ} (o : Fin n) {t t' : ℝ≥0} (h : t ≤ t') (l : ℕ) :
    core_arithmetic_eq_of_matrix_lem_476 (artinGaloisDef_1548 o t) l ≤ core_arithmetic_eq_of_matrix_lem_476 (artinGaloisDef_1548 o t') l := by
  rw [core_arithmetic_le_lem_6102, core_arithmetic_le_lem_6102]
  split_ifs
  exacts [h, le_rfl]

namespace ConvexMeasureNs1562
open ConvexMeasureNs2052
variable {R : ConvexMeasureNs2052} (W : ConvexMeasureNs1562 R) {σ : Type} [Fintype σ] {o : Fin R.n}

theorem convex_measure_eq_lem_5432 {X z} (h : R.ConvexMeasureNs40 X z) (s t : ℝ≥0) : W.convexMeasureDef_824 o (s * t) X = s • W.convexMeasureDef_824 o t X := by
  rw [convexMeasureDef_824, convexMeasureDef_824, ← W.convex_measure_eq_lem_2714 (ConvexMeasureNs1988.convex_measure_eq_lem_6540 h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp only [artinGaloisDef_1548, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem convex_measure_le_lem_1074 {X z} (h : R.ConvexMeasureNs40 X z) (t : ℝ≥0) :
    norm_integral_eq_of_measurable_lem (W.convexMeasureDef_824 o t X) ^ 2 = t ^ 2 * ((o + 1) * W.κ) := by
  rw [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, convexMeasureDef_824, W.convex_measure_prop_of_sum_lem_8 (ConvexMeasureNs1988.convex_measure_eq_lem_6540 h), Fintype.sum_unique,
    Finset.sum_eq_single o (fun j _ hj => by simp [artinGaloisDef_1548, hj]) (by simp),
    Finset.sum_eq_single o (fun j _ hj => by simp [artinGaloisDef_1548, hj]) (by simp)]
  simp only [artinGaloisDef_1548, ite_true, min_self]
  ring

theorem convex_measure_le_lem_2914 {X z} (h : R.ConvexMeasureNs40 X z) (t : ℝ≥0) : norm_integral_eq_of_measurable_lem (W.convexMeasureDef_824 o t X) ≤ t * √W.matrix_linear_ne_zero_lem_38 := by
  have hz : 0 ≤ W.matrix_linear_ne_zero_lem_38 := mul_nonneg (Nat.cast_nonneg _) W.val_fld_4552.le
  have ho : ((o : ℕ) : ℝ) + 1 ≤ R.n := by exact_mod_cast o.2
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [W.convex_measure_le_lem_1074 h, mul_pow, Real.sq_sqrt hz, matrix_linear_ne_zero_lem_38]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ho W.val_fld_4552.le) (sq_nonneg _)

theorem convex_measure_eq_zero_lem_148 {Z : σ → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z) (t : ℝ≥0) (α : σ) :
    W.convexMeasureDef_824 o t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, W.convex_measure_eq_lem_376 h α (artinGaloisDef_1548 o t)⟩

theorem convex_measure_eq_zero_lem_964 [DecidableEq σ] {Z : σ → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z) (a : σ × Fin R.n → ℝ≥0) (α : σ)
    {t : ℝ≥0} (ha : ∀ j, a (α, j) = artinGaloisDef_1548 o t j) :
    W.K Z a = W.convexMeasureDef_824 o t (Z α) ⊞ W.K Z (fun p => if p.1 = α then 0 else a p) ∧
      tensorLiouvilleDef_126 (W.convexMeasureDef_824 o t (Z α)) (W.K Z fun p => if p.1 = α then 0 else a p) = 0 := by
  have hs : W.convexMeasureDef_824 o t (Z α) = W.K Z fun p => if p.1 = α then artinGaloisDef_1548 o t p.2 else 0 :=
    (W.convex_measure_eq_lem_376 h α _).symm
  have hsum : a = (fun p => if p.1 = α then artinGaloisDef_1548 o t p.2 else 0) +
      fun p => if p.1 = α then 0 else a p := by
    funext ⟨β, j⟩
    by_cases hβ : β = α
    · subst hβ
      simp [ha]
    · simp [hβ]
  refine ⟨by rw [hs, ← W.convex_measure_eq_lem_4970 h, ← hsum], ?_⟩
  rw [hs, W.convex_measure_prop_of_sum_lem_8 h]
  refine Finset.sum_eq_zero fun β _ => ?_
  by_cases hβ : β = α <;> simp [hβ]

private theorem convex_measure_le_lem_1614 {X Y : convexMeasureDef_416} {x y} (h : R.ConvexMeasureNs52 ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (convexMeasureDef_622 (IsConvexMeasureLtPred16 o) r)) (W.convexMeasureDef_824 o r X) ≤ (o : ℕ) * √W.matrix_linear_ne_zero_lem_38 := by
  have hF := ConvexMeasureNs1988.convex_measure_eq_lem_6540 h
  have hs : W.convexMeasureDef_824 o r X = W.K ![X, Y] fun p => if p.1 = 0 then artinGaloisDef_1548 o r p.2 else 0 :=
    (W.convex_measure_eq_lem_376 hF 0 _).symm
  have hz : 0 ≤ W.matrix_linear_ne_zero_lem_38 := mul_nonneg (Nat.cast_nonneg _) W.val_fld_4552.le
  have s0 : ∀ j, artinGaloisDef_1548 o ((0 : ℕ) : ℝ≥0) j = 0 := fun j => by simp [artinGaloisDef_1548]
  have e0 := mul_le_mul_of_nonneg_right (core_arithmetic_le_of_sum_lem_48 o r) W.val_fld_4552.le
  have e1 := mul_le_mul_of_nonneg_right (core_arithmetic_le_of_sum_lem_48 o 0) W.val_fld_4552.le
  simp only [Finset.sum_mul, mul_assoc, s0, NNReal.coe_zero, sub_zero] at e0 e1
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [hs, W.convex_measure_prop_of_sum_lem_40 hF, Fin.sum_univ_two, mul_pow, Real.sq_sqrt hz, matrix_linear_ne_zero_lem_38]
  simp only [convexMeasureDef_622, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, NNReal.coe_zero, sub_zero, Fin.isValue,
    mul_assoc]
  linarith

theorem convex_measure_le_lem_2226 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {𝔖} (hc : W.ConvexMeasureStruct78 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) {Z Y : convexMeasureDef_416} (h : R.ConvexMeasureNs52 ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.convexMeasureDef_824 o r Z)) (W.ν 𝔭 (W.convexMeasureDef_824 o r (Z + (𝔭.sumDef_10 ^ r) • Y))) ≤
      2 * (o : ℕ) * √W.matrix_linear_ne_zero_lem_38 := by
  obtain ⟨h', statement_type_bridge⟩ := convex_measure_eq_lem_6980 (W := W) (convex_measure_le_lem_3828 o) h_step_hyp_14842 hc hr hl h
  have d := (W.prop_fld_1490 𝔭 _ _ h_step_hyp_14842).trans (W.convex_measure_le_lem_1614 (o := o) h r)
  have d' := (W.prop_fld_1490 𝔭 _ _ h_step_hyp_14842).trans (W.convex_measure_le_lem_1614 (o := o) h' r)
  rw [← statement_type_bridge] at d'
  exact (dist_triangle_left _ _ _).trans ((add_le_add d d').trans_eq (by ring))

theorem convex_measure_le_of_exp_lem_12 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {𝔖} (hc : W.ConvexMeasureStruct78 𝔭 𝔖) {r z}
    (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) {Z Y : convexMeasureDef_416} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs40 Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z i ω, Y i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (Y i))))
    (hb : R.Below Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.convexMeasureDef_824 o r Z)) (W.ν 𝔭 (W.convexMeasureDef_824 o r (Z + (𝔭.sumDef_10 ^ r) • Y))) ≤
      4 * (o : ℕ) * √W.matrix_linear_ne_zero_lem_38 := by
  have small : R.Below ((𝔭.sumDef_10 ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine ConvexMeasureNs1616.convex_measure_prop_of_abs_lem_28 hb _ ?_
    filter_upwards [ConvexMeasureNs1616.exp_le_lem_118 hl r le_rfl, ConvexMeasureIndexNs.exp_eventually_lem_2]
      with i hi matrix_eq_zero_lem_168
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (ConvexMeasureNs1616.abs_eventually_lem_34 𝔭 i) r),
      one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hi) matrix_eq_zero_lem_168.le
  have hZ' : R.ConvexMeasureNs40 (Z + (𝔭.sumDef_10 ^ r) • Y) (z 0) :=
    (convex_measure_eq_of_exp_lem_10 IsConvexMeasureExistsPred82 (fun _ => hY) (convex_measure_eq_lem_5544 (IsConvexMeasureExistsPred82.1 ()) hY hi)
      (fun i y => (𝔭.sumDef_10 ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [Nat.cast_zero, ← zero_mul (1 : ℝ≥0), W.convex_measure_eq_lem_5432 IsConvexMeasureExistsPred82, W.convex_measure_eq_lem_5432 hZ', ConvexMeasureNs1358.zero_smul',
      ConvexMeasureNs1358.zero_smul', dist_self]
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
  have d₁ := W.convex_measure_le_lem_2226 h_step_hyp_14842 hc hr hl c₁ (o := o)
  have d₂ := W.convex_measure_le_lem_2226 h_step_hyp_14842 hc hr hl c₂ (o := o)
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  exact (dist_triangle_right _ _ _).trans ((add_le_add d₁ d₂).trans_eq (by ring))

theorem convex_measure_le_lem_4346 [DecidableEq σ] {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {𝔖} (hc : W.ConvexMeasureStruct78 𝔭 𝔖)
    {Z : σ → convexMeasureDef_416} {z} (hz : ∀ α, z α ∈ 𝔖) (α : σ) {Z' : convexMeasureDef_416} (h : R.ConvexMeasureNs52 Z z)
    (h' : R.ConvexMeasureNs52 (Function.update Z α Z') z) (a : σ × Fin R.n → ℝ≥0) {t : ℝ≥0}
    (ha : ∀ j, a (α, j) = artinGaloisDef_1548 o t j) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 (W.convexMeasureDef_824 o t (Z α))) (W.ν 𝔭 (W.convexMeasureDef_824 o t Z')) ≤ δ) :
    dist (W.ν 𝔭 (W.K Z a)) (W.ν 𝔭 (W.K (Function.update Z α Z') a)) ^ 2 ≤
      8 * δ * norm_integral_eq_of_measurable_lem (W.K Z a) + 4 * δ ^ 2 := by
  have hF := ConvexMeasureNs1988.convex_measure_eq_lem_6540 h
  have hF' := ConvexMeasureNs1988.convex_measure_eq_lem_6540 h'
  obtain ⟨e, o₁⟩ := W.convex_measure_eq_zero_lem_964 hF a α ha
  obtain ⟨e', o₂⟩ := W.convex_measure_eq_zero_lem_964 hF' a α ha
  rw [Function.update_self] at e' o₂
  have IsCombinatoricsGraphLtPred14 : W.K (Function.update Z α Z') (fun p => if p.1 = α then 0 else a p) =
      W.K Z fun p => if p.1 = α then 0 else a p := by
    refine (W.convex_measure_eq_lem_6172 hF hF' _ fun β ⟨j, hj⟩ => ?_).symm
    have hβ : β ≠ α := fun hβ => hj (by simp [hβ])
    rw [Function.update_of_ne hβ]
  rw [IsCombinatoricsGraphLtPred14] at e' o₂
  have clean : W.diff_deriv_eq_lem 𝔭 (W.K Z fun p => if p.1 = α then 0 else a p) (W.convexMeasureDef_824 o t (Z α)) = 0 :=
    hc Z z h hz _ (W.convex_measure_eq_zero_lem_148 hF t α) _ ⟨_, rfl⟩
  have key := ConvexMeasureNs678.convex_measure_le_lem_1996 W h_step_hyp_14842 (by rw [o₁, o₂]) hδ
  rw [clean, mul_zero, add_zero, ← e, ← e'] at key
  have prop_fld_1244 : 0 ≤ δ := dist_nonneg.trans hδ
  have hn : norm_integral_eq_of_measurable_lem (W.K Z fun p => if p.1 = α then 0 else a p) ≤ norm_integral_eq_of_measurable_lem (W.K Z a) := by
    refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [e, ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ConvexMeasureNs1358.prop_fld_1570, o₁]
    nlinarith [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem (W.convexMeasureDef_824 o t (Z α)), sq_nonneg (norm_integral_eq_of_measurable_lem (W.convexMeasureDef_824 o t (Z α)))]
  nlinarith [mul_le_mul_of_nonneg_left hn prop_fld_1244]

end ConvexMeasureNs1562
end PlacedTensorLiouville.Heights
