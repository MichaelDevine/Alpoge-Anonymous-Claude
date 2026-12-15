module

public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.MatrixLinearNs370PowerCardEq550Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs826

theorem convex_measure_le_lem_3998 {r D : ℝ} (h : ∀ N : ℕ, 0 < N → N * r ≤ D * √N) : r ≤ 0 := by
  by_contra! hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((D / r) ^ 2)
  have val_fld_4070 : (0 : ℝ) < N := (sq_nonneg _).trans_lt hN
  have hs : D / r < √N :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by rwa [Real.sq_sqrt val_fld_4070.le])
  have hD : D < √N * r := (div_lt_iff₀ hr).1 hs
  have e := Real.mul_self_sqrt val_fld_4070.le
  have := h N (by exact_mod_cast val_fld_4070)
  nlinarith [mul_lt_mul_of_pos_left hD (Real.sqrt_pos.2 val_fld_4070)]
section Cone
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

theorem convex_measure_eq_lem_614 {z : ℕ → X} {c : ℝ} (hc : 0 ≤ c) (hn : ∀ i, norm_integral_eq_of_measurable_lem (z i) = c)
    (h : ∀ N, tensorLiouvilleDef_126 (abs_eq_zero_lem_246 z N) (z N) = 0) (N : ℕ) : norm_integral_eq_of_measurable_lem (abs_eq_zero_lem_246 z N) = c * √N := by
  induction N with
  | zero => simp [abs_eq_zero_lem_246, norm_integral_eq_of_measurable_lem]
  | succ n ih =>
    have e : norm_integral_eq_of_measurable_lem (abs_eq_zero_lem_246 z (n + 1)) ^ 2 = (c * √(n + 1 : ℕ)) ^ 2 := by
      rw [abs_eq_zero_lem_246, convex_measure_le_lem_3988, ih, h, hn, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast
      ring
    exact (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (mul_nonneg hc (Real.sqrt_nonneg _)) two_ne_zero).1 e
theorem ConvexMeasureConeNs22.abs_eq_zero_lem_246 {𝒦 : Set X} (h : ConvexMeasureConeNs22 𝒦) {z : ℕ → X} {N : ℕ}
    (hz : ∀ i < N, z i ∈ 𝒦) : abs_eq_zero_lem_246 z N ∈ 𝒦 := by
  induction N with
  | zero => exact h.zero
  | succ n ih => exact h.box _ (ih fun i hi => hz i (by omega)) _ (hz n (by omega))
variable [MulAction convexMeasureDef_312 X] [IsIsometricSMul convexMeasureDef_312 X] [SMulCommClass convexMeasureDef_312 ℝ≥0 X]
theorem convex_measure_eq_lem_6928 {x : X} (g : ℕ → convexMeasureDef_312)
    (h : ∀ N, tensorLiouvilleDef_126 (abs_eq_zero_lem_246 (fun i => g i • x) N) (g N • x) = 0) : ConvexMeasureConeNs14 x := fun p hp => by
  have hn : ∀ i, norm_integral_eq_of_measurable_lem (g i • x) = norm_integral_eq_of_measurable_lem x := fun i => by
    rw [norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, ← dist_smul (g i) x 0, convex_measure_eq_zero_lem_972]
  have e : ∀ i, tensorLiouvilleDef_126 p (g i • x) = tensorLiouvilleDef_126 x p := fun i => by rw [convex_measure_eq_lem_500, ← convex_measure_eq_lem_3466 (g i) x p, hp]
  refine convex_measure_le_lem_3998 (D := norm_integral_eq_of_measurable_lem x * norm_integral_eq_of_measurable_lem p) fun N _ => ?_
  have h₁ := sum_le_lem_286 p (fun i => g i • x) N
  have h₂ := abs_le_lem_606 p (abs_eq_zero_lem_246 (fun i => g i • x) N)
  rw [convex_measure_eq_lem_614 (convex_measure_eq_zero_lem_728 x) hn h N] at h₂
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  nlinarith [le_abs_self (tensorLiouvilleDef_126 p (abs_eq_zero_lem_246 (fun i => g i • x) N))]
theorem convex_measure_le_lem_514 {I σ J} (h : ConvexMeasureConeNs28 ∅ I σ J) {x : X} (hN : ConvexMeasureConeNs14 x)
    (hx : ConvexMeasureConeNs26 I x) {N : ℕ} (pos : 0 < N) :
    norm_integral_eq_of_measurable_lem (abs_eq_zero_lem_246 (fun i => σ i • x) N) ≤ norm_integral_eq_of_measurable_lem x * √N := by
  have hm := convex_measure_le_lem_3804 h (u := x) (by simpa using hx) pos
  rw [convex_measure_eq_lem_1872 hx, (convex_measure_iff_lem_368 x).1 hN, ← norm_integral_eq_of_measurable_lem, convexMeasureDef_132, convex_measure_eq_lem_6884] at hm
  have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast pos
  push_cast at hm
  rw [mul_pow, inv_pow, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) val_fld_4070] at hm
  rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 x), ← Real.sqrt_mul (sq_nonneg _)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
end Cone

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {ι : Type} [Fintype ι]

theorem convex_measure_eq_zero_lem_982 {x : W.M.F} (h : ConvexMeasureConeNs14 x) : x.integrable_integral_eq_of_tendsto_lem = 0 := by
  have e : ∀ c : ℝ, tensorLiouvilleDef_126 x ((0 : W.M.F).convex_measure_eq_lem_126 c) = c * x.integrable_integral_eq_of_tendsto_lem := fun c => by
    rw [FilteredRingGrading.convex_measure_eq_lem_5708]; simp
  have inv : ∀ c : ℝ, ConvexMeasureConeNs18 ((0 : W.M.F).convex_measure_eq_lem_126 c) := fun c g => by
    rw [W.convex_measure_eq_lem_14, W.convex_measure_eq_lem_1200, W.convex_measure_eq_zero_lem_490]
  have h₁ := h _ (inv 1)
  have h₂ := h _ (inv (-1))
  rw [e] at h₁ h₂
  linarith
theorem sum_le_lem_1150 (z : ℕ → W.M.F) (S : W.M.Sub ι) (N : ℕ) :
    ∑ i ∈ Finset.range N, integralDef_28 (z i) S ≤ integralDef_28 (abs_eq_zero_lem_246 z N) S := by
  have h_step_hyp_55384 : integralDef_28 (0 : W.M.F) S = 0 := by
    cases isEmpty_or_nonempty ι
    · simp [integralDef_28, card_ne_zero_lem_56]
    · rw [integrable_card_eq_lem, convex_measure_iff_lem_82.1 ((convex_measure_eq_lem_6954 ι 0).trans (convex_measure_iff_lem_82.2 rfl)), convex_measure_eq_zero_lem_128,
        mul_zero]
  induction N with
  | zero => rw [Finset.sum_range_zero]; exact h_step_hyp_55384.symm.le
  | succ n ih =>
    rw [Finset.sum_range_succ, abs_eq_zero_lem_246]
    linarith [convex_measure_exists_lem_382 (abs_eq_zero_lem_246 z n) (z n) S]
theorem convex_measure_eq_lem_7462 (g : convexMeasureDef_312) (x : W.M.F) (S : W.M.Sub ι) :
    integralDef_28 (g • x) ((W.act.hom g).app ι S) = integralDef_28 x S := by
  have e : convexMeasureDef_420 (g • x) ((W.act.hom g).app ι S) = convexMeasureDef_420 x S := funext fun a => by
    rw [convexMeasureDef_420, convexMeasureDef_420, convex_measure_mem_lem_412, ← CoreArithmeticNs170.Hom.matrix_linear_eq_lem_890, ← CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1646, W.prop_fld_1460, W.prop_fld_1460]
  simp only [integralDef_28, e]
theorem disjoint_exists_lem_46 {I : Finset CombinatoricsGraphNs16} {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.ConvexMeasureNs1992 I) : ConvexMeasureConeNs26 I (W.F x) :=
  convex_measure_exists_lem_350 h
theorem disjoint_exists_lem_18 {I : Finset CombinatoricsGraphNs16} {S : W.M.Sub ι} (hS : CoreArithmeticNs170.ConvexMeasureNs104 (IsDisjointAbsExistsPred W I) ι S) :
    ∃ I', Disjoint I I' ∧ ∀ (g : convexMeasureDef_312) J, Renaming g.1 J → Disjoint I' J →
      (W.act.hom g).app ι S = S := by
  have key : ∃ I', Disjoint I I' ∧ CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F I') ι S := by
    induction hS with
    | gen hU => obtain ⟨I', hd, hU⟩ := hU; exact ⟨I', hd, .gen hU⟩
    | bot => exact ⟨∅, Finset.disjoint_empty_right _, .bot _⟩
    | inf _ _ a b | sup _ _ a b =>
      obtain ⟨I₁, d₁, a⟩ := a
      obtain ⟨I₂, d₂, b⟩ := b
      refine ⟨I₁ ∪ I₂, Finset.disjoint_union_right.2 ⟨d₁, d₂⟩, ?_⟩
      constructor
      exacts [a.mono fun _ hU => .gen (disjoint_mem_lem_4 (by simp) hU),
        b.mono fun _ hU => .gen (disjoint_mem_lem_4 (by simp) hU)]
    | map t _ a => obtain ⟨I', d, a⟩ := a; exact ⟨I', d, a.map t⟩
    | comap t _ a => obtain ⟨I', d, a⟩ := a; exact ⟨I', d, a.comap t⟩
  obtain ⟨I', hd, hw⟩ := key
  exact ⟨I', hd, fun g J hg matrix_eq_zero_lem_168 => CoreArithmeticNs170.Hom.matrix_linear_eq_lem_8108 (W.act.hom g) (ψ := CoreArithmeticNs170.Hom.polynomial_rings_eq_lem_6 _)
    (fun U hU => convex_measure_eq_of_disjoint_lem_42 hg matrix_eq_zero_lem_168.symm hU) hw⟩
theorem convex_measure_le_lem_2592 {I : Finset CombinatoricsGraphNs16} {x : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs26 I x) {S : W.M.Sub ι}
    (hS : CoreArithmeticNs170.ConvexMeasureNs104 (IsDisjointAbsExistsPred W I) ι S) : integralDef_28 x S ≤ 0 := by
  obtain ⟨I', hd, fix⟩ := disjoint_exists_lem_18 hS
  obtain ⟨σ, J, hc, matrix_eq_zero_lem_168⟩ := disjoint_exists_lem_14 (Finset.disjoint_empty_left I) I'
  obtain ⟨C, hC, hfv⟩ := card_le_lem_926 S
  have e : ∀ i, integralDef_28 (σ i • x) S = integralDef_28 x S := fun i => by
    rw [← convex_measure_eq_lem_7462 (σ i) x S, fix (σ i) _ (hc.convex_measure_eq_lem_6174 i).renaming.1
      (Finset.disjoint_union_right.2 ⟨hd.symm, (matrix_eq_zero_lem_168 i).symm⟩)]
  refine convex_measure_le_lem_3998 (D := C * norm_integral_eq_of_measurable_lem x) fun N val_fld_4070 => ?_
  have h₁ := sum_le_lem_1150 (fun i => σ i • x) S N
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  linarith [hfv (abs_eq_zero_lem_246 (fun i => σ i • x) N),
    mul_le_mul_of_nonneg_left (convex_measure_le_lem_514 hc hN hx val_fld_4070) hC]
theorem convex_measure_eq_zero_lem_938 {I : Finset CombinatoricsGraphNs16} {x : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs26 I x)
    (ind : ∀ U ∈ IsDisjointAbsExistsPred W I, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator U) x = 0) {S : W.M.Sub ι}
    (hS : CoreArithmeticNs170.ConvexMeasureNs104 (IsDisjointAbsExistsPred W I) ι S) : integralDef_28 x S = 0 :=
  convex_measure_eq_zero_lem_848 (convex_measure_eq_zero_lem_982 hN) (fun _ _ _ hS' => convex_measure_le_lem_2592 hN hx hS')
    (fun U hU => (convex_measure_eq_zero_lem_620 x U).trans (ind U hU)) hS
theorem matrix_linear_eq_zero_lem_1260 {I : Finset CombinatoricsGraphNs16} {x y : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs26 I x)
    (ind : ∀ U ∈ IsDisjointAbsExistsPred W I, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator U) x = 0) (hy : ConvexMeasureNs352 W I y) : tensorLiouvilleDef_126 x y = 0 :=
  convex_measure_eq_zero_lem_718 (convex_measure_eq_zero_lem_982 hN) (fun _ hS => convex_measure_eq_zero_lem_938 hN hx ind hS) hy
theorem convex_measure_eq_lem_2698 {U : W.M.Sub Unit} {x : W.M.F}
    (h : ∀ a, matrixLinearDef_900 (U ⊓ x.step a) = matrixLinearDef_900 U * matrixLinearDef_900 (x.step a)) :
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator U) x = matrixLinearDef_900 U * x.integrable_integral_eq_of_tendsto_lem := by
  have e : ∀ a, convexMeasureDef_420 x U a = matrixLinearDef_900 U * convexMeasureDef_420 x (⊤ : W.M.Sub Unit) a := fun a => by
    simp only [convexMeasureDef_420, CoreArithmeticNs170.Sub.matrix_mem_lem_262, top_inf_eq, h, ConvexMeasureNs826.card_eq_lem_38, Fintype.card_unit, Nat.cast_one,
      one_mul, W.mass]
    split_ifs <;> ring
  have e' : integralDef_28 x U = matrixLinearDef_900 U * integralDef_28 x (⊤ : W.M.Sub Unit) := by simp only [integralDef_28, e, integral_const_mul]
  rw [← convex_measure_eq_zero_lem_620, e', card_eq_lem_326]
  simp
end PlacedTensorLiouville.MatrixLinearNs370
