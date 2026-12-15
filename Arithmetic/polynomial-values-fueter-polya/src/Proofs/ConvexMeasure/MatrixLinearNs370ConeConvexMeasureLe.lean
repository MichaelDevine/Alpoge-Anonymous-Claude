module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart24
public import Proofs.ConvexMeasure.MatrixLinearNs370PowerCardEq550

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs826

theorem convex_measure_le_lem_3998 {r D : ℝ} (h : ∀ N : ℕ, 0 < N → N * r ≤ D * √N) : r ≤ 0 := by
  by_contra! hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((D / r) ^ 2)
  have pos : (0 : ℝ) < N := (sq_nonneg _).trans_lt hN
  have h₁ : D < √N * r := (div_lt_iff₀ hr).1 (Real.lt_sqrt_of_sq_lt hN)
  have h₂ := h N (Nat.cast_pos.1 pos)
  have h₃ := mul_lt_mul_of_pos_right h₁ (Real.sqrt_pos.2 pos)
  rw [mul_right_comm, Real.mul_self_sqrt pos.le] at h₃
  linarith

section Cone
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

theorem convex_measure_eq_lem_614 {z : ℕ → X} {c : ℝ} (hc : 0 ≤ c) (hn : ∀ i, norm_integral_eq_of_measurable_lem (z i) = c)
    (h : ∀ N, tensorLiouvilleDef_126 (abs_eq_zero_lem_246 z N) (z N) = 0) (N : ℕ) : norm_integral_eq_of_measurable_lem (abs_eq_zero_lem_246 z N) = c * √N := by
  have sq : norm_integral_eq_of_measurable_lem (abs_eq_zero_lem_246 z N) ^ 2 = c ^ 2 * N := by
    induction N with
    | zero => simp [abs_eq_zero_lem_246]
    | succ N ih => rw [abs_eq_zero_lem_246, convex_measure_le_lem_3988, ih, hn, h]; push_cast; ring
  rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 _), sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem ConvexMeasureConeNs22.abs_eq_zero_lem_246 {𝒦 : Set X} (h : ConvexMeasureConeNs22 𝒦) {z : ℕ → X} {N : ℕ} (hz : ∀ i < N, z i ∈ 𝒦) : abs_eq_zero_lem_246 z N ∈ 𝒦 := by
  induction N with
  | zero => exact h.zero
  | succ N ih => exact h.box _ (ih fun i hi => hz i (by omega)) _ (hz N (by omega))

variable [MulAction convexMeasureDef_312 X] [IsIsometricSMul convexMeasureDef_312 X] [SMulCommClass convexMeasureDef_312 ℝ≥0 X]
theorem convex_measure_eq_lem_6928 {x : X} (g : ℕ → convexMeasureDef_312) (h : ∀ N, tensorLiouvilleDef_126 (abs_eq_zero_lem_246 (fun i => g i • x) N) (g N • x) = 0) : ConvexMeasureConeNs14 x := by
  intro p hp
  refine convex_measure_le_lem_3998 (D := norm_integral_eq_of_measurable_lem p * norm_integral_eq_of_measurable_lem x) fun N _ => ?_
  have hn : ∀ i, norm_integral_eq_of_measurable_lem (g i • x) = norm_integral_eq_of_measurable_lem x := fun i => by rw [norm_integral_eq_of_measurable_lem, ← convex_measure_eq_zero_lem_972 (g i), _root_.dist_smul, norm_integral_eq_of_measurable_lem]
  have h₁ := sum_le_lem_286 p (fun i => g i • x) N
  have h₂ : ∀ i, tensorLiouvilleDef_126 p (g i • x) = tensorLiouvilleDef_126 x p := fun i => by rw [← hp (g i), convex_measure_eq_lem_3466, hp, convex_measure_eq_lem_500]
  simp only [h₂, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  rw [mul_assoc, ← convex_measure_eq_lem_614 (convex_measure_eq_zero_lem_728 x) hn h]
  exact h₁.trans ((le_abs_self _).trans (abs_le_lem_606 _ _))

theorem convex_measure_le_lem_514 {I σ J} (h : ConvexMeasureConeNs28 ∅ I σ J) {x : X} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs26 I x) {N : ℕ}
    (pos : 0 < N) : norm_integral_eq_of_measurable_lem (abs_eq_zero_lem_246 (fun i => σ i • x) N) ≤ norm_integral_eq_of_measurable_lem x * √N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 pos
  have h₁ := convex_measure_le_lem_3804 h (u := x) (by simpa using hx) pos
  rw [convex_measure_eq_lem_1872 hx, (convex_measure_iff_lem_368 x).1 hN, ← norm_integral_eq_of_measurable_lem, convexMeasureDef_132, convex_measure_eq_lem_6884, NNReal.coe_inv, NNReal.coe_natCast, mul_pow, inv_pow,
    inv_mul_le_iff₀ (by positivity)] at h₁
  refine (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) (mul_nonneg (convex_measure_eq_zero_lem_728 _) (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hN'.le]
  refine h₁.trans_eq ?_
  field_simp
end Cone

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {ι : Type} [Fintype ι]

theorem convex_measure_eq_zero_lem_982 {x : W.M.F} (h : ConvexMeasureConeNs14 x) : x.integrable_integral_eq_of_tendsto_lem = 0 := by
  have inv : ∀ c, ConvexMeasureConeNs18 (FilteredRingGrading.const c : W.M.F) := fun c g =>
    FilteredRingGrading.convex_measure_eq_lem_3900 _ (W.prop_fld_1460 g Unit) ((W.act.hom g).app Unit).map_top' c
  have h₁ := h _ (inv 1)
  have h₂ := h _ (inv (-1))
  rw [convex_measure_eq_lem_500, FilteredRingGrading.convex_measure_eq_lem_1096] at h₁ h₂
  linarith

theorem sum_le_lem_1150 (z : ℕ → W.M.F) (S : W.M.Sub ι) (N : ℕ) :
    ∑ i ∈ Finset.range N, integralDef_28 (z i) S ≤ integralDef_28 (abs_eq_zero_lem_246 z N) S := by
  induction N with
  | zero =>
    have e : convexMeasureDef_420 (0 : W.M.F) S = 0 := funext fun a => by
      rw [convexMeasureDef_420, FilteredRingGrading.convex_measure_ne_zero_lem_168]; split_ifs <;> simp [convex_measure_eq_zero_lem_754]
    simp [abs_eq_zero_lem_246, integralDef_28, e]
  | succ N ih => rw [Finset.sum_range_succ, abs_eq_zero_lem_246]; linarith [convex_measure_exists_lem_382 (abs_eq_zero_lem_246 z N) (z N) S]

theorem convex_measure_eq_lem_7462 (g : convexMeasureDef_312) (x : W.M.F) (S : W.M.Sub ι) : integralDef_28 (g • x) ((W.act.hom g).app ι S) = integralDef_28 x S := by
  simp only [integralDef_28, convexMeasureDef_420, W.convex_measure_eq_lem_14, W.convex_measure_eq_lem_2926, ← CoreArithmeticNs170.Hom.matrix_linear_eq_lem_890, ← CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1646, W.prop_fld_1460]

theorem disjoint_exists_lem_46 {I : Finset CombinatoricsGraphNs16} {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.ConvexMeasureNs1992 I) : ConvexMeasureConeNs26 I (W.F x) := fun g _ hg hd => by
  rw [W.convex_measure_eq_lem_14, W.convex_measure_eq_zero_lem_816 g ⟨I, h⟩, h.convex_measure_eq_of_disjoint_lem_18 hg hd.symm]

theorem disjoint_exists_lem_18 {I : Finset CombinatoricsGraphNs16} {S : W.M.Sub ι} (hS : CoreArithmeticNs170.ConvexMeasureNs104 (IsDisjointAbsExistsPred W I) ι S) :
    ∃ I', Disjoint I I' ∧ ∀ (g : convexMeasureDef_312) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι S = S := by
  have two : ∀ {ι : Type} [Fintype ι] {A B : W.M.Sub ι},
      (∃ I', Disjoint I I' ∧ ∀ (g : convexMeasureDef_312) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι A = A) →
      (∃ I', Disjoint I I' ∧ ∀ (g : convexMeasureDef_312) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι B = B) →
      ∃ I', Disjoint I I' ∧ ∀ (g : convexMeasureDef_312) J, Renaming g.1 J → Disjoint I' J →
        (W.act.hom g).app ι A = A ∧ (W.act.hom g).app ι B = B := fun ⟨I₁, d₁, h₁⟩ ⟨I₂, d₂, h₂⟩ =>
    ⟨I₁ ∪ I₂, Finset.disjoint_union_right.2 ⟨d₁, d₂⟩, fun g J hg hd =>
      ⟨h₁ g J hg (Finset.disjoint_union_left.1 hd).1, h₂ g J hg (Finset.disjoint_union_left.1 hd).2⟩⟩
  induction hS with
  | gen h =>
    obtain ⟨I', hd, x, a, -, hx, rfl⟩ := h
    exact ⟨I', hd, fun g J hg matrix_eq_zero_lem_168 => congrArg (FilteredRingGrading.step · a) (disjoint_exists_lem_46 hx g J hg matrix_eq_zero_lem_168)⟩
  | bot => exact ⟨∅, by simp, fun g _ _ _ => CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9968 _⟩
  | inf _ _ ha hb =>
    exact (two ha hb).imp fun _ h => ⟨h.1, fun g J hg hd => by
      rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1646, (h.2 g J hg hd).1, (h.2 g J hg hd).2]⟩
  | sup _ _ ha hb =>
    exact (two ha hb).imp fun _ h => ⟨h.1, fun g J hg hd => by
      rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1716, (h.2 g J hg hd).1, (h.2 g J hg hd).2]⟩
  | map t _ ha => exact ha.imp fun _ h => ⟨h.1, fun g J hg hd => by rw [CoreArithmeticNs170.Hom.core_arithmetic_eq_lem_4674, h.2 g J hg hd]⟩
  | comap t _ ha => exact ha.imp fun _ h => ⟨h.1, fun g J hg hd => by rw [CoreArithmeticNs170.Hom.matrix_fld_26, h.2 g J hg hd]⟩

theorem convex_measure_le_lem_2592 {I : Finset CombinatoricsGraphNs16} {x : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs26 I x) {S : W.M.Sub ι}
    (hS : CoreArithmeticNs170.ConvexMeasureNs104 (IsDisjointAbsExistsPred W I) ι S) : integralDef_28 x S ≤ 0 := by
  obtain ⟨I', hd, fix⟩ := disjoint_exists_lem_18 hS
  obtain ⟨σ, J, hσ, matrix_eq_zero_lem_168⟩ := disjoint_exists_lem_14 (Finset.disjoint_empty_left I) I'
  obtain ⟨C, hC, le⟩ := card_le_lem_926 S
  refine convex_measure_le_lem_3998 (D := C * norm_integral_eq_of_measurable_lem x) fun N pos => ?_
  have e : ∀ i, integralDef_28 (σ i • x) S = integralDef_28 x S := fun i => by
    rw [← convex_measure_eq_lem_7462 (σ i) x S,
      fix (σ i) _ (hσ.convex_measure_eq_lem_6174 i).renaming.1 (Finset.disjoint_union_right.2 ⟨hd.symm, (matrix_eq_zero_lem_168 i).symm⟩)]
  have h₁ := sum_le_lem_1150 (fun i => σ i • x) S N
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  rw [mul_assoc]
  exact h₁.trans ((le _).trans (mul_le_mul_of_nonneg_left (convex_measure_le_lem_514 hσ hN hx pos) hC))

theorem convex_measure_eq_zero_lem_938 {I : Finset CombinatoricsGraphNs16} {x : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs26 I x)
    (ind : ∀ U ∈ IsDisjointAbsExistsPred W I, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator U) x = 0) {S : W.M.Sub ι} (hS : CoreArithmeticNs170.ConvexMeasureNs104 (IsDisjointAbsExistsPred W I) ι S) :
    integralDef_28 x S = 0 :=
  convex_measure_eq_zero_lem_848 (convex_measure_eq_zero_lem_982 hN) (fun _ _ _ h => convex_measure_le_lem_2592 hN hx h) (fun U hU => by rw [convex_measure_eq_zero_lem_620, ind U hU]) hS

theorem matrix_linear_eq_zero_lem_1260 {I : Finset CombinatoricsGraphNs16} {x y : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs26 I x)
    (ind : ∀ U ∈ IsDisjointAbsExistsPred W I, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator U) x = 0) (hy : ConvexMeasureNs352 W I y) : tensorLiouvilleDef_126 x y = 0 :=
  convex_measure_eq_zero_lem_718 (convex_measure_eq_zero_lem_982 hN) (fun _ hS => convex_measure_eq_zero_lem_938 hN hx ind hS) hy

theorem convex_measure_eq_lem_2698 {U : W.M.Sub Unit} {x : W.M.F} (h : ∀ a, matrixLinearDef_900 (U ⊓ x.step a) = matrixLinearDef_900 U * matrixLinearDef_900 (x.step a)) :
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator U) x = matrixLinearDef_900 U * x.integrable_integral_eq_of_tendsto_lem := by
  have top : matrixLinearDef_900 (⊤ : W.M.Sub Unit) = 1 := W.mass
  rw [← one_mul x.integrable_integral_eq_of_tendsto_lem, ← FilteredRingGrading.convex_measure_eq_lem_1096, ← FilteredRingGrading.abs_eq_zero_lem_96, FilteredRingGrading.integral_le_lem_134, FilteredRingGrading.integral_le_lem_134,
    ← integral_const_mul]
  simp only [convex_measure_eq_lem_1920, h, top, top_inf_eq, mul_sub, mul_ite, mul_one, mul_zero]

end PlacedTensorLiouville.MatrixLinearNs370
