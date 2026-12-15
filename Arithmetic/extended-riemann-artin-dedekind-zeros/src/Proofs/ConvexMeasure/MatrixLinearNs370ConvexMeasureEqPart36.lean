module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureMeasurablePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure150Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart39
import Proofs.ConvexMeasure.ConvexMeasureDescentNsDescentConvexMeasureEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs1926 ConvexMeasureDescentNs

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}

private theorem convex_measure_eq_lem_706 (g : MatrixLinearNs2728 p) (x y : M.F) : tensorLiouvilleDef_126 (a.convexMeasureDef_370 g x) y = tensorLiouvilleDef_126 x (a.convexMeasureDef_370 g⁻¹ y) := by
  conv_rhs => rw [← matrix_linear_eq_lem_2596 g, ← ConvexMeasureNs1594.convex_measure_eq_lem_3448, mul_inv_cancel, ConvexMeasureNs1594.convex_measure_eq_lem_2502]

private theorem card_zmod_exists_lem_4 (s t : OnePoint (ZMod p)) : ∃ u, s ≠ u ∧ t ≠ u := by
  obtain ⟨v, w, core_arithmetic_eq_lem_15176, hw, hvw⟩ := convex_measure_exists_of_zmod_lem_2 s
  exact (em (t = v)).elim (fun h => ⟨w, hw, by rwa [h]⟩) fun h => ⟨v, core_arithmetic_eq_lem_15176, h⟩

private theorem convex_measure_eq_lem_808 (x : M.F) : (1 / 2 : ℝ≥0) • ((2 : ℝ≥0) • x) = x := by
  rw [← mul_smul, show (1 / 2 : ℝ≥0) * 2 = 1 by norm_num, one_smul]

namespace ConvexMeasureNs1978
open ConvexMeasureNs34
variable [IsAlgClosed K] (hM : M.mass_2 = 1) {X : ConvexMeasureNs34 a} (B : ConvexMeasureNs1978 X)
include hM
private theorem convex_measure_eq_lem_3586 (l : ℝ≥0) (s) : X.star l (linear_recurrence_le_lem p s) =
    (2 : ℝ≥0) • (B.convex_measure_ne_zero_lem_166 ((ConvexMeasureNs884.const l).primePrimeDef_36.add (ConvexMeasureNs884.const l).primeDef_106)).convex_measure_eq_lem_6218 s := by
  rw [ConvexMeasureNs34.convex_measure_eq_lem_116 hM, ((B.convex_measure_mem_lem_398 l).star hM 1 _).symm, convex_measure_eq_lem_988 hM B, convex_measure_eq_lem_6080]

theorem convex_measure_ne_zero_lem_28 {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
    [Algebra (ZMod p) K] {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}
    {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N} (hN : N.mass_2 = 1) {X : ConvexMeasureNs34 a} {X' : ConvexMeasureNs34 b} (B : ConvexMeasureNs1978 X)
    (B' : ConvexMeasureNs1978 X') (𝒦 : Set (M.F × N.F)) (hc : IsClosed 𝒦)
    (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦) (hl : ∀ s, (X.convex_measure_eq_lem_6218 s, X'.convex_measure_eq_lem_6218 s) ∈ 𝒦)
    (hf : ∀ l s, (X.star l (linear_recurrence_le_lem p s), X'.star l (linear_recurrence_le_lem p s)) ∈ 𝒦) (γ s) :
    ((B.convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_6218 s, (B'.convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_6218 s) ∈ 𝒦 := by
  have := B.fin; have := B'.fin
  have hm : (B.m + B'.m) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by simp [Measure.add_apply, B.supp, B'.supp]
  obtain ⟨u, artin_galois_eq_lem_9628, -⟩ := card_zmod_exists_lem_4 s s
  rw [← B.convex_measure_eq_lem_6798 γ s u, ← B'.convex_measure_eq_lem_6798 γ s u]
  refine convex_measure_prop_lem_746 (B.m + B'.m) hm (fun γ γ' => ∀ s t, s ≠ t →
    (B.zmodZmodDef_78 γ γ' s t, B'.zmodZmodDef_78 γ γ' s t) ∈ 𝒦) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ γ (.const 0) s u artin_galois_eq_lem_9628
  · intro γ γ' δ δ' e h s t hst
    rw [← B.convex_measure_eq_lem_7646 hst e, ← B'.convex_measure_eq_lem_7646 hst e]; exact h s t hst
  · intro γ γ' δ δ' h₁ h₂ s t hst
    rw [B.convex_measure_eq_lem_2156 hst, B'.convex_measure_eq_lem_2156 hst]; exact hb (_, _) (h₁ s t hst) (_, _) (h₂ s t hst)
  · intro c γ γ' h s t hst; rw [B.convex_measure_ne_lem_10, B'.convex_measure_ne_lem_10]; exact hs c (_, _) (h s t hst)
  · intro γ γ' h s t hst; rw [B.convex_measure_eq_lem_2174, B'.convex_measure_eq_lem_2174]; exact h t s hst.symm
  · intro γ γ' h s t hst
    obtain ⟨u, artin_galois_eq_lem_9628, htu⟩ := card_zmod_exists_lem_4 s t
    have := hs (1 / 2) _ (hb (_, _) (h s t hst) (_, _) (h s u artin_galois_eq_lem_9628))
    rw [B.convex_measure_eq_lem_6798, B'.convex_measure_eq_lem_6798]
    rwa [B.convex_measure_eq_lem_4844 hst artin_galois_eq_lem_9628 htu, B'.convex_measure_eq_lem_4844 hst artin_galois_eq_lem_9628 htu, convex_measure_eq_lem_808, convex_measure_eq_lem_808] at this
  · intro γ γ' h s t hst
    rw [← hc.closure_eq, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨δ, δ', hδ, sum_ne_zero_of_abs_lem⟩ := h (ε ^ 2) (by positivity)
    refine ⟨_, hδ s t hst, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨B.convex_measure_lt_of_integral_lem hst hm (Measure.le_add_right le_rfl) hε sum_ne_zero_of_abs_lem,
      B'.convex_measure_lt_of_integral_lem hst hm (Measure.le_add_left le_rfl) hε sum_ne_zero_of_abs_lem⟩
  · intro s t _; rw [B.convex_measure_eq_lem_6798, B'.convex_measure_eq_lem_6798, B.one.convex_measure_eq_lem_6218, B'.one.convex_measure_eq_lem_6218]; exact hl s
  · intro l _ s t _
    have := hs (1 / 2) _ (hf l s)
    rw [B.convex_measure_eq_lem_6798, B'.convex_measure_eq_lem_6798]
    rwa [convex_measure_eq_lem_3586 hM B, convex_measure_eq_lem_3586 hN B', convex_measure_eq_lem_808, convex_measure_eq_lem_808] at this

theorem cone_2 (𝒦 : Set M.F) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (hl : ∀ s, X.convex_measure_eq_lem_6218 s ∈ 𝒦)
    (hf : ∀ l s, X.star l (linear_recurrence_le_lem p s) ∈ 𝒦) (γ s) : (B.convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_6218 s ∈ 𝒦 :=
  convex_measure_ne_zero_lem_28 hM hM B B {x | x.1 ∈ 𝒦} (hc.preimage continuous_fst) (fun c x hx => hs c x.1 hx)
    (fun _ hx _ hy => hb _ hx _ hy) hl hf γ s

private theorem abs_ne_zero_lem_290 {u : M.F} (h : ∀ s, 0 ≤ tensorLiouvilleDef_126 (X.convex_measure_eq_lem_6218 s) u) (γ s) :
    0 ≤ tensorLiouvilleDef_126 ((B.convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_6218 s) u := by
  refine cone_2 hM B {z | 0 ≤ tensorLiouvilleDef_126 z u} (abs_le_lem_972 u).1 (abs_le_lem_1024 u) (abs_eq_zero_lem_380 u) h
    (fun l t => ?_) γ s
  refine le_trans (Finset.sum_nonneg fun v _ => ?_) (sum_le_lem_424 (u := u) ..)
  simp only [convex_measure_eq_lem_1146]; exact mul_nonneg l.2 (h _)

theorem convex_measure_eq_zero_lem_1116 (n : ℕ) (S : M.Sub Unit)
    (h : ∀ d φ, MatrixLinearNs2146 p φ → (∀ i < n, φ (e p i) = 0) → φ d ≠ 0 →
      FilteredRingGrading.ConvexMeasureShiftNs2 (X.F d) (X.H φ) S) (γ d φ)
    (hφ : MatrixLinearNs2146 p φ) (hn : ∀ i < n, φ (e p i) = 0) (hd : φ d ≠ 0) :
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) ((B.convex_measure_ne_zero_lem_166 γ).F d) = 0 ∧ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) ((B.convex_measure_ne_zero_lem_166 γ).H φ) = 0 := by
  obtain ⟨g, hg₁, hg₂⟩ := convex_measure_eq_lem_6276 hφ hd
  obtain ⟨N, hN⟩ := matrix_linear_eventually_of_zmod_lem g (n := n) (hg₂ ▸ hn)
  have matrix_linear_mem_lem_2650 : ∀ l > N, ∀ s, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (a.convexMeasureDef_370 (g * primeDef_232 p 1 l) (X.convex_measure_eq_lem_6218 s)) = 0 :=
    fun l hl => convex_measure_eq_zero_lem_98 X _ fun s t hst =>
      h _ _ ((matrix_linear_eq_of_zmod_lem_28 t).IsAbsZmodEqPred2 _) (hN l hl t) (by
        change absZmodDef_42 t ((g * primeDef_232 p 1 l).1.symm ((g * primeDef_232 p 1 l).1 (absZmodDef_34 s))) ≠ 0
        rw [LinearEquiv.symm_apply_apply]; exact mt matrix_linear_iff_of_zmod_lem_2.1 (Ne.symm hst))
  obtain ⟨hF, hH⟩ := convex_measure_mem_of_closed_lem (B.convex_measure_ne_zero_lem_166 γ) (abs_le_lem_972 (a.convexMeasureDef_370 g⁻¹ (FilteredRingGrading.propIndicator S))).1 (abs_le_lem_1024 _)
    (abs_eq_zero_lem_380 _) N fun l hl s => by
      change 0 ≤ tensorLiouvilleDef_126 _ _
      rw [convex_measure_eq_lem_706, ← ConvexMeasureNs1594.convex_measure_eq_lem_3448, ← mul_inv_rev]
      refine abs_ne_zero_lem_290 hM B (fun s => ?_) γ s
      rw [← convex_measure_eq_lem_706, convex_measure_eq_lem_500]; exact (matrix_linear_mem_lem_2650 l hl s).ge
  have IsArtinGaloisLtPred82 : a.convexMeasureDef_370 g ((B.convex_measure_ne_zero_lem_166 γ).f 0) = (B.convex_measure_ne_zero_lem_166 γ).F d := by
    rw [← (B.convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_2454 _ d (inv_ne_zero hd), ← hg₁]; exact (B.convex_measure_ne_zero_lem_166 γ).prop_fld_178 g _ (matrix_linear_ne_zero_lem 0)
  have coreArithmeticDef_776 : a.convexMeasureDef_370 g ((B.convex_measure_ne_zero_lem_166 γ).h 0) = (B.convex_measure_ne_zero_lem_166 γ).H φ := by
    rw [← hg₂]; exact (B.convex_measure_ne_zero_lem_166 γ).prop_fld_2368 g _ (convex_measure_eq_lem_5268 0)
  have := ((B.convex_measure_ne_zero_lem_166 γ).matrix_linear_eq_zero_lem_88 hφ hd).convex_measure_iff_lem_230 (FilteredRingGrading.propIndicator S)
  rw [← IsArtinGaloisLtPred82, ← coreArithmeticDef_776] at this ⊢
  simp only [convex_measure_eq_lem_500 (FilteredRingGrading.propIndicator S), convex_measure_eq_lem_706] at this ⊢
  constructor <;> linarith [hF.out, hH.out]

theorem polynomial_rings_prop_lem_2038 (S : M.Sub Unit)
    (h : ∀ d φ, MatrixLinearNs2146 p φ → φ d ≠ 0 → FilteredRingGrading.ConvexMeasureShiftNs2 (X.F d) (X.H φ) S) (γ d φ)
    (hφ : MatrixLinearNs2146 p φ) (hd : φ d ≠ 0) :
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) ((B.convex_measure_ne_zero_lem_166 γ).F d) = 0 ∧ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) ((B.convex_measure_ne_zero_lem_166 γ).H φ) = 0 :=
  convex_measure_eq_zero_lem_1116 hM B 0 S (fun d φ hφ _ hd => h d φ hφ hd) γ d φ hφ (by simp) hd

end ConvexMeasureNs1978
theorem ConvexMeasureNs1978.core_arithmetic_prop_lem_28 [IsAlgClosed K] (hM : M.mass_2 = 1) (i : ConvexMeasureNs142 a b) (X : ConvexMeasureNs34 a)
    (B : ConvexMeasureNs1978 (X.convexMeasureDef_358 i)) : Nonempty (ConvexMeasureNs1978 X) := by
  have hN : N.mass_2 = 1 := (ConvexMeasureNs826.ConvexMeasureNs748.mass_2 (φ := i.hom) i.matrixLinearDef_900).trans hM
  have convex_measure_eq_lem_6218 : ∀ γ s, (B.convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_6218 s ∈ Set.range i.convexMeasureDef_370 := fun γ s =>
    ConvexMeasureNs1978.cone_2 hN B _ (closed_mem_lem i) (convex_measure_mem_lem_156 i) (convex_measure_ne_zero_lem_128 i)
      (fun s => ⟨_, (ConvexMeasureNs34.matrix_zmod_exists_lem_12 i X s).symm⟩)
      (fun l s => ⟨_, (ConvexMeasureNs34.convex_measure_eq_lem_6098 hM i X l _).symm⟩) γ s
  choose P hP using fun γ => convex_measure_prop_lem_1376 i (convex_measure_eq_lem_6218 γ)
  have inj : ∀ {Y Z : ConvexMeasureNs34 a}, (Y.convexMeasureDef_358 i).Eqv (Z.convexMeasureDef_358 i) → Y.Eqv Z := fun h =>
    ⟨inj_mem_lem_6 i h.1, inj_mem_lem_6 i h.2⟩
  have linear_recurrence_eq_lem_96 : ∀ γ, i.convexMeasureDef_370 ((P γ).f 0) = (B.convex_measure_ne_zero_lem_166 γ).f 0 := fun γ => (hP γ).1
  have h0 : ∀ γ, i.convexMeasureDef_370 ((P γ).h 0) = (B.convex_measure_ne_zero_lem_166 γ).h 0 := fun γ => (hP γ).2
  have hP' : ∀ γ, (B.convex_measure_ne_zero_lem_166 γ).Eqv ((P γ).convexMeasureDef_358 i) := fun γ => ⟨(linear_recurrence_eq_lem_96 γ).symm, (h0 γ).symm⟩
  have convex_measure_eq_lem_828 : ∀ γ γ', (P γ).convex_measure_eq_lem_828 (P γ') = (B.convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_828 (B.convex_measure_ne_zero_lem_166 γ') := fun γ γ' => by
    rw [ConvexMeasureNs34.convex_measure_eq_lem_828, ← convex_measure_eq_lem_2520 _ (i.matrixLinearDef_900 Unit) ((P γ).f 0)]; exact congrArg₂ tensorLiouvilleDef_126 (linear_recurrence_eq_lem_96 γ) (linear_recurrence_eq_lem_96 γ')
  refine ⟨⟨B.m, B.fin, B.supp, P, fun γ γ' h_step_hyp_36504 e => ?_, fun c γ γ' e => inj ?_,
    fun γ γ' => (convex_measure_eq_lem_828 γ γ').trans (B.integral_eq_lem_164 γ γ'),
    inj ⟨(linear_recurrence_eq_lem_96 _).trans B.one.1, (h0 _).trans B.one.2⟩,
    fun I γ e => (ConvexMeasureNs34.convex_measure_iff_lem_208 hM i).1 ((B.prop_fld_442 I γ e).congr hN (hP' γ))⟩⟩
  · have s := B.add γ γ' h_step_hyp_36504 e
    have box : ∀ x y : M.F, i.convexMeasureDef_370 (x ⊞₂ y) = i.convexMeasureDef_370 x ⊞₂ i.convexMeasureDef_370 y := convex_measure_eq_lem_1150 _ (i.matrixLinearDef_900 Unit)
    refine ⟨(ConvexMeasureNs34.convex_measure_iff_lem_234 i).1 (s.1.congr (hP' γ) (hP' γ')), inj_mem_lem_6 i ?_,
      inj_mem_lem_6 i ?_⟩
    · rw [box, linear_recurrence_eq_lem_96, linear_recurrence_eq_lem_96, linear_recurrence_eq_lem_96]; exact s.2.1
    · rw [box, h0, h0, h0]; exact s.2.2
  · rw [ConvexMeasureNs34.convex_measure_eq_lem_7336]
    exact ⟨(linear_recurrence_eq_lem_96 γ').trans ((B.smul c γ γ' e).1.trans (congrArg (c • ·) (linear_recurrence_eq_lem_96 γ).symm)),
      (h0 γ').trans ((B.smul c γ γ' e).2.trans (congrArg (c • ·) (h0 γ).symm))⟩

end PlacedTensorLiouville.MatrixLinearNs370
