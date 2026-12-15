module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureMeasurable
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure150
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart13
import Proofs.ConvexMeasure.ConvexMeasureDescentNsDescentConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs1926 ConvexMeasureDescentNs

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
namespace ConvexMeasureNs1978
open ConvexMeasureNs34
variable [IsAlgClosed K] (hM : M.mass_2 = 1) {X : ConvexMeasureNs34 a} (B : ConvexMeasureNs1978 X)
include hM
private theorem convex_measure_eq_lem_3586 (l : ℝ≥0) (s) : X.star l (linear_recurrence_le_lem p s) =
    (2 : ℝ≥0) • (B.convex_measure_ne_zero_lem_166 ((ConvexMeasureNs884.const l).primePrimeDef_36.add (ConvexMeasureNs884.const l).primeDef_106)).convex_measure_eq_lem_6218 s := by
  rw [convex_measure_eq_lem_116 hM, ← (B.convex_measure_mem_lem_398 l).star hM, B.convex_measure_eq_lem_988 hM, B.convex_measure_eq_lem_6080]
theorem convex_measure_ne_zero_lem_28 {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}
    {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N} (hN : N.mass_2 = 1) {X : ConvexMeasureNs34 a} {X' : ConvexMeasureNs34 b} (B : ConvexMeasureNs1978 X) (B' : ConvexMeasureNs1978 X')
    (𝒦 : Set (M.F × N.F)) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦) (hl : ∀ s, (X.convex_measure_eq_lem_6218 s, X'.convex_measure_eq_lem_6218 s) ∈ 𝒦)
    (hf : ∀ l s, (X.star l (linear_recurrence_le_lem p s), X'.star l (linear_recurrence_le_lem p s)) ∈ 𝒦) (γ s) :
    ((B.convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_6218 s, (B'.convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_6218 s) ∈ 𝒦 := by
  have := B.fin
  have := B'.fin
  replace hs : ∀ (c : ℝ≥0) {x : M.F} {y : N.F}, (x, y) ∈ 𝒦 → (c • x, c • y) ∈ 𝒦 := fun c _ _ h => hs c _ h
  replace hb : ∀ {x x' : M.F} {y y' : N.F}, (x, y) ∈ 𝒦 → (x', y') ∈ 𝒦 → (x ⊞₂ x', y ⊞₂ y') ∈ 𝒦 :=
    fun h h' => by simpa only using hb _ h _ h'
  have det_eq_lem_278 : ∀ {x : M.F} {y : N.F}, ((2 : ℝ≥0) • x, (2 : ℝ≥0) • y) ∈ 𝒦 → (x, y) ∈ 𝒦 := fun h => by
    simpa [← mul_smul] using hs 2⁻¹ h
  have mem : ∀ {x x' : M.F} {y y' : N.F}, x = x' → y = y' → (x', y') ∈ 𝒦 → (x, y) ∈ 𝒦 := fun e e' h => e ▸ e' ▸ h
  have supp : (B.m + B'.m) (Set.Ico 1 (p : ℝ))ᶜ = 0 :=
    (Measure.add_apply ..).trans (add_eq_zero.2 ⟨B.supp, B'.supp⟩)
  have all := convex_measure_prop_lem_746 (B.m + B'.m) supp
    (fun γ γ' => ∀ s t, s ≠ t → (B.zmodZmodDef_78 γ γ' s t, B'.zmodZmodDef_78 γ γ' s t) ∈ 𝒦)
    (fun γ γ' δ δ' e h s t hst => mem (B.convex_measure_eq_lem_7646 hst e).symm (B'.convex_measure_eq_lem_7646 hst e).symm (h s t hst))
    (fun γ γ' δ δ' h h' s t hst =>
      mem (B.convex_measure_eq_lem_2156 hst ..) (B'.convex_measure_eq_lem_2156 hst ..) (hb (h s t hst) (h' s t hst)))
    (fun c γ γ' h s t hst => mem (B.convex_measure_ne_lem_10 ..) (B'.convex_measure_ne_lem_10 ..) (hs c (h s t hst)))
    (fun γ γ' h s t hst => mem (B.convex_measure_eq_lem_2174 ..) (B'.convex_measure_eq_lem_2174 ..) (h t s hst.symm))
    (fun γ γ' h s _ _ => mem (B.convex_measure_eq_lem_6798 ..) (B'.convex_measure_eq_lem_6798 ..) (det_eq_lem_278 ?_)) (fun γ γ' h s t hst => ?_)
    (fun s t _ => mem ((B.convex_measure_eq_lem_6798 ..).trans (B.one.convex_measure_eq_lem_6218 s)) ((B'.convex_measure_eq_lem_6798 ..).trans (B'.one.convex_measure_eq_lem_6218 s)) (hl s))
    (fun l _ s t _ => mem (B.convex_measure_eq_lem_6798 ..) (B'.convex_measure_eq_lem_6798 ..)
      (det_eq_lem_278 (mem (B.convex_measure_eq_lem_3586 hM l s).symm (B'.convex_measure_eq_lem_3586 hN l s).symm (hf l s)))) γ (.const 0)
  · obtain ⟨t, -, hst, -⟩ := convex_measure_exists_of_zmod_lem_2 s
    exact mem (B.convex_measure_eq_lem_6798 ..).symm (B'.convex_measure_eq_lem_6798 ..).symm (all s t hst)
  · obtain ⟨t, u, h₁, h₂, h₃⟩ := convex_measure_exists_of_zmod_lem_2 s
    exact mem (B.convex_measure_eq_lem_4844 h₁ h₂ h₃ ..).symm (B'.convex_measure_eq_lem_4844 h₁ h₂ h₃ ..).symm
      (hb (h s t h₁) (h s u h₂))
  · refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨δ, δ', hδ, sum_ne_zero_of_abs_lem⟩ := h (ε ^ 2) (by positivity)
    exact ⟨_, hδ s t hst, max_lt_iff.2 ⟨B.convex_measure_lt_of_integral_lem hst supp (Measure.le_add_right le_rfl) hε sum_ne_zero_of_abs_lem,
      B'.convex_measure_lt_of_integral_lem hst supp (Measure.le_add_left le_rfl) hε sum_ne_zero_of_abs_lem⟩⟩
theorem cone_2 (𝒦 : Set M.F) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (hl : ∀ s, X.convex_measure_eq_lem_6218 s ∈ 𝒦) (hf : ∀ l s, X.star l (linear_recurrence_le_lem p s) ∈ 𝒦) (γ s) :
    (B.convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_6218 s ∈ 𝒦 :=
  B.convex_measure_ne_zero_lem_28 hM hM B {x | x.1 ∈ 𝒦} (hc.preimage continuous_fst) (fun c x => hs c x.1)
    (fun x hx y hy => hb x.1 hx y.1 hy) hl hf γ s
private theorem abs_ne_zero_lem_290 {u : M.F} (h : ∀ s, 0 ≤ tensorLiouvilleDef_126 (X.convex_measure_eq_lem_6218 s) u) (γ s) : 0 ≤ tensorLiouvilleDef_126 ((B.convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_6218 s) u := by
  refine B.cone_2 hM {z | 0 ≤ tensorLiouvilleDef_126 z u} (abs_le_lem_972 u).1 (abs_le_lem_1024 u) (abs_eq_zero_lem_380 u) h (fun l s => ?_) γ s
  refine le_trans (Finset.sum_nonneg fun v _ => ?_) (sum_le_lem_424 p _ _ _ u)
  exact abs_le_lem_1024 u l _ (h _)
theorem convex_measure_eq_zero_lem_1116 (n : ℕ) (S : M.Sub Unit)
    (h : ∀ d φ, MatrixLinearNs2146 p φ → (∀ i < n, φ (e p i) = 0) → φ d ≠ 0 → FilteredRingGrading.ConvexMeasureShiftNs2 (X.F d) (X.H φ) S) (γ d φ)
    (hφ : MatrixLinearNs2146 p φ) (hn : ∀ i < n, φ (e p i) = 0) (hd : φ d ≠ 0) :
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) ((B.convex_measure_ne_zero_lem_166 γ).F d) = 0 ∧ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) ((B.convex_measure_ne_zero_lem_166 γ).H φ) = 0 := by
  obtain ⟨g, hg, hg'⟩ := convex_measure_eq_lem_6276 hφ hd
  obtain ⟨N, hN⟩ := matrix_linear_eventually_of_zmod_lem g (hg' ▸ hn)
  have move : ∀ g z, tensorLiouvilleDef_126 z (a.convexMeasureDef_370 g⁻¹ (FilteredRingGrading.propIndicator S)) = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (a.convexMeasureDef_370 g z) := fun g z => by
    rw [← matrix_linear_eq_lem_2596 (a := a) g, ← ConvexMeasureNs1594.convex_measure_eq_lem_3448, mul_inv_cancel, ConvexMeasureNs1594.convex_measure_eq_lem_2502, convex_measure_eq_lem_500]
  have matrix_linear_mem_lem_2650 : ∀ l > N, ∀ s, 0 ≤ tensorLiouvilleDef_126 (a.convexMeasureDef_370 (primeDef_232 p 1 l) ((B.convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_6218 s)) (a.convexMeasureDef_370 g⁻¹ (FilteredRingGrading.propIndicator S)) := by
    intro l hl s
    rw [move, ← ConvexMeasureNs1594.convex_measure_eq_lem_3448, ← move]
    refine B.abs_ne_zero_lem_290 hM (fun s => ?_) γ s
    rw [move, convex_measure_eq_zero_lem_98 X _ fun s t hst => h _ _ ((matrix_linear_eq_of_zmod_lem_28 t).IsAbsZmodEqPred2 _) (hN l hl t) ?_]
    rw [IsAbsZmodEqPred2, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact matrix_linear_iff_of_zmod_lem_2.not.2 hst.symm
  obtain ⟨h₁, h₂⟩ := convex_measure_mem_of_closed_lem (B.convex_measure_ne_zero_lem_166 γ) (abs_le_lem_972 _).1 (abs_le_lem_1024 _) (abs_eq_zero_lem_380 _) N matrix_linear_mem_lem_2650
  rw [Set.mem_ofPred_eq, move, (B.convex_measure_ne_zero_lem_166 γ).prop_fld_178 _ _ (matrix_linear_ne_zero_lem 0), hg, (B.convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_2454 _ _ (inv_ne_zero hd)] at h₁
  rw [Set.mem_ofPred_eq, move, (B.convex_measure_ne_zero_lem_166 γ).prop_fld_2368 _ _ (convex_measure_eq_lem_5268 0), show _ ∘ₗ _ = φ from hg'] at h₂
  have := ((B.convex_measure_ne_zero_lem_166 γ).matrix_linear_eq_zero_lem_88 hφ hd).convex_measure_iff_lem_230 (FilteredRingGrading.propIndicator S)
  constructor <;> linarith
theorem polynomial_rings_prop_lem_2038 (S : M.Sub Unit) (h : ∀ d φ, MatrixLinearNs2146 p φ → φ d ≠ 0 → FilteredRingGrading.ConvexMeasureShiftNs2 (X.F d) (X.H φ) S) (γ d φ)
    (hφ : MatrixLinearNs2146 p φ) (hd : φ d ≠ 0) :
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) ((B.convex_measure_ne_zero_lem_166 γ).F d) = 0 ∧ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) ((B.convex_measure_ne_zero_lem_166 γ).H φ) = 0 :=
  B.convex_measure_eq_zero_lem_1116 hM 0 S (fun d φ h₁ _ h₂ => h d φ h₁ h₂) γ d φ hφ (by simp) hd
end ConvexMeasureNs1978
theorem ConvexMeasureNs1978.core_arithmetic_prop_lem_28 [IsAlgClosed K] (hM : M.mass_2 = 1) (i : ConvexMeasureNs142 a b) (X : ConvexMeasureNs34 a)
    (B : ConvexMeasureNs1978 (X.convexMeasureDef_358 i)) : Nonempty (ConvexMeasureNs1978 X) := by
  have matrix_linear_mem_lem_2650 := B.cone_2 ((convex_measure_eq_lem_6134 i.core_arithmetic_le_of_poly_lem_2.toConvexMeasureNs2184).trans hM) _ (closed_mem_lem i) (convex_measure_mem_lem_156 i)
    (convex_measure_ne_zero_lem_128 i) (fun s => ⟨_, (ConvexMeasureNs34.matrix_zmod_exists_lem_12 i X s).symm⟩) fun l s => ⟨_, (ConvexMeasureNs34.convex_measure_eq_lem_6098 hM i X l _).symm⟩
  choose Z IsConvexMeasureExistsPred82 using fun γ => convex_measure_prop_lem_1376 i (matrix_linear_mem_lem_2650 γ)
  have hf : ∀ γ, i.convexMeasureDef_370 ((Z γ).f 0) = (B.convex_measure_ne_zero_lem_166 γ).f 0 := fun γ => (IsConvexMeasureExistsPred82 γ).1
  have hh : ∀ γ, i.convexMeasureDef_370 ((Z γ).h 0) = (B.convex_measure_ne_zero_lem_166 γ).h 0 := fun γ => (IsConvexMeasureExistsPred82 γ).2
  have back : ∀ γ, (B.convex_measure_ne_zero_lem_166 γ).Eqv ((Z γ).convexMeasureDef_358 i) := fun γ => ⟨(hf γ).symm, (hh γ).symm⟩
  have box : ∀ x y, i.convexMeasureDef_370 (x ⊞₂ y) = i.convexMeasureDef_370 x ⊞₂ i.convexMeasureDef_370 y := convex_measure_eq_lem_1150 _ _
  have smul : ∀ (c : ℝ≥0) x, i.convexMeasureDef_370 (c • x) = c • i.convexMeasureDef_370 x := convex_measure_eq_zero_lem_1064 _ _
  have inj := inj_mem_lem_6 i
  refine ⟨⟨B.m, B.fin, B.supp, Z, fun γ γ' h_step_hyp_36504 e => ?_, fun c γ γ' e => ?_, fun γ γ' => ?_,
    ⟨inj ((hf _).trans B.one.1), inj ((hh _).trans B.one.2)⟩, fun I γ e => ?_⟩⟩
  · obtain ⟨h₀, h₁, h₂⟩ := B.add γ γ' h_step_hyp_36504 e
    exact ⟨(ConvexMeasureNs34.convex_measure_iff_lem_234 i).1 (h₀.congr (back γ) (back γ')), inj (by rw [box, hf, hf, hf, h₁]),
      inj (by rw [box, hh, hh, hh, h₂])⟩
  · obtain ⟨h₁, h₂⟩ := B.smul c γ γ' e
    exact ⟨inj ((hf _).trans (h₁.trans (by rw [ConvexMeasureNs34.f, ConvexMeasureNs34.convex_measure_eq_lem_4114, ConvexMeasureNs34.f, ConvexMeasureNs34.convex_measure_eq_lem_4114, smul, hf]))),
      inj ((hh _).trans (h₂.trans (by rw [ConvexMeasureNs34.h, ConvexMeasureNs34.convex_measure_eq_lem_880, ConvexMeasureNs34.h, ConvexMeasureNs34.convex_measure_eq_lem_880, smul, hh])))⟩
  · rw [← B.integral_eq_lem_164, ConvexMeasureNs34.convex_measure_eq_lem_828, ConvexMeasureNs34.convex_measure_eq_lem_828, ← hf, ← hf]
    exact (convex_measure_eq_lem_2520 _ _ _ _).symm
  · exact (ConvexMeasureNs34.convex_measure_iff_lem_208 hM i).1
      ((B.prop_fld_442 I γ e).congr ((convex_measure_eq_lem_6134 i.core_arithmetic_le_of_poly_lem_2.toConvexMeasureNs2184).trans hM) (back γ))

end PlacedTensorLiouville.MatrixLinearNs370
