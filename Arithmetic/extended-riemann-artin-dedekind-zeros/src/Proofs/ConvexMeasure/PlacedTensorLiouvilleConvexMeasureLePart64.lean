module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableAbsIntegralPart3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart56
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureExistsPart10

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]
open CoreArithmeticNs3666

theorem convex_measure_le_lem_2362 (x y : FilteredRingGrading L) : x ⊞₂ y = core_arithmetic_prop_lem_8 x y := by
  have hx : dist (tensorLiouvilleDef_6 (1 / 2) (core_arithmetic_prop_lem_8 x y)) x = 1 / 2 * dist x y := by
    rw [dist_comm]; exact ConvexMeasureNs2082.convex_measure_eq_lem_1414 x y
  have hy : dist (tensorLiouvilleDef_6 (1 / 2) (core_arithmetic_prop_lem_8 x y)) y = 1 / 2 * dist x y := by
    rw [convex_measure_eq_zero_lem_14, dist_comm, dist_comm x y]; exact ConvexMeasureNs2082.convex_measure_eq_lem_1414 y x
  have h := CoreArithmeticNs176.tendsto_le_lem_12 x y (tensorLiouvilleDef_6 (1 / 2) (core_arithmetic_prop_lem_8 x y))
  rw [hx, hy] at h
  have hm : CoreArithmeticNs176.mid x y = tensorLiouvilleDef_6 (1 / 2) (core_arithmetic_prop_lem_8 x y) :=
    (dist_eq_zero.1 (by
      nlinarith [dist_nonneg (x := tensorLiouvilleDef_6 (1 / 2) (core_arithmetic_prop_lem_8 x y)) (y := CoreArithmeticNs176.mid x y)])).symm
  change (2 : ℝ≥0) • CoreArithmeticNs176.mid x y = core_arithmetic_prop_lem_8 x y
  rw [hm, convex_measure_eq_lem_14, ← core_arithmetic_lt_lem_326]
  norm_num [convex_measure_eq_lem_7410]

theorem convex_measure_prop_lem_1492 (x y : FilteredRingGrading L) (c : ℝ) : (x ⊞₂ y).step c =
    ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by
  rw [convex_measure_le_lem_2362, core_arithmetic_eq_of_sum_lem_30]

theorem integral_eq_lem_164 (x y : FilteredRingGrading L) : tensorLiouvilleDef_126 x y = ∫ p, p.1 * p.2 ∂complex_analytic_eq_lem_698 x y := by
  show (dist x (const 0) ^ 2 + dist y (const 0) ^ 2 - dist x y ^ 2) / 2 = integralDef_34 x y
  rw [ConvexMeasureNs2082.convex_measure_eq_lem_5044, ConvexMeasureNs2082.convex_measure_eq_lem_5044, ConvexMeasureNs2082.integral_eq_lem_264]
  ring

theorem convex_measure_eq_zero_lem_898 (x y : FilteredRingGrading L) : (x ⊞₂ y).schemes_curves_eq_lem_2 = (complex_analytic_eq_lem_698 x y).map fun p => p.1 + p.2 := by
  rw [convex_measure_le_lem_2362]; exact convex_measure_eq_lem_6668 x y

theorem convex_measure_le_lem_4060 (deg : L → ℝ) (h0 : deg ⊥ = 0)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    {x y : FilteredRingGrading L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    integralDef_30 deg x + integralDef_30 deg y ≤ integralDef_30 deg (x ⊞₂ y) := by
  rw [convex_measure_le_lem_2362]
  exact convex_measure_le_lem_2508 deg ⊤ h0 (fun a _ b _ => sup a b) hx hy (fun _ => trivial) (fun _ => trivial)

theorem abs_integral_eq_lem_10 (A : ℝ≥0) : LipschitzWith 1 (convex_measure_le_lem_8 A : FilteredRingGrading L → FilteredRingGrading L) := ConvexMeasureNs2082.abs_integral_eq_lem_10 A

theorem measurable_abs_integral_le_lem_2 (A : ℝ≥0) (x : FilteredRingGrading L) :
    dist x (x.convex_measure_le_lem_8 A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.schemes_curves_eq_lem_2 :=
  ConvexMeasureNs2082.measurable_abs_integral_le_lem_2 A x

theorem convex_measure_le_lem_3330 {δ θ : ℝ} (hδ : 0 < δ) (x : FilteredRingGrading L) : dist x (x.convex_measure_prop_lem δ θ hδ) ≤ δ * √(mass_2 L) :=
  ConvexMeasureNs2082.convex_measure_le_lem_3330 hδ x

theorem convex_measure_le_lem_1578 (deg : L → ℝ) (P : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ P, ∀ b ∈ P, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : FilteredRingGrading L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hx' : ∀ a, x.step a ∈ P)
    (hy' : ∀ a, y.step a ∈ P) :
    integralDef_30 deg x + integralDef_30 deg y ≤ integralDef_30 deg (x ⊞₂ y) ∧ ∀ a, (x ⊞₂ y).step a ∈ P := by
  rw [convex_measure_le_lem_2362]
  exact ⟨convex_measure_le_lem_2508 deg P h0 sup hx hy hx' hy', convex_measure_mem_lem_342 hx hx' hy'⟩

theorem matrix_linear_subset_lem_60 {x x' y y' : FilteredRingGrading L} (h : x ≤ x') (h' : y ≤ y') : x ⊞₂ y ≤ x' ⊞₂ y' := by
  rw [convex_measure_le_lem_2362, convex_measure_le_lem_2362]
  intro c
  rw [core_arithmetic_eq_of_sum_lem_30, core_arithmetic_eq_of_sum_lem_30]
  exact iInf₂_mono fun c' _ => iSup_mono fun a => inf_le_inf (h a) (h' _)

theorem measurable_eq_lem_184 (x y : FilteredRingGrading L) : complex_analytic_eq_lem_698 x (x ⊞₂ y) = (complex_analytic_eq_lem_698 x y).map fun p => (p.1, p.1 + p.2) := by
  rw [convex_measure_le_lem_2362]; exact convex_measure_eq_lem_6124 x y

theorem convex_measure_eq_lem_6664 (x y : FilteredRingGrading L) (c : ℝ) : x.convex_measure_eq_lem_126 c ⊞₂ y = (x ⊞₂ y).convex_measure_eq_lem_126 c := by
  rw [convex_measure_le_lem_2362, convex_measure_le_lem_2362]
  refine FilteredRingGrading.ext (funext fun d => ?_)
  simp only [convex_measure_eq_zero_lem_412, core_arithmetic_eq_of_sum_lem_30]
  apply le_antisymm
  · refine le_iInf₂ fun e he => iInf₂_le_of_le (e + c) (by simp at he ⊢; linarith) ?_
    exact iSup_le fun a => le_iSup_of_le (a - c) (le_of_eq (by congr 2; ring))
  · refine le_iInf₂ fun e he => iInf₂_le_of_le (e - c) (by simp at he ⊢; linarith) ?_
    exact iSup_le fun a => le_iSup_of_le (a + c) (le_of_eq (by congr 2 <;> ring))

theorem convex_measure_eq_lem_4738 (x : FilteredRingGrading L) (c : ℝ) : x ⊞₂ const c = x.convex_measure_eq_lem_126 c := by
  have hc : (const c : FilteredRingGrading L) = (const 0 : FilteredRingGrading L).convex_measure_eq_lem_126 c :=
    FilteredRingGrading.ext (funext fun a => by simp only [convex_measure_eq_zero_lem_412, convex_measure_le_lem_3048, sub_nonpos])
  rw [hc, convex_measure_eq_lem_5090, convex_measure_eq_lem_6664, ← convex_measure_eq_lem_136, convex_measure_eq_lem_2438]

theorem convex_measure_eq_lem_92 (h : ConvexMeasureNs412 id) (x : FilteredRingGrading L) : comp id h x = x := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [abs_le_lem_2240]
  exact le_antisymm (iSup₂_le fun b hb => x.anti hb) (le_iSup₂_of_le a (le_refl a) le_rfl)

theorem convex_measure_eq_lem_1244 (t : ℝ≥0) (h : ConvexMeasureNs412 fun a => t * a) (x : FilteredRingGrading L) : t • x = comp _ h x := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [convex_measure_eq_lem_14, convex_measure_eq_zero_lem_1130, abs_le_lem_2240]
  split_ifs with ht
  · subst ht
    rw [convex_measure_le_lem_3048]
    split_ifs with ha <;> simp [ha, x.top]
  · have htp : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    apply le_antisymm
    · exact le_iSup₂_of_le (a / t) (show a ≤ t * (a / t) by rw [mul_div_cancel₀ _ htp.ne'])
        le_rfl
    · refine iSup₂_le fun b hb => x.anti ?_
      have hb : a ≤ t * b := hb
      exact (div_le_iff₀ htp).2 (by linarith)

theorem convex_measure_eq_lem_6086 (A : ℝ≥0) (h : ConvexMeasureNs412 fun a => max (-A) (min A a)) (x : FilteredRingGrading L) :
    convex_measure_le_lem_8 A x = comp _ h x := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [convex_measure_le_lem_2954, abs_le_lem_2240]
  split_ifs with h1 h2
  · refine (eq_top_iff.2 ?_).symm
    rw [← x.top]
    exact iSup_le fun b => le_iSup₂_of_le b (show a ≤ max _ _ from le_max_of_le_left h1) le_rfl
  · refine le_antisymm (le_iSup₂_of_le a (show a ≤ max _ _ from le_max_of_le_right
      (le_min h2 le_rfl)) le_rfl) (iSup₂_le fun b (hb : a ≤ max (-(A : ℝ)) (min A b)) => ?_)
    exact x.anti (((le_max_iff.1 hb).resolve_left h1).trans (min_le_right _ _))
  · refine (eq_bot_iff.2 (iSup₂_le fun b (hb : a ≤ max (-(A : ℝ)) (min A b)) => ?_)).symm
    exact absurd hb (not_le.2 (max_lt (not_le.1 h1) ((min_le_left _ _).trans_lt (not_le.1 h2))))

theorem integral_eq_lem_262 (φ ψ : ℝ → ℝ) (hφ : ConvexMeasureNs412 φ) (hψ : ConvexMeasureNs412 ψ) (x : FilteredRingGrading L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.schemes_curves_eq_lem_2 :=
  ConvexMeasureNs2082.integral_eq_lem_262 φ ψ hφ hψ x

theorem convex_measure_prop_lem_1816 {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : FilteredRingGrading L → FilteredRingGrading L) := ConvexMeasureNs2082.convex_measure_prop_lem_1816 h hK

theorem tendsto_abs_integral_eq_lem (x : FilteredRingGrading L) : Tendsto (fun A : ℝ≥0 => convex_measure_le_lem_8 A x) atTop (𝓝 x) :=
  ConvexMeasureNs2082.tendsto_abs_integral_eq_lem x

theorem convex_measure_le_lem_1622 {x y : FilteredRingGrading L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.convex_measure_eq_lem_126 δ)
    (h₂ : y ≤ x.convex_measure_eq_lem_126 δ) :
    dist x y ≤ δ * √(mass_2 L) := ConvexMeasureNs2082.convex_measure_le_lem_1622 hδ h₁ h₂

theorem closed_abs_eq_zero_lem : IsClosed {p : FilteredRingGrading L × FilteredRingGrading L | p.1 ≤ p.2} := ConvexMeasureNs2082.closed_abs_eq_zero_lem

theorem closed_abs_mem_lem_2 {S : Set L} (hS : ConvexMeasureNs2062.core_arithmetic_eq_lem_154 S ⊆ S) :
    IsClosed {x : FilteredRingGrading L | ∀ a, x.step a ∈ S} :=
  ConvexMeasureNs2082.closed_abs_mem_lem_2 hS

private theorem convex_measure_eq_lem_2026 {φ ψ : ℝ → ℝ} (hφ : ConvexMeasureNs412 φ) (hψ : ConvexMeasureNs412 ψ) : ConvexMeasureNs412 (φ + ψ) := by
  obtain ⟨C, hC⟩ := hφ.abelian_heights_le_lem_190
  obtain ⟨D, hD⟩ := hψ.abelian_heights_le_lem_190
  exact ⟨hφ.mono.add hψ.mono, C + D, fun a => by
    simp only [Pi.add_apply]; nlinarith [abs_add_le (φ a) (ψ a), hC a, hD a]⟩

private theorem convex_measure_le_of_abs_lem_4 {φ : ℝ → ℝ} {C : ℝ} (hC : ∀ a, |φ a| ≤ C * (1 + |a|)) :
    0 ≤ C := (abs_nonneg _).trans (by simpa using hC 0)

private theorem convex_measure_eq_lem_5892 {φ k : ℝ → ℝ} (hφ : ConvexMeasureNs412 φ) (hk : ConvexMeasureNs412 k) : ConvexMeasureNs412 (φ ∘ k) := by
  obtain ⟨C, hC⟩ := hφ.abelian_heights_le_lem_190
  obtain ⟨D, hD⟩ := hk.abelian_heights_le_lem_190
  have val_fld_5594 := convex_measure_le_of_abs_lem_4 hC
  refine ⟨hφ.mono.comp hk.mono, C * (1 + D), fun a => (hC (k a)).trans ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left (hD a) val_fld_5594, mul_nonneg val_fld_5594 (abs_nonneg a)]

private theorem convex_measure_eq_lem_5734 {e : ℝ} (he : 0 ≤ e) : ConvexMeasureNs412 fun t : ℝ => e * t :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h he, e, fun a => by
    rw [abs_mul, abs_of_nonneg he]; nlinarith [abs_nonneg a]⟩

private theorem convex_measure_eq_lem_6640 {F : ℝ → ℝ} (hF : ConvexMeasureNs412 F) {e : ℝ} (he : 0 < e) :
    ∃ k : ℝ → ℝ, ConvexMeasureNs412 k ∧ ∀ t, k (F t + e * t) = t := by
  have hs : StrictMono fun t => F t + e * t :=
    hF.mono.add_strictMono (strictMono_mul_left_of_pos he)
  let S : ℝ → Set ℝ := fun s => {t | F t + e * t ≤ s}
  have hlo : ∀ s, min 0 ((s - F 0) / e) ∈ S s := fun s => by
    have h2 := mul_le_mul_of_nonneg_left (min_le_right 0 ((s - F 0) / e)) he.le
    rw [mul_div_cancel₀ _ he.ne'] at h2
    exact show F _ + e * _ ≤ s by linarith [hF.mono (min_le_left 0 ((s - F 0) / e))]
  have mvpoly_poly_ideal_exists_lem_42 : ∀ s, ∀ t ∈ S s, t ≤ max 0 ((s - F 0) / e) := fun s t (ht : F t + e * t ≤ s) => by
    rcases le_or_gt t 0 with h0 | h0
    · exact h0.trans (le_max_left _ _)
    · exact le_max_of_le_right (by rw [le_div_iff₀ he]; linarith [hF.mono h0.le])
  have hbdd : ∀ s, BddAbove (S s) := fun s => ⟨_, mvpoly_poly_ideal_exists_lem_42 s⟩
  refine ⟨fun s => sSup (S s), ⟨fun s s' hss => csSup_le_csSup (hbdd s') ⟨_, hlo s⟩
    fun t ht => le_trans (show F t + e * t ≤ s from ht) hss, (1 + |F 0|) / e, fun s => ?_⟩,
    fun t => ?_⟩
  · show |sSup (S s)| ≤ _
    have h1 := le_csSup (hbdd s) (hlo s)
    have h2 := csSup_le ⟨_, hlo s⟩ (mvpoly_poly_ideal_exists_lem_42 s)
    have hq : |(s - F 0) / e| ≤ (1 + |F 0|) / e * (1 + |s|) := by
      rw [abs_div, abs_of_pos he, div_mul_eq_mul_div, div_le_div_iff_of_pos_right he]
      have := abs_sub s (F 0)
      nlinarith [abs_nonneg s, abs_nonneg (F 0)]
    have hK : 0 ≤ (1 + |F 0|) / e * (1 + |s|) := by positivity
    obtain ⟨polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := abs_le.1 hq
    exact abs_le.2 ⟨le_trans (le_min (by linarith) polynomial_rings_eq_lem_774) h1, h2.trans (max_le hK norm_le_lem_540)⟩
  · show sSup (S (F t + e * t)) = t
    rw [show S (F t + e * t) = Set.Iic t from Set.ext fun _ => hs.le_iff_le, csSup_Iic]

private theorem convex_measure_eq_lem_3766 {φ φ' : ℝ → ℝ} {h : ConvexMeasureNs412 φ} {h' : ConvexMeasureNs412 φ'} (e : φ = φ') (V : FilteredRingGrading L) :
    comp φ h V = comp φ' h' V := by
  subst e; rfl

private theorem computable_eq_lem_960 {f g : ℝ → ℝ} (hf : ConvexMeasureNs412 f) (hg : ConvexMeasureNs412 g) (hgf : ConvexMeasureNs412 (g ∘ f)) (V : FilteredRingGrading L) :
    comp g hg (comp f hf V) = comp (g ∘ f) hgf V := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  simp only [abs_le_lem_2240]
  apply le_antisymm
  · refine iSup₂_le fun b hb => iSup₂_le fun c hc => le_iSup₂_of_le c ?_ le_rfl
    exact (show a ≤ g (f c) from (show a ≤ g b from hb).trans (hg.mono (show b ≤ f c from hc)))
  · exact iSup₂_le fun c hc => le_iSup₂_of_le (f c) (show a ≤ g (f c) from hc)
      (le_iSup₂_of_le c (show f c ≤ f c from le_rfl) le_rfl)

private theorem integrable_integral_eq_lem_34 (V z : FilteredRingGrading L) {f : ℝ → ℝ} (hf : ConvexMeasureNs412 f) :
    Integrable (fun p : ℝ × ℝ => f p.1 * p.2) (complex_analytic_eq_lem_698 V z) ∧
      tensorLiouvilleDef_126 (comp f hf V) z = ∫ p, f p.1 * p.2 ∂complex_analytic_eq_lem_698 V z := by
  have hl : complex_analytic_eq_lem_698 (comp f hf V) z = (complex_analytic_eq_lem_698 V z).map fun p => (f p.1, p.2) := by
    conv_lhs => rw [← convex_measure_eq_lem_92 ConvexMeasureNs2082.convex_measure_eq_lem_3378 z]
    rw [convex_measure_eq_lem_5052]; rfl
  have := hf.mono.measurable
  have hm : AEMeasurable (fun p : ℝ × ℝ => (f p.1, p.2)) (complex_analytic_eq_lem_698 V z) := by fun_prop
  have hg : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1 * p.2)
      ((complex_analytic_eq_lem_698 V z).map fun p => (f p.1, p.2)) := by fun_prop
  have hi := ConvexMeasureNs2082.integrable_abs_integral_eq_lem (comp f hf V) z
  rw [hl] at hi
  refine ⟨(integrable_map_measure hg hm).1 hi, ?_⟩
  rw [integral_eq_lem_164, hl, integral_map hm hg]

private theorem convex_measure_eq_lem_972 (V z : FilteredRingGrading L) {φ ψ : ℝ → ℝ} (hφ : ConvexMeasureNs412 φ) (hψ : ConvexMeasureNs412 ψ)
    (h : ConvexMeasureNs412 (φ + ψ)) :
    tensorLiouvilleDef_126 (comp φ hφ V) z + tensorLiouvilleDef_126 (comp ψ hψ V) z = tensorLiouvilleDef_126 (comp (φ + ψ) h V) z := by
  obtain ⟨core_arithmetic_le_lem_4728, e1⟩ := integrable_integral_eq_lem_34 V z hφ
  obtain ⟨core_arithmetic_le_lem_2850, e2⟩ := integrable_integral_eq_lem_34 V z hψ
  rw [e1, e2, (integrable_integral_eq_lem_34 V z h).2, ← integral_add core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850]
  congr 1; ext p; simp only [Pi.add_apply]; ring

theorem convex_measure_eq_lem_4556 (φ ψ : ℝ → ℝ) (hφ : ConvexMeasureNs412 φ) (hψ : ConvexMeasureNs412 ψ) (h : ConvexMeasureNs412 (φ + ψ)) (x : FilteredRingGrading L) :
    comp φ hφ x ⊞₂ comp ψ hψ x = comp (φ + ψ) h x := by
  set a := comp φ hφ x
  set b := comp ψ hψ x
  set w := comp (φ + ψ) h x
  have hw : tensorLiouvilleDef_126 a w + tensorLiouvilleDef_126 b w = tensorLiouvilleDef_126 w w := convex_measure_eq_lem_972 x w hφ hψ h
  have ha : tensorLiouvilleDef_126 a a + tensorLiouvilleDef_126 b a = tensorLiouvilleDef_126 w a := convex_measure_eq_lem_972 x a hφ hψ h
  have hb : tensorLiouvilleDef_126 a b + tensorLiouvilleDef_126 b b = tensorLiouvilleDef_126 w b := convex_measure_eq_lem_972 x b hφ hψ h
  have := convex_measure_eq_zero_lem_266 a; have := convex_measure_eq_zero_lem_266 b; have := convex_measure_eq_zero_lem_266 w; have := convex_measure_le_lem_3988 a b
  have := convex_measure_eq_lem_500 a w; have := convex_measure_eq_lem_500 b w; have := convex_measure_eq_lem_500 b a
  have e : norm_integral_eq_of_measurable_lem (a ⊞₂ b) ^ 2 = norm_integral_eq_of_measurable_lem w ^ 2 := by linarith
  refine (convex_measure_eq_lem_7478 ?_ ?_).symm
  · nlinarith [convex_measure_eq_zero_lem_728 w, convex_measure_eq_zero_lem_728 (a ⊞₂ b)]
  · linarith

private theorem integral_eq_of_measurable_lem_6 (V x : FilteredRingGrading L) {G : ℝ → ℝ} (hG : Measurable G) :
    ∫ p, G p.1 ∂complex_analytic_eq_lem_698 V x = ∫ p, G p.1 ∂complex_analytic_eq_lem_698 V V := by
  have h0 : ConvexMeasureNs412 fun _ : ℝ => (0 : ℝ) := ⟨monotone_const, 0, fun a => by simp⟩
  have key : ∀ y : FilteredRingGrading L, ∫ p, G p.1 ∂complex_analytic_eq_lem_698 V y = ∫ p, G p.1 ∂complex_analytic_eq_lem_698 V (comp _ h0 V) := by
    intro y
    have hz : comp _ h0 y = comp _ h0 V := FilteredRingGrading.ext (funext fun a => by
      rw [abs_le_lem_2240, abs_le_lem_2240]; by_cases ha : a ≤ 0 <;> simp [ha, y.top, V.top])
    have hl : complex_analytic_eq_lem_698 V (comp _ h0 y) = (complex_analytic_eq_lem_698 V y).map fun p => (p.1, 0) := by
      conv_lhs => rw [← convex_measure_eq_lem_92 ConvexMeasureNs2082.convex_measure_eq_lem_3378 V]
      rw [convex_measure_eq_lem_5052]; rfl
    rw [← hz, hl,
      integral_map (by fun_prop) (by exact (hG.comp measurable_fst).aestronglyMeasurable)]
  exact (key x).trans (key V).symm

private theorem convex_measure_eq_lem_884 (W x : FilteredRingGrading L) {g : ℝ → ℝ} (hg : ConvexMeasureNs412 g) :
    tensorLiouvilleDef_126 (comp g hg W) (W ⊞₂ x) = tensorLiouvilleDef_126 (comp g hg W) W + tensorLiouvilleDef_126 (comp g hg W) x := by
  have hgm : Measurable g := hg.mono.measurable
  obtain ⟨core_arithmetic_le_lem_4728, e1⟩ := integrable_integral_eq_lem_34 W (W ⊞₂ x) hg
  obtain ⟨core_arithmetic_le_lem_2850, e2⟩ := integrable_integral_eq_lem_34 W x hg
  have hm : AEMeasurable (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) (complex_analytic_eq_lem_698 W x) := by fun_prop
  have hf : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1 * p.2)
      ((complex_analytic_eq_lem_698 W x).map fun p => (p.1, p.1 + p.2)) := by fun_prop
  rw [measurable_eq_lem_184] at core_arithmetic_le_lem_4728 e1
  rw [integral_map hm hf] at e1
  have h_eq_hyp_3084 := (integrable_map_measure hf hm).1 core_arithmetic_le_lem_4728
  have core_arithmetic_le_lem_3670 : Integrable (fun p : ℝ × ℝ => g p.1 * p.1) (complex_analytic_eq_lem_698 W x) :=
    (h_eq_hyp_3084.sub core_arithmetic_le_lem_2850).congr (Eventually.of_forall fun p => by
      simp only [Pi.sub_apply, Function.comp_apply]; ring)
  have hW : ∫ p, g p.1 * p.2 ∂complex_analytic_eq_lem_698 W W = ∫ p, g p.1 * p.1 ∂complex_analytic_eq_lem_698 W x := by
    have := integral_eq_of_measurable_lem_6 W x (G := fun t => g t * t) (hgm.mul measurable_id)
    rw [this, convex_measure_mem_lem_276, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
  rw [e1, e2, (integrable_integral_eq_lem_34 W W hg).2, hW, ← integral_add core_arithmetic_le_lem_3670 core_arithmetic_le_lem_2850]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  show g p.1 * (p.1 + p.2) = g p.1 * p.1 + g p.1 * p.2
  ring

private theorem convex_measure_eq_lem_5946 (y z : FilteredRingGrading L) : tensorLiouvilleDef_126 y (y ⊞₂ z) = norm_integral_eq_of_measurable_lem y ^ 2 + tensorLiouvilleDef_126 y z := by
  have := abs_le_lem_16 y (y ⊞₂ z)
  rw [convex_measure_le_lem_3588, convex_measure_le_lem_3988] at this
  linarith

private theorem convex_measure_eq_lem_2308 (W x : FilteredRingGrading L) {g : ℝ → ℝ} (hg : ConvexMeasureNs412 g) :
    comp g hg W ⊞₂ (W ⊞₂ x) = comp g hg W ⊞₂ W ⊞₂ x := by
  have coreArithmeticDef_2274 : ConvexMeasureNs412 (g + id) := convex_measure_eq_lem_2026 hg ConvexMeasureNs2082.convex_measure_eq_lem_3378
  have h_step_hyp_42952 := convex_measure_eq_lem_4556 g id hg ConvexMeasureNs2082.convex_measure_eq_lem_3378 coreArithmeticDef_2274 W
  rw [convex_measure_eq_lem_92] at h_step_hyp_42952
  have matrix_linear_le_lem_250 : ∀ z, tensorLiouvilleDef_126 (comp g hg W ⊞₂ W) z = tensorLiouvilleDef_126 (comp g hg W) z + tensorLiouvilleDef_126 W z := fun z => by
    rw [h_step_hyp_42952, ← convex_measure_eq_lem_972 W z hg ConvexMeasureNs2082.convex_measure_eq_lem_3378 coreArithmeticDef_2274, convex_measure_eq_lem_92]
  set c := comp g hg W
  have hS : tensorLiouvilleDef_126 c (W ⊞₂ x) = tensorLiouvilleDef_126 c W + tensorLiouvilleDef_126 c x := convex_measure_eq_lem_884 W x hg
  set s := c ⊞₂ (W ⊞₂ x)
  have e1 : norm_integral_eq_of_measurable_lem s ^ 2 =
      norm_integral_eq_of_measurable_lem c ^ 2 + norm_integral_eq_of_measurable_lem W ^ 2 + norm_integral_eq_of_measurable_lem x ^ 2 + 2 * tensorLiouvilleDef_126 W x + 2 * tensorLiouvilleDef_126 c W + 2 * tensorLiouvilleDef_126 c x := by
    rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988, hS]; ring
  have e2 : norm_integral_eq_of_measurable_lem (c ⊞₂ W ⊞₂ x) ^ 2 =
      norm_integral_eq_of_measurable_lem c ^ 2 + norm_integral_eq_of_measurable_lem W ^ 2 + 2 * tensorLiouvilleDef_126 c W + norm_integral_eq_of_measurable_lem x ^ 2 + 2 * (tensorLiouvilleDef_126 c x + tensorLiouvilleDef_126 W x) := by
    rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988, ← matrix_linear_le_lem_250]
  refine convex_measure_eq_lem_7478 ?_ ?_
  · nlinarith [convex_measure_eq_zero_lem_728 s, convex_measure_eq_zero_lem_728 (c ⊞₂ W ⊞₂ x)]
  · have a1 := matrix_linear_le_lem_250 s
    have a2 : tensorLiouvilleDef_126 c s = norm_integral_eq_of_measurable_lem c ^ 2 + tensorLiouvilleDef_126 c (W ⊞₂ x) := convex_measure_eq_lem_5946 c _
    have a3 := convex_measure_le_lem_3684 W c (W ⊞₂ x)
    have polynomial_rings_le_lem_1128 := convex_measure_eq_lem_5946 W x
    have polynomial_rings_le_lem_1056 := convex_measure_le_lem_3684 x c (W ⊞₂ x)
    have polynomial_rings_exists_lem_148 : tensorLiouvilleDef_126 x (W ⊞₂ x) = norm_integral_eq_of_measurable_lem x ^ 2 + tensorLiouvilleDef_126 x W := by rw [convex_measure_eq_lem_5090]; exact convex_measure_eq_lem_5946 x W
    have := convex_measure_eq_lem_500 s (c ⊞₂ W); have := convex_measure_eq_lem_500 s x; have := convex_measure_eq_lem_500 W c
    have := convex_measure_eq_lem_500 x c; have := convex_measure_eq_lem_500 x W
    rw [e2]
    linarith

private theorem convex_measure_eq_lem_2870 {φ ψ : ℝ → ℝ} (hφ : ConvexMeasureNs412 φ) (hψ : ConvexMeasureNs412 ψ) (V x : FilteredRingGrading L) (e : ℝ≥0)
    (he : e ∈ Set.Ioi 0) : comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ e • V ⊞₂ x) =
      comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ e • V) ⊞₂ x := by
  have matrix_linear_eq_zero_lem_1192 : (0 : ℝ) < e := NNReal.coe_pos.2 he
  have hl := convex_measure_eq_lem_5734 matrix_linear_eq_zero_lem_1192.le
  have hF : ConvexMeasureNs412 (ψ + fun t => (e : ℝ) * t) := convex_measure_eq_lem_2026 hψ hl
  have hbe : comp ψ hψ V ⊞₂ e • V = comp _ hF V := by
    rw [convex_measure_eq_lem_1244 e hl V]; exact convex_measure_eq_lem_4556 ψ _ hψ hl hF V
  obtain ⟨k, hk, hk'⟩ := convex_measure_eq_lem_6640 hψ matrix_linear_eq_zero_lem_1192
  have h_eq_hyp_1516 := convex_measure_eq_lem_5892 hφ hk
  have h_eq_hyp_9734 : (φ ∘ k) ∘ (ψ + fun t => (e : ℝ) * t) = φ :=
    funext fun t => by simp only [Function.comp_apply, Pi.add_apply, hk']
  have ha : comp φ hφ V = comp (φ ∘ k) h_eq_hyp_1516 (comp _ hF V) := by
    rw [computable_eq_lem_960 hF h_eq_hyp_1516 (convex_measure_eq_lem_5892 h_eq_hyp_1516 hF)]; exact convex_measure_eq_lem_3766 h_eq_hyp_9734.symm V
  rw [hbe, ha]
  exact convex_measure_eq_lem_2308 _ x h_eq_hyp_1516

theorem convex_measure_eq_lem_4350 (φ ψ : ℝ → ℝ) (hφ : ConvexMeasureNs412 φ) (hψ : ConvexMeasureNs412 ψ) (h : ConvexMeasureNs412 (φ + ψ)) (V x : FilteredRingGrading L) :
    comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ x) = comp (φ + ψ) h V ⊞₂ x := by
  rw [← convex_measure_eq_lem_4556 φ ψ hφ hψ h V]
  have key := convex_measure_eq_lem_2870 hφ hψ V x
  have IsCoreArithmeticLtPred24 : ∀ {f g : ℝ≥0 → FilteredRingGrading L}, Continuous f → Continuous g → Continuous fun e => f e ⊞₂ g e :=
    fun hf hg => convex_measure_le_of_cont_lem_2.comp₂ hf hg
  have cs : Continuous fun e : ℝ≥0 => e • V :=
    CoreArithmeticNs3666.convex_measure_eq_zero_of_cont_lem.comp₂ continuous_id continuous_const
  have h_eq_hyp_8374 := IsCoreArithmeticLtPred24 (f := fun _ => comp ψ hψ V) continuous_const cs
  have := tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ≥0))
    (((IsCoreArithmeticLtPred24 continuous_const (IsCoreArithmeticLtPred24 h_eq_hyp_8374 continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds)
    ((((IsCoreArithmeticLtPred24 (IsCoreArithmeticLtPred24 continuous_const h_eq_hyp_8374) continuous_const).tendsto 0).mono_left
      nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun e he => (key e he).symm))
  rwa [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2852] at this

end FilteredRingGrading

end PlacedTensorLiouville
