module
public import Proofs.Measure.MeasurableMeasureZmod55
import Proofs.Measure.MeasureFilterDist20
import Proofs.Measure.MeasureIntegralFilterMem
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureIntegrableIntegralLe53

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

def AuxNs751 {L : Type*} [aux_sym_7861 L] (r : ℝ) (x y : aux_sym_6440 L) : Prop :=
  ∀ a, y.step (a + r) ≤ x.step a ∧ x.step a ≤ y.step (a - r)

section Lat
variable {L : Type*} [aux_sym_7861 L]

theorem AuxNs751.symm {r : ℝ} {x y : aux_sym_6440 L} (h : AuxNs751 r x y) : AuxNs751 r y x := by
  intro a
  refine ⟨?_, ?_⟩
  · simpa using (h (a + r)).2
  · simpa using (h (a - r)).1

theorem AuxNs751.trans {r r' : ℝ} {x y z : aux_sym_6440 L} (h : AuxNs751 r x y) (h' : AuxNs751 r' y z) : AuxNs751 (r + r') x z := by
  intro a
  refine ⟨?_, ?_⟩
  · calc z.step (a + (r + r')) = z.step (a + r + r') := by rw [add_assoc]
      _ ≤ y.step (a + r) := (h' (a + r)).1
      _ ≤ x.step a := (h a).1
  · calc x.step a ≤ y.step (a - r) := (h a).2
      _ ≤ z.step (a - r - r') := (h' (a - r)).2
      _ = z.step (a - (r + r')) := by rw [sub_add_eq_sub_sub]

theorem AuxNs751.mono {r r' : ℝ} {x y : aux_sym_6440 L} (h : AuxNs751 r x y) (hr : r ≤ r') : AuxNs751 r' x y := by
  intro a
  exact ⟨le_trans (y.anti (by linarith)) (h a).1, le_trans (h a).2 (y.anti (by linarith))⟩

theorem AuxNs751.aux_sym_10291 {r : ℝ} {x y : aux_sym_6440 L} (h : AuxNs751 r x y) {t : ℝ≥0} (ht : t ≠ 0) (a : ℝ) :
    y.step (a / t + r) ≤ (t • x).step a ∧ (t • x).step a ≤ y.step (a / t - r) := by
  rw [aux_sym_6440.aux_sym_10291 ht]
  exact h (a / t)

end Lat

variable {A : aux_sym_279} {d : AuxNs273 A}

theorem dist_le_lem_76 {C : ℝ} (hA : d.aux_decl_646 C) {y : A.M.F} {R B : ℝ} (h : IsRat d y R B) {δ R' : ℝ}
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, A.AuxNs1526 w ∧ auxDef_4865 w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.aux_sym_181| ≤ 2 * δ ∧ AuxNs751 (2 * δ) w y := by
  obtain ⟨θ, ⟨h_step_54337, h_step_45155⟩, hD⟩ := d.aux_lem_9704 h.fin hδ
  have aux_sym_5513 : δ ≠ 0 := hδ.ne'
  have aux_sym_5024 : ∀ a, ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := by
    intro a
    rw [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_eq_lem_12189]
    have e : a - -θ - θ = a := by ring
    rw [e]
  have hlo : ∀ a, a ≤ θ + δ * ⌈a / δ⌉ := by
    intro a
    have h1 := Int.le_ceil (a / δ)
    have h2 : δ * (a / δ) = a := by field_simp
    nlinarith
  have hhi : ∀ a, θ + δ * ⌈a / δ⌉ < a + 2 * δ := by
    intro a
    have h1 := Int.ceil_lt_add_one (a / δ)
    have h2 : δ * (a / δ) = a := by field_simp
    nlinarith
  obtain ⟨h_step_31306, h_step_39470⟩ := h.fin
  obtain ⟨hyT, h_step_17361⟩ := h.range
  have hdist : dist ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)) y ≤ 2 * δ := by
    have hr := aux_sym_6440.dist_le_lem_299 (θ := θ) hδ y
    rw [aux_eq_lem_4943, Real.sqrt_one, mul_one] at hr
    calc dist ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)) y
        ≤ dist ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)) (y.aux_decl_82 δ θ hδ) + dist (y.aux_decl_82 δ θ hδ) y :=
          dist_triangle _ _ _
      _ = |-θ| + dist y (y.aux_decl_82 δ θ hδ) := by
          rw [aux_sym_6440.dist_eq_lem_42 (aux_eq_lem_4943 A), dist_comm (y.aux_decl_82 δ θ hδ) y]
      _ ≤ δ + δ := by
          rw [abs_neg, abs_of_nonneg h_step_54337]
          exact add_le_add h_step_45155.le hr
      _ = 2 * δ := by ring
  refine ⟨(y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ), ⟨h_step_31306.subset ?_, fun a => ?_⟩, ⟨fun a => ?_, ?_, ?_⟩, ?_, hdist, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, (aux_sym_5024 a).symm⟩
  · rw [aux_sym_5024 a]
    exact h_step_39470 _
  · rw [aux_sym_5024 a, aux_sym_5024 (δ * ⌈a / δ⌉)]
    have e : δ * (⌈a / δ⌉ : ℝ) / δ = ⌈a / δ⌉ := by field_simp
    rw [e, Int.ceil_intCast]
  · rw [aux_sym_5024]
    apply top_unique
    calc ⊤ = y.step (-R) := hyT.symm
      _ ≤ y.step (θ + δ * ⌈-R' / δ⌉) := y.anti (by linarith [hhi (-R')])
  · intro a ha
    rw [aux_sym_5024]
    exact h_step_17361 _ (by linarith [hlo a])
  · have e := d.aux_sym_2338 1 (-θ) (y.aux_decl_82 δ θ hδ)
    simp only [one_smul, NNReal.coe_one, one_mul] at e
    rw [e]
    exact hD.trans h.ht
  · have hm := aux_sym_6440.dist_le_lem_339 (aux_eq_lem_4943 A) ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)) y
    rw [h.mean, sub_zero] at hm
    exact hm.trans hdist
  · intro a
    rw [aux_sym_5024 a]
    exact ⟨y.anti (by linarith [hhi a]), y.anti (by linarith [hlo a])⟩

end aux_sym_9833
