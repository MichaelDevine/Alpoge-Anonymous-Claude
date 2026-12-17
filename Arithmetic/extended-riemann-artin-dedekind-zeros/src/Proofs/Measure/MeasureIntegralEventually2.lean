module

public import Proofs.Measure.MeasureIntegralTendsto6
public import Proofs.Measure.MeasurableMeasureIntegrableEq43

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
namespace aux_sym_4249.aux_sym_1256.AuxNs6519
open aux_sym_10020

variable {L : Type*} [aux_sym_7861 L] {x z : aux_sym_6440 L} {R ϑ : ℝ} {r : ℕ}

theorem aux_lem_21286 (hR : 0 ≤ R) : aux_sym_740 (0 : aux_sym_6440 L) R :=
  ⟨by rw [aux_sym_6440.aux_sym_8603]; exact ite_eq_left (by linarith),
    fun a ha => by rw [aux_sym_6440.aux_sym_8603]; exact ite_eq_right (not_le.2 (by linarith))⟩

theorem aux_le_lem_1753 (hL : aux_sym_127 L = 1) (hR : 0 ≤ R) (hx : aux_sym_740 x R) : aux_sym_2804 x ≤ R := by
  have h := aux_sym_6440.aux_le_lem_8212 hx.1 hx.2
  rw [hL, mul_one] at h
  nlinarith [aux_sym_6881 x]

theorem aux_le_lem_3759 (hL : aux_sym_127 L = 1) (S : L) : aux_sym_2804 (aux_sym_6440.aux_sym_294 S) ≤ 1 := by
  nlinarith [aux_sym_6440.aux_eq_lem_10643 S, aux_sym_7861.aux_sym_630 S, aux_sym_6881 (aux_sym_6440.aux_sym_294 S)]

theorem aux_le_lem_2120 (hL : aux_sym_127 L = 1) (S : L) (x : aux_sym_6440 L) : |aux_sym_6129 (aux_sym_6440.aux_sym_294 S) x| ≤ aux_sym_2804 x :=
  (aux_le_lem_2748 _ _).trans (mul_le_of_le_one_left (aux_sym_6881 x) (aux_le_lem_3759 hL S))

theorem aux_le_lem_5372 (hL : aux_sym_127 L = 1) (x : aux_sym_6440 L) : |x.aux_sym_181| ≤ aux_sym_2804 x := by
  have h := aux_le_lem_2120 hL ⊤ x
  rwa [aux_sym_6440.aux_eq_lem_4087, aux_sym_6440.aux_eq_lem_2372, one_mul] at h

theorem sum_eq_lem_815 (aux_sym_4395 : 0 < ϑ) (hz : auxDef_4865 z ϑ (r * ϑ)) (u : aux_sym_6440 L) :
    aux_sym_6129 z u = -(r * ϑ) * u.aux_sym_181
      + ϑ * ∑ v : Fin (2 * r), aux_sym_6129 (aux_sym_6440.aux_sym_294 (z.step (((v : ℕ) + 1 - r) * ϑ))) u := by
  obtain ⟨hm, h₁, h₂⟩ := hz
  rw [aux_sym_6440.integral_eq_lem_85 (by positivity) h₁ h₂ u]
  congr 1
  have aux_sym_2433 (k : ℕ) : ∫ a in ((k : ℝ) - r) * ϑ..((k : ℝ) + 1 - r) * ϑ, aux_sym_6129 (aux_sym_6440.aux_sym_294 (z.step a)) u
      = ϑ * aux_sym_6129 (aux_sym_6440.aux_sym_294 (z.step (((k : ℝ) + 1 - r) * ϑ))) u := by
    rw [intervalIntegral.integral_congr_ae
      (g := fun _ => aux_sym_6129 (aux_sym_6440.aux_sym_294 (z.step (((k : ℝ) + 1 - r) * ϑ))) u),
      intervalIntegral.integral_const, smul_eq_mul]
    · ring
    refine Filter.Eventually.of_forall fun a ha => ?_
    rw [Set.uIoc_of_le (by linarith)] at ha
    have hc : ⌈a / ϑ⌉ = (k : ℤ) + 1 - r := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ aux_sym_4395, div_le_iff₀ aux_sym_4395]
      push_cast
      constructor <;> linarith [ha.1, ha.2]
    rw [hm a, hc]
    push_cast
    ring_nf
  have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := fun k : ℕ => ((k : ℝ) - r) * ϑ) (n := 2 * r) (f := fun a => aux_sym_6129 (aux_sym_6440.aux_sym_294 (z.step a)) u)
    fun k _ => aux_sym_6440.measure_lem_19 z u _ _
  push_cast at hs
  rw [show (0 - (r : ℝ)) * ϑ = -(r * ϑ) by ring, show (2 * (r : ℝ) - r) * ϑ = r * ϑ by ring] at hs
  rw [← hs, Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k => ϑ * aux_sym_6129 (aux_sym_6440.aux_sym_294 (z.step (((k : ℝ) + 1 - r) * ϑ))) u)]
  exact Finset.sum_congr rfl fun k _ => aux_sym_2433 k

theorem aux_lem_14899 (aux_sym_4395 : 0 < ϑ) (hz : aux_sym_740 z R) (hr : R ≤ r * ϑ) :
    auxDef_4865 (z.aux_decl_82 ϑ 0 aux_sym_4395) ϑ (r * ϑ) := by
  simp only [auxDef_4865, aux_sym_740, aux_sym_6440.aux_eq_lem_12189, sub_zero, zero_add]
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [mul_div_assoc, show ϑ * (⌈a / ϑ⌉ / ϑ) = (⌈a / ϑ⌉ : ℝ) by field_simp, Int.ceil_intCast]
  · rw [show -(r * ϑ) / ϑ = ((-(r : ℤ) : ℤ) : ℝ) by push_cast; field_simp, Int.ceil_intCast]
    exact top_unique (hz.1 ▸ z.anti (by push_cast; linarith))
  · exact hz.2 _ (by linarith [(div_le_iff₀' aux_sym_4395).1 (Int.le_ceil (a / ϑ))])

end aux_sym_4249.aux_sym_1256.AuxNs6519
