module

public import Proofs.Measure.MeasureIntegralTendsto3
public import Proofs.Measure.MeasurableMeasureIntegrableEq13

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
namespace aux_sym_4249.aux_sym_1256.AuxNs6519
open aux_sym_10020

variable {L : Type*} [aux_sym_7861 L] {x z : aux_sym_6440 L} {R ϑ : ℝ} {r : ℕ}

theorem aux_lem_21286 (hR : 0 ≤ R) : aux_sym_740 (0 : aux_sym_6440 L) R :=
  ⟨aux_sym_6440.aux_eq_lem_12571 (neg_nonpos.2 hR), fun _ ha => aux_sym_6440.aux_eq_lem_3421 (hR.trans_lt ha)⟩

theorem aux_le_lem_1753 (hL : aux_sym_127 L = 1) (hR : 0 ≤ R) (hx : aux_sym_740 x R) : aux_sym_2804 x ≤ R := by
  have := aux_sym_6440.aux_le_lem_8212 hx.1 hx.2
  rw [hL, mul_one] at this
  exact (abs_le_of_sq_le_sq' this hR).2

theorem aux_le_lem_3759 (hL : aux_sym_127 L = 1) (S : L) : aux_sym_2804 (aux_sym_6440.aux_sym_294 S) ≤ 1 := by
  have := aux_sym_6440.aux_sym_630 S
  rw [hL, ← aux_sym_6440.aux_eq_lem_10643, ← one_pow 2] at this
  exact (abs_le_of_sq_le_sq' this zero_le_one).2

theorem aux_le_lem_2120 (hL : aux_sym_127 L = 1) (S : L) (x : aux_sym_6440 L) : |aux_sym_6129 (aux_sym_6440.aux_sym_294 S) x| ≤ aux_sym_2804 x :=
  (aux_le_lem_2748 _ _).trans (mul_le_of_le_one_left (aux_sym_6881 x) (aux_le_lem_3759 hL S))

theorem aux_le_lem_5372 (hL : aux_sym_127 L = 1) (x : aux_sym_6440 L) : |x.aux_sym_181| ≤ aux_sym_2804 x := by
  simpa [aux_sym_6440.aux_eq_lem_4087, aux_sym_6440.aux_eq_lem_2372] using aux_le_lem_2120 hL ⊤ x

theorem sum_eq_lem_815 (aux_sym_4395 : 0 < ϑ) (hz : auxDef_4865 z ϑ (r * ϑ)) (u : aux_sym_6440 L) :
    aux_sym_6129 z u = -(r * ϑ) * u.aux_sym_181 + ϑ * ∑ v : Fin (2 * r), aux_sym_6129 (aux_sym_6440.aux_sym_294 (z.step (((v : ℕ) + 1 - r) * ϑ))) u := by
  have aux_sym_5798 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := 2 * r)
    (a := fun k : ℕ => ((k : ℝ) - r) * ϑ) fun k _ => aux_sym_6440.measure_lem_19 z u _ _
  have aux_sym_2433 : ∀ k : ℕ, ∫ a in ((k : ℝ) - r) * ϑ..(((k + 1 : ℕ) : ℝ) - r) * ϑ, aux_sym_6129 (aux_sym_6440.aux_sym_294 (z.step a)) u =
      ϑ * aux_sym_6129 (aux_sym_6440.aux_sym_294 (z.step (((k : ℝ) + 1 - r) * ϑ))) u := fun k => by
    have le : ((k : ℝ) - r) * ϑ ≤ (((k + 1 : ℕ) : ℝ) - r) * ϑ := by push_cast; nlinarith
    rw [intervalIntegral.integral_congr_ae (g := fun _ => aux_sym_6129 (aux_sym_6440.aux_sym_294 (z.step (((k : ℝ) + 1 - r) * ϑ))) u)
      (ae_of_all _ fun a ha => ?_), intervalIntegral.integral_const, smul_eq_mul]
    · push_cast; ring
    rw [Set.uIoc_of_le le] at ha
    have ceil : ⌈a / ϑ⌉ = (k : ℤ) + 1 - r := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ aux_sym_4395, div_le_iff₀ aux_sym_4395]
      push_cast at ha ⊢
      exact ⟨by linarith [ha.1], ha.2⟩
    rw [hz.1 a, ceil, mul_comm]
    push_cast
    rfl
  rw [aux_sym_6440.integral_eq_lem_85 (by positivity) hz.2.1 hz.2.2, Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k : ℕ => ϑ * aux_sym_6129 (aux_sym_6440.aux_sym_294 (z.step (((k : ℝ) + 1 - r) * ϑ))) u),
    ← Finset.sum_congr rfl fun k _ => aux_sym_2433 k, aux_sym_5798]
  congr 2 <;> push_cast <;> ring

theorem aux_lem_14899 (aux_sym_4395 : 0 < ϑ) (hz : aux_sym_740 z R) (hr : R ≤ r * ϑ) : auxDef_4865 (z.aux_decl_82 ϑ 0 aux_sym_4395) ϑ (r * ϑ) := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · simp [mul_div_cancel_left₀ _ aux_sym_4395.ne']
  · have : -(r * ϑ) / ϑ = ((-r : ℤ) : ℝ) := by push_cast; field_simp
    rw [aux_sym_6440.aux_eq_lem_12189, sub_zero, this, Int.ceil_intCast, eq_top_iff, ← hz.1]
    exact z.anti (by push_cast; linarith)
  · refine hz.2 _ ?_
    have := Int.le_ceil (a / ϑ)
    rw [div_le_iff₀ aux_sym_4395] at this
    rw [sub_zero]
    linarith

end aux_sym_4249.aux_sym_1256.AuxNs6519
