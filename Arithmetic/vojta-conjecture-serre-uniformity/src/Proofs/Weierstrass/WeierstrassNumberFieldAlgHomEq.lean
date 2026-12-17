module

public import Proofs.Weierstrass.WeierstrassNumberFieldAlgHom

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField WeierstrassCurve

private theorem aux_eq_lem_11570 {F K : Type} [Field F] [Field K] [Algebra F K]
    (W : WeierstrassCurve F) : aux_sym_4971 (W.baseChange K) = algebraMap F K (aux_sym_4971 W) := by
  simp [aux_sym_4971, baseChange, map_c₄, map_Δ]

private theorem aux_le_lem_5709 {K : Type} [Field K] [DecidablePred fun x : K => x = 0] (x : K) :
    AbsoluteValue.trivial (S := ℝ) x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [AbsoluteValue.trivial_apply hx]

private theorem aux_lem_5118 {K : Type} [Field K] [DecidablePred fun x : K => x = 0] :
    IsNonarchimedean (AbsoluteValue.trivial (R := K) (S := ℝ)) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  · exact (aux_le_lem_5709 _).trans
      ((AbsoluteValue.trivial_apply (S := ℝ) hx).symm.le.trans (le_max_left _ _))

private theorem aux_eq_zero_lem_1383 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    aux_sym_7900 w (0 : F) = 0 := by
  simp [aux_sym_7900]

theorem aux_lem_23715 : auxDef_8492 := by
  classical
  intro aux_sym_9549 hint hclosed F _ _ W p T ρ hΔ hp hp3 hT hρ
  have h_step_39671 : (W.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  have h_step_22640 : ρ ≠ 0 := by
    rintro rfl
    have h := hint _ AbsoluteValue.trivial _ aux_lem_5118 h_step_39671 (aux_le_lem_5709 _)
      (aux_le_lem_5709 _) (aux_le_lem_5709 _) (aux_le_lem_5709 _) p T hp hp3 hT
    rw [← hρ, map_zero, map_zero, AbsoluteValue.trivial_apply h_step_39671, one_pow] at h
    norm_num at h
  refine ⟨h_step_22640, fun w => ?_⟩
  obtain ⟨v, q, aux_sym_6589, hq, hvx⟩ := aux_sym_9549 F w
  have aux_sym_5406 (x : F) (n : ℕ) (hx : x ≠ 0) :
      v (algebraMap F _ x) ^ n = q ^ (-(n * aux_sym_7900 w x)) := by
    rw [hvx x hx, ← zpow_natCast, ← zpow_mul]
    ring_nf
  have hle (m n : ℤ) : q ^ m ≤ q ^ n ↔ m ≤ n := zpow_le_zpow_iff_right₀ hq
  have hp1 : ((p - 1 : ℕ) : ℤ) = p - 1 := by have := hp.one_le; omega
  obtain ⟨h_step_41736, h_step_37040⟩ := hclosed _ v _ aux_sym_6589 h_step_39671 p T hp hp3 hT
  rw [aux_eq_lem_11570, ← hρ] at h_step_41736 h_step_37040
  constructor
  · intro hj
    have hj1 : v (algebraMap F _ (aux_sym_4971 W)) ≤ 1 := by
      by_cases hj0 : aux_sym_4971 W = 0
      · simp [hj0]
      · rw [hvx _ hj0]
        exact zpow_le_one_of_nonpos₀ hq.le (by omega)
    have h := h_step_41736 hj1
    rw [← map_ofNat (algebraMap F (AlgebraicClosure F)) 6, aux_sym_5406 _ _ (by norm_num), hvx _ h_step_22640,
      hle] at h
    push_cast [hp1] at h
    linarith
  · intro hj
    have hj0 : aux_sym_4971 W ≠ 0 := fun h => by simp [h, aux_eq_zero_lem_1383] at hj
    rcases h_step_37040 (by rw [hvx _ hj0]; exact one_lt_zpow₀ hq (by omega)) with h | h
    · left
      rw [aux_sym_5406 _ _ hj0, hvx _ h_step_22640, hle, hp1] at h
      linarith
    · right
      rw [aux_sym_5406 _ _ h_step_22640, aux_sym_5406 _ _ hj0, ← zpow_add₀ (one_pos.trans hq).ne', ← zpow_zero q] at h
      have := zpow_right_injective₀ (one_pos.trans hq) hq.ne' h
      rw [hp1] at this
      linarith

end AuxNs3019
