import Proofs.NumberField.NumberFieldPlaceMvpoly43
import Proofs.Prime.Coprime2

noncomputable section
namespace aux_sym_5167.AuxNs108
open Polynomial NumberField Module aux_sym_5167.One

private theorem alg_hom_eq_of_number_field_lem_6 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] {d : ℕ}
    (x₀ : F) (π : k) (u : Fin d → k) : AuxNs336 x₀ (π • u) = algebraMap k F π * AuxNs336 x₀ u := by
  have hsum : (∑ i, C ((π • u) i) * X ^ (i : ℕ)) = π • ∑ i, C (u i) * X ^ (i : ℕ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, C_mul, smul_eq_C_mul, mul_assoc]
  simp only [AuxNs336]
  rw [hsum, map_smul, map_smul, Algebra.smul_def]
  ring

private theorem aux_eq_lem_7984 {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k) (π : k) (f : MvPolynomial (Fin d) ℚ) :
    auxDef_7086 t (π • u) f = π * auxDef_7086 t u f := by
  simp only [auxDef_7086, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem eq_zero_of_number_field_mvpoly_lem {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k) (f : MvPolynomial (Fin d) ℚ)
    (h : MvPolynomial.aeval t f = 0) : auxDef_7086 t u f = 0 := by
  simp only [auxDef_7086, h, div_zero]

private theorem of_number_field_place_lem_16 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) :
    IsNonarchimedean v.1 :=
  fun x y => v.add_le x y

private theorem le_of_place_lem_102 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) (n : ℤ) :
    v (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := v.1) (by simp) (by simp) (fun a => by simp)
    (of_number_field_place_lem_16 v)

theorem aux_lem_8972 : auxDef_2090 := by
  intro hSB h_step_28077 k F _ _ _ _ _ d x₀ P w π u c e hd hx0 hx1 h_step_53634 hπ h_step_38998 hc hint
  obtain ⟨m, hm, h_step_5868⟩ := h_step_53634
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  set N : ℝ := ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)
  have aux_sym_6804 : 0 < N := zero_lt_one.trans hN1
  have h_step_3293 : ∀ z : F, 0 ≤ P z := fun z => P.1.nonneg z
  have h_step_21348 : ∀ z : k, 0 ≤ w z := fun z => w.1.nonneg z
  have aux_sym_8119 : P (AuxNs336 x₀ u) * P (algebraMap k F π) = P (AuxNs336 x₀ (π • u)) := by
    rw [alg_hom_eq_of_number_field_lem_6, map_mul, mul_comm]
  by_cases aux_sym_5293 : π = 0
  · have h0 : P (algebraMap k F π) = 0 := by simp [aux_sym_5293]
    simp only [h0, mul_zero]
    have hb : 0 ≤ min (P x₀) (P (1 - x₀)) := le_min (h_step_3293 _) (h_step_3293 _)
    exact ⟨mul_nonneg (pow_nonneg (by positivity) _) hb, fun _ _ _ _ => ⟨hb, fun _ => zero_lt_one⟩⟩
  have h_step_43558 : w π = N⁻¹ := by
    rw [(h_step_28077 k w).1 π aux_sym_5293, hπ, zpow_neg_one]
  obtain ⟨γ, hγ⟩ := h_step_38998 π
  have hbound : ∀ f ∈ listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      P.1 (algebraMap k F (auxDef_7086 (aux_sym_10132 k d x₀) (π • u) f)) ≤ 1 := by
    intro f hf
    change P _ ≤ 1
    rw [aux_eq_lem_7984, h_step_5868]
    refine pow_le_one₀ (h_step_21348 _) ?_
    by_cases ha : MvPolynomial.aeval (aux_sym_10132 k d x₀) f = 0
    · simp [eq_zero_of_number_field_mvpoly_lem _ _ _ ha]
    have h := hint f hf ha
    set L := auxDef_7086 (aux_sym_10132 k d x₀) u f
    set o : ℤ := order w ((d.factorial : k) ^ e * MvPolynomial.aeval (aux_sym_10132 k d x₀) f)
    have hL : w L ≤ N := by
      calc w L = w ((L - c * o) + c * o) := by rw [sub_add_cancel]
        _ ≤ max (w (L - c * o)) (w (c * o)) := w.add_le _ _
        _ ≤ N := by
          refine max_le (h.trans hN1.le) ?_
          rw [map_mul]
          calc w c * w (o : k) ≤ N * 1 :=
                mul_le_mul hc (le_of_place_lem_102          w o) (h_step_21348 _) aux_sym_6804.le
            _ = N := mul_one N
    rw [map_mul, h_step_43558]
    calc N⁻¹ * w L ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hL (inv_nonneg.2 aux_sym_6804.le)
      _ = 1 := inv_mul_cancel₀ aux_sym_6804.ne'
  obtain ⟨h1, h2⟩ := hSB k F P.1 d x₀ (π • u) γ hd hx0 hx1 hγ (Or.inl (of_number_field_place_lem_16 P)) hbound
  refine ⟨by rw [aux_sym_8119]; exact h1, fun q hq h_step_49406 h_step_8840 => ?_⟩
  obtain ⟨h_step_30231, h2b⟩ := h2 q hq h_step_49406 h_step_8840
  refine ⟨by rw [aux_sym_8119]; exact h_step_30231, fun hx => ?_⟩
  rw [aux_sym_8119]
  have h_step_28143 : P (d.factorial : F) = 1 :=
    aux_sym_5167.AuxNs108.aux_lem_19147 F P.1 q d.factorial hq (of_number_field_place_lem_16 P) h_step_8840
      (by rw [hq.dvd_factorial, not_le]; exact h_step_49406)
  have h_step_55489 : w (d.factorial : k) = 1 := by
    have h := h_step_5868 (d.factorial : k)
    rw [map_natCast, h_step_28143] at h
    exact (pow_eq_one_iff_of_nonneg (h_step_21348 _) hm.ne').1 h.symm
  refine h2b (N ^ m) (π * c) (one_lt_pow₀ hN1 hm.ne') ?_ ?_ hx
  · change P _ ≤ 1
    rw [h_step_5868, map_mul, h_step_43558]
    refine pow_le_one₀ (mul_nonneg (inv_nonneg.2 aux_sym_6804.le) (h_step_21348 _)) ?_
    calc N⁻¹ * w c ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hc (inv_nonneg.2 aux_sym_6804.le)
      _ = 1 := inv_mul_cancel₀ aux_sym_6804.ne'
  intro f hf ha
  have h_step_26621 : order w ((d.factorial : k) ^ e * MvPolynomial.aeval (aux_sym_10132 k d x₀) f) =
      order w (MvPolynomial.aeval (aux_sym_10132 k d x₀) f) := by
    have aux_sym_8036 : (d.factorial : k) ^ e * MvPolynomial.aeval (aux_sym_10132 k d x₀) f ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 d.factorial_ne_zero)) ha
    have aux_sym_6589 := (h_step_28077 k w).1 _ aux_sym_8036
    rw [map_mul, map_pow, h_step_55489, one_pow, one_mul, (h_step_28077 k w).1 _ ha] at aux_sym_6589
    have := zpow_right_injective₀ aux_sym_6804 hN1.ne' aux_sym_6589
    omega
  refine ⟨order w (MvPolynomial.aeval (aux_sym_10132 k d x₀) f), ?_, ?_⟩
  · change P _ = _
    rw [h_step_5868, (h_step_28077 k w).1 _ ha, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  · change P _ < 1
    have h := hint f hf ha
    rw [aux_eq_lem_7984, h_step_5868, show π * auxDef_7086 (aux_sym_10132 k d x₀) u f -
        π * c * (order w (MvPolynomial.aeval (aux_sym_10132 k d x₀) f) : k) = π * (auxDef_7086 (aux_sym_10132 k d x₀) u f -
        c * (order w ((d.factorial : k) ^ e * MvPolynomial.aeval (aux_sym_10132 k d x₀) f) : k)) by rw [h_step_26621]; ring,
      map_mul, h_step_43558]
    refine pow_lt_one₀ (mul_nonneg (inv_nonneg.2 aux_sym_6804.le) (h_step_21348 _)) ?_ hm.ne'
    calc N⁻¹ * w _ ≤ N⁻¹ * 1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 aux_sym_6804.le)
      _ = N⁻¹ := mul_one _
      _ < 1 := inv_lt_one_of_one_lt₀ hN1

end aux_sym_5167.AuxNs108
