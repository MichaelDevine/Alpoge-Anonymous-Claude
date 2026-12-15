import Proofs.WittSubspace.RelativeFormCoreArithmeticModel
import Proofs.CoreArithmetic.RelativeFormCoreArithmeticLePart2

noncomputable section
namespace Arithmetic2.RelativeForm
open Polynomial NumberField Module Arithmetic2.One

private theorem witt_subspace_eq_lem_2286 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] {d : ℕ}
    (x₀ : F) (π : k) (u : Fin d → k) : MatrixLinearNs108 x₀ (π • u) = algebraMap k F π * MatrixLinearNs108 x₀ u := by
  have hsum : (∑ i, C ((π • u) i) * X ^ (i : ℕ)) = π • ∑ i, C (u i) * X ^ (i : ℕ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, C_mul, smul_eq_C_mul, mul_assoc]
  simp only [MatrixLinearNs108]
  rw [hsum, map_smul, map_smul, Algebra.smul_def]
  ring

private theorem polynomial_rings_eq_lem_3566 {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k) (π : k) (f : MvPolynomial (Fin d) ℚ) :
    polynomialRingsDef_630 t (π • u) f = π * polynomialRingsDef_630 t u f := by
  simp only [polynomialRingsDef_630, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_54 {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k) (f : MvPolynomial (Fin d) ℚ)
    (h : MvPolynomial.aeval t f = 0) : polynomialRingsDef_630 t u f = 0 := by
  simp only [polynomialRingsDef_630, h, div_zero]

private theorem witt_subspace_prop_of_fin_place_lem_14 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) :
    IsNonarchimedean v.1 :=
  fun x y => v.add_le x y

private theorem witt_subspace_le_of_fin_place_lem_104 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) (n : ℤ) :
    v (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := v.1) (by simp) (by simp) (fun a => by simp)
    (witt_subspace_prop_of_fin_place_lem_14 v)

theorem witt_subspace_eq_lem_952 : IsWittSubspaceEqPred220 := by
  intro hSB h_step_hyp_31830 k F _ _ _ _ _ d x₀ P w π u c e hd hx0 hx1 h_ideal_hyp_142 hπ h_step_hyp_44144 hc hint
  obtain ⟨m, hm, h_eq_hyp_998⟩ := h_ideal_hyp_142
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  set N : ℝ := ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)
  have val_fld_4070 : 0 < N := zero_lt_one.trans hN1
  have h_prod_le_hyp_2 : ∀ z : F, 0 ≤ P z := fun z => P.1.nonneg z
  have h_step_hyp_24090 : ∀ z : k, 0 ≤ w z := fun z => w.1.nonneg z
  have polynomial_rings_eq_lem_5442 : P (MatrixLinearNs108 x₀ u) * P (algebraMap k F π) = P (MatrixLinearNs108 x₀ (π • u)) := by
    rw [witt_subspace_eq_lem_2286, map_mul, mul_comm]
  by_cases nat_deg_lt_fld_2 : π = 0
  · have h0 : P (algebraMap k F π) = 0 := by simp [nat_deg_lt_fld_2]
    simp only [h0, mul_zero]
    have hb : 0 ≤ min (P x₀) (P (1 - x₀)) := le_min (h_prod_le_hyp_2 _) (h_prod_le_hyp_2 _)
    exact ⟨mul_nonneg (pow_nonneg (by positivity) _) hb, fun _ _ _ _ => ⟨hb, fun _ => zero_lt_one⟩⟩
  have h_val_hyp_266 : w π = N⁻¹ := by
    rw [(h_step_hyp_31830 k w).1 π nat_deg_lt_fld_2, hπ, zpow_neg_one]
  obtain ⟨γ, hγ⟩ := h_step_hyp_44144 π
  have hbound : ∀ f ∈ linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      P.1 (algebraMap k F (polynomialRingsDef_630 (coeffDef_90 k d x₀) (π • u) f)) ≤ 1 := by
    intro f hf
    change P _ ≤ 1
    rw [polynomial_rings_eq_lem_3566, h_eq_hyp_998]
    refine pow_le_one₀ (h_step_hyp_24090 _) ?_
    by_cases ha : MvPolynomial.aeval (coeffDef_90 k d x₀) f = 0
    · simp [witt_subspace_eq_zero_of_mvpoly_poly_lem_54 _ _ _ ha]
    have h := hint f hf ha
    set L := polynomialRingsDef_630 (coeffDef_90 k d x₀) u f
    set o : ℤ := order w ((d.factorial : k) ^ e * MvPolynomial.aeval (coeffDef_90 k d x₀) f)
    have hL : w L ≤ N := by
      calc w L = w ((L - c * o) + c * o) := by rw [sub_add_cancel]
        _ ≤ max (w (L - c * o)) (w (c * o)) := w.add_le _ _
        _ ≤ N := by
          refine max_le (h.trans hN1.le) ?_
          rw [map_mul]
          calc w c * w (o : k) ≤ N * 1 :=
                mul_le_mul hc (witt_subspace_le_of_fin_place_lem_104          w o) (h_step_hyp_24090 _) val_fld_4070.le
            _ = N := mul_one N
    rw [map_mul, h_val_hyp_266]
    calc N⁻¹ * w L ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hL (inv_nonneg.2 val_fld_4070.le)
      _ = 1 := inv_mul_cancel₀ val_fld_4070.ne'
  obtain ⟨h1, h2⟩ := hSB k F P.1 d x₀ (π • u) γ hd hx0 hx1 hγ (Or.inl (witt_subspace_prop_of_fin_place_lem_14 P)) hbound
  refine ⟨by rw [polynomial_rings_eq_lem_5442]; exact h1, fun q hq h_diff_hyp_96 h_eq_hyp_1520 => ?_⟩
  obtain ⟨h_step_hyp_34306, h2b⟩ := h2 q hq h_diff_hyp_96 h_eq_hyp_1520
  refine ⟨by rw [polynomial_rings_eq_lem_5442]; exact h_step_hyp_34306, fun hx => ?_⟩
  rw [polynomial_rings_eq_lem_5442]
  have h_step_hyp_31916 : P (d.factorial : F) = 1 :=
    Arithmetic2.RelativeForm.core_arithmetic_le_lem_3974 F P.1 q d.factorial hq (witt_subspace_prop_of_fin_place_lem_14 P) h_eq_hyp_1520
      (by rw [hq.dvd_factorial, not_le]; exact h_diff_hyp_96)
  have h_step_hyp_62676 : w (d.factorial : k) = 1 := by
    have h := h_eq_hyp_998 (d.factorial : k)
    rw [map_natCast, h_step_hyp_31916] at h
    exact (pow_eq_one_iff_of_nonneg (h_step_hyp_24090 _) hm.ne').1 h.symm
  refine h2b (N ^ m) (π * c) (one_lt_pow₀ hN1 hm.ne') ?_ ?_ hx
  · change P _ ≤ 1
    rw [h_eq_hyp_998, map_mul, h_val_hyp_266]
    refine pow_le_one₀ (mul_nonneg (inv_nonneg.2 val_fld_4070.le) (h_step_hyp_24090 _)) ?_
    calc N⁻¹ * w c ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hc (inv_nonneg.2 val_fld_4070.le)
      _ = 1 := inv_mul_cancel₀ val_fld_4070.ne'
  intro f hf ha
  have h_step_hyp_30152 : order w ((d.factorial : k) ^ e * MvPolynomial.aeval (coeffDef_90 k d x₀) f) =
      order w (MvPolynomial.aeval (coeffDef_90 k d x₀) f) := by
    have coeff_ne_zero_of_val_lem : (d.factorial : k) ^ e * MvPolynomial.aeval (coeffDef_90 k d x₀) f ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 d.factorial_ne_zero)) ha
    have core_arithmetic_eq_lem_15176 := (h_step_hyp_31830 k w).1 _ coeff_ne_zero_of_val_lem
    rw [map_mul, map_pow, h_step_hyp_62676, one_pow, one_mul, (h_step_hyp_31830 k w).1 _ ha] at core_arithmetic_eq_lem_15176
    have := zpow_right_injective₀ val_fld_4070 hN1.ne' core_arithmetic_eq_lem_15176
    omega
  refine ⟨order w (MvPolynomial.aeval (coeffDef_90 k d x₀) f), ?_, ?_⟩
  · change P _ = _
    rw [h_eq_hyp_998, (h_step_hyp_31830 k w).1 _ ha, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  · change P _ < 1
    have h := hint f hf ha
    rw [polynomial_rings_eq_lem_3566, h_eq_hyp_998, show π * polynomialRingsDef_630 (coeffDef_90 k d x₀) u f -
        π * c * (order w (MvPolynomial.aeval (coeffDef_90 k d x₀) f) : k) = π * (polynomialRingsDef_630 (coeffDef_90 k d x₀) u f -
        c * (order w ((d.factorial : k) ^ e * MvPolynomial.aeval (coeffDef_90 k d x₀) f) : k)) by rw [h_step_hyp_30152]; ring,
      map_mul, h_val_hyp_266]
    refine pow_lt_one₀ (mul_nonneg (inv_nonneg.2 val_fld_4070.le) (h_step_hyp_24090 _)) ?_ hm.ne'
    calc N⁻¹ * w _ ≤ N⁻¹ * 1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 val_fld_4070.le)
      _ = N⁻¹ := mul_one _
      _ < 1 := inv_lt_one_of_one_lt₀ hN1

end Arithmetic2.RelativeForm
