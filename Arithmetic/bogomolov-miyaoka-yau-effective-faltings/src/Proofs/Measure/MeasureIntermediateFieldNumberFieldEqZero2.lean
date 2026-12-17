import Proofs.Measure.MeasurableMeasureIntegral46

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

theorem laurent_coeff_eq_zero_lem_2 {k : Type} [Field k] (n : ℕ) (F : k⸨X⸩) (c : k)
    (hn : (n : k) ≠ 0) (hc : c ≠ 0) (h_step_26621 : F.order = 0) (hcoeff : F.coeff 0 = c ^ n) :
    ∃ g : k⸨X⸩, g ^ n = F ∧ g.order = 0 ∧ g.coeff 0 = c := by
  have aux_sym_1930 : n ≠ 0 := by rintro rfl; simp at hn
  set P := F.powerSeriesPart with h_step_45036
  have hP : HahnSeries.ofPowerSeries ℤ k P = F := by
    rw [h_step_45036, LaurentSeries.ofPowerSeries_powerSeriesPart, h_step_26621]; simp
  have hP0 : PowerSeries.constantCoeff P = c ^ n := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h_step_45036,
      LaurentSeries.powerSeriesPart_coeff, h_step_26621]
    simpa using hcoeff
  have := IsAdicComplete.henselianRing (PowerSeries k) (Ideal.span {PowerSeries.X})
  obtain ⟨a, ha, hsub⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X})
    (Polynomial.X ^ n - Polynomial.C P) (monic_X_pow_sub_C P aux_sym_1930) (PowerSeries.C c) (by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
      simp [hP0]) (by
      apply IsUnit.map
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_natCast,
        eval_pow, eval_X, map_mul, map_pow, map_natCast, PowerSeries.constantCoeff_C]
      exact (IsUnit.mk0 _ hn).mul ((IsUnit.mk0 _ hc).pow _))
  have han : a ^ n = P := by
    have := ha; simp only [Polynomial.IsRoot, eval_sub, eval_pow, eval_X, eval_C] at this
    exact sub_eq_zero.mp this
  have ha0 : PowerSeries.constantCoeff a = c := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at hsub
    simpa [sub_eq_zero] using hsub
  refine ⟨HahnSeries.ofPowerSeries ℤ k a, ?_, ?_, ?_⟩
  · rw [← map_pow, han, hP]
  · have h := HahnSeries.order_pow (HahnSeries.ofPowerSeries ℤ k a) n
    rw [← map_pow, han, hP, h_step_26621, nsmul_eq_mul] at h
    rcases mul_eq_zero.mp h.symm with h1 | h1
    · exact absurd (by exact_mod_cast h1) aux_sym_1930
    · exact h1
  · simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply, ha0] using
      LaurentSeries.coeff_coe_powerSeries a 0

theorem aux_lem_24235 : laurentAlgHomCoeffDef := by
  intro k K K' _ _ _ _ _ _ _ n f w j c hn aux_sym_5102 hc h_step_26621 hcoeff
  obtain ⟨hw, htop, hrank⟩ := aux_sym_5102
  have aux_sym_1930 : n ≠ 0 := by rintro rfl; simp at hn
  have : FiniteDimensional K K' := Module.finite_of_finrank_pos (by omega)
  have hint : IsIntegral K w := IsIntegral.of_finite K w
  have aux_sym_2099 : minpoly K w = X ^ n - C f :=
    (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (monic_X_pow_sub_C f aux_sym_1930)
      (minpoly.dvd K w (by simp [hw])) (by
        rw [natDegree_X_pow_sub_C, ← IntermediateField.adjoin.finrank hint, htop,
          IntermediateField.finrank_top', hrank])).symm
  obtain ⟨g, hg, h_step_46016, aux_sym_8786⟩ := laurent_coeff_eq_zero_lem_2 n (j f) c hn hc h_step_26621 hcoeff
  let e : AdjoinRoot (minpoly K w) ≃ₐ[K] K' :=
    (IntermediateField.adjoinRootEquivAdjoin K hint).trans
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
  have he : e (AdjoinRoot.root _) = w := by
    simp [e, IntermediateField.adjoinRootEquivAdjoin_apply_root]
  have hr : (minpoly K w).eval₂ (j : K →+* k⸨X⸩) g = 0 := by
    rw [aux_sym_2099]; simp [hg]
  let φ : K' →+* k⸨X⸩ := (AdjoinRoot.lift (j : K →+* k⸨X⸩) g hr).comp e.symm.toRingHom
  have h_step_15997 : ∀ y, φ (algebraMap K K' y) = j y := by
    intro y
    simp [φ, AdjoinRoot.algebraMap_eq]
  have hφw : φ w = g := by
    rw [← he]; simp [φ]
  refine ⟨{ φ with commutes' := fun a => ?_ }, h_step_15997, ?_, ?_⟩
  · change φ (algebraMap k K' a) = _
    rw [IsScalarTower.algebraMap_apply k K K', h_step_15997, j.commutes]
  · change (φ w).order = 0; rw [hφw, h_step_46016]
  · change (φ w).coeff 0 = c; rw [hφw, aux_sym_8786]

end aux_sym_5167.aux_sym_7962.AuxNs1254
