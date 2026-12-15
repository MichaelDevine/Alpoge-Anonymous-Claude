import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



open scoped LaurentSeries

namespace SchemesCurvesNs176

lemma deriv_coeff_eq_lem_48 {F : Type} [Field F] (f : F⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative F f).coeff n = (n + 1) • f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right,
    Nat.cast_one]

lemma deriv_le_lem_14 {F : Type} [Field F] (f : F⸨X⸩) (hf : 0 ≤ f.order) :
    0 ≤ (LaurentSeries.derivative F f).order := by
  by_cases h : LaurentSeries.derivative F f = 0
  · simp [h]
  rw [HahnSeries.le_order_iff_forall h]
  intro n hn
  rw [deriv_coeff_eq_lem_48]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h1 | h1
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le h1 hf), smul_zero]
  · rw [h1, zero_smul]

lemma deriv_ne_zero_lem_36 {F : Type} [Field F] (f : F⸨X⸩) (hf : f.order = 1) :
    LaurentSeries.derivative F f ≠ 0 ∧ (LaurentSeries.derivative F f).order = 0 := by
  have coeff_ne_zero_of_val_lem : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hc : (LaurentSeries.derivative F f).coeff 0 ≠ 0 := by
    rw [deriv_coeff_eq_lem_48, zero_add, one_smul, ← hf]
    exact fun h => coeff_ne_zero_of_val_lem (HahnSeries.coeff_order_eq_zero.1 h)
  have h0 : LaurentSeries.derivative F f ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hc
  exact ⟨h0, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc)
    (deriv_le_lem_14 f (by rw [hf]; norm_num))⟩

end SchemesCurvesNs176

theorem SchemesCurvesNs176 : IsCoreArithmeticEqPred2152 := by
  intro g F _ _ C x τ hτ
  obtain ⟨j, hj⟩ := (g.val_fld_3682 F C).1 x
  have h_step_hyp_30152 : (j τ).order = 1 := ((g.val_fld_4942 F C x j hj).1 τ).1 hτ
  have hff := (g.words' F C).1
  have hmem : ∀ f, f ∈ localRing x.polynomial_rings_prop_lem_22 ↔ 0 ≤ (j f).order := fun f => (hj.2 f).symm
  have matrix_linear_mem_lem_1702 : Transcendental F τ := by
    intro halg
    obtain ⟨c, hc⟩ := hff.2 τ halg
    have h0 : (j τ).order = 0 := by
      rw [← hc, AlgHom.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.ofPowerSeries_C]
      exact HahnSeries.order_C
    omega
  refine ⟨matrix_linear_mem_lem_1702, (hmem τ).2 (by rw [h_step_hyp_30152]; norm_num), fun f hf => ?_⟩
  obtain ⟨s, hs⟩ :=
    ((g.core_arithmetic_eq_lem_11654 F C 1).2 τ matrix_linear_mem_lem_1702).1.2 (power_2 F 1 (KaehlerDifferential.D F C.field f))
  have hD :
      KaehlerDifferential.D F C.field f = s • KaehlerDifferential.D F C.field τ := by
    have h := congrArg
      (PiTensorProduct.subsingletonEquiv (R := C.field) (s := fun _ : Fin 1 => Ω[C.field⁄F]) 0) hs
    simpa [power_2] using h.symm
  refine ⟨s, ?_, hD⟩
  have hch := g.chain F C.field hff j τ 1 ⟨τ, h_step_hyp_30152⟩ matrix_linear_mem_lem_1702 one_pos
  have hds := (hch.2 f s).1 hD
  obtain ⟨core_arithmetic_exists_lem_828, h_le_hyp_3500⟩ := SchemesCurvesNs176.deriv_ne_zero_lem_36 (j τ) h_step_hyp_30152
  rw [hmem]
  by_cases hjs : j s = 0
  · rw [hjs]
    simp
  have hfd := SchemesCurvesNs176.deriv_le_lem_14 (j f) ((hmem f).1 hf)
  rw [hds, HahnSeries.order_mul hjs core_arithmetic_exists_lem_828, h_le_hyp_3500, add_zero] at hfd
  exact hfd

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
