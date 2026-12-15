import Proofs.CoreArithmetic.SmoothCurvePolynomialRingsStruct232

noncomputable section

namespace Arithmetic2.SmoothCurve



namespace SchemesCurvesNs282

open scoped LaurentSeries

theorem coeff_iff_lem_60 {F : Type} [Field F] (f : F⸨X⸩) :
    (∀ n : ℤ, n < 0 → f.coeff n = 0) ↔ 0 ≤ f.order := by
  constructor
  · intro h
    by_contra hlt
    replace hlt := lt_of_not_ge hlt
    have h0 := h _ hlt
    rw [HahnSeries.coeff_order_eq_zero] at h0
    subst h0
    simp at hlt
  · intro h n hn
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn h)

theorem deriv_coeff_eq_lem {F : Type} [Field F] (f : F⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative F f).coeff n = (n + 1) • f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp

theorem deriv_le_lem_20 {F : Type} [Field F] (f : F⸨X⸩) (hf : 0 ≤ f.order) :
    0 ≤ (LaurentSeries.derivative F f).order := by
  rw [← coeff_iff_lem_60] at hf ⊢
  intro n hn
  rw [deriv_coeff_eq_lem]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h | h
  · rw [hf _ h, smul_zero]
  · rw [h, zero_smul]

theorem deriv_ne_zero_lem_56 {F : Type} [Field F] [CharZero F] (f : F⸨X⸩)
    (hf : f.order = 1) : LaurentSeries.derivative F f ≠ 0 ∧
      (LaurentSeries.derivative F f).order = 0 := by
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hc : (LaurentSeries.derivative F f).coeff 0 ≠ 0 := by
    rw [deriv_coeff_eq_lem]
    have h1 : f.coeff 1 ≠ 0 := by
      rw [← hf]
      exact mt HahnSeries.coeff_order_eq_zero.mp core_arithmetic_eq_zero_lem_46
    simpa using h1
  refine ⟨HahnSeries.ne_zero_of_coeff_ne_zero hc, le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero hc) (deriv_le_lem_20 f (by rw [hf]; norm_num))⟩

theorem schemes_curves_iff_lem_216 {F : Type} [Field F] (a b : F⸨X⸩) (hb : b ≠ 0)
    (polynomial_rings_eq_lem_496 : b.order = 0) : 0 ≤ (a * b).order ↔ 0 ≤ a.order := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [HahnSeries.order_mul ha hb, polynomial_rings_eq_lem_496, add_zero]

end SchemesCurvesNs282

theorem SchemesCurvesNs282 : IsCoreArithmeticEqPred472 := by
  intro G PolynomialRingsNs922 CoreArithmeticNs812 IsMatrixLinearIffPred88 F K _ _ _ _ h_mem_hyp_2840 j t m hz ht hm s
  have h_step_hyp_31830 : IsArtinGaloisExistsPred16 F K := h_mem_hyp_2840.1
  obtain ⟨P, h_step_hyp_210, hP⟩ := (G.val_fld_996 F K).2 j
  have h_step_hyp_61058 : Over F P := h_step_hyp_210.1
  obtain ⟨A, hA, h_eq_hyp_2550⟩ : ∃ A : Subalgebra F K, ArtinGaloisStruct650 A ∧ (A : Set K) ⊆ P := by
    have polynomial_rings_iff_lem_290 := (G.val_fld_1666 F K h_step_hyp_31830 t ht).1
    rcases polynomial_rings_iff_lem_290.2.2 P h_step_hyp_61058 with h | h
    · exact ⟨_, polynomial_rings_iff_lem_290.1, h⟩
    · exact ⟨_, polynomial_rings_iff_lem_290.2.1, h⟩
  obtain ⟨z, h_mem_hyp_1534, h_step_hyp_38174, h_le_hyp_14420⟩ := IsMatrixLinearIffPred88 F K h_step_hyp_31830 A P hA h_eq_hyp_2550
  have hbij := (G.val_fld_3932 F K h_step_hyp_31830).2.2 z h_step_hyp_38174
  obtain ⟨π, hπ⟩ := hz
  obtain ⟨e, he⟩ := hbij.2 (KaehlerDifferential.D F K π)
  obtain ⟨d, hd⟩ := hbij.2 (KaehlerDifferential.D F K t)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ c : K, power_2 F m (c • KaehlerDifferential.D F K z) =
      c ^ m • power_2 F m (KaehlerDifferential.D F K z) := by
    intro c
    have := (PolynomialRingsNs922 F K h_step_hyp_31830 z m h_step_hyp_38174).2 (fun _ => c)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hch := CoreArithmeticNs812 F K h_mem_hyp_2840 j z m ⟨π, hπ⟩ h_step_hyp_38174.1 hm
  have h_step_hyp_21306 : π ∈ P := (hP π).1 (by rw [hπ]; norm_num)
  have h_step_hyp_45142 : e ∈ P := by
    have hmem : power_2 F m (KaehlerDifferential.D F K π) ∈ pluriformsOn F m (P : Set K) := by
      refine Submodule.subset_span ⟨1, P.one_mem, fun _ => π, fun _ => h_step_hyp_21306, ?_⟩
      rw [one_smul]
      rfl
    rw [← he, deriv_coeff_nat_deg_le_lem_6, h_le_hyp_14420] at hmem
    have h1 := (hP _).2 hmem
    rw [map_pow, HahnSeries.order_pow, nsmul_eq_mul] at h1
    rw [← hP]
    by_contra hneg
    replace hneg := lt_of_not_ge hneg
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    nlinarith
  obtain ⟨nat_deg_lt_fld_2, h_mem_hyp_2274⟩ := SchemesCurvesNs282.deriv_ne_zero_lem_56 (j π) hπ
  have h_eq_hyp_4440 := (hch.2 π e).1 he.symm
  have h_step_hyp_21172 : (LaurentSeries.derivative F (j z)).order = 0 := by
    have h_mem_hyp_3560 : 0 ≤ (LaurentSeries.derivative F (j z)).order :=
      SchemesCurvesNs282.deriv_le_lem_20 _ ((hP z).2 (h_eq_hyp_2550 h_mem_hyp_1534))
    have abs_exists_lem_488 : 0 ≤ (j e).order := (hP e).2 h_step_hyp_45142
    have h_le_hyp_13486 : j e ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h_eq_hyp_4440
      exact nat_deg_lt_fld_2 h_eq_hyp_4440
    rw [h_eq_hyp_4440, HahnSeries.order_mul h_le_hyp_13486 hch.1] at h_mem_hyp_2274
    omega
  have h_step_hyp_18114 := (hch.2 t d).1 hd.symm
  have h_closed_hyp_32 : {f : K | 0 ≤ (j f).order} = (P : Set K) := Set.ext hP
  have sumDef_264 : s • power_2 F m (KaehlerDifferential.D F K t) =
      (s * d ^ m) • power_2 F m (KaehlerDifferential.D F K z) := by
    rw [← hd, deriv_coeff_nat_deg_le_lem_6, smul_smul]
  have h_step_hyp_52186 : j s * LaurentSeries.derivative F (j t) ^ m =
      j (s * d ^ m) * LaurentSeries.derivative F (j z) ^ m := by
    rw [h_step_hyp_18114, map_mul, map_pow, mul_pow]
    ring
  rw [h_closed_hyp_32, sumDef_264, h_le_hyp_14420, SchemesCurvesNs282.coeff_iff_lem_60, h_step_hyp_52186,
    SchemesCurvesNs282.schemes_curves_iff_lem_216 _ _ (pow_ne_zero _ hch.1)
      (by rw [HahnSeries.order_pow, h_step_hyp_21172, smul_zero]), hP]

end Arithmetic2.SmoothCurve
