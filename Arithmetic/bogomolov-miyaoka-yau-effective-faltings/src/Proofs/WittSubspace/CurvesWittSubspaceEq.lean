import Proofs.WittSubspace.CurvesInjAbsStruct6

noncomputable section

namespace Arithmetic2.MilnorWood.Curves

open NumberField Height Module Polynomial
open MatrixLinearNs110
open Arithmetic2.MilnorWood.MatrixLinearNs110

theorem witt_subspace_eq_of_fin_place_lem_52 {E : Type} [Field E] [NumberField E] {d : ℕ}
    (α : Fin d → E) (b a : E) (ha : a ≠ 0) (v : FinitePlace E) :
    combinatorics_graph_eq_lem_3162 (fun i => (α i - b) / a) v = combinatorics_graph_eq_lem_3162 α v := by
  have hva : 0 < v a := FinitePlace.pos_iff.mpr ha
  have hc : 0 ≤ (v a)⁻¹ := inv_nonneg.mpr hva.le
  have hc0 : (v a)⁻¹ ≠ 0 := inv_ne_zero hva.ne'
  have key : ∀ i j, v ((α i - b) / a - (α j - b) / a) = v (α i - α j) * (v a)⁻¹ := by
    intro i j
    rw [show (α i - b) / a - (α j - b) / a = (α i - α j) / a by ring, map_div₀, div_eq_mul_inv]
  unfold combinatorics_graph_eq_lem_3162
  simp only [key]
  simp only [← Real.iSup_mul_of_nonneg hc, ← Real.iInf_mul_of_nonneg hc]
  exact mul_div_mul_right _ _ hc0

theorem witt_subspace_lt_lem_94 : IsWittSubspaceEqPred1194 := by
  intro h_eq_hyp_7458 h_step_hyp_36616 h_step_hyp_61504 hCB h_mem_hyp_2498 h_step_hyp_48764 h_step_hyp_146 F E _ _ _ _ _ d m f α hd h_finrank_le_hyp_74 hinj hf
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos h_finrank_le_hyp_74 (by omega)
  have h_inj_hyp_20 : Function.Injective (algebraMap F E) := (algebraMap F E).injective
  have hfm : f.Monic := Polynomial.monic_of_injective h_inj_hyp_20 (by
    rw [hf]; exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (α i))
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := hfm.ne_zero
  have hroots : IsProdEqPred16 f α := by
    unfold IsProdEqPred16; rw [hfm.leadingCoeff, map_one, C_1, one_mul]; exact hf
  have hP : ∀ β : Fin d → E, Function.Injective β →
      (∏ i, ∏ j ∈ Finset.Ioi i, (β i - β j) ^ 2) ≠ 0 :=
    fun β hβ => Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
      pow_ne_zero _ (sub_ne_zero.mpr (hβ.ne (Finset.mem_Ioi.mp hj).ne))
  obtain ⟨IsPolyCoeffNatDegLePred6, hdisc⟩ := h_eq_hyp_7458 F E f d α core_arithmetic_eq_zero_lem_46 hroots
  have h_discr_abs_lt_hyp : f.discr ≠ 0 := by
    intro h
    rw [h, map_zero, hfm.leadingCoeff, map_one, one_pow, one_mul] at hdisc
    exact hP α hinj hdisc.symm
  obtain ⟨h_supp_finite_hyp_4, h_step_hyp_58940⟩ := h_mem_hyp_2498 F m f hfm (IsPolyCoeffNatDegLePred6 ▸ h_finrank_le_hyp_74) h_discr_abs_lt_hyp
  obtain ⟨h_finite_hyp_14, -⟩ := h_step_hyp_61504 F E d f α core_arithmetic_eq_zero_lem_46 hroots hinj
  have h_eq_hyp_64 := hCB E d α hd hinj
  have matrix_linear_mem_lem_1702 := (h_step_hyp_36616.2.2.1 F E).2.2
  have h_eq_hyp_322 : ∀ w ∈ {w | ¬ ArtinGaloisNs3078 f w} \ {w | ¬ IsMvpolyPolyDiscrExistsPred4 m f w}, ∃ t : F, t ≠ 0 ∧ w t < 1 ∧
      ∀ v ∈ InjSurjStruct E {w}, -Real.log (v (algebraMap F E t)) ≤ Real.log (combinatorics_graph_eq_lem_3162 α v) / m := by
    rintro w ⟨h_step_hyp_3576, hwB⟩
    simp only [Set.mem_ofPred_eq, not_not] at h_step_hyp_3576 hwB
    obtain ⟨a, b, t, g, ha, ht, hg, h_step_hyp_40776, h_le_hyp_5326⟩ := h_step_hyp_58940 w hwB
    set ι := algebraMap F E with hι
    have ha' : ι a ≠ 0 := (map_ne_zero ι).mpr ha
    have ht' : ι t ≠ 0 := (map_ne_zero ι).mpr ht
    set β : Fin d → E := fun i => (α i - ι b) / ι a with hβ
    have h_step_hyp_27810 : g.map ι = C (ι t ^ m) * ∏ i, (X - C (β i)) := by
      rw [hg, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, hf, Polynomial.prod_comp,
        IsPolyCoeffNatDegLePred6]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        sub_comp, X_comp, C_comp]
      have hfac : ∀ i, C (ι a) * X + C (ι b) - C (α i) = C (ι a) * (X - C (β i)) := by
        intro i
        have e : ι a * β i = α i - ι b := by simp only [hβ]; field_simp
        rw [mul_sub, ← C_mul, e, C_sub]; ring
      simp only [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← C_pow, ← mul_assoc, ← C_mul]
      congr 2
      rw [map_div₀, map_pow, map_pow]; field_simp
    have h_eq_hyp_3216 : (g.map ι).leadingCoeff = ι t ^ m := by
      rw [h_step_hyp_27810, leadingCoeff_mul, leadingCoeff_C,
        (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (β i)).leadingCoeff, mul_one]
    have hlc : g.leadingCoeff = t ^ m :=
      h_inj_hyp_20 (by rw [← leadingCoeff_map_of_injective h_inj_hyp_20, h_eq_hyp_3216, map_pow])
    have hg0 : g ≠ 0 := by
      intro h; rw [h, leadingCoeff_zero] at hlc; exact pow_ne_zero m ht hlc.symm
    have h_le_hyp_13788 : w t ≤ 1 := by
      have h1 := h_step_hyp_40776 g.natDegree
      rw [coeff_natDegree, hlc, map_pow] at h1
      exact (pow_le_one_iff_of_nonneg (FinitePlace.pos_iff.mpr ht).le hm0.ne').mp h1
    have h_step_hyp_9712 : IsProdEqPred16 g β := by
      unfold IsProdEqPred16; rw [hlc, map_pow]; exact h_step_hyp_27810
    obtain ⟨-, matrix_linear_eq_lem_5466⟩ := h_eq_hyp_7458 F E g d β hg0 h_step_hyp_9712
    rw [hlc, map_pow] at matrix_linear_eq_lem_5466
    have hwt : w t < 1 := by
      refine lt_of_le_of_ne h_le_hyp_13788 fun h1 =>
        h_step_hyp_3576 ⟨a, b, (a ^ f.natDegree)⁻¹, C ((t ^ m)⁻¹) * g, ha, ?_, ?_, ?_, ?_⟩
      · rw [hg, ← mul_assoc, ← C_mul]; congr 2; field_simp
      · rw [Monic, leadingCoeff_mul, leadingCoeff_C, hlc, inv_mul_cancel₀ (pow_ne_zero m ht)]
      · intro i; rw [coeff_C_mul, map_mul, map_inv₀, map_pow, h1, one_pow, inv_one, one_mul]
        exact h_step_hyp_40776 i
      · have hg1 : (C ((t ^ m)⁻¹) * g).leadingCoeff = 1 := by
          rw [leadingCoeff_mul, leadingCoeff_C, hlc, inv_mul_cancel₀ (pow_ne_zero m ht)]
        have hr1 : IsProdEqPred16 (C ((t ^ m)⁻¹) * g) β := by
          unfold IsProdEqPred16
          rw [hg1, map_one, C_1, one_mul, Polynomial.map_mul, Polynomial.map_C, h_step_hyp_27810, ← mul_assoc,
            ← C_mul, map_inv₀, map_pow, inv_mul_cancel₀ (pow_ne_zero m ht'), C_1, one_mul]
        have coeff_ne_zero_of_val_lem : C ((t ^ m)⁻¹) * g ≠ 0 := by
          intro h; rw [h, leadingCoeff_zero] at hg1; exact zero_ne_one hg1
        obtain ⟨-, core_arithmetic_eq_lem_3242⟩ := h_eq_hyp_7458 F E _ d β coeff_ne_zero_of_val_lem hr1
        rw [hg1, map_one, one_pow, one_mul] at core_arithmetic_eq_lem_3242
        have hrel : g.discr = (t ^ m) ^ (2 * d - 2) * (C ((t ^ m)⁻¹) * g).discr :=
          h_inj_hyp_20 (by rw [map_mul, core_arithmetic_eq_lem_3242, matrix_linear_eq_lem_5466, map_pow, map_pow])
        rw [hrel, map_mul, map_pow, map_pow, h1, one_pow, one_pow, one_mul] at h_le_hyp_5326
        exact h_le_hyp_5326
    refine ⟨t, ht, hwt, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    have h_exp_le_hyp_16 : ∀ i, v ((g.map ι).coeff i) ≤ 1 := fun i => by
      rw [coeff_map]; exact ((matrix_linear_mem_lem_1702 w v core_arithmetic_eq_lem_15176 _).1).mpr (h_step_hyp_40776 i)
    have h_step_hyp_8888 : IsProdEqPred16 (g.map ι) β := by
      unfold IsProdEqPred16
      rw [Algebra.algebraMap_self, Polynomial.map_id, h_eq_hyp_3216, RingHom.id_apply]; exact h_step_hyp_27810
    obtain ⟨-, h_finrank_lt_hyp_2⟩ := h_eq_hyp_7458 E E (g.map ι) d β (Polynomial.map_ne_zero hg0) h_step_hyp_8888
    simp only [Algebra.algebraMap_self, RingHom.id_apply, h_eq_hyp_3216] at h_finrank_lt_hyp_2
    have h_step_hyp_42908 : v (g.map ι).discr = 1 := by
      rw [h_finrank_lt_hyp_2, ← matrix_linear_eq_lem_5466]; exact ((matrix_linear_mem_lem_1702 w v core_arithmetic_eq_lem_15176 _).2).mpr h_le_hyp_5326
    have hiso := h_step_hyp_48764 E d (g.map ι) β v hd (Polynomial.map_ne_zero hg0) h_step_hyp_8888 h_exp_le_hyp_16 h_step_hyp_42908
    rw [h_eq_hyp_3216] at hiso
    have hαβ : combinatorics_graph_eq_lem_3162 α v = combinatorics_graph_eq_lem_3162 β v :=
      (witt_subspace_eq_of_fin_place_lem_52 α (ι b) (ι a) ha' v).symm
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
    rw [hαβ, hiso, map_pow, Real.log_inv, Real.log_pow]
    exact le_of_eq (by field_simp)
  have h_le_hyp_12154 := h_step_hyp_146 F E ({w | ¬ ArtinGaloisNs3078 f w} \ {w | ¬ IsMvpolyPolyDiscrExistsPred4 m f w})
    (fun v => Real.log (combinatorics_graph_eq_lem_3162 α v) / m) (h_finite_hyp_14.subset Set.sdiff_subset)
    (fun v => div_nonneg (Real.log_nonneg (h_eq_hyp_64.1 v)) (Nat.cast_nonneg m))
    (h_eq_hyp_64.2.1.subset fun v core_arithmetic_eq_lem_15176 => by
      rw [Function.mem_support] at core_arithmetic_eq_lem_15176
      simp only [Set.mem_ofPred_eq]
      intro h; apply core_arithmetic_eq_lem_15176; rw [h, Real.log_one, zero_div]) h_eq_hyp_322
  have hsum : (∑ᶠ v, Real.log (combinatorics_graph_eq_lem_3162 α v) / (m : ℝ)) = convex_measure_eq_lem_1400 α / m := by
    simp only [convex_measure_eq_lem_1400, div_eq_mul_inv, finsum_mul]
  rw [hsum] at h_le_hyp_12154
  have hpos : (0 : ℝ) < finrank F E := Nat.cast_pos.mpr Module.finrank_pos
  have hS : primeSum ({w | ¬ ArtinGaloisNs3078 f w} \ {w | ¬ IsMvpolyPolyDiscrExistsPred4 m f w}) ≤
      convex_measure_eq_lem_1400 α / m / finrank F E := by
    rw [le_div_iff₀ hpos]; linarith
  have hsplit : primeSum {w | ¬ ArtinGaloisNs3078 f w} =
      primeSum ({w | ¬ ArtinGaloisNs3078 f w} ∩ {w | ¬ IsMvpolyPolyDiscrExistsPred4 m f w}) +
      primeSum ({w | ¬ ArtinGaloisNs3078 f w} \ {w | ¬ IsMvpolyPolyDiscrExistsPred4 m f w}) := by
    unfold primeSum; exact (finsum_mem_inter_add_sdiff _ h_finite_hyp_14).symm
  have hAB := (h_step_hyp_36616.1 F ({w | ¬ ArtinGaloisNs3078 f w} ∩ {w | ¬ IsMvpolyPolyDiscrExistsPred4 m f w}) _).2 h_supp_finite_hyp_4
    Set.inter_subset_right
  linarith

end Arithmetic2.MilnorWood.Curves
