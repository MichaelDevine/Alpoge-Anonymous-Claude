import Proofs.NumberField.NumberFieldPlacePoly22

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs6255

open NumberField Height Module Polynomial
open aux_sym_279
open aux_sym_5167.aux_sym_7962.aux_sym_279

theorem eq_of_number_field_place_lem_8 {E : Type} [Field E] [NumberField E] {d : ℕ}
    (α : Fin d → E) (b a : E) (ha : a ≠ 0) (v : FinitePlace E) :
    aux_sym_5851 (fun i => (α i - b) / a) v = aux_sym_5851 α v := by
  have hva : 0 < v a := FinitePlace.pos_iff.mpr ha
  have hc : 0 ≤ (v a)⁻¹ := inv_nonneg.mpr hva.le
  have hc0 : (v a)⁻¹ ≠ 0 := inv_ne_zero hva.ne'
  have key : ∀ i j, v ((α i - b) / a - (α j - b) / a) = v (α i - α j) * (v a)⁻¹ := by
    intro i j
    rw [show (α i - b) / a - (α j - b) / a = (α i - α j) / a by ring, map_div₀, div_eq_mul_inv]
  unfold aux_sym_5851
  simp only [key]
  simp only [← Real.iSup_mul_of_nonneg hc, ← Real.iInf_mul_of_nonneg hc]
  exact mul_div_mul_right _ _ hc0

theorem aux_lem_17315 : auxDef_10518 := by
  intro h_step_42762 h_step_32314 h_step_54421 hCB h_step_32240 h_step_43160 h_step_109 F E _ _ _ _ _ d m f α hd h_step_23904 hinj hf
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos h_step_23904 (by omega)
  have h_step_3536 : Function.Injective (algebraMap F E) := (algebraMap F E).injective
  have hfm : f.Monic := Polynomial.monic_of_injective h_step_3536 (by
    rw [hf]; exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (α i))
  have aux_sym_706 : f ≠ 0 := hfm.ne_zero
  have hroots : polyProdDef_14 f α := by
    unfold polyProdDef_14; rw [hfm.leadingCoeff, map_one, C_1, one_mul]; exact hf
  have hP : ∀ β : Fin d → E, Function.Injective β →
      (∏ i, ∏ j ∈ Finset.Ioi i, (β i - β j) ^ 2) ≠ 0 :=
    fun β hβ => Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
      pow_ne_zero _ (sub_ne_zero.mpr (hβ.ne (Finset.mem_Ioi.mp hj).ne))
  obtain ⟨aux_sym_8921, hdisc⟩ := h_step_42762 F E f d α aux_sym_706 hroots
  have h_step_804 : f.discr ≠ 0 := by
    intro h
    rw [h, map_zero, hfm.leadingCoeff, map_one, one_pow, one_mul] at hdisc
    exact hP α hinj hdisc.symm
  obtain ⟨h_step_19817, h_step_52168⟩ := h_step_32240 F m f hfm (aux_sym_8921 ▸ h_step_23904) h_step_804
  obtain ⟨h_step_2914, -⟩ := h_step_54421 F E d f α aux_sym_706 hroots hinj
  have h_step_533 := hCB E d α hd hinj
  have aux_sym_6778 := (h_step_32314.2.2.1 F E).2.2
  have h_step_2030 : ∀ w ∈ {w | ¬ AuxNs6688 f w} \ {w | ¬ placeMvpolyPolyDef m f w}, ∃ t : F, t ≠ 0 ∧ w t < 1 ∧
      ∀ v ∈ aux_sym_325 E {w}, -Real.log (v (algebraMap F E t)) ≤ Real.log (aux_sym_5851 α v) / m := by
    rintro w ⟨h_step_3140, hwB⟩
    simp only [Set.mem_ofPred_eq, not_not] at h_step_3140 hwB
    obtain ⟨a, b, t, g, ha, ht, hg, h_step_36023, h_step_19107⟩ := h_step_52168 w hwB
    set ι := algebraMap F E with hι
    have ha' : ι a ≠ 0 := (map_ne_zero ι).mpr ha
    have ht' : ι t ≠ 0 := (map_ne_zero ι).mpr ht
    set β : Fin d → E := fun i => (α i - ι b) / ι a with hβ
    have h_step_24584 : g.map ι = C (ι t ^ m) * ∏ i, (X - C (β i)) := by
      rw [hg, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, hf, Polynomial.prod_comp,
        aux_sym_8921]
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
    have h_step_18302 : (g.map ι).leadingCoeff = ι t ^ m := by
      rw [h_step_24584, leadingCoeff_mul, leadingCoeff_C,
        (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (β i)).leadingCoeff, mul_one]
    have hlc : g.leadingCoeff = t ^ m :=
      h_step_3536 (by rw [← leadingCoeff_map_of_injective h_step_3536, h_step_18302, map_pow])
    have hg0 : g ≠ 0 := by
      intro h; rw [h, leadingCoeff_zero] at hlc; exact pow_ne_zero m ht hlc.symm
    have h_step_49973 : w t ≤ 1 := by
      have h1 := h_step_36023 g.natDegree
      rw [coeff_natDegree, hlc, map_pow] at h1
      exact (pow_le_one_iff_of_nonneg (FinitePlace.pos_iff.mpr ht).le hm0.ne').mp h1
    have h_step_8542 : polyProdDef_14 g β := by
      unfold polyProdDef_14; rw [hlc, map_pow]; exact h_step_24584
    obtain ⟨-, aux_sym_4448⟩ := h_step_42762 F E g d β hg0 h_step_8542
    rw [hlc, map_pow] at aux_sym_4448
    have hwt : w t < 1 := by
      refine lt_of_le_of_ne h_step_49973 fun h1 =>
        h_step_3140 ⟨a, b, (a ^ f.natDegree)⁻¹, C ((t ^ m)⁻¹) * g, ha, ?_, ?_, ?_, ?_⟩
      · rw [hg, ← mul_assoc, ← C_mul]; congr 2; field_simp
      · rw [Monic, leadingCoeff_mul, leadingCoeff_C, hlc, inv_mul_cancel₀ (pow_ne_zero m ht)]
      · intro i; rw [coeff_C_mul, map_mul, map_inv₀, map_pow, h1, one_pow, inv_one, one_mul]
        exact h_step_36023 i
      · have hg1 : (C ((t ^ m)⁻¹) * g).leadingCoeff = 1 := by
          rw [leadingCoeff_mul, leadingCoeff_C, hlc, inv_mul_cancel₀ (pow_ne_zero m ht)]
        have hr1 : polyProdDef_14 (C ((t ^ m)⁻¹) * g) β := by
          unfold polyProdDef_14
          rw [hg1, map_one, C_1, one_mul, Polynomial.map_mul, Polynomial.map_C, h_step_24584, ← mul_assoc,
            ← C_mul, map_inv₀, map_pow, inv_mul_cancel₀ (pow_ne_zero m ht'), C_1, one_mul]
        have aux_sym_8036 : C ((t ^ m)⁻¹) * g ≠ 0 := by
          intro h; rw [h, leadingCoeff_zero] at hg1; exact zero_ne_one hg1
        obtain ⟨-, aux_sym_1538⟩ := h_step_42762 F E _ d β aux_sym_8036 hr1
        rw [hg1, map_one, one_pow, one_mul] at aux_sym_1538
        have hrel : g.discr = (t ^ m) ^ (2 * d - 2) * (C ((t ^ m)⁻¹) * g).discr :=
          h_step_3536 (by rw [map_mul, aux_sym_1538, aux_sym_4448, map_pow, map_pow])
        rw [hrel, map_mul, map_pow, map_pow, h1, one_pow, one_pow, one_mul] at h_step_19107
        exact h_step_19107
    refine ⟨t, ht, hwt, fun v aux_sym_6589 => ?_⟩
    have h_step_8070 : ∀ i, v ((g.map ι).coeff i) ≤ 1 := fun i => by
      rw [coeff_map]; exact ((aux_sym_6778 w v aux_sym_6589 _).1).mpr (h_step_36023 i)
    have h_step_7814 : polyProdDef_14 (g.map ι) β := by
      unfold polyProdDef_14
      rw [Algebra.algebraMap_self, Polynomial.map_id, h_step_18302, RingHom.id_apply]; exact h_step_24584
    obtain ⟨-, h_step_9963⟩ := h_step_42762 E E (g.map ι) d β (Polynomial.map_ne_zero hg0) h_step_7814
    simp only [Algebra.algebraMap_self, RingHom.id_apply, h_step_18302] at h_step_9963
    have h_step_37899 : v (g.map ι).discr = 1 := by
      rw [h_step_9963, ← aux_sym_4448]; exact ((aux_sym_6778 w v aux_sym_6589 _).2).mpr h_step_19107
    have hiso := h_step_43160 E d (g.map ι) β v hd (Polynomial.map_ne_zero hg0) h_step_7814 h_step_8070 h_step_37899
    rw [h_step_18302] at hiso
    have hαβ : aux_sym_5851 α v = aux_sym_5851 β v :=
      (eq_of_number_field_place_lem_8 α (ι b) (ι a) ha' v).symm
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
    rw [hαβ, hiso, map_pow, Real.log_inv, Real.log_pow]
    exact le_of_eq (by field_simp)
  have h_step_43678 := h_step_109 F E ({w | ¬ AuxNs6688 f w} \ {w | ¬ placeMvpolyPolyDef m f w})
    (fun v => Real.log (aux_sym_5851 α v) / m) (h_step_2914.subset Set.sdiff_subset)
    (fun v => div_nonneg (Real.log_nonneg (h_step_533.1 v)) (Nat.cast_nonneg m))
    (h_step_533.2.1.subset fun v aux_sym_6589 => by
      rw [Function.mem_support] at aux_sym_6589
      simp only [Set.mem_ofPred_eq]
      intro h; apply aux_sym_6589; rw [h, Real.log_one, zero_div]) h_step_2030
  have hsum : (∑ᶠ v, Real.log (aux_sym_5851 α v) / (m : ℝ)) = aux_sym_2126 α / m := by
    simp only [aux_sym_2126, div_eq_mul_inv, finsum_mul]
  rw [hsum] at h_step_43678
  have hpos : (0 : ℝ) < finrank F E := Nat.cast_pos.mpr Module.finrank_pos
  have hS : primeSum_2 ({w | ¬ AuxNs6688 f w} \ {w | ¬ placeMvpolyPolyDef m f w}) ≤
      aux_sym_2126 α / m / finrank F E := by
    rw [le_div_iff₀ hpos]; linarith
  have hsplit : primeSum_2 {w | ¬ AuxNs6688 f w} =
      primeSum_2 ({w | ¬ AuxNs6688 f w} ∩ {w | ¬ placeMvpolyPolyDef m f w}) +
      primeSum_2 ({w | ¬ AuxNs6688 f w} \ {w | ¬ placeMvpolyPolyDef m f w}) := by
    unfold primeSum_2; exact (finsum_mem_inter_add_sdiff _ h_step_2914).symm
  have hAB := (h_step_32314.1 F ({w | ¬ AuxNs6688 f w} ∩ {w | ¬ placeMvpolyPolyDef m f w}) _).2 h_step_19817
    Set.inter_subset_right
  linarith

end aux_sym_5167.aux_sym_7962.AuxNs6255
