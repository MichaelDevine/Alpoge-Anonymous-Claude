import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private lemma coeff_eq_lem_23 (P : aux_sym_9762 k F) (z f : F) (i : ℤ) :
    (P.aux_decl_412 z f).coeff i = P.aux_decl_4 z i f := by
  have hsupp : (Function.support fun i => P.aux_decl_4 z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.aux_sym_61 f, fun j hj => ?_⟩).isPWO
    by_contra hlt
    exact hj (by simp [aux_sym_9762.aux_decl_4, lt_of_not_ge hlt])
  simp only [aux_sym_9762.aux_decl_412, hsupp, ↓reduceDIte]

private lemma aux_lem_603 (hC : algHomDef_173) [AuxNs699 k F] (P : aux_sym_9762 k F) : P.aux_sym_61 (1 : F) = 0 := by
  simpa using hC k F P 1 one_ne_zero

private lemma aux_eq_lem_15486 (hM : auxDef_6758) (hC : algHomDef_173) [AuxNs699 k F] (P : aux_sym_9762 k F) {a : F}
    (ha : a ≠ 0) : P.aux_sym_61 a⁻¹ = -P.aux_sym_61 a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, aux_lem_603 hC] at h
  omega

private lemma aux_sym_285 (hM : auxDef_6758) (hC : algHomDef_173) [AuxNs699 k F] (P : aux_sym_9762 k F) {a : F}
    (ha : a ≠ 0) : P.aux_sym_61 (-a) = P.aux_sym_61 a := by
  have h1 : P.aux_sym_61 (-1 : F) = 0 := by
    simpa using hC k F P (-1) (neg_ne_zero.mpr one_ne_zero)
  have h := hM k F P (-1) a (neg_ne_zero.mpr one_ne_zero) ha
  rw [neg_one_mul, h1, zero_add] at h
  exact h

private lemma aux_lem_611 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) [AuxNs699 k F] (P : aux_sym_9762 k F)
    {a : F} {c : k} (h : P.aux_decl_218 1 (a - algebraMap k F c)) : P.val a = c := by
  have hex : ∃ c : k, P.aux_decl_218 1 (a - algebraMap k F c) := ⟨c, h⟩
  have hc' := Classical.choose_spec hex
  have aux_sym_6589 : P.val a = Classical.choose hex := by simp only [aux_sym_9762.val, hex, ↓reduceDIte]
  rw [aux_sym_6589]
  set c' := Classical.choose hex
  have hneg : P.aux_decl_218 1 (-(a - algebraMap k F c)) := by
    rcases h with h | h
    · left; rw [h, neg_zero]
    · by_cases h0 : a - algebraMap k F c = 0
      · left; rw [h0, neg_zero]
      · right; rwa [aux_sym_285 hM hC P h0]
  have hsum := hA k F P 1 _ _ hc' hneg
  have heq : a - algebraMap k F c' + -(a - algebraMap k F c) = algebraMap k F (c - c') := by
    rw [map_sub]; ring
  rw [heq] at hsum
  by_contra aux_sym_8036
  have hd : c - c' ≠ 0 := sub_ne_zero.mpr (Ne.symm aux_sym_8036)
  rcases hsum with h0 | h0
  · exact hd ((map_eq_zero_iff _ (algebraMap k F).injective).mp h0)
  · rw [hC k F P _ hd] at h0
    omega

private lemma aux_eq_lem_3458 (hP : auxDef_7035) [AuxNs699 k F] (P : aux_sym_9762 k F) : P.aux_sym_61 P.aux_sym_350 = 1 := by
  have hex := hP k F P
  simp only [aux_sym_9762.aux_sym_350, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private lemma aux_eq_lem_7092 (hE : laurentAlgHomDef_11) [AuxNs699 k F] (P : aux_sym_9762 k F) {z : F} (hz : P.aux_sym_61 z = 1)
    (i : ℤ) (f g : F) (c : k) :
    P.aux_decl_4 z i (f + g) = P.aux_decl_4 z i f + P.aux_decl_4 z i g ∧
      P.aux_decl_4 z i (algebraMap k F c * f) = c * P.aux_decl_4 z i f := by
  obtain ⟨φ, hφ, -⟩ := hE k F P z hz
  refine ⟨?_, ?_⟩
  · rw [← coeff_eq_lem_23, ← coeff_eq_lem_23, ← coeff_eq_lem_23, ← hφ, ← hφ, ← hφ, map_add,
      HahnSeries.coeff_add]
  · rw [← coeff_eq_lem_23, ← coeff_eq_lem_23, ← hφ, ← hφ, map_mul, AlgHom.commutes,
      LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private lemma aux_eq_zero_lem_556 (hE : laurentAlgHomDef_11) [AuxNs699 k F] (P : aux_sym_9762 k F) {z : F} (hz : P.aux_sym_61 z = 1)
    (i : ℤ) : P.aux_decl_4 z i 0 = 0 := by
  have h := (aux_eq_lem_7092 hE P hz i 0 0 0).1
  rw [add_zero] at h
  simpa using h

private lemma aux_ne_zero_lem_585 (hE : laurentAlgHomDef_11) [AuxNs699 k F] (P : aux_sym_9762 k F) {z : F}
    (hz : P.aux_sym_61 z = 1) : z ≠ 0 := by
  rintro rfl
  obtain ⟨φ, -, h1⟩ := hE k F P 0 hz
  rw [map_zero] at h1
  have := congrArg (fun s : LaurentSeries k => s.coeff 1) h1
  simp at this

theorem aux_lem_5565 : auxDef_12625 := by
  intro hE _ hU hR hK hM hA hC _ hV hP
  refine ⟨?_, ?_, ?_⟩
  · intro k F _ _ _ _ Φ P f g c
    have hz := aux_eq_lem_3458 hP P
    refine ⟨?_, ?_⟩
    · simp only [Frame.aux_sym_81, add_div]
      exact (aux_eq_lem_7092 hE P hz _ _ _ 0).1
    · simp only [Frame.aux_sym_81, mul_div_assoc]
      exact (aux_eq_lem_7092 hE P hz _ _ 0 c).2
  · intro k F _ _ _ _ Φ P f hf
    have hz := aux_eq_lem_3458 hP P
    simp only [Frame.aux_sym_81]
    rw [hK k F Φ P _ hz, neg_neg] at hf
    by_cases hg : f / Φ.D P.aux_sym_350 = 0
    · rw [hg]; exact aux_eq_zero_lem_556 hE P hz _
    · have aux_sym_706 : f ≠ 0 := fun h => hg (by rw [h, zero_div])
      have hD0 : Φ.D P.aux_sym_350 ≠ 0 := fun h => hg (by rw [h, div_zero])
      have h_step_26621 : P.aux_sym_61 (f / Φ.D P.aux_sym_350) = P.aux_sym_61 f - P.aux_sym_61 (Φ.D P.aux_sym_350) := by
        rw [div_eq_mul_inv, hM k F P _ _ aux_sym_706 (inv_ne_zero hD0), aux_eq_lem_15486 hM hC P hD0]; ring
      have hle : P.aux_sym_61 (Φ.D P.aux_sym_350) ≤ P.aux_sym_61 f := hf.resolve_left aux_sym_706
      simp only [aux_sym_9762.aux_decl_4]
      simp [show (-1 : ℤ) < P.aux_sym_61 (f / Φ.D P.aux_sym_350) by omega]
  · intro k F _ _ _ _ Φ P z f hz hf
    have h_step_18726 := aux_eq_lem_3458 hP P
    have h_step_14590 := aux_ne_zero_lem_585 hE P hz
    have hres : Φ.aux_sym_81 P f = P.aux_decl_4 z (-1) (f / Φ.D z) := hR k F Φ P _ _ f h_step_18726 hz
    rw [hres, show f * z / Φ.D z = f / Φ.D z * z by ring]
    rw [hK k F Φ P z hz, neg_neg] at hf
    set g := f / Φ.D z with h_step_45057
    by_cases hg : g = 0
    · rw [hg, aux_eq_zero_lem_556 hE P hz, zero_mul]
      exact (aux_lem_611 hM hA hC P (c := 0) (by left; simp)).symm
    · have aux_sym_706 : f ≠ 0 := fun h => hg (by rw [h_step_45057, h, zero_div])
      have hD0 : Φ.D z ≠ 0 := fun h => hg (by rw [h_step_45057, h, div_zero])
      have h_step_26621 : P.aux_sym_61 g = P.aux_sym_61 f - P.aux_sym_61 (Φ.D z) := by
        rw [h_step_45057, div_eq_mul_inv, hM k F P _ _ aux_sym_706 (inv_ne_zero hD0), aux_eq_lem_15486 hM hC P hD0]; ring
      have hle : P.aux_sym_61 (Φ.D z) - 1 ≤ P.aux_sym_61 f := hf.resolve_left aux_sym_706
      have h_step_5611 : P.aux_decl_218 0 (g * z) := by
        right; rw [hM k F P _ _ hg h_step_14590, hz]; omega
      set c := P.val (g * z) with h_step_47321
      have h1 := hV k F P _ h_step_5611
      rw [← h_step_47321] at h1
      have h_step_1963 : P.aux_decl_218 0 ((g * z - algebraMap k F c) * z⁻¹) := by
        by_cases h0 : g * z - algebraMap k F c = 0
        · left; rw [h0, zero_mul]
        · right
          rw [hM k F P _ _ h0 (inv_ne_zero h_step_14590), aux_eq_lem_15486 hM hC P h_step_14590, hz]
          have := h1.resolve_left h0
          omega
      have hsplit : g = (∑ i ∈ Finset.Ico (-1 : ℤ) 0, algebraMap k F ((fun _ => c) i) * z ^ i) +
          z ^ (0 : ℤ) * ((g * z - algebraMap k F c) * z⁻¹) := by
        have : Finset.Ico (-1 : ℤ) 0 = {-1} := by decide
        rw [this, Finset.sum_singleton, zpow_neg_one, zpow_zero]
        field_simp
        ring
      have := (hU k F P z g _ (-1) 0 (fun _ => c) hz h_step_1963 (by norm_num) hsplit).2 (-1)
        (by simp)
      exact this

end aux_sym_5167.AuxNs6291
