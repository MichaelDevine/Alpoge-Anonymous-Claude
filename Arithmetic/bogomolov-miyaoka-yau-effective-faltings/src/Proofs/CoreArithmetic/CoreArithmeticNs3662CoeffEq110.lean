import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private lemma coeff_eq_lem_110 (P : Place k F) (z f : F) (i : ℤ) :
    (P.sum_exists_lem_8 z f).coeff i = P.mvpoly_poly_tot_deg_exists_lem z i f := by
  have hsupp : (Function.support fun i => P.mvpoly_poly_tot_deg_exists_lem z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.nat_deg_exists_lem f, fun j hj => ?_⟩).isPWO
    by_contra hlt
    exact hj (by simp [Place.mvpoly_poly_tot_deg_exists_lem, lt_of_not_ge hlt])
  simp only [Place.sum_exists_lem_8, hsupp, ↓reduceDIte]

private lemma artin_galois_eq_zero_lem_10 (hC : ArtinGaloisStruct412) [MatrixLinearNs232 k F] (P : Place k F) : P.nat_deg_exists_lem (1 : F) = 0 := by
  simpa using hC k F P 1 one_ne_zero

private lemma artin_galois_eq_lem_9850 (hM : ArtinGaloisStruct316) (hC : ArtinGaloisStruct412) [MatrixLinearNs232 k F] (P : Place k F) {a : F}
    (ha : a ≠ 0) : P.nat_deg_exists_lem a⁻¹ = -P.nat_deg_exists_lem a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, artin_galois_eq_zero_lem_10 hC] at h
  omega

private lemma artin_galois_eq_lem_102 (hM : ArtinGaloisStruct316) (hC : ArtinGaloisStruct412) [MatrixLinearNs232 k F] (P : Place k F) {a : F}
    (ha : a ≠ 0) : P.nat_deg_exists_lem (-a) = P.nat_deg_exists_lem a := by
  have h1 : P.nat_deg_exists_lem (-1 : F) = 0 := by
    simpa using hC k F P (-1) (neg_ne_zero.mpr one_ne_zero)
  have h := hM k F P (-1) a (neg_ne_zero.mpr one_ne_zero) ha
  rw [neg_one_mul, h1, zero_add] at h
  exact h

private lemma matrix_linear_eq_lem_226 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) [MatrixLinearNs232 k F] (P : Place k F)
    {a : F} {c : k} (h : P.suppSumProdDef 1 (a - algebraMap k F c)) : P.val a = c := by
  have hex : ∃ c : k, P.suppSumProdDef 1 (a - algebraMap k F c) := ⟨c, h⟩
  have hc' := Classical.choose_spec hex
  have core_arithmetic_eq_lem_15176 : P.val a = Classical.choose hex := by simp only [Place.val, hex, ↓reduceDIte]
  rw [core_arithmetic_eq_lem_15176]
  set c' := Classical.choose hex
  have hneg : P.suppSumProdDef 1 (-(a - algebraMap k F c)) := by
    rcases h with h | h
    · left; rw [h, neg_zero]
    · by_cases h0 : a - algebraMap k F c = 0
      · left; rw [h0, neg_zero]
      · right; rwa [artin_galois_eq_lem_102 hM hC P h0]
  have hsum := hA k F P 1 _ _ hc' hneg
  have heq : a - algebraMap k F c' + -(a - algebraMap k F c) = algebraMap k F (c - c') := by
    rw [map_sub]; ring
  rw [heq] at hsum
  by_contra coeff_ne_zero_of_val_lem
  have hd : c - c' ≠ 0 := sub_ne_zero.mpr (Ne.symm coeff_ne_zero_of_val_lem)
  rcases hsum with h0 | h0
  · exact hd ((map_eq_zero_iff _ (algebraMap k F).injective).mp h0)
  · rw [hC k F P _ hd] at h0
    omega

private lemma artin_galois_eq_lem_2096 (hP : ArtinGaloisStruct334) [MatrixLinearNs232 k F] (P : Place k F) : P.nat_deg_exists_lem P.polynomial_rings_exists_lem_18 = 1 := by
  have hex := hP k F P
  simp only [Place.polynomial_rings_exists_lem_18, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private lemma matrix_linear_eq_lem_6048 (hE : ArtinGaloisStruct354) [MatrixLinearNs232 k F] (P : Place k F) {z : F} (hz : P.nat_deg_exists_lem z = 1)
    (i : ℤ) (f g : F) (c : k) :
    P.mvpoly_poly_tot_deg_exists_lem z i (f + g) = P.mvpoly_poly_tot_deg_exists_lem z i f + P.mvpoly_poly_tot_deg_exists_lem z i g ∧
      P.mvpoly_poly_tot_deg_exists_lem z i (algebraMap k F c * f) = c * P.mvpoly_poly_tot_deg_exists_lem z i f := by
  obtain ⟨φ, hφ, -⟩ := hE k F P z hz
  refine ⟨?_, ?_⟩
  · rw [← coeff_eq_lem_110, ← coeff_eq_lem_110, ← coeff_eq_lem_110, ← hφ, ← hφ, ← hφ, map_add,
      HahnSeries.coeff_add]
  · rw [← coeff_eq_lem_110, ← coeff_eq_lem_110, ← hφ, ← hφ, map_mul, AlgHom.commutes,
      LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private lemma core_arithmetic_eq_zero_lem_272 (hE : ArtinGaloisStruct354) [MatrixLinearNs232 k F] (P : Place k F) {z : F} (hz : P.nat_deg_exists_lem z = 1)
    (i : ℤ) : P.mvpoly_poly_tot_deg_exists_lem z i 0 = 0 := by
  have h := (matrix_linear_eq_lem_6048 hE P hz i 0 0 0).1
  rw [add_zero] at h
  simpa using h

private lemma combinatorics_graph_ne_zero_lem_260 (hE : ArtinGaloisStruct354) [MatrixLinearNs232 k F] (P : Place k F) {z : F}
    (hz : P.nat_deg_exists_lem z = 1) : z ≠ 0 := by
  rintro rfl
  obtain ⟨φ, -, h1⟩ := hE k F P 0 hz
  rw [map_zero] at h1
  have := congrArg (fun s : LaurentSeries k => s.coeff 1) h1
  simp at this

theorem core_arithmetic_eq_lem_4288 : IsArtinGaloisEqPred2008 := by
  intro hE _ hU hR hK hM hA hC _ hV hP
  refine ⟨?_, ?_, ?_⟩
  · intro k F _ _ _ _ Φ P f g c
    have hz := artin_galois_eq_lem_2096 hP P
    refine ⟨?_, ?_⟩
    · simp only [Frame.tensor_liouville_le_lem_2, add_div]
      exact (matrix_linear_eq_lem_6048 hE P hz _ _ _ 0).1
    · simp only [Frame.tensor_liouville_le_lem_2, mul_div_assoc]
      exact (matrix_linear_eq_lem_6048 hE P hz _ _ 0 c).2
  · intro k F _ _ _ _ Φ P f hf
    have hz := artin_galois_eq_lem_2096 hP P
    simp only [Frame.tensor_liouville_le_lem_2]
    rw [hK k F Φ P _ hz, neg_neg] at hf
    by_cases hg : f / Φ.D P.polynomial_rings_exists_lem_18 = 0
    · rw [hg]; exact core_arithmetic_eq_zero_lem_272 hE P hz _
    · have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun h => hg (by rw [h, zero_div])
      have hD0 : Φ.D P.polynomial_rings_exists_lem_18 ≠ 0 := fun h => hg (by rw [h, div_zero])
      have h_step_hyp_30152 : P.nat_deg_exists_lem (f / Φ.D P.polynomial_rings_exists_lem_18) = P.nat_deg_exists_lem f - P.nat_deg_exists_lem (Φ.D P.polynomial_rings_exists_lem_18) := by
        rw [div_eq_mul_inv, hM k F P _ _ core_arithmetic_eq_zero_lem_46 (inv_ne_zero hD0), artin_galois_eq_lem_9850 hM hC P hD0]; ring
      have hle : P.nat_deg_exists_lem (Φ.D P.polynomial_rings_exists_lem_18) ≤ P.nat_deg_exists_lem f := hf.resolve_left core_arithmetic_eq_zero_lem_46
      simp only [Place.mvpoly_poly_tot_deg_exists_lem]
      simp [show (-1 : ℤ) < P.nat_deg_exists_lem (f / Φ.D P.polynomial_rings_exists_lem_18) by omega]
  · intro k F _ _ _ _ Φ P z f hz hf
    have h_step_hyp_21172 := artin_galois_eq_lem_2096 hP P
    have h_step_hyp_16570 := combinatorics_graph_ne_zero_lem_260 hE P hz
    have hres : Φ.tensor_liouville_le_lem_2 P f = P.mvpoly_poly_tot_deg_exists_lem z (-1) (f / Φ.D z) := hR k F Φ P _ _ f h_step_hyp_21172 hz
    rw [hres, show f * z / Φ.D z = f / Φ.D z * z by ring]
    rw [hK k F Φ P z hz, neg_neg] at hf
    set g := f / Φ.D z with h_step_hyp_50890
    by_cases hg : g = 0
    · rw [hg, core_arithmetic_eq_zero_lem_272 hE P hz, zero_mul]
      exact (matrix_linear_eq_lem_226 hM hA hC P (c := 0) (by left; simp)).symm
    · have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun h => hg (by rw [h_step_hyp_50890, h, zero_div])
      have hD0 : Φ.D z ≠ 0 := fun h => hg (by rw [h_step_hyp_50890, h, div_zero])
      have h_step_hyp_30152 : P.nat_deg_exists_lem g = P.nat_deg_exists_lem f - P.nat_deg_exists_lem (Φ.D z) := by
        rw [h_step_hyp_50890, div_eq_mul_inv, hM k F P _ _ core_arithmetic_eq_zero_lem_46 (inv_ne_zero hD0), artin_galois_eq_lem_9850 hM hC P hD0]; ring
      have hle : P.nat_deg_exists_lem (Φ.D z) - 1 ≤ P.nat_deg_exists_lem f := hf.resolve_left core_arithmetic_eq_zero_lem_46
      have h_ne_zero_hyp_186 : P.suppSumProdDef 0 (g * z) := by
        right; rw [hM k F P _ _ hg h_step_hyp_16570, hz]; omega
      set c := P.val (g * z) with h_step_hyp_53444
      have h1 := hV k F P _ h_ne_zero_hyp_186
      rw [← h_step_hyp_53444] at h1
      have h_eq_hyp_310 : P.suppSumProdDef 0 ((g * z - algebraMap k F c) * z⁻¹) := by
        by_cases h0 : g * z - algebraMap k F c = 0
        · left; rw [h0, zero_mul]
        · right
          rw [hM k F P _ _ h0 (inv_ne_zero h_step_hyp_16570), artin_galois_eq_lem_9850 hM hC P h_step_hyp_16570, hz]
          have := h1.resolve_left h0
          omega
      have hsplit : g = (∑ i ∈ Finset.Ico (-1 : ℤ) 0, algebraMap k F ((fun _ => c) i) * z ^ i) +
          z ^ (0 : ℤ) * ((g * z - algebraMap k F c) * z⁻¹) := by
        have : Finset.Ico (-1 : ℤ) 0 = {-1} := by decide
        rw [this, Finset.sum_singleton, zpow_neg_one, zpow_zero]
        field_simp
        ring
      have := (hU k F P z g _ (-1) 0 (fun _ => c) hz h_eq_hyp_310 (by norm_num) hsplit).2 (-1)
        (by simp)
      exact this

end Arithmetic2.CoreArithmeticNs3662
