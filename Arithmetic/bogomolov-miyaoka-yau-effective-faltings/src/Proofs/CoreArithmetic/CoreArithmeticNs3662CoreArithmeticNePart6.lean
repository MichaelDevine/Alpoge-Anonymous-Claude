import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

private theorem core_arithmetic_ne_zero_lem_578 (P : Place k F) {z : F} (hz : P.nat_deg_exists_lem z = 1) : z ≠ 0 := by
  intro h
  rw [h, P.artin_galois_eq_zero_lem_4] at hz
  exact absurd hz (by norm_num)

private theorem core_arithmetic_eq_lem_18098 (hU : SumStruct102) (P : Place k F) {z : F} (hz : P.nat_deg_exists_lem z = 1)
    (n i : ℤ) : P.mvpoly_poly_tot_deg_exists_lem z i (z ^ n) = if i = n then 1 else 0 := by
  have h := hU k F P z (z ^ n) 0 n (max i n + 1) (fun j => if j = n then 1 else 0) hz
    (P.matrix_linear_le_lem_2294 0) (by omega) (by
      rw [mul_zero, add_zero, Finset.sum_eq_single n]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hn
        exact absurd (Finset.mem_Ico.mpr ⟨le_refl n, by omega⟩) hn)
  by_cases hi : i < n
  · rw [h.1 i hi, ite_eq_right (by omega)]
  · exact h.2 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

private theorem core_arithmetic_eq_zero_lem_272 (hU : SumStruct102) (P : Place k F) {z : F} (hz : P.nat_deg_exists_lem z = 1)
    (i : ℤ) : P.mvpoly_poly_tot_deg_exists_lem z i 0 = 0 :=
  (hU k F P z 0 0 (i + 1) (i + 1) (fun _ => 0) hz (P.matrix_linear_le_lem_2294 0) le_rfl
    (by simp)).1 i (lt_add_one i)

private theorem core_arithmetic_eq_zero_lem_966 (hU : SumStruct102) (hO : ArtinGaloisStruct274) (P : Place k F)
    {z : F} (hz : P.nat_deg_exists_lem z = 1) (f : F) : ∃ m : ℤ, ∀ i < m, P.mvpoly_poly_tot_deg_exists_lem z i f = 0 := by
  by_cases hf : f = 0
  · exact ⟨0, fun i _ => hf ▸ core_arithmetic_eq_zero_lem_272 hU P hz i⟩
  · exact ⟨P.nat_deg_exists_lem f, (hO k F P z f hz hf).1⟩

private theorem coeff_eq_lem_498 (hU : SumStruct102) (hO : ArtinGaloisStruct274) (P : Place k F) {z : F}
    (hz : P.nat_deg_exists_lem z = 1) {φ : F →ₐ[k] LaurentSeries k} (hφ : ∀ f, φ f = P.sum_exists_lem_8 z f) (f : F)
    (i : ℤ) : P.mvpoly_poly_tot_deg_exists_lem z i f = (φ f).coeff i := by
  obtain ⟨m, hm⟩ := core_arithmetic_eq_zero_lem_966 hU hO P hz f
  have h_supp_eq_hyp_44 : (Function.support fun i => P.mvpoly_poly_tot_deg_exists_lem z i f).IsPWO := by
    refine Set.IsWF.isPWO (BddBelow.isWF ⟨m, fun j hj => ?_⟩)
    by_contra h
    exact hj (hm j (not_le.mp h))
  rw [hφ, Place.sum_exists_lem_8, dite_eq_left h_supp_eq_hyp_44]

private theorem core_arithmetic_eq_lem_11018 (hH : ArtinGaloisStruct354) (hU : SumStruct102) (hO : ArtinGaloisStruct274) (P : Place k F)
    {z : F} (hz : P.nat_deg_exists_lem z = 1) (i : ℤ) (a b : F) :
    P.mvpoly_poly_tot_deg_exists_lem z i (a + b) = P.mvpoly_poly_tot_deg_exists_lem z i a + P.mvpoly_poly_tot_deg_exists_lem z i b := by
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  simp only [coeff_eq_lem_498 hU hO P hz hφ, map_add, HahnSeries.coeff_add]

private theorem core_arithmetic_eq_lem_1614 (hH : ArtinGaloisStruct354) (hU : SumStruct102) (hO : ArtinGaloisStruct274) (P : Place k F)
    {z : F} (hz : P.nat_deg_exists_lem z = 1) (i : ℤ) (a b : F) :
    P.mvpoly_poly_tot_deg_exists_lem z i (a - b) = P.mvpoly_poly_tot_deg_exists_lem z i a - P.mvpoly_poly_tot_deg_exists_lem z i b := by
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  simp only [coeff_eq_lem_498 hU hO P hz hφ, map_sub, HahnSeries.coeff_sub]

private theorem core_arithmetic_eq_lem_12300 (hH : ArtinGaloisStruct354) (hU : SumStruct102) (hO : ArtinGaloisStruct274)
    (P : Place k F) {z : F} (hz : P.nat_deg_exists_lem z = 1) (i : ℤ) (c : k) (a : F) :
    P.mvpoly_poly_tot_deg_exists_lem z i (algebraMap k F c * a) = c * P.mvpoly_poly_tot_deg_exists_lem z i a := by
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  simp only [coeff_eq_lem_498 hU hO P hz hφ]
  rw [map_mul, AlgHom.commutes]
  rw [LaurentSeries.algebraMap_apply]
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private theorem sum_mem_lem_2170 (hH : ArtinGaloisStruct354) (hU : SumStruct102) (hO : ArtinGaloisStruct274)
    (P : Place k F) {z : F} (hz : P.nat_deg_exists_lem z = 1) (s : Finset ℤ) (c : ℤ → k) (w : ℤ → F) (i : ℤ) :
    P.mvpoly_poly_tot_deg_exists_lem z i (∑ j ∈ s, algebraMap k F (c j) * w j) = ∑ j ∈ s, c j * P.mvpoly_poly_tot_deg_exists_lem z i (w j) := by
  induction s using Finset.induction_on with
  | empty => simp [core_arithmetic_eq_zero_lem_272 hU P hz]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, core_arithmetic_eq_lem_11018 hH hU hO P hz,
      core_arithmetic_eq_lem_12300 hH hU hO P hz, ih]

private theorem core_arithmetic_eq_zero_lem_280 (hU : SumStruct102) (hO : ArtinGaloisStruct274) (P : Place k F)
    {z : F} (hz : P.nat_deg_exists_lem z = 1) {g : F} (hg : P.suppSumProdDef 0 g) : P.mvpoly_poly_tot_deg_exists_lem z (-1) g = 0 := by
  by_cases hg0 : g = 0
  · rw [hg0]
    exact core_arithmetic_eq_zero_lem_272 hU P hz (-1)
  · exact (hO k F P z g hz hg0).1 (-1) (by have := (P.matrix_linear_iff_lem_570 hg0).mp hg; omega)

private theorem core_arithmetic_mem_lem_152 (hD : SumStruct90) (P : Place k F) {z' : F} (hz' : P.nat_deg_exists_lem z' = 1)
    {D' : Derivation k F F} (hD' : D' z' = 1) {f : F} (hf : f ∈ P.R) : D' f ∈ P.R :=
  (hD k F P z' (D'.restrictScalars ℤ) 0 hz' (fun c => by
      rw [Derivation.coe_restrictScalars, D'.map_algebraMap, Derivation.zero_apply,
        map_zero])).1.mpr
    (by rw [Derivation.coe_restrictScalars, hD']; exact P.R.one_mem) f hf

private theorem core_arithmetic_eq_zero_lem_738 (hU : SumStruct102) (hD : SumStruct90) (P : Place k F)
    {z' : F} (hz' : P.nat_deg_exists_lem z' = 1) {D' : Derivation k F F} (hD' : D' z' = 1) (y : F) :
    P.mvpoly_poly_tot_deg_exists_lem z' (-1) (D' y) = 0 := by
  have h := (hD k F P z' (D'.restrictScalars ℤ) 0 hz' (fun c => by
      rw [Derivation.coe_restrictScalars, D'.map_algebraMap, Derivation.zero_apply,
        map_zero])).2 y (-1)
  simp only [Derivation.coe_restrictScalars, hD', Derivation.zero_apply,
    zero_add] at h
  rw [h]
  apply Finset.sum_eq_zero
  intro j _
  rw [← zpow_zero z', core_arithmetic_eq_lem_18098 hU P hz']
  by_cases hj : j = 0
  · subst hj
    simp
  · simp [hj]

private theorem core_arithmetic_eq_zero_lem_152 (hU : SumStruct102) (hD : SumStruct90) (P : Place k F)
    {z' : F} (hz' : P.nat_deg_exists_lem z' = 1) {D' : Derivation k F F} (hD' : D' z' = 1) (z : F) {i : ℤ}
    (hi : i ≠ -1) : P.mvpoly_poly_tot_deg_exists_lem z' (-1) (z ^ i * D' z) = 0 := by
  have : CharZero k := (inferInstance : MatrixLinearNs232 k F).val_fld_5046
  have coeff_ne_zero_of_val_lem : ((i + 1 : ℤ) : k) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have h_ne_zero_hyp_988 : ((i + 1 : ℤ) : F) ≠ 0 := by
    rw [← map_intCast (algebraMap k F)]
    exact (map_ne_zero _).mpr coeff_ne_zero_of_val_lem
  have key : z ^ i * D' z = D' ((((i + 1 : ℤ) : k)⁻¹) • z ^ (i + 1)) := by
    rw [D'.map_smul, Derivation.leibniz_zpow, add_sub_cancel_right, Algebra.smul_def, map_inv₀,
      map_intCast, zsmul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h_ne_zero_hyp_988, one_mul]
  rw [key]
  exact core_arithmetic_eq_zero_lem_738 hU hD P hz' hD' _

private theorem core_arithmetic_eq_lem_10466 (hH : ArtinGaloisStruct354) (hU : SumStruct102) (hO : ArtinGaloisStruct274)
    (hD : SumStruct90) (hM : ArtinGaloisStruct316) (h_lt_hyp_276 : ArtinGaloisStruct296) (P : Place k F) {z' u : F}
    (hz' : P.nat_deg_exists_lem z' = 1) (hu0 : u ≠ 0) (hu : P.nat_deg_exists_lem u = 0) {D' : Derivation k F F}
    (hD' : D' z' = 1) : P.mvpoly_poly_tot_deg_exists_lem z' (-1) ((z' * u) ^ (-1 : ℤ) * D' (z' * u)) = 1 := by
  have h_step_hyp_21172 := core_arithmetic_ne_zero_lem_578 P hz'
  have h_mem_hyp_98 : u ∈ P.R := (h_lt_hyp_276 k F P u).mpr (Or.inr hu.ge)
  have hdu : P.suppSumProdDef 0 (D' u) := (h_lt_hyp_276 k F P _).mp (core_arithmetic_mem_lem_152 hD P hz' hD' h_mem_hyp_98)
  have hiu : P.suppSumProdDef 0 u⁻¹ := Or.inr (by rw [P.artin_galois_eq_lem_9850 hM hu0, hu]; norm_num)
  have hreg : P.suppSumProdDef 0 (D' u * u⁻¹) := by
    have := P.matrix_linear_le_lem_176 hM hdu hiu
    rwa [zero_add] at this
  have heq : (z' * u) ^ (-1 : ℤ) * D' (z' * u) = z' ^ (-1 : ℤ) + D' u * u⁻¹ := by
    rw [Derivation.leibniz, hD', smul_eq_mul, smul_eq_mul, mul_one, zpow_neg_one, zpow_neg_one]
    field_simp
    ring
  rw [heq, core_arithmetic_eq_lem_11018 hH hU hO P hz', core_arithmetic_eq_lem_18098 hU P hz', ite_eq_left rfl,
    core_arithmetic_eq_zero_lem_280 hU hO P hz' hreg, add_zero]

private theorem core_arithmetic_eq_lem_11888 (hH : ArtinGaloisStruct354) (hU : SumStruct102) (hO : ArtinGaloisStruct274)
    (hD : SumStruct90) (hM : ArtinGaloisStruct316) (h_lt_hyp_276 : ArtinGaloisStruct296) (P : Place k F) {z z' : F}
    (hz : P.nat_deg_exists_lem z = 1) (hz' : P.nat_deg_exists_lem z' = 1) {D' : Derivation k F F} (hD' : D' z' = 1)
    (g : F) : P.mvpoly_poly_tot_deg_exists_lem z (-1) g = P.mvpoly_poly_tot_deg_exists_lem z' (-1) (g * D' z) := by
  obtain ⟨m, hm⟩ := core_arithmetic_eq_zero_lem_966 hU hO P hz g
  obtain ⟨m', h_le_hyp_5130, h_step_hyp_19938⟩ : ∃ m' : ℤ, m' ≤ m ∧ m' ≤ -1 :=
    ⟨min m (-1), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨s, hs⟩ : ∃ s : F, s = ∑ i ∈ Finset.Ico m' 0, algebraMap k F (P.mvpoly_poly_tot_deg_exists_lem z i g) * z ^ i :=
    ⟨_, rfl⟩
  have mvpoly_poly_supp_mem_lem_114 : ∀ i, P.mvpoly_poly_tot_deg_exists_lem z i s = if i ∈ Finset.Ico m' 0 then P.mvpoly_poly_tot_deg_exists_lem z i g else 0 := by
    intro i
    rw [hs, sum_mem_lem_2170 hH hU hO P hz]
    simp only [core_arithmetic_eq_lem_18098 hU P hz, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
  have hh : P.suppSumProdDef 0 (g - s) := by
    by_cases h0 : g - s = 0
    · exact Or.inl h0
    right
    by_contra hlt
    push Not at hlt
    apply (hO k F P z (g - s) hz h0).2
    rw [core_arithmetic_eq_lem_1614 hH hU hO P hz, mvpoly_poly_supp_mem_lem_114]
    by_cases hle : m' ≤ P.nat_deg_exists_lem (g - s)
    · rw [ite_eq_left (Finset.mem_Ico.mpr ⟨hle, hlt⟩), sub_self]
    · rw [ite_eq_right (fun hmem => hle (Finset.mem_Ico.mp hmem).1), hm _ (by omega), sub_zero]
  have h_mem_hyp_2100 : z ∈ P.R := (h_lt_hyp_276 k F P z).mpr (Or.inr (by rw [hz]; norm_num))
  have hDz : P.suppSumProdDef 0 (D' z) := (h_lt_hyp_276 k F P _).mp (core_arithmetic_mem_lem_152 hD P hz' hD' h_mem_hyp_2100)
  have hreg : P.suppSumProdDef 0 ((g - s) * D' z) := by
    have := P.matrix_linear_le_lem_176 hM hh hDz
    rwa [zero_add] at this
  have h_abs_hyp_36 : ∀ i, P.mvpoly_poly_tot_deg_exists_lem z' (-1) (z ^ i * D' z) = if (-1 : ℤ) = i then 1 else 0 := by
    intro i
    by_cases hi : i = -1
    · subst hi
      rw [ite_eq_left rfl]
      have h_log_hyp_186 := core_arithmetic_ne_zero_lem_578 P hz'
      have h_step_hyp_21172 := core_arithmetic_ne_zero_lem_578 P hz
      have hu0 : z / z' ≠ 0 := div_ne_zero h_step_hyp_21172 h_log_hyp_186
      have hu : P.nat_deg_exists_lem (z / z') = 0 := by rw [P.sum_prod_ne_zero_lem_10 hM h_step_hyp_21172 h_log_hyp_186, hz, hz', sub_self]
      have hzu : z' * (z / z') = z := by field_simp
      have := core_arithmetic_eq_lem_10466 hH hU hO hD hM h_lt_hyp_276 P hz' hu0 hu hD'
      rwa [hzu] at this
    · rw [ite_eq_right (Ne.symm hi)]
      exact core_arithmetic_eq_zero_lem_152 hU hD P hz' hD' z hi
  have hR : g * D' z =
      (∑ i ∈ Finset.Ico m' 0, algebraMap k F (P.mvpoly_poly_tot_deg_exists_lem z i g) * (z ^ i * D' z)) +
        (g - s) * D' z := by
    have hsum : (∑ i ∈ Finset.Ico m' 0, algebraMap k F (P.mvpoly_poly_tot_deg_exists_lem z i g) * (z ^ i * D' z)) =
        s * D' z := by
      rw [hs, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    rw [hsum]
    ring
  rw [hR, core_arithmetic_eq_lem_11018 hH hU hO P hz', sum_mem_lem_2170 hH hU hO P hz',
    core_arithmetic_eq_zero_lem_280 hU hO P hz' hreg, add_zero]
  simp only [h_abs_hyp_36, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_Ico.mpr ⟨h_step_hyp_19938, by norm_num⟩)]

theorem core_arithmetic_ne_lem_194 : IsArtinGaloisEqPred1192 := by
  intro hH hU hO hD prop_fld_2140 hFE hM _ hC h_lt_hyp_276 _ k F _ _ _ _ Φ P z z' f hz hz'
  have hnc : ∀ c : k, z' ≠ algebraMap k F c := by
    intro c hc
    by_cases h0 : c = 0
    · rw [hc, h0, map_zero, P.artin_galois_eq_zero_lem_4] at hz'
      exact absurd hz' (by norm_num)
    · rw [hc, hC k F P c h0] at hz'
      exact absurd hz' (by norm_num)
  obtain ⟨D', hD'⟩ := hFE k F z' hnc
  have hΦ := prop_fld_2140 k F D' Φ.D z' hD'
  have h_step_hyp_21172 : Φ.D z ≠ 0 := Φ.matrix_linear_ne_zero_lem_434 hC hFE prop_fld_2140 P hz
  have hmul : Φ.D z = Φ.D z' * D' z := by
    conv_lhs => rw [hΦ]
    rw [Derivation.smul_apply, smul_eq_mul]
  have hDz : D' z ≠ 0 := by
    intro h
    apply h_step_hyp_21172
    rw [hmul, h, mul_zero]
  rw [core_arithmetic_eq_lem_11888 hH hU hO hD hM h_lt_hyp_276 P hz hz' hD' (f / Φ.D z), hmul,
    div_mul_eq_mul_div, mul_div_mul_right _ _ hDz]

end Arithmetic2.CoreArithmeticNs3662
