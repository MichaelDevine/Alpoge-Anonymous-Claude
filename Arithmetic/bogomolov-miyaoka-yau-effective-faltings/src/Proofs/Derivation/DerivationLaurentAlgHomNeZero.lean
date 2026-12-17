import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

private theorem aux_ne_zero_lem_882 (P : aux_sym_9762 k F) {z : F} (hz : P.aux_sym_61 z = 1) : z ≠ 0 := by
  intro h
  rw [h, P.aux_sym_210] at hz
  exact absurd hz (by norm_num)

private theorem aux_eq_lem_11695 (hU : algHomFinsetSumDef_5) (P : aux_sym_9762 k F) {z : F} (hz : P.aux_sym_61 z = 1)
    (n i : ℤ) : P.aux_decl_4 z i (z ^ n) = if i = n then 1 else 0 := by
  have h := hU k F P z (z ^ n) 0 n (max i n + 1) (fun j => if j = n then 1 else 0) hz
    (P.aux_sym_10205 0) (by omega) (by
      rw [mul_zero, add_zero, Finset.sum_eq_single n]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hn
        exact absurd (Finset.mem_Ico.mpr ⟨le_refl n, by omega⟩) hn)
  by_cases hi : i < n
  · rw [h.1 i hi, ite_eq_right (by omega)]
  · exact h.2 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

private theorem aux_eq_zero_lem_556 (hU : algHomFinsetSumDef_5) (P : aux_sym_9762 k F) {z : F} (hz : P.aux_sym_61 z = 1)
    (i : ℤ) : P.aux_decl_4 z i 0 = 0 :=
  (hU k F P z 0 0 (i + 1) (i + 1) (fun _ => 0) hz (P.aux_sym_10205 0) le_rfl
    (by simp)).1 i (lt_add_one i)

private theorem aux_eq_zero_lem_1940 (hU : algHomFinsetSumDef_5) (hO : auxDef_5980) (P : aux_sym_9762 k F)
    {z : F} (hz : P.aux_sym_61 z = 1) (f : F) : ∃ m : ℤ, ∀ i < m, P.aux_decl_4 z i f = 0 := by
  by_cases hf : f = 0
  · exact ⟨0, fun i _ => hf ▸ aux_eq_zero_lem_556 hU P hz i⟩
  · exact ⟨P.aux_sym_61 f, (hO k F P z f hz hf).1⟩

private theorem coeff_eq_of_laurent_alg_hom_lem_7 (hU : algHomFinsetSumDef_5) (hO : auxDef_5980) (P : aux_sym_9762 k F) {z : F}
    (hz : P.aux_sym_61 z = 1) {φ : F →ₐ[k] LaurentSeries k} (hφ : ∀ f, φ f = P.aux_decl_412 z f) (f : F)
    (i : ℤ) : P.aux_decl_4 z i f = (φ f).coeff i := by
  obtain ⟨m, hm⟩ := aux_eq_zero_lem_1940 hU hO P hz f
  have h_step_35415 : (Function.support fun i => P.aux_decl_4 z i f).IsPWO := by
    refine Set.IsWF.isPWO (BddBelow.isWF ⟨m, fun j hj => ?_⟩)
    by_contra h
    exact hj (hm j (not_le.mp h))
  rw [hφ, aux_sym_9762.aux_decl_412, dite_eq_left h_step_35415]

private theorem aux_eq_lem_7072 (hH : laurentAlgHomDef_11) (hU : algHomFinsetSumDef_5) (hO : auxDef_5980) (P : aux_sym_9762 k F)
    {z : F} (hz : P.aux_sym_61 z = 1) (i : ℤ) (a b : F) :
    P.aux_decl_4 z i (a + b) = P.aux_decl_4 z i a + P.aux_decl_4 z i b := by
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  simp only [coeff_eq_of_laurent_alg_hom_lem_7 hU hO P hz hφ, map_add, HahnSeries.coeff_add]

private theorem aux_eq_lem_1153 (hH : laurentAlgHomDef_11) (hU : algHomFinsetSumDef_5) (hO : auxDef_5980) (P : aux_sym_9762 k F)
    {z : F} (hz : P.aux_sym_61 z = 1) (i : ℤ) (a b : F) :
    P.aux_decl_4 z i (a - b) = P.aux_decl_4 z i a - P.aux_decl_4 z i b := by
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  simp only [coeff_eq_of_laurent_alg_hom_lem_7 hU hO P hz hφ, map_sub, HahnSeries.coeff_sub]

private theorem alg_hom_eq_lem_190 (hH : laurentAlgHomDef_11) (hU : algHomFinsetSumDef_5) (hO : auxDef_5980)
    (P : aux_sym_9762 k F) {z : F} (hz : P.aux_sym_61 z = 1) (i : ℤ) (c : k) (a : F) :
    P.aux_decl_4 z i (algebraMap k F c * a) = c * P.aux_decl_4 z i a := by
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  simp only [coeff_eq_of_laurent_alg_hom_lem_7 hU hO P hz hφ]
  rw [map_mul, AlgHom.commutes]
  rw [LaurentSeries.algebraMap_apply]
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private theorem alg_hom_sum_eq_of_finset_lem_7 (hH : laurentAlgHomDef_11) (hU : algHomFinsetSumDef_5) (hO : auxDef_5980)
    (P : aux_sym_9762 k F) {z : F} (hz : P.aux_sym_61 z = 1) (s : Finset ℤ) (c : ℤ → k) (w : ℤ → F) (i : ℤ) :
    P.aux_decl_4 z i (∑ j ∈ s, algebraMap k F (c j) * w j) = ∑ j ∈ s, c j * P.aux_decl_4 z i (w j) := by
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_556 hU P hz]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, aux_eq_lem_7072 hH hU hO P hz,
      alg_hom_eq_lem_190 hH hU hO P hz, ih]

private theorem aux_eq_zero_lem_568 (hU : algHomFinsetSumDef_5) (hO : auxDef_5980) (P : aux_sym_9762 k F)
    {z : F} (hz : P.aux_sym_61 z = 1) {g : F} (hg : P.aux_decl_218 0 g) : P.aux_decl_4 z (-1) g = 0 := by
  by_cases hg0 : g = 0
  · rw [hg0]
    exact aux_eq_zero_lem_556 hU P hz (-1)
  · exact (hO k F P z g hz hg0).1 (-1) (by have := (P.aux_iff_lem_967 hg0).mp hg; omega)

private theorem aux_sym_1272 (hD : derivationAlgHomFinsetDef) (P : aux_sym_9762 k F) {z' : F} (hz' : P.aux_sym_61 z' = 1)
    {D' : Derivation k F F} (hD' : D' z' = 1) {f : F} (hf : f ∈ P.R) : D' f ∈ P.R :=
  (hD k F P z' (D'.restrictScalars ℤ) 0 hz' (fun c => by
      rw [Derivation.coe_restrictScalars, D'.map_algebraMap, Derivation.zero_apply,
        map_zero])).1.mpr
    (by rw [Derivation.coe_restrictScalars, hD']; exact P.R.one_mem) f hf

private theorem eq_zero_of_derivation_lem_82 (hU : algHomFinsetSumDef_5) (hD : derivationAlgHomFinsetDef) (P : aux_sym_9762 k F)
    {z' : F} (hz' : P.aux_sym_61 z' = 1) {D' : Derivation k F F} (hD' : D' z' = 1) (y : F) :
    P.aux_decl_4 z' (-1) (D' y) = 0 := by
  have h := (hD k F P z' (D'.restrictScalars ℤ) 0 hz' (fun c => by
      rw [Derivation.coe_restrictScalars, D'.map_algebraMap, Derivation.zero_apply,
        map_zero])).2 y (-1)
  simp only [Derivation.coe_restrictScalars, hD', Derivation.zero_apply,
    zero_add] at h
  rw [h]
  apply Finset.sum_eq_zero
  intro j _
  rw [← zpow_zero z', aux_eq_lem_11695 hU P hz']
  by_cases hj : j = 0
  · subst hj
    simp
  · simp [hj]

private theorem eq_zero_of_derivation_lem_17 (hU : algHomFinsetSumDef_5) (hD : derivationAlgHomFinsetDef) (P : aux_sym_9762 k F)
    {z' : F} (hz' : P.aux_sym_61 z' = 1) {D' : Derivation k F F} (hD' : D' z' = 1) (z : F) {i : ℤ}
    (hi : i ≠ -1) : P.aux_decl_4 z' (-1) (z ^ i * D' z) = 0 := by
  have : CharZero k := (inferInstance : AuxNs699 k F).fld_2218
  have aux_sym_8036 : ((i + 1 : ℤ) : k) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have h_step_27408 : ((i + 1 : ℤ) : F) ≠ 0 := by
    rw [← map_intCast (algebraMap k F)]
    exact (map_ne_zero _).mpr aux_sym_8036
  have key : z ^ i * D' z = D' ((((i + 1 : ℤ) : k)⁻¹) • z ^ (i + 1)) := by
    rw [D'.map_smul, Derivation.leibniz_zpow, add_sub_cancel_right, Algebra.smul_def, map_inv₀,
      map_intCast, zsmul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h_step_27408, one_mul]
  rw [key]
  exact eq_zero_of_derivation_lem_82 hU hD P hz' hD' _

private theorem eq_of_derivation_lem_299 (hH : laurentAlgHomDef_11) (hU : algHomFinsetSumDef_5) (hO : auxDef_5980)
    (hD : derivationAlgHomFinsetDef) (hM : auxDef_6758) (h_step_7053 : auxDef_6227) (P : aux_sym_9762 k F) {z' u : F}
    (hz' : P.aux_sym_61 z' = 1) (hu0 : u ≠ 0) (hu : P.aux_sym_61 u = 0) {D' : Derivation k F F}
    (hD' : D' z' = 1) : P.aux_decl_4 z' (-1) ((z' * u) ^ (-1 : ℤ) * D' (z' * u)) = 1 := by
  have h_step_18726 := aux_ne_zero_lem_882 P hz'
  have h_step_1129 : u ∈ P.R := (h_step_7053 k F P u).mpr (Or.inr hu.ge)
  have hdu : P.aux_decl_218 0 (D' u) := (h_step_7053 k F P _).mp (aux_sym_1272 hD P hz' hD' h_step_1129)
  have hiu : P.aux_decl_218 0 u⁻¹ := Or.inr (by rw [P.aux_eq_lem_15486 hM hu0, hu]; norm_num)
  have hreg : P.aux_decl_218 0 (D' u * u⁻¹) := by
    have := P.aux_sym_1014 hM hdu hiu
    rwa [zero_add] at this
  have heq : (z' * u) ^ (-1 : ℤ) * D' (z' * u) = z' ^ (-1 : ℤ) + D' u * u⁻¹ := by
    rw [Derivation.leibniz, hD', smul_eq_mul, smul_eq_mul, mul_one, zpow_neg_one, zpow_neg_one]
    field_simp
    ring
  rw [heq, aux_eq_lem_7072 hH hU hO P hz', aux_eq_lem_11695 hU P hz', ite_eq_left rfl,
    aux_eq_zero_lem_568 hU hO P hz' hreg, add_zero]

private theorem eq_of_derivation_lem_340 (hH : laurentAlgHomDef_11) (hU : algHomFinsetSumDef_5) (hO : auxDef_5980)
    (hD : derivationAlgHomFinsetDef) (hM : auxDef_6758) (h_step_7053 : auxDef_6227) (P : aux_sym_9762 k F) {z z' : F}
    (hz : P.aux_sym_61 z = 1) (hz' : P.aux_sym_61 z' = 1) {D' : Derivation k F F} (hD' : D' z' = 1)
    (g : F) : P.aux_decl_4 z (-1) g = P.aux_decl_4 z' (-1) (g * D' z) := by
  obtain ⟨m, hm⟩ := aux_eq_zero_lem_1940 hU hO P hz g
  obtain ⟨m', h_step_18440, h_step_17640⟩ : ∃ m' : ℤ, m' ≤ m ∧ m' ≤ -1 :=
    ⟨min m (-1), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨s, hs⟩ : ∃ s : F, s = ∑ i ∈ Finset.Ico m' 0, algebraMap k F (P.aux_decl_4 z i g) * z ^ i :=
    ⟨_, rfl⟩
  have aux_sym_9897 : ∀ i, P.aux_decl_4 z i s = if i ∈ Finset.Ico m' 0 then P.aux_decl_4 z i g else 0 := by
    intro i
    rw [hs, alg_hom_sum_eq_of_finset_lem_7 hH hU hO P hz]
    simp only [aux_eq_lem_11695 hU P hz, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
  have hh : P.aux_decl_218 0 (g - s) := by
    by_cases h0 : g - s = 0
    · exact Or.inl h0
    right
    by_contra hlt
    push Not at hlt
    apply (hO k F P z (g - s) hz h0).2
    rw [aux_eq_lem_1153 hH hU hO P hz, aux_sym_9897]
    by_cases hle : m' ≤ P.aux_sym_61 (g - s)
    · rw [ite_eq_left (Finset.mem_Ico.mpr ⟨hle, hlt⟩), sub_self]
    · rw [ite_eq_right (fun hmem => hle (Finset.mem_Ico.mp hmem).1), hm _ (by omega), sub_zero]
  have h_step_27280 : z ∈ P.R := (h_step_7053 k F P z).mpr (Or.inr (by rw [hz]; norm_num))
  have hDz : P.aux_decl_218 0 (D' z) := (h_step_7053 k F P _).mp (aux_sym_1272 hD P hz' hD' h_step_27280)
  have hreg : P.aux_decl_218 0 ((g - s) * D' z) := by
    have := P.aux_sym_1014 hM hh hDz
    rwa [zero_add] at this
  have h_step_12338 : ∀ i, P.aux_decl_4 z' (-1) (z ^ i * D' z) = if (-1 : ℤ) = i then 1 else 0 := by
    intro i
    by_cases hi : i = -1
    · subst hi
      rw [ite_eq_left rfl]
      have h_step_19906 := aux_ne_zero_lem_882 P hz'
      have h_step_18726 := aux_ne_zero_lem_882 P hz
      have hu0 : z / z' ≠ 0 := div_ne_zero h_step_18726 h_step_19906
      have hu : P.aux_sym_61 (z / z') = 0 := by rw [P.aux_eq_lem_10546 hM h_step_18726 h_step_19906, hz, hz', sub_self]
      have hzu : z' * (z / z') = z := by field_simp
      have := eq_of_derivation_lem_299 hH hU hO hD hM h_step_7053 P hz' hu0 hu hD'
      rwa [hzu] at this
    · rw [ite_eq_right (Ne.symm hi)]
      exact eq_zero_of_derivation_lem_17 hU hD P hz' hD' z hi
  have hR : g * D' z =
      (∑ i ∈ Finset.Ico m' 0, algebraMap k F (P.aux_decl_4 z i g) * (z ^ i * D' z)) +
        (g - s) * D' z := by
    have hsum : (∑ i ∈ Finset.Ico m' 0, algebraMap k F (P.aux_decl_4 z i g) * (z ^ i * D' z)) =
        s * D' z := by
      rw [hs, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    rw [hsum]
    ring
  rw [hR, aux_eq_lem_7072 hH hU hO P hz', alg_hom_sum_eq_of_finset_lem_7 hH hU hO P hz',
    aux_eq_zero_lem_568 hU hO P hz' hreg, add_zero]
  simp only [h_step_12338, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_Ico.mpr ⟨h_step_17640, by norm_num⟩)]

theorem aux_lem_27715 : auxDef_7738 := by
  intro hH hU hO hD aux_sym_9857 hFE hM _ hC h_step_7053 _ k F _ _ _ _ Φ P z z' f hz hz'
  have hnc : ∀ c : k, z' ≠ algebraMap k F c := by
    intro c hc
    by_cases h0 : c = 0
    · rw [hc, h0, map_zero, P.aux_sym_210] at hz'
      exact absurd hz' (by norm_num)
    · rw [hc, hC k F P c h0] at hz'
      exact absurd hz' (by norm_num)
  obtain ⟨D', hD'⟩ := hFE k F z' hnc
  have hΦ := aux_sym_9857 k F D' Φ.D z' hD'
  have h_step_18726 : Φ.D z ≠ 0 := Φ.aux_ne_zero_lem_598 hC hFE aux_sym_9857 P hz
  have hmul : Φ.D z = Φ.D z' * D' z := by
    conv_lhs => rw [hΦ]
    rw [Derivation.smul_apply, smul_eq_mul]
  have hDz : D' z ≠ 0 := by
    intro h
    apply h_step_18726
    rw [hmul, h, mul_zero]
  rw [eq_of_derivation_lem_340 hH hU hO hD hM h_step_7053 P hz hz' hD' (f / Φ.D z), hmul,
    div_mul_eq_mul_div, mul_div_mul_right _ _ hDz]

end aux_sym_5167.AuxNs6291
