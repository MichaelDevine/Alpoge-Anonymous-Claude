import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearIff

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical

namespace CoreArithmeticNs1580

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

theorem coeff_eq_zero_lem_272 (P : Place k F) (z : F) {i : ℤ} {f : F} (h : i < P.nat_deg_exists_lem f) : P.mvpoly_poly_tot_deg_exists_lem z i f = 0 := by
  unfold Place.mvpoly_poly_tot_deg_exists_lem; rw [if_pos h]

theorem coeff_eq_lem_110 (P : Place k F) (z f : F) (i : ℤ) : (P.sum_exists_lem_8 z f).coeff i = P.mvpoly_poly_tot_deg_exists_lem z i f := by
  have hb : BddBelow (Function.support fun i => P.mvpoly_poly_tot_deg_exists_lem z i f) := by
    refine ⟨P.nat_deg_exists_lem f, fun l hl => ?_⟩
    by_contra h
    exact hl (coeff_eq_zero_lem_272 P z (lt_of_not_ge h))
  unfold Place.sum_exists_lem_8
  rw [dif_pos hb.isWF.isPWO]

theorem prod_ne_zero_lem_6 (P : Place k F) {z : F} (hz : P.nat_deg_exists_lem z = 1) : z ≠ 0 := by
  rintro rfl; rw [P.artin_galois_eq_zero_lem_4] at hz; exact absurd hz (by norm_num)

end CoreArithmeticNs1580

open CoreArithmeticNs1580 in
theorem core_arithmetic_eq_lem_7250 : IsMatrixLinearEqPred1800 := by
  intro hC k F _ _ _ _ X P z hz
  have hM := hC.val_eq_lem_308; have hA := hC.artinGaloisDef_482; have hK := hC.val_fld_270; have hV := hC.val_fld_4816
  obtain ⟨φ, hφ, h_step_hyp_53272⟩ := hC.val_fld_4782 k F P z hz
  have hc : ∀ i f, P.mvpoly_poly_tot_deg_exists_lem z i f = (φ f).coeff i := fun i f => by rw [hφ, coeff_eq_lem_110]
  have z0 := prod_ne_zero_lem_6 P hz
  have hA' : ∀ c : k, algebraMap k (LaurentSeries k) c = HahnSeries.single 0 c := fun c => by
    first
    | rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    | rw [HahnSeries.algebraMap_apply, HahnSeries.C_apply]; rfl
    | simp [HahnSeries.C_apply]
  have c1 : ∀ i f g, P.mvpoly_poly_tot_deg_exists_lem z i (f + g) = P.mvpoly_poly_tot_deg_exists_lem z i f + P.mvpoly_poly_tot_deg_exists_lem z i g := by
    intro i f g; simp only [hc, map_add, HahnSeries.coeff_add]
  have c2 : ∀ i (c : k) f, P.mvpoly_poly_tot_deg_exists_lem z i (c • f) = c * P.mvpoly_poly_tot_deg_exists_lem z i f := by
    intro i c f
    rw [hc, hc, Algebra.smul_def, map_mul, AlgHom.commutes, hA', HahnSeries.coeff_single_mul, sub_zero]
  have matrix_linear_eq_lem_12938 : ∀ (i j : ℤ) f, P.mvpoly_poly_tot_deg_exists_lem z i (z ^ j * f) = P.mvpoly_poly_tot_deg_exists_lem z (i - j) f := by
    intro i j f
    rw [hc, hc, map_mul, map_zpow₀, h_step_hyp_53272, ← RatFunc.single_zpow, HahnSeries.coeff_single_mul, one_mul]
  have combinatoricsGraphDef_634 : ∀ i c, P.mvpoly_poly_tot_deg_exists_lem z i (algebraMap k F c) = if i = 0 then c else 0 := by
    intro i c
    rw [hc, AlgHom.commutes]
    rw [hA', HahnSeries.coeff_single]
    by_cases h : i = 0 <;> simp [h]
  have combinatoricsGraphDef_290 : ∀ i f, P.suppSumProdDef i f ↔ ∀ l < i, P.mvpoly_poly_tot_deg_exists_lem z l f = 0 := by
    intro i f
    by_cases hf : f = 0
    · subst hf
      simp only [P.matrix_linear_le_lem_2294, true_iff]
      intro l _
      rw [hc, map_zero, HahnSeries.coeff_zero]
    · rw [P.matrix_linear_iff_lem_570 hf]
      obtain ⟨h1, h2⟩ := hC.val_fld_4136 k F P z f hz hf
      constructor
      · intro h l hl; exact h1 l (by omega)
      · intro h; by_contra h'; exact h2 (h _ (by omega))
  have matrix_linear_prop_lem_1382 : ∀ f, P.suppSumProdDef 0 f → P.val f = P.mvpoly_poly_tot_deg_exists_lem z 0 f := by
    intro f hf
    have h1 := P.matrix_linear_prop_lem_254 hV hf
    have hg : P.suppSumProdDef 0 ((f - algebraMap k F (P.val f)) * z⁻¹) := by
      have hi : P.suppSumProdDef (-1) z⁻¹ := Or.inr (by rw [P.artin_galois_eq_lem_9850 hM z0, hz])
      simpa using P.matrix_linear_le_lem_176 hM h1 hi
    have he : f = (∑ i ∈ Finset.Ico (0 : ℤ) 1, algebraMap k F ((fun _ => P.val f) i) * z ^ i) +
        z ^ (1 : ℤ) * ((f - algebraMap k F (P.val f)) * z⁻¹) := by
      simp only [show Finset.Ico (0 : ℤ) 1 = {0} from rfl, Finset.sum_singleton, zpow_zero,
        mul_one, zpow_one]
      field_simp
      ring
    have := (hC.val_fld_2580 k F P z f _ 0 1 _ hz hg (by norm_num) he).2 0 (by simp)
    exact this.symm
  refine ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290, ?_, matrix_linear_prop_lem_1382, ?_, ?_, ?_⟩
  · intro i f
    have hD := (X.matrix_linear_ne_zero_lem_864 hK hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 P hz).1
    let a : Derivation ℤ F F := mvpoly_poly_val_exists_lem X (X.D z)⁻¹
    have ha : ∀ c : k, a (algebraMap k F c) = algebraMap k F ((0 : Derivation ℤ k k) c) := by
      intro c; simp [a, mvpoly_poly_val_exists_lem]
    have h := (hC.val_fld_568 k F P z a 0 hz ha).2 f i
    have h_eventually_hyp_194 : a z = 1 := by simp [a, mvpoly_poly_val_exists_lem, hD]
    have haf : a f = X.D f / X.D z := by simp [a, mvpoly_poly_val_exists_lem, div_eq_inv_mul]
    rw [haf, h_eventually_hyp_194, P.artin_galois_eq_zero_lem_10 hM] at h
    rw [h]
    simp only [Derivation.zero_apply, zero_add]
    have h_step_hyp_13106 : ∀ j : ℤ, P.mvpoly_poly_tot_deg_exists_lem z j (1 : F) = if j = 0 then 1 else 0 := fun j => by
      simpa using combinatoricsGraphDef_634 j 1
    simp only [h_step_hyp_13106, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_Icc]
    split_ifs with hh
    · simp
    · rw [coeff_eq_zero_lem_272 P z (show i + 1 < P.nat_deg_exists_lem f by omega), mul_zero]
  · intro i j f g hf hg
    have hzi : ∀ m : ℤ, P.suppSumProdDef (-m) (z ^ (-m)) := fun m => Or.inr (by rw [P.artin_galois_eq_zero_lem_668 hM z0, hz]; ring_nf; rfl)
    have e1 : ∀ (m : ℤ) h, P.mvpoly_poly_tot_deg_exists_lem z m h = P.mvpoly_poly_tot_deg_exists_lem z 0 (z ^ (-m) * h) := fun m h => by
      rw [matrix_linear_eq_lem_12938]; ring_nf
    have hf' : P.suppSumProdDef 0 (z ^ (-i) * f) := by simpa using P.matrix_linear_le_lem_176 hM (hzi i) hf
    have hg' : P.suppSumProdDef 0 (z ^ (-j) * g) := by simpa using P.matrix_linear_le_lem_176 hM (hzi j) hg
    have hfg : z ^ (-(i + j)) * (f * g) = (z ^ (-i) * f) * (z ^ (-j) * g) := by
      rw [neg_add, zpow_add₀ z0]; ring
    rw [e1 (i + j), e1 i, e1 j, hfg, ← matrix_linear_prop_lem_1382 _ hf', ← matrix_linear_prop_lem_1382 _ hg', ← matrix_linear_prop_lem_1382 _ (by simpa using P.matrix_linear_le_lem_176 hM hf' hg'),
      P.artin_galois_mem_lem_24 hM hA hK hV hf' hg']
  · intro n i q
    obtain ⟨hD, hKP⟩ := X.matrix_linear_ne_zero_lem_864 hK hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 P hz
    by_cases hq : q = 0
    · subst hq; simp [P.matrix_linear_le_lem_2294]
    · have hq' : q / X.D z ^ n ≠ 0 := div_ne_zero hq (zpow_ne_zero _ hD)
      rw [P.matrix_linear_iff_lem_570 hq, P.matrix_linear_iff_lem_570 hq', P.sum_prod_ne_zero_lem_10 hM hq (zpow_ne_zero _ hD), P.artin_galois_eq_zero_lem_668 hM hD, hKP]
      constructor <;> intro h <;> linarith
  · intro f
    exact hC.val_fld_1764 k F X P P.polynomial_rings_exists_lem_18 z f (P.matrix_linear_exists_lem_1188 hC.val_fld_3306) hz
