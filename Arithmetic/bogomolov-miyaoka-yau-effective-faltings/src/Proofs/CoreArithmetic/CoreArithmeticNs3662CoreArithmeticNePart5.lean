import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

namespace CoreArithmeticNs1696

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (P : Place k F)

private theorem core_arithmetic_ne_zero_lem_578 {z : F} (hz : P.nat_deg_exists_lem z = 1) : z ≠ 0 := by
  rintro rfl
  rw [P.artin_galois_eq_zero_lem_4] at hz
  exact absurd hz (by norm_num)

private theorem core_arithmetic_prop_lem_2510 (hM : ArtinGaloisStruct316) (hC : ArtinGaloisStruct412) {z : F} (hz : P.nat_deg_exists_lem z = 1) (c : k)
    {n i : ℤ} (hi : n ≤ i) : P.suppSumProdDef n (algebraMap k F c * z ^ i) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  · refine Or.inr ?_
    rw [P.matrix_linear_eq_lem_1704 hM hC hc, P.artin_galois_eq_zero_lem_668 hM (core_arithmetic_ne_zero_lem_578 P hz), hz, mul_one]
    exact hi

private theorem core_arithmetic_prop_lem_3154 (hM : ArtinGaloisStruct316) {z g : F} (hz : P.nat_deg_exists_lem z = 1) (hg : P.suppSumProdDef 0 g) {n N : ℤ}
    (hN : n ≤ N) : P.suppSumProdDef n (z ^ N * g) := by
  have h1 : P.suppSumProdDef N (z ^ N) :=
    Or.inr (by rw [P.artin_galois_eq_zero_lem_668 hM (core_arithmetic_ne_zero_lem_578 P hz), hz, mul_one])
  exact P.sum_mem_lem_1812 hN (by simpa using P.matrix_linear_le_lem_176 hM h1 hg)

private theorem sum_mem_lem_692 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) {z g : F} (hz : P.nat_deg_exists_lem z = 1)
    (c : ℤ → k) (hg : P.suppSumProdDef 0 g) {m N : ℤ} (hmN : m ≤ N) :
    P.suppSumProdDef m ((∑ i ∈ Finset.Ico m N, algebraMap k F (c i) * z ^ i) + z ^ N * g) :=
  hA k F P m _ _ (P.sum_mem_lem_1008 hA _ m _ fun i hi =>
      core_arithmetic_prop_lem_2510 P hM hC hz (c i) (Finset.mem_Ico.mp hi).1)
    (core_arithmetic_prop_lem_3154 P hM hz hg hmN)

private theorem sum_eq_zero_lem_124 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) {z g : F}
    (hz : P.nat_deg_exists_lem z = 1) (c : ℤ → k) (hg : P.suppSumProdDef 0 g) (n : ℕ) :
    ∀ m N : ℤ, N - m = n →
      (∑ i ∈ Finset.Ico m N, algebraMap k F (c i) * z ^ i) + z ^ N * g = 0 →
      ∀ i ∈ Finset.Ico m N, c i = 0 := by
  have h_step_hyp_21172 := core_arithmetic_ne_zero_lem_578 P hz
  induction n with
  | zero =>
    intro m N hn _ i hi
    rw [Finset.mem_Ico] at hi
    omega
  | succ n ih =>
    intro m N hn hsum
    have hmN : m < N := by omega
    rw [← Finset.insert_Ico_add_one_left_eq_Ico hmN, Finset.sum_insert (by simp),
      add_assoc] at hsum
    have h_prod_mem_hyp_4 := sum_mem_lem_692 P hM hA hC hz c hg (show m + 1 ≤ N by omega)
    have abs_eq_lem_1044 : c m = 0 := by
      by_contra hc
      have h1 := eq_neg_of_add_eq_zero_left hsum
      have h2 := P.matrix_linear_eq_lem_9004 hM h_prod_mem_hyp_4
      rw [← h1] at h2
      have coeff_ne_zero_of_val_lem : algebraMap k F (c m) * z ^ m ≠ 0 :=
        mul_ne_zero ((map_ne_zero _).mpr hc) (zpow_ne_zero _ h_step_hyp_21172)
      rw [P.matrix_linear_iff_lem_570 coeff_ne_zero_of_val_lem, P.matrix_linear_eq_lem_1704 hM hC hc, P.artin_galois_eq_zero_lem_668 hM h_step_hyp_21172, hz] at h2
      omega
    rw [abs_eq_lem_1044, map_zero, zero_mul, zero_add] at hsum
    intro i hi
    by_cases core_arithmetic_eq_of_has_deriv_lem : i = m
    · rw [core_arithmetic_eq_of_has_deriv_lem]
      exact abs_eq_lem_1044
    · exact ih (m + 1) N (by omega) hsum i (by rw [Finset.mem_Ico] at hi ⊢; omega)

private theorem sum_mem_lem_672 (hM : ArtinGaloisStruct316) (hV : ArtinGaloisStruct298) {z : F}
    (hz : P.nat_deg_exists_lem z = 1) (f : F) (n : ℕ) :
    P.suppSumProdDef 0 (P.norm_exists_of_submodule_lem z f n) ∧
      f = (∑ i ∈ Finset.Ico (P.nat_deg_exists_lem f) (P.nat_deg_exists_lem f + n), algebraMap k F (P.mvpoly_poly_tot_deg_exists_lem z i f) * z ^ i) +
        z ^ (P.nat_deg_exists_lem f + n) * P.norm_exists_of_submodule_lem z f n := by
  have h_step_hyp_21172 := core_arithmetic_ne_zero_lem_578 P hz
  induction n with
  | zero =>
    have hr : P.norm_exists_of_submodule_lem z f 0 = f * z ^ (-P.nat_deg_exists_lem f) := rfl
    refine ⟨?_, ?_⟩
    · by_cases hf : f = 0
      · exact Or.inl (by rw [hr, hf, zero_mul])
      · refine Or.inr ?_
        rw [hr, hM k F P _ _ hf (zpow_ne_zero _ h_step_hyp_21172), P.artin_galois_eq_zero_lem_668 hM h_step_hyp_21172, hz]
        omega
    · rw [hr, Nat.cast_zero, add_zero, Finset.Ico_self, Finset.sum_empty, zero_add, zpow_neg,
        mul_comm f, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ h_step_hyp_21172), one_mul]
  | succ n ih =>
    obtain ⟨h0, hf⟩ := ih
    have hr : P.norm_exists_of_submodule_lem z f (n + 1) =
        (P.norm_exists_of_submodule_lem z f n - algebraMap k F (P.val (P.norm_exists_of_submodule_lem z f n))) / z := rfl
    have h_step_hyp_40776 : P.mvpoly_poly_tot_deg_exists_lem z (P.nat_deg_exists_lem f + n) f = P.val (P.norm_exists_of_submodule_lem z f n) := by
      have hn : ¬P.nat_deg_exists_lem f + n < P.nat_deg_exists_lem f := by omega
      unfold Place.mvpoly_poly_tot_deg_exists_lem
      simp only [hn, ↓reduceIte]
      congr 2
      omega
    refine ⟨?_, ?_⟩
    · rw [hr, div_eq_mul_inv]
      have hi : P.suppSumProdDef (-1) z⁻¹ := Or.inr (by rw [P.artin_galois_eq_lem_9850 hM h_step_hyp_21172, hz])
      simpa using P.matrix_linear_le_lem_176 hM (P.matrix_linear_prop_lem_254 hV h0) hi
    · rw [Nat.cast_succ, ← add_assoc,
        ← Finset.insert_Ico_right_eq_Ico_add_one (by omega : P.nat_deg_exists_lem f ≤ P.nat_deg_exists_lem f + n),
        Finset.sum_insert Finset.right_notMem_Ico, h_step_hyp_40776, hr, zpow_add_one₀ h_step_hyp_21172]
      conv_lhs => rw [hf]
      field_simp
      ring

private theorem analytic_norm_exists_lem (hM : ArtinGaloisStruct316) (hV : ArtinGaloisStruct298) {z f : F}
    (hz : P.nat_deg_exists_lem z = 1) (hf : f ≠ 0) {m : ℤ} (hm : m ≤ P.nat_deg_exists_lem f) (N : ℤ) :
    ∃ g, P.suppSumProdDef 0 g ∧
      f = (∑ i ∈ Finset.Ico m N, algebraMap k F (P.mvpoly_poly_tot_deg_exists_lem z i f) * z ^ i) + z ^ N * g := by
  have h_step_hyp_21172 := core_arithmetic_ne_zero_lem_578 P hz
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ i < P.nat_deg_exists_lem f, P.mvpoly_poly_tot_deg_exists_lem z i f = 0 := fun i hi => by
    unfold Place.mvpoly_poly_tot_deg_exists_lem
    simp only [hi, ↓reduceIte]
  by_cases hN : N ≤ P.nat_deg_exists_lem f
  · refine ⟨f * z ^ (-N), Or.inr ?_, ?_⟩
    · rw [hM k F P _ _ hf (zpow_ne_zero _ h_step_hyp_21172), P.artin_galois_eq_zero_lem_668 hM h_step_hyp_21172, hz]
      omega
    · rw [Finset.sum_eq_zero fun i hi => by
          rw [polynomial_rings_le_of_mvpoly_poly_lem_152 i (by rw [Finset.mem_Ico] at hi; omega), map_zero, zero_mul],
        zero_add, zpow_neg, mul_comm f, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ h_step_hyp_21172),
        one_mul]
  · obtain ⟨h0, matrix_linear_eq_lem_5150⟩ := sum_mem_lem_672 P hM hV hz f (N - P.nat_deg_exists_lem f).toNat
    have hN' : P.nat_deg_exists_lem f + ((N - P.nat_deg_exists_lem f).toNat : ℤ) = N := by omega
    rw [hN'] at matrix_linear_eq_lem_5150
    refine ⟨_, h0, ?_⟩
    rw [← Finset.sum_subset (Finset.Ico_subset_Ico_left hm) fun i hi hi' => by
      rw [polynomial_rings_le_of_mvpoly_poly_lem_152 i (by rw [Finset.mem_Ico] at hi hi'; omega), map_zero, zero_mul]]
    exact matrix_linear_eq_lem_5150

private theorem abs_eq_zero_lem_202 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (hV : ArtinGaloisStruct298) (z : F) (n : ℕ) :
    P.norm_exists_of_submodule_lem z 0 n = 0 := by
  induction n with
  | zero => exact zero_mul _
  | succ n ih =>
    have hr : P.norm_exists_of_submodule_lem z 0 (n + 1) =
        (P.norm_exists_of_submodule_lem z 0 n - algebraMap k F (P.val (P.norm_exists_of_submodule_lem z 0 n))) / z := rfl
    have core_arithmetic_eq_lem_15176 : P.val (0 : F) = 0 := by
      simpa using P.val_iff_lem_102 hM hA hC hV (0 : k)
    rw [hr, ih, core_arithmetic_eq_lem_15176, map_zero, sub_zero, zero_div]

end CoreArithmeticNs1696

theorem core_arithmetic_eq_lem_13284 : IsArtinGaloisEqPred872 := by
  intro hM hA hC _ hV _
  refine ⟨?_, ?_⟩
  · intro k F _ _ _ _ P z f hz hf
    refine ⟨fun i hi => by unfold Place.mvpoly_poly_tot_deg_exists_lem; simp only [hi, ↓reduceIte], ?_⟩
    unfold Place.mvpoly_poly_tot_deg_exists_lem
    simp only [lt_irrefl, ↓reduceIte, sub_self, Int.toNat_zero]
    intro core_arithmetic_eq_lem_15176
    have h0 := (CoreArithmeticNs1696.sum_mem_lem_672 P hM hV hz f 0).1
    have h1 := P.matrix_linear_prop_lem_254 hV h0
    rw [core_arithmetic_eq_lem_15176, map_zero, sub_zero] at h1
    have h_step_hyp_21172 := CoreArithmeticNs1696.core_arithmetic_ne_zero_lem_578 P hz
    have hr : P.norm_exists_of_submodule_lem z f 0 = f * z ^ (-P.nat_deg_exists_lem f) := rfl
    have coeff_ne_zero_of_val_lem : P.norm_exists_of_submodule_lem z f 0 ≠ 0 := by
      rw [hr]
      exact mul_ne_zero hf (zpow_ne_zero _ h_step_hyp_21172)
    rw [P.matrix_linear_iff_lem_570 coeff_ne_zero_of_val_lem, hr, hM k F P _ _ hf (zpow_ne_zero _ h_step_hyp_21172), P.artin_galois_eq_zero_lem_668 hM h_step_hyp_21172, hz] at h1
    omega
  · intro k F _ _ _ _ P z f g m N c hz hg hmN hf
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ i < P.nat_deg_exists_lem f, P.mvpoly_poly_tot_deg_exists_lem z i f = 0 := fun i hi => by
      unfold Place.mvpoly_poly_tot_deg_exists_lem
      simp only [hi, ↓reduceIte]
    by_cases core_arithmetic_eq_zero_lem_46 : f = 0
    · have h_step_hyp_40776 : ∀ i, P.mvpoly_poly_tot_deg_exists_lem z i f = 0 := fun i => by
        unfold Place.mvpoly_poly_tot_deg_exists_lem
        split_ifs
        · rfl
        · rw [core_arithmetic_eq_zero_lem_46, CoreArithmeticNs1696.abs_eq_zero_lem_202 P hM hA hC hV]
          simpa using P.val_iff_lem_102 hM hA hC hV (0 : k)
      have hsum := hf.symm.trans core_arithmetic_eq_zero_lem_46
      refine ⟨fun i _ => h_step_hyp_40776 i, fun i hi => ?_⟩
      rw [h_step_hyp_40776 i, eq_comm]
      exact CoreArithmeticNs1696.sum_eq_zero_lem_124 P hM hA hC hz c hg (N - m).toNat m N
        (by omega) hsum i hi
    · have IsSumExistsPred28 : P.suppSumProdDef m f := by
        rw [hf]
        exact CoreArithmeticNs1696.sum_mem_lem_692 P hM hA hC hz c hg hmN
      have hm : m ≤ P.nat_deg_exists_lem f := (P.matrix_linear_iff_lem_570 core_arithmetic_eq_zero_lem_46).mp IsSumExistsPred28
      refine ⟨fun i hi => polynomial_rings_le_of_mvpoly_poly_lem_152 i (by omega), fun i hi => ?_⟩
      obtain ⟨g', hg', matrix_linear_eq_lem_5150⟩ := CoreArithmeticNs1696.analytic_norm_exists_lem P hM hV hz core_arithmetic_eq_zero_lem_46 hm N
      have hdiff : (∑ j ∈ Finset.Ico m N, algebraMap k F (P.mvpoly_poly_tot_deg_exists_lem z j f - c j) * z ^ j) +
          z ^ N * (g' - g) = 0 := by
        have h : (∑ j ∈ Finset.Ico m N, algebraMap k F (P.mvpoly_poly_tot_deg_exists_lem z j f - c j) * z ^ j) +
            z ^ N * (g' - g) =
            ((∑ j ∈ Finset.Ico m N, algebraMap k F (P.mvpoly_poly_tot_deg_exists_lem z j f) * z ^ j) + z ^ N * g') -
            ((∑ j ∈ Finset.Ico m N, algebraMap k F (c j) * z ^ j) + z ^ N * g) := by
          simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
          ring
        rw [h, ← matrix_linear_eq_lem_5150, ← hf, sub_self]
      exact sub_eq_zero.mp (CoreArithmeticNs1696.sum_eq_zero_lem_124 P hM hA hC hz _
        (P.matrix_linear_eq_lem_4472 hM hA hg' hg) (N - m).toNat m N (by omega) hdiff i hi)

end Arithmetic2.CoreArithmeticNs3662
