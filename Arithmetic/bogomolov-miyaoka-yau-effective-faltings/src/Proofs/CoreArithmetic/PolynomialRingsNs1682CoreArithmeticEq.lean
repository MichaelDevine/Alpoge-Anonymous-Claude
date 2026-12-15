import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

namespace CoreArithmeticNs3420

open Arithmetic2.V.SchemeSetting

variable {K : Type} [Field K] [Algebra ℂ K] {X : ArtinGaloisNs80 ℂ K} {P : Fin (X.M + 1) → ℂ}
  {b : Fin (X.M + 1)} {q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)} {ev : core_arithmetic_eq_lem_236 q →ₐ[ℂ] ℂ}

theorem core_arithmetic_eq_lem_8536 (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ r v, HasValue X r P v ↔ ∃ h : r ∈ core_arithmetic_eq_lem_236 q, ev ⟨r, h⟩ = v) {r : K}
    {u v : ℂ} (hu : HasValue X r P u) (core_arithmetic_eq_lem_15176 : HasValue X r P v) : u = v := by
  obtain ⟨h1, rfl⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12 _ _).1 hu
  obtain ⟨h2, rfl⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12 _ _).1 core_arithmetic_eq_lem_15176
  rfl

theorem artin_galois_mem_lem_24 (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ r v, HasValue X r P v ↔ ∃ h : r ∈ core_arithmetic_eq_lem_236 q, ev ⟨r, h⟩ = v) {r s : K}
    {u v : ℂ} (hr : HasValue X r P u) (hs : HasValue X s P v) : HasValue X (r * s) P (u * v) := by
  obtain ⟨hr', rfl⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12 _ _).1 hr
  obtain ⟨hs', rfl⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12 _ _).1 hs
  exact (matrix_linear_eq_of_mvpoly_poly_lem_12 _ _).2 ⟨mul_mem hr' hs', by rw [← map_mul]; rfl⟩

theorem artin_galois_mem_lem_22 (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ r v, HasValue X r P v ↔ ∃ h : r ∈ core_arithmetic_eq_lem_236 q, ev ⟨r, h⟩ = v) {r s : K}
    {u v : ℂ} (hr : HasValue X r P u) (hs : HasValue X s P v) : HasValue X (r + s) P (u + v) := by
  obtain ⟨hr', rfl⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12 _ _).1 hr
  obtain ⟨hs', rfl⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12 _ _).1 hs
  exact (matrix_linear_eq_of_mvpoly_poly_lem_12 _ _).2 ⟨add_mem hr' hs', by rw [← map_add]; rfl⟩

theorem prod_mem_lem_162 (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ r v, HasValue X r P v ↔ ∃ h : r ∈ core_arithmetic_eq_lem_236 q, ev ⟨r, h⟩ = v) {ι : Type}
    (s : Finset ι) (r : ι → K) (v : ι → ℂ) (h : ∀ i ∈ s, HasValue X (r i) P (v i)) :
    HasValue X (∏ i ∈ s, r i) P (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact (matrix_linear_eq_of_mvpoly_poly_lem_12 _ _).2 ⟨one_mem _, by convert map_one ev⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact artin_galois_mem_lem_24 matrix_linear_eq_of_mvpoly_poly_lem_12 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem sum_mem_lem_4 (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ r v, HasValue X r P v ↔ ∃ h : r ∈ core_arithmetic_eq_lem_236 q, ev ⟨r, h⟩ = v) {ι : Type}
    (s : Finset ι) (r : ι → K) (v : ι → ℂ) (h : ∀ i ∈ s, HasValue X (r i) P (v i)) :
    HasValue X (∑ i ∈ s, r i) P (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (matrix_linear_eq_of_mvpoly_poly_lem_12 _ _).2 ⟨zero_mem _, by convert map_zero ev⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact artin_galois_mem_lem_22 matrix_linear_eq_of_mvpoly_poly_lem_12 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end CoreArithmeticNs3420

theorem CoreArithmeticNs3420 : IsCoreArithmeticEqPred1582 := by
  intro hPi h_subset_hyp_122 h_step_hyp_40454 K _ _ X p t b D z U W ψ c y h g hC hg w hw hh hw0
  obtain ⟨hP, hb1, -⟩ := hC.point w hw
  obtain ⟨q, ev, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h_subset_hyp_122 ℂ K X (ψ w) b hP (by rw [hb1]; exact one_ne_zero)
  have diff_deriv_eq_lem_12 : ∀ l, HasValue X (D l (sumDef_586 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i)) (ψ w)
      (fderiv ℂ (g l) w (Pi.single l 1)) := fun l =>
    (h_step_hyp_40454 K X (p + 1) b D z U W ψ U _ (g l) hC hC.isOpen.1 subset_rfl (hg l)).2 w hw l
  have hz : ∀ i, HasValue X (z i) (ψ w) (w i) := hC.value w hw
  have hsum := CoreArithmeticNs3420.sum_mem_lem_4 matrix_linear_eq_of_mvpoly_poly_lem_12 Finset.univ
    (fun l => z l * D l (sumDef_586 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i))
    (fun l => w l * fderiv ℂ (g l) w (Pi.single l 1))
    fun l _ => CoreArithmeticNs3420.artin_galois_mem_lem_24 matrix_linear_eq_of_mvpoly_poly_lem_12 (hz l) (diff_deriv_eq_lem_12 l)
  have mvpoly_poly_tot_deg_le_lem_206 := CoreArithmeticNs3420.artin_galois_mem_lem_24 matrix_linear_eq_of_mvpoly_poly_lem_12
    (CoreArithmeticNs3420.prod_mem_lem_162 matrix_linear_eq_of_mvpoly_poly_lem_12 Finset.univ z w fun i _ => hz i) hh
  have det_exists_lem_30 : ∀ l, D l (∏ i ∈ Finset.univ.erase l, z i) = 0 := by
    intro l
    refine Finset.prod_induction _ (fun x => D l x = 0) ?_ ?_ ?_
    · intro a a' ha ha'
      rw [Derivation.leibniz, ha, ha', smul_zero, smul_zero, add_zero]
    · exact Derivation.map_one_eq_zero _
    · intro i hi
      rw [hC.dual.1 l i]
      simp [(Finset.ne_of_mem_erase hi).symm]
  have coreArithmeticDef_2274 : ∑ l, z l * D l (sumDef_586 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) =
      (∏ i, z i) * combinatorics_graph_lt_lem_2 D c y := by
    rw [← hPi ℂ K p t D z c y hC.dual, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.leibniz, det_exists_lem_30 l, smul_zero, zero_add, smul_eq_mul,
      ← Finset.mul_prod_erase Finset.univ z (Finset.mem_univ l)]
    ring
  rw [coreArithmeticDef_2274] at hsum
  have h_zmod_eq_hyp_14 := CoreArithmeticNs3420.core_arithmetic_eq_lem_8536 matrix_linear_eq_of_mvpoly_poly_lem_12 hsum mvpoly_poly_tot_deg_le_lem_206
  have coeff_ne_zero_of_val_lem : (∏ i, w i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hw0 i
  have key : ∀ l, fderiv ℂ (g l) w (Pi.single l 1) / IsAbsNePred l w =
      w l * fderiv ℂ (g l) w (Pi.single l 1) / ∏ i, w i := by
    intro l
    rw [← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ l), IsAbsNePred]
    have h1 := hw0 l
    have h2 : ∏ i ∈ Finset.univ.erase l, w i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hw0 i
    field_simp
  rw [Finset.sum_congr rfl fun l _ => key l, ← Finset.sum_div, h_zmod_eq_hyp_14, mul_div_cancel_left₀ _ coeff_ne_zero_of_val_lem]

end Arithmetic2.PolynomialRingsNs1682
