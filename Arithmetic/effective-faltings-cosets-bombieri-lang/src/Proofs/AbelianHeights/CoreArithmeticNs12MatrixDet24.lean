import Proofs.AbelianHeights.CoreArithmeticNs12ZmodZmod22

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.CoreArithmeticNs12

open NumberField Height MvPolynomial

private def matrixDetDef_24 : Fin 3 → Fin 2 → Fin 3 := ![![1, 2], ![2, 0], ![0, 1]]

private lemma matrix_det_eq_lem_312 {F : Type} [Field F] (z y : Fin 3 → F) (a : Fin 3) :
    (Matrix.of fun s t =>
      (Fin.cons z (fun _ : Fin 1 => y) : Fin 2 → Fin 3 → F) s (matrixDetDef_24 a t)).det = crossProduct z y a := by
  rw [Matrix.det_fin_two]
  fin_cases a <;> simp [matrixDetDef_24, cross_apply]

private lemma prod_mem_lem_220 {M : Type} [CommMonoid M] (h : Fin 3 → M) (a : Fin 3) :
    ∏ t, h (matrixDetDef_24 a t) = ∏ l ∈ Finset.univ.erase a, h l := by
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  · rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.prod_pair (by decide)]
    simp [matrixDetDef_24, Fin.prod_univ_two]
  · rw [show Finset.univ.erase (1 : Fin 3) = {2, 0} by decide, Finset.prod_pair (by decide)]
    simp [matrixDetDef_24, Fin.prod_univ_two]
  · rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide, Finset.prod_pair (by decide)]
    simp [matrixDetDef_24, Fin.prod_univ_two]

private lemma card_prod_mem_lem_8 {F : Type} [Field F] (Λ : Finset (Fin 3)) (z : Fin 3 → F) (w : F) (a : Fin 3) :
    ∏ t, (if matrixDetDef_24 a t ∈ Λ then w / z (matrixDetDef_24 a t) else 1) =
      w ^ (Λ.erase a).card / ∏ l ∈ Λ.erase a, z l := by
  rw [prod_mem_lem_220 (fun l => if l ∈ Λ then w / z l else 1), Finset.prod_ite_mem, Finset.erase_inter,
    Finset.univ_inter, Finset.prod_div_distrib, Finset.prod_const]

private lemma matrix_linear_exists_of_submodule_lem_36 {F : Type} [Field F] (Λ : Finset (Fin 3)) (z : Fin 3 → F) (a : Fin 3) :
    ∏ l ∈ Λ, z l = (if a ∈ Λ then z a else 1) * ∏ l ∈ Λ.erase a, z l := by
  split_ifs with ha
  · exact (Finset.mul_prod_erase Λ z ha).symm
  · rw [Finset.erase_eq_of_notMem ha, one_mul]

private lemma prod_mem_of_mvpoly_poly_lem_38 {F : Type} [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F)
    (z y : Fin 3 → F) (c : F) (hz : ∀ l ∈ Λ, z l ≠ 0)
    (hzy : crossProduct z y = c • fun i => eval z (pderiv i G)) (p : Fin 3 × Fin 3) :
    abelianHeightsDef_496 (Λ : Set (Fin 3)) z (Fin.cons z fun _ : Fin 1 => y) (matrixDetDef_24 p.1) (fun _ => p.2) =
      c / (∏ l ∈ Λ, z l) * eval z (zmodZmodDef_22 Λ G p) := by
  obtain ⟨a, j⟩ := p
  have h_step_hyp_10702 : crossProduct z y a = c * eval z (pderiv a G) := by simpa using congrFun hzy a
  have h_prod_mem_hyp_4 : ∏ l ∈ Λ.erase a, z l ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l hl => hz l (Finset.mem_of_mem_erase hl)
  unfold abelianHeightsDef_496
  simp only [Finset.mem_coe]
  rw [matrix_det_eq_lem_312, h_step_hyp_10702, card_prod_mem_lem_8, matrix_linear_exists_of_submodule_lem_36 Λ z a]
  simp only [zmodZmodDef_22, eval_mul, eval_pow, eval_X, apply_ite (eval z), map_one]
  split_ifs with ha
  · have hza : z a ≠ 0 := hz a ha
    field_simp
  · field_simp

theorem prod_ne_zero_lem_2 : MvpolyPolyLogHeightStruct4 := by
  intro F _ _ Λ G z y c hc hz hzy
  have hs : c / ∏ l ∈ Λ, z l ≠ 0 := div_ne_zero hc (Finset.prod_ne_zero_iff.mpr hz)
  have h_step_hyp_18382 : (fun p => eval z (zmodZmodDef_22 Λ G p)) = (c / ∏ l ∈ Λ, z l)⁻¹ •
      ((fun q : (Fin 2 → Fin 3) × (Fin 2 → Fin 3) =>
        abelianHeightsDef_496 (Λ : Set (Fin 3)) z (Fin.cons z fun _ : Fin 1 => y) q.1 q.2) ∘
        fun p : Fin 3 × Fin 3 => (matrixDetDef_24 p.1, fun _ => p.2)) := by
    funext p
    rw [Pi.smul_apply, Function.comp_apply, smul_eq_mul, prod_mem_of_mvpoly_poly_lem_38 Λ G z y c hz hzy p,
      ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  rw [h_step_hyp_18382, logHeight_smul_eq_logHeight _ (inv_ne_zero hs)]
  exact logHeight_comp_le _ _

end Arithmetic2.AbelianHeightsStateNs.CoreArithmeticNs12
