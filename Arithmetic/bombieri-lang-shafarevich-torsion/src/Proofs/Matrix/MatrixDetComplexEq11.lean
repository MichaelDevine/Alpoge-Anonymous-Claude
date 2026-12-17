import Mathlib
import Proofs.Matrix.MatrixDetLinIndep4
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_5475
open Matrix

variable {g : ℕ}

private lemma complex_eq_lem_53 (q : ℚ) (D : ℕ) (hD0 : 0 < D) (hD : q.den ∣ D) :
    ∃ z : ℤ, (q : ℂ) = z / D := by
  obtain ⟨m, rfl⟩ := hD
  have hm : (m : ℂ) ≠ 0 := by
    have : m ≠ 0 := by
      rintro rfl
      simp at hD0
    exact_mod_cast this
  refine ⟨q.num * m, ?_⟩
  rw [Rat.cast_def]
  push_cast
  rw [mul_div_mul_right _ _ hm]

private lemma complex_eq_lem_15 (L : ℕ) (hL : 0 < L) (γ : aux_sym_5458 g) (hγ : AuxNs1940 (4 * L ^ 2) γ.1 1)
    (y : aux_sym_8611 g → ℤ) : ∃ k : aux_sym_8611 g → ℤ,
      aux_sym_2041 ℂ γ *ᵥ (fun i => (y i : ℂ) / L) = fun i => (y i : ℂ) / L + 2 * L * k i := by
  choose E hE using hγ
  refine ⟨fun i => 2 * ∑ j, E i j * y j, ?_⟩
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  funext i
  have h_step_25772 : ∀ j, ((γ.1 i j : ℤ) : ℂ) = (1 : AuxNs196 g ℂ) i j + 4 * (L : ℂ) ^ 2 * E i j := by
    intro j
    have h := hE i j
    rw [Matrix.sub_apply, sub_eq_iff_eq_add] at h
    rw [h, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> push_cast <;> ring
  simp only [aux_sym_2041, Matrix.mulVec, dotProduct, Matrix.map_apply, h_step_25772, add_mul, Finset.sum_add_distrib,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

private lemma complex_eq_lem_661 (aux_sym_5306 : auxDef_8528) (τ : aux_sym_3628 g) (L : ℕ) (hL : 0 < L) (γ : aux_sym_5458 g)
    (hγ : AuxNs1940 (4 * L ^ 2) γ.1 1) (y : aux_sym_8611 g → ℂ) (hy : ∀ i, ∃ z : ℤ, y i = z / L) :
    auxDef_12410 τ (aux_sym_2041 ℂ γ *ᵥ y) = auxDef_12410 τ y ∧ aux_sym_10000 τ (aux_sym_2041 ℂ γ *ᵥ y) = aux_sym_10000 τ y := by
  choose z hz using hy
  have hy' : y = fun i => (z i : ℂ) / L := funext hz
  obtain ⟨k, hk⟩ := complex_eq_lem_15 L hL γ hγ z
  rw [hy', hk]
  exact aux_sym_5306 g L τ z k hL

private def auxDef_4535 (γ : aux_sym_5458 g) : aux_sym_5458 g :=
  ⟨-γ.1, by
    rw [SymplecticGroup.mem_iff]
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact SymplecticGroup.mem_iff.mp γ.2⟩

private lemma aux_eq_lem_9861 (Y : aux_sym_3628 g) : (-Y)⁻¹ = -Y⁻¹ := by
  by_cases h : IsUnit Y.det
  · apply Matrix.inv_eq_left_inv
    rw [neg_mul_neg, Matrix.nonsing_inv_mul Y h]
  · have h' : ¬IsUnit (-Y).det := by
      rw [Matrix.det_neg]
      intro hu
      exact h (isUnit_of_mul_isUnit_right hu)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h', Matrix.nonsing_inv_apply_not_isUnit _ h, neg_zero]

private lemma aux_eq_lem_15199 (γ : aux_sym_5458 g) (τ : aux_sym_3628 g) : den (auxDef_4535 γ).1 τ = -den γ.1 τ := by
  simp only [den, auxDef_4535]
  ext i j
  simp [Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.mul_apply, Finset.sum_neg_distrib]
  ring

private lemma aux_eq_lem_3257 (γ : aux_sym_5458 g) (v : complexDef_360 g) : auxDef_2809 (auxDef_4535 γ) v = auxDef_2809 γ v := by
  have hnum : ((auxDef_4535 γ).1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v +
      ((auxDef_4535 γ).1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ =
      -((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v + (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) := by
    simp only [auxDef_4535]
    ext i j
    simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.mul_apply, Finset.sum_neg_distrib]
    ring
  simp only [auxDef_2809, aux_sym_47]
  rw [hnum, aux_eq_lem_15199, aux_eq_lem_9861, neg_mul_neg]

theorem aux_lem_5161 : auxDef_4351 := by
  intro aux_sym_5755 aux_sym_5948 aux_sym_5306 aux_sym_9997 aux_sym_3045 g y₀ v1 hv1 h_step_7003
  obtain ⟨aux_sym_7479, aux_sym_3988⟩ := aux_sym_3045 g v1 hv1 ⟨y₀, h_step_7003⟩
  set L₀ : ℕ := (∏ i, (y₀ i).den) * ∏ a, ∏ i, (aux_sym_7479 a i).den with h_step_39855
  have h_step_40166 : 0 < L₀ := Nat.mul_pos (Finset.prod_pos fun i _ => (y₀ i).den_pos)
    (Finset.prod_pos fun a _ => Finset.prod_pos fun i _ => (aux_sym_7479 a i).den_pos)
  have hy₀ : ∀ i, ∃ z : ℤ, ((y₀ i : ℚ) : ℂ) = z / L₀ := fun i =>
    complex_eq_lem_53 _ _ h_step_40166
      (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun i => (y₀ i).den) (Finset.mem_univ i)) _)
  have h_step_53602 : ∀ a i, ∃ z : ℤ, ((aux_sym_7479 a i : ℚ) : ℂ) = z / L₀ := fun a i =>
    complex_eq_lem_53 _ _ h_step_40166 (dvd_mul_of_dvd_right
      ((Finset.dvd_prod_of_mem (fun i => (aux_sym_7479 a i).den) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun a => ∏ i, (aux_sym_7479 a i).den) (Finset.mem_univ a))) _)
  let W : complexDef_360 g → aux_sym_3628 g := fun v => of fun j a => aux_sym_10000 (sym v) (fun i => (aux_sym_7479 a i : ℂ)) j
  have core : ∀ γ : aux_sym_5458 g, AuxNs1940 (4 * L₀ ^ 2) γ.1 1 → ∀ v ∈ aux_sym_7103 g,
      aux_sym_5344 (sym v) y₀ • W (auxDef_2809 γ v) = aux_sym_5344 (sym (auxDef_2809 γ v)) y₀ • (den γ.1 (sym v) * W v) := by
    intro γ hγ v aux_sym_6589
    have h4 : AuxNs1940 4 γ.1 1 := fun i j =>
      (Int.natCast_dvd_natCast.mpr (Dvd.intro (L₀ ^ 2) rfl)).trans (hγ i j)
    obtain ⟨κ, -, hκ⟩ := aux_sym_9997 g γ h4 v aux_sym_6589
    have hθ : aux_sym_5344 (sym v) y₀ = κ * aux_sym_5344 (sym (auxDef_2809 γ v)) y₀ := by
      rw [(aux_sym_5755 g).1, (aux_sym_5755 g).1, (hκ _).1, (complex_eq_lem_661 aux_sym_5306 _ L₀ h_step_40166 γ hγ _ hy₀).1]
    have hW : den γ.1 (sym v) * W v = κ • W (auxDef_2809 γ v) := by
      ext j a
      have h := congrFun (hκ fun i => (aux_sym_7479 a i : ℂ)).2 j
      rw [(complex_eq_lem_661 aux_sym_5306 _ L₀ h_step_40166 γ hγ _ (h_step_53602 a)).2] at h
      simpa [W, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    rw [hW, hθ, smul_smul, mul_comm]
  refine ⟨2 * L₀ ^ 2, W, by positivity, fun i j => (aux_sym_5948 g (aux_sym_7479 j)).2 i, aux_sym_3988, ?_⟩
  intro γ hγ
  have h2 : 2 * (2 * L₀ ^ 2) = 4 * L₀ ^ 2 := by ring
  rw [h2] at hγ
  rcases hγ with hγ | hγ
  · exact ⟨1, one_pow 2, fun v aux_sym_6589 => by rw [one_mul]; exact core γ hγ v aux_sym_6589⟩
  · refine ⟨-1, by norm_num, fun v aux_sym_6589 => ?_⟩
    have hneg : AuxNs1940 (4 * L₀ ^ 2) (auxDef_4535 γ).1 1 := fun i j => by
      have h := dvd_neg.mpr (hγ i j)
      convert h using 1
      simp only [auxDef_4535, Matrix.sub_apply, Matrix.neg_apply]
      ring
    have h := core (auxDef_4535 γ) hneg v aux_sym_6589
    rw [aux_eq_lem_3257, aux_eq_lem_15199] at h
    rw [h, Matrix.neg_mul, smul_neg, neg_one_mul, neg_smul]

end aux_sym_9078.aux_sym_5475
