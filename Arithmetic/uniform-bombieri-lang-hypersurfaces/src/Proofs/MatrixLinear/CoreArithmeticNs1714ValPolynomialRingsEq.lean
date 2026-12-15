module
public import Proofs.WittSubspace.MatrixLinearNs768MatrixLinearNs82

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714
open AbcStatement NumberField MvPolynomial Module Matrix Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs768

section Val
variable {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F)

theorem polynomial_rings_eq_lem_4206 {f : K} (hf : f ∈ z.A) : z.val f = z.φ ⟨f, hf⟩ := by
  simp [Arithmetic2.V.CoreArithmeticNs62.val, hf]

theorem polynomial_rings_eq_zero_lem_18 {f : K} (hf : f ∉ z.A) : z.val f = 0 := by
  simp [Arithmetic2.V.CoreArithmeticNs62.val, hf]

theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.zero_mem]; exact (congrArg z.φ rfl).trans (map_zero z.φ)

theorem tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.one_mem]; exact (congrArg z.φ rfl).trans (map_one z.φ)

theorem artin_galois_mem_lem_22 {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f + g) = z.val f + z.val g := by
  rw [polynomial_rings_eq_lem_4206 z (z.A.add_mem hf hg), polynomial_rings_eq_lem_4206 z hf, polynomial_rings_eq_lem_4206 z hg, ← map_add]; rfl

theorem artin_galois_mem_lem_24 {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f * g) = z.val f * z.val g := by
  rw [polynomial_rings_eq_lem_4206 z (z.A.mul_mem hf hg), polynomial_rings_eq_lem_4206 z hf, polynomial_rings_eq_lem_4206 z hg, ← map_mul]; rfl

theorem artin_galois_mem_lem_6 {f : K} (hf : f ∈ z.A) : z.val (-f) = -z.val f := by
  rw [polynomial_rings_eq_lem_4206 z (z.A.neg_mem hf), polynomial_rings_eq_lem_4206 z hf, ← map_neg]; rfl

theorem artin_galois_mem_lem_14 {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f - g) = z.val f - z.val g := by
  rw [polynomial_rings_eq_lem_4206 z (z.A.sub_mem hf hg), polynomial_rings_eq_lem_4206 z hf, polynomial_rings_eq_lem_4206 z hg, ← map_sub]; rfl

theorem artin_galois_eq_lem_28 (n : ℤ) : z.val (n : K) = n := by
  rw [polynomial_rings_eq_lem_4206 z (intCast_mem z.A n)]
  exact (congrArg z.φ (Subtype.ext (by simp))).trans (map_intCast z.φ n)

theorem artin_galois_eq_zero_lem_8 {f : K} (hf : f ∈ z.A) (n : ℕ) : z.val (f ^ n) = z.val f ^ n := by
  rw [polynomial_rings_eq_lem_4206 z (z.A.pow_mem hf n), polynomial_rings_eq_lem_4206 z hf, ← map_pow]; rfl

theorem sum_mem_lem_4 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [artin_galois_eq_zero_lem_6]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      artin_galois_mem_lem_22 z (hf a (Finset.mem_insert_self a s)) (z.A.sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem prod_mem_lem_162 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensor_liouville_eq_zero_lem_2]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      artin_galois_mem_lem_24 z (hf a (Finset.mem_insert_self a s)) (z.A.prod_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem det_card_mem_of_submodule_matrix_lem {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A := by
  rw [Matrix.det_apply]
  refine z.A.sum_mem fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  exact z.A.mul_mem (intCast_mem z.A _) (z.A.prod_mem fun i _ => hM _ _)

theorem det_mem_of_matrix_lem_30 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  rw [polynomial_rings_eq_lem_4206 z (det_card_mem_of_submodule_matrix_lem z M hM)]
  let M' : Matrix n n z.A := fun i j => ⟨M i j, hM i j⟩
  have h1 : (⟨M.det, det_card_mem_of_submodule_matrix_lem z M hM⟩ : z.A) = M'.det := by
    apply Subtype.ext
    change M.det = z.A.subtype M'.det
    rw [RingHom.map_det]; rfl
  rw [h1, RingHom.map_det]
  congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Arithmetic2.V.CoreArithmeticNs62.val, dif_pos (hM i j)]; rfl

theorem abs_ne_zero_lem (hz : MatrixLinearNs82 z) {f : K} (hf : f ∈ z.A) (h0 : z.val f ≠ 0) :
    f⁻¹ ∈ z.A ∧ z.val f⁻¹ = (z.val f)⁻¹ := by
  have hi := hz f hf h0
  refine ⟨hi, eq_inv_of_mul_eq_one_left ?_⟩
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by rintro rfl; exact h0 (artin_galois_eq_zero_lem_6 z)
  rw [← artin_galois_mem_lem_24 z hi hf, inv_mul_cancel₀ core_arithmetic_eq_zero_lem_46, tensor_liouville_eq_zero_lem_2]

theorem polynomial_rings_mem_lem_6 (hz : MatrixLinearNs82 z) {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) (h0 : z.val g ≠ 0) :
    f / g ∈ z.A ∧ z.val (f / g) = z.val f / z.val g := by
  obtain ⟨hi, core_arithmetic_eq_lem_15176⟩ := abs_ne_zero_lem z hz hg h0
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨z.A.mul_mem hf hi, by rw [artin_galois_mem_lem_24 z hf hi, core_arithmetic_eq_lem_15176]⟩

end Val
end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714
