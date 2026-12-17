module
public import Proofs.NumberField.NumberFieldPlaceDerivation3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937
open aux_sym_4157 NumberField MvPolynomial Module Matrix aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.AuxNs1934

section Val
variable {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F)

theorem aux_sym_6400 {f : K} (hf : f ∈ z.A) : z.val f = z.φ ⟨f, hf⟩ := by
  simp [aux_sym_5167.V.AuxStruct13.val, hf]

theorem aux_eq_zero_lem_42 {f : K} (hf : f ∉ z.A) : z.val f = 0 := by
  simp [aux_sym_5167.V.AuxStruct13.val, hf]

theorem aux_sym_290 : z.val 0 = 0 := by
  rw [aux_sym_6400 z z.A.zero_mem]; exact (congrArg z.φ rfl).trans (map_zero z.φ)

theorem aux_lem_319 : z.val 1 = 1 := by
  rw [aux_sym_6400 z z.A.one_mem]; exact (congrArg z.φ rfl).trans (map_one z.φ)

theorem aux_lem_530 {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f + g) = z.val f + z.val g := by
  rw [aux_sym_6400 z (z.A.add_mem hf hg), aux_sym_6400 z hf, aux_sym_6400 z hg, ← map_add]; rfl

theorem aux_lem_585 {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f * g) = z.val f * z.val g := by
  rw [aux_sym_6400 z (z.A.mul_mem hf hg), aux_sym_6400 z hf, aux_sym_6400 z hg, ← map_mul]; rfl

theorem aux_eq_lem_77 {f : K} (hf : f ∈ z.A) : z.val (-f) = -z.val f := by
  rw [aux_sym_6400 z (z.A.neg_mem hf), aux_sym_6400 z hf, ← map_neg]; rfl

theorem aux_lem_432 {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f - g) = z.val f - z.val g := by
  rw [aux_sym_6400 z (z.A.sub_mem hf hg), aux_sym_6400 z hf, aux_sym_6400 z hg, ← map_sub]; rfl

theorem aux_eq_lem_60 (n : ℤ) : z.val (n : K) = n := by
  rw [aux_sym_6400 z (intCast_mem z.A n)]
  exact (congrArg z.φ (Subtype.ext (by simp))).trans (map_intCast z.φ n)

theorem aux_lem_531 {f : K} (hf : f ∈ z.A) (n : ℕ) : z.val (f ^ n) = z.val f ^ n := by
  rw [aux_sym_6400 z (z.A.pow_mem hf n), aux_sym_6400 z hf, ← map_pow]; rfl

theorem sum_lem_4 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_290]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      aux_lem_530 z (hf a (Finset.mem_insert_self a s)) (z.A.sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem aux_lem_14696 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_lem_319]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      aux_lem_585 z (hf a (Finset.mem_insert_self a s)) (z.A.prod_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem det_lem_55 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A := by
  rw [Matrix.det_apply]
  refine z.A.sum_mem fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  exact z.A.mul_mem (intCast_mem z.A _) (z.A.prod_mem fun i _ => hM _ _)

theorem det_eq_of_matrix_lem_29 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  rw [aux_sym_6400 z (det_lem_55 z M hM)]
  let M' : Matrix n n z.A := fun i j => ⟨M i j, hM i j⟩
  have h1 : (⟨M.det, det_lem_55 z M hM⟩ : z.A) = M'.det := by
    apply Subtype.ext
    change M.det = z.A.subtype M'.det
    rw [RingHom.map_det]; rfl
  rw [h1, RingHom.map_det]
  congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, aux_sym_5167.V.AuxStruct13.val, dif_pos (hM i j)]; rfl

theorem aux_sym_63 (hz : AuxNs245 z) {f : K} (hf : f ∈ z.A) (h0 : z.val f ≠ 0) :
    f⁻¹ ∈ z.A ∧ z.val f⁻¹ = (z.val f)⁻¹ := by
  have hi := hz f hf h0
  refine ⟨hi, eq_inv_of_mul_eq_one_left ?_⟩
  have aux_sym_706 : f ≠ 0 := by rintro rfl; exact h0 (aux_sym_290 z)
  rw [← aux_lem_585 z hi hf, inv_mul_cancel₀ aux_sym_706, aux_lem_319]

theorem aux_lem_517 (hz : AuxNs245 z) {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) (h0 : z.val g ≠ 0) :
    f / g ∈ z.A ∧ z.val (f / g) = z.val f / z.val g := by
  obtain ⟨hi, aux_sym_6589⟩ := aux_sym_63 z hz hg h0
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨z.A.mul_mem hf hi, by rw [aux_lem_585 z hf hi, aux_sym_6589]⟩

end Val
end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937
