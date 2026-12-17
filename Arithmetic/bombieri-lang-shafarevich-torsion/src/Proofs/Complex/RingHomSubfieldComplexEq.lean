module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule14

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

private theorem aux_eq_lem_1151 (M k : ℕ) :
    complexExpDef_8 M k = complexExpDef_8 M 1 ^ k := by
  unfold complexExpDef_8
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem aux_lem_24101 {M : ℕ} (hM : 0 < M) :
    IsPrimitiveRoot (complexExpDef_8 M 1) (M ^ 2) := by
  have h := Complex.isPrimitiveRoot_exp (M ^ 2) (pow_ne_zero 2 hM.ne')
  unfold complexExpDef_8
  convert h using 2
  push_cast
  ring

private theorem aux_mem_lem_649 (M : ℕ) :
    complexExpDef_8 M 1 ∈ subfieldComplexDef M :=
  Subfield.subset_closure rfl

private theorem mem_of_ring_hom_complex_lem_18 {M : ℕ} (hM : 0 < M) (ψ : ℂ →+* ℂ) :
    ψ (complexExpDef_8 M 1) ∈ subfieldComplexDef M := by
  have hω := aux_lem_24101 hM
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  have aux_sym_5406 : ψ (complexExpDef_8 M 1) ^ (M ^ 2) = 1 := by
    rw [← map_pow, hω.pow_eq_one, map_one]
  obtain ⟨i, -, hi⟩ := hω.eq_pow_of_pow_eq_one aux_sym_5406
  rw [← hi]
  exact Subfield.pow_mem _ (aux_mem_lem_649 M) i

private theorem mem_of_ring_hom_complex_lem_8 {M : ℕ} (hM : 0 < M) (ψ : ℂ →+* ℂ) {x : ℂ}
    (hx : x ∈ subfieldComplexDef M) : ψ x ∈ subfieldComplexDef M := by
  have hle : subfieldComplexDef M ≤ (subfieldComplexDef M).comap ψ := by
    refine Subfield.closure_le.mpr ?_
    rintro y rfl
    exact mem_of_ring_hom_complex_lem_18 hM ψ
  exact hle hx

private theorem sum_eq_lem_717 {g M : ℕ} (hM : 0 < M) (k : ℕ) (c : aux_sym_10374 g M) :
    complexExpSumDef_5 M k c = complexExpDef_8 M 1 ^
      (M * ∑ j, (c.1 j : ℕ) * (k * (c.2 j : ℕ) / M)) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold complexExpSumDef_5 complexExpDef_8
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [← Finset.sum_div, Finset.mul_sum]
  field_simp
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem aux_mem_lem_2783 {g M : ℕ} (hM : 0 < M) (k : ℕ) (c : aux_sym_10374 g M) :
    complexExpSumDef_5 M k c ∈ subfieldComplexDef M := by
  rw [sum_eq_lem_717 hM]
  exact Subfield.pow_mem _ (aux_mem_lem_649 M) _

theorem aux_lem_28727 : ringHomComplexDef_72 := fun _ _ hM =>
  ⟨fun ψ _ hx => mem_of_ring_hom_complex_lem_8 hM ψ hx, fun k c => aux_mem_lem_2783 hM k c⟩

end aux_sym_5167.aux_sym_6953
