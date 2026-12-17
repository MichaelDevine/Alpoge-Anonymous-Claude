module
public import Proofs.Matrix.MatrixSubfieldComplexEq
public import Proofs.Derivation.DerivationMatrixDet23

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

private theorem aux_mem_lem_350 (M : ℕ) : auxDef_11426 M ∈ aux_sym_6098 M :=
  (IntermediateField.mem_toSubfield _ _).2 (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))

private def aux_sym_1000 (M : ℕ) (c : aux_sym_10374 g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

private def auxDef_10944 (M : ℕ) (c : aux_sym_10374 g M) (n : Fin g → ℤ) (p : auxDef_8359 g) : ℤ :=
  aux_sym_1000 M c n p.1.1 * aux_sym_1000 M c n p.1.2

private def complexMultisetSumDef (s : Multiset (Fin g)) (M : ℕ) (c : aux_sym_10374 g M) (n : Fin g → ℤ) : ℂ :=
  auxDef_3497 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
    auxDef_11426 M ^ (8 * ∑ j, aux_sym_1000 M c n j * ((c.2 j : ℕ) : ℤ))

private theorem complex_eq_lem_671 {M : ℕ} (hM : 0 < M) (c : aux_sym_10374 g M) (n : Fin g → ℤ) (j : Fin g) :
    (aux_sym_1000 M c n j : ℂ) = M * (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [aux_sym_1000]
  push_cast
  field_simp

private theorem mem_of_multiset_lem_2 {M : ℕ} (s : Multiset (Fin g)) (c : aux_sym_10374 g M) (n : Fin g → ℤ) :
    complexMultisetSumDef s M c n ∈ aux_sym_6098 M := by
  refine mul_mem ?_ (zpow_mem (aux_mem_lem_350 M) _)
  induction s using Multiset.induction_on with
  | empty =>
    simp only [auxDef_3497, Multiset.map_zero, Multiset.prod_zero]
    exact one_mem _
  | cons j s ih =>
    rw [complex_eq_of_multiset_lem_3]
    refine mul_mem ?_ ih
    have h : (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) = (((n j : ℚ) + ((c.1 j : ℕ) : ℚ) / M : ℚ) : ℂ) := by
      push_cast
      ring
    rw [h]
    exact SubfieldClass.ratCast_mem _ _

private theorem aux_lem_22814 (M : ℕ) (c : aux_sym_10374 g M) (n : Fin g → ℤ) :
    AuxNs2141 (auxDef_10944 M c n) := by
  intro p
  simp only [auxDef_10944, auxDef_12882, abs_mul]
  have h := two_mul_le_add_sq |aux_sym_1000 M c n p.1.1| |aux_sym_1000 M c n p.1.2|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

private theorem aux_le_lem_10272 {M : ℕ} (hM : 0 < M) (c : aux_sym_10374 g M) (B : ℕ) :
    {n : Fin g → ℤ | aux_sym_5547 (auxDef_10944 M c n) ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -((B : ℤ) + M)) fun _ => (B : ℤ) + M).subset fun n hn => ?_
  have hn : aux_sym_5547 (auxDef_10944 M c n) ≤ B := hn
  simp only [aux_sym_5547, auxDef_10944, auxDef_12882] at hn
  have hj : ∀ j, aux_sym_1000 M c n j * aux_sym_1000 M c n j ≤ B := fun j =>
    (Finset.single_le_sum (f := fun i => aux_sym_1000 M c n i * aux_sym_1000 M c n i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)).trans hn
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · have h := hj j
    have ha : (((c.1 j : ℕ) : ℤ)) < M := Nat.cast_lt.2 (c.1 j).isLt
    have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hM1 : (1 : ℤ) ≤ M := Nat.one_le_cast.2 hM
    have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg _
    have h1 := Int.le_self_sq (aux_sym_1000 M c n j)
    have h2 := Int.le_self_sq (-aux_sym_1000 M c n j)
    simp only [aux_sym_1000] at h h1 h2
    rcases le_or_gt 0 (n j) with aux_sym_1930 | aux_sym_1930
    · nlinarith [mul_le_mul_of_nonneg_right hM1 aux_sym_1930]
    · nlinarith [mul_le_mul_of_nonpos_right hM1 aux_sym_1930.le]

private theorem complex_of_multiset_lem_7 {M : ℕ} (hM : 0 < M) (s : Multiset (Fin g)) (c : aux_sym_10374 g M)
    (n : Fin g → ℤ) (x : optionDef_95 g → ℂ) :
    complexMultisetSumDef s M c n * complexDef_264 M 0 (auxDef_10944 M c n) x =
      auxDef_3497 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
        aux_sym_8395 (matrixDef_67 x) (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
          (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := complex_eq_lem_671 hM c n
  have h1 : 2 * Real.pi * I * ∑ p, (auxDef_10944 M c n p : ℂ) * x (some p) / (M : ℂ) ^ 2 =
      Real.pi * I * ∑ p, x (some p) * (2 * ((((n p.1.1 : ℝ) + ((c.1 p.1.1 : ℕ) : ℝ) / M : ℝ) : ℂ) *
        (((n p.1.2 : ℝ) + ((c.1 p.1.2 : ℕ) : ℝ) / M : ℝ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [auxDef_10944, Int.cast_mul, hA, hA]
    field_simp
  have h2 : ((8 * ∑ j, aux_sym_1000 M c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) =
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ
        fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    simp only [dotProduct, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA]
    push_cast
    field_simp
  rw [complexMultisetSumDef, complexDef_264, aux_sym_8395, matrixDef_67, sum_eq_of_complex_lem_82, pow_zero, one_mul,
    Complex.exp_add, auxDef_11426, ← Complex.exp_int_mul]
  rw [h1, h2]
  ring

theorem of_multiset_lem_3 {M : ℕ} (hM : 0 < M) (s : Multiset (Fin g)) (c : aux_sym_10374 g M) :
    AuxNs3064 (aux_sym_6098 M) M (multisetDef_2 s M c) := by
  refine ⟨Fin g → ℤ, fun _ => 0, auxDef_10944 M c, complexMultisetSumDef s M c, mem_of_multiset_lem_2 s c,
    aux_lem_22814 M c, fun D B => ?_, fun x => ?_⟩
  · simp only [zero_le, true_and]
    exact aux_le_lem_10272 hM c B
  · have hs := norm_of_matrix_complex_lem_3 s (τ := matrixDef_67 x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
      (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
    simp only [complex_of_multiset_lem_7 hM]
    exact ⟨hs.of_norm.hasSum, hs⟩

theorem aux_lem_32849 {M : ℕ} (hM : 0 < M) {F : aux_sym_765 g} (hF : F ∈ algHomSubalgebraComplexDef g M) :
    AuxNs3064 (aux_sym_6098 M) M F := by
  unfold algHomSubalgebraComplexDef at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    rcases hF with rfl | rfl | ⟨p, rfl⟩
    · exact alg_hom_complex_of_subfield_lem M (aux_mem_lem_350 M)
    · exact of_subfield_complex_lem_12 _ M
    · exact of_multiset_lem_3 hM p.1 p.2
  | algebraMap r =>
    have h : algebraMap ℚ (aux_sym_765 g) r = algebraMap ℂ (aux_sym_765 g) (r : ℂ) := by
      rw [← eq_ratCast (algebraMap ℚ ℂ) r, ← RingHom.comp_apply,
        RingHom.ext_rat (algebraMap ℚ (aux_sym_765 g)) ((algebraMap ℂ (aux_sym_765 g)).comp (algebraMap ℚ ℂ))]
    rw [h]
    exact alg_hom_complex_of_subfield_lem M (SubfieldClass.ratCast_mem _ r)
  | add F G _ _ hF hG => exact hF.add hG
  | mul F G _ _ hF hG => exact hF.mul hG

end aux_sym_5167.aux_sym_6953
