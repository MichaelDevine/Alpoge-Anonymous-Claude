import Proofs.CoreArithmetic.CoreArithmeticNs2556DPoly4

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.LT.CoreArithmeticNs2556
open Matrix Complex MatrixLinearNs2372

variable {g₁ r₁ g r : ℕ}

theorem matrix_linear_eq_lem_12134 (s : ArtinGaloisNs1088 (g₁ + r₁)) (T : ArtinGaloisNs1088 (g + r)) (x y) :
    zmodDef_96 s T x y = fromBlocks s 0 0 T ((convex_measure_eq_lem_4402 g₁ r₁ g r).symm x) ((convex_measure_eq_lem_4402 g₁ r₁ g r).symm y) := by
  simp [zmodDef_96, reindex_apply]
@[simp] theorem matrix_linear_eq_lem_4962 (i : Fin g₁) : (convex_measure_eq_lem_4402 g₁ r₁ g r).symm (Fin.castAdd (r₁ + r) (Fin.castAdd g i)) = .inl (Fin.castAdd r₁ i) := by
  rw [Equiv.symm_apply_eq, core_arithmetic_eq_lem_9416]
@[simp] theorem matrix_linear_eq_lem_7012 (j : Fin r₁) : (convex_measure_eq_lem_4402 g₁ r₁ g r).symm (Fin.natAdd (g₁ + g) (Fin.castAdd r j)) = .inl (Fin.natAdd g₁ j) := by
  rw [Equiv.symm_apply_eq, core_arithmetic_eq_lem_18648]
@[simp] theorem matrix_linear_eq_lem_754 (i : Fin g) : (convex_measure_eq_lem_4402 g₁ r₁ g r).symm (Fin.castAdd (r₁ + r) (Fin.natAdd g₁ i)) = .inr (Fin.castAdd r i) := by
  rw [Equiv.symm_apply_eq, core_arithmetic_eq_lem_25412]
@[simp] theorem matrix_linear_eq_lem_11900 (j : Fin r) : (convex_measure_eq_lem_4402 g₁ r₁ g r).symm (Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j)) = .inr (Fin.natAdd g j) := by
  rw [Equiv.symm_apply_eq, core_arithmetic_eq_lem_12984]

theorem matrix_linear_lt_lem_80 (s : ArtinGaloisNs1088 (g₁ + r₁)) (T : ArtinGaloisNs1088 (g + r)) : tau_2 (zmodDef_96 s T) = polyDef_4 (tau_2 s) (tau_2 T) := by
  apply core_arithmetic_eq_of_matrix_lem_678 <;> intro i j <;> simp [tau_2, matrix_linear_eq_lem_12134]
theorem matrix_linear_lt_lem_396 (s : ArtinGaloisNs1088 (g₁ + r₁)) (T : ArtinGaloisNs1088 (g + r)) : submoduleDef_176 (zmodDef_96 s T) = polyDef_4 (submoduleDef_176 s) (submoduleDef_176 T) := by
  apply core_arithmetic_eq_of_matrix_lem_678 <;> intro i j <;> simp [submoduleDef_176, matrix_linear_eq_lem_12134]
theorem matrix_linear_eq_lem_11626 (s : ArtinGaloisNs1088 (g₁ + r₁)) (T : ArtinGaloisNs1088 (g + r)) :
    (zmodDef_96 s T).submatrix (Fin.natAdd (g₁ + g)) (Fin.natAdd (g₁ + g)) =
      polyDef_4 (s.submatrix (Fin.natAdd g₁) (Fin.natAdd g₁)) (T.submatrix (Fin.natAdd g) (Fin.natAdd g)) := by
  apply core_arithmetic_eq_of_matrix_lem_678 <;> intro i j <;> simp [matrix_linear_eq_lem_12134]
theorem abs_lt_lem_398 (s : ArtinGaloisNs1088 (g₁ + r₁)) (T : ArtinGaloisNs1088 (g + r)) : (zmodDef_96 s T)ᵀ = zmodDef_96 sᵀ Tᵀ := by
  ext x y; simp only [transpose_apply, matrix_linear_eq_lem_12134]
  rcases (convex_measure_eq_lem_4402 g₁ r₁ g r).symm x with a | a <;> rcases (convex_measure_eq_lem_4402 g₁ r₁ g r).symm y with b | b <;> simp
theorem matrix_linear_eq_lem_12146 {s s' : ArtinGaloisNs1088 (g₁ + r₁)} {T T' : ArtinGaloisNs1088 (g + r)} (h : zmodDef_96 s T = zmodDef_96 s' T') : s = s' ∧ T = T' := by
  constructor
  · ext a b; have := congrFun (congrFun h (convex_measure_eq_lem_4402 g₁ r₁ g r (.inl a))) (convex_measure_eq_lem_4402 g₁ r₁ g r (.inl b))
    simpa [matrix_linear_eq_lem_12134] using this
  · ext a b; have := congrFun (congrFun h (convex_measure_eq_lem_4402 g₁ r₁ g r (.inr a))) (convex_measure_eq_lem_4402 g₁ r₁ g r (.inr b))
    simpa [matrix_linear_eq_lem_12134] using this


section PD
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
theorem matrix_eq_zero_lem_224 {k : Type} [Fintype k] {M : Matrix k k ℝ} (hM : M.PosDef) (v : k → ℝ) : 0 ≤ star v ⬝ᵥ M *ᵥ v := by
  by_cases core_arithmetic_eq_lem_15176 : v = 0
  · simp [core_arithmetic_eq_lem_15176]
  · exact le_of_lt (hM.dotProduct_mulVec_pos core_arithmetic_eq_lem_15176)
theorem matrix_linear_prop_of_matrix_lem_292 {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (fromBlocks A 0 0 B).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hA.isHermitian.fromBlocks (by simp) hB.isHermitian) ?_
  intro x hx
  have e : star x ⬝ᵥ fromBlocks A 0 0 B *ᵥ x =
      star (fun a => x (Sum.inl a)) ⬝ᵥ A *ᵥ (fun a => x (Sum.inl a)) + star (fun a => x (Sum.inr a)) ⬝ᵥ B *ᵥ (fun a => x (Sum.inr a)) := by
    simp [dotProduct, fromBlocks_mulVec, Fintype.sum_sum_type, mulVec]
  rw [e]
  by_cases hu : (fun a => x (Sum.inl a)) = 0
  · have core_arithmetic_eq_lem_15176 : (fun a => x (Sum.inr a)) ≠ 0 := by
      intro core_arithmetic_eq_lem_15176; apply hx; funext c; rcases c with a | a
      · exact congrFun hu a
      · exact congrFun core_arithmetic_eq_lem_15176 a
    have := hB.dotProduct_mulVec_pos core_arithmetic_eq_lem_15176; have := matrix_eq_zero_lem_224 hA (fun a => x (Sum.inl a)); linarith
  · have := hA.dotProduct_mulVec_pos hu; have := matrix_eq_zero_lem_224 hB (fun a => x (Sum.inr a)); linarith
end PD

section h_step_hyp_24734
variable {m₁ m₂ : ℕ}
theorem matrix_linear_eq_of_matrix_lem_508 {R : Type} [Zero R] {n₁ n₂ : ℕ} {A A' : Matrix (Fin m₁) (Fin n₁) R} {B B' : Matrix (Fin m₂) (Fin n₂) R}
    (h : polyDef_4 A B = polyDef_4 A' B') : A = A' ∧ B = B' := by
  constructor
  · ext i j; have := congrFun (congrFun h (Fin.castAdd m₂ i)) (Fin.castAdd n₂ j); simpa using this
  · ext i j; have := congrFun (congrFun h (Fin.natAdd m₁ i)) (Fin.natAdd n₁ j); simpa using this
theorem matrix_linear_iff_of_matrix_lem_38 (A : Matrix (Fin m₁) (Fin m₁) ℝ) (B : Matrix (Fin m₂) (Fin m₂) ℝ) :
    (polyDef_4 A B).PosDef ↔ A.PosDef ∧ B.PosDef := by
  constructor
  · intro h
    have e1 : (polyDef_4 A B).submatrix (Fin.castAdd m₂) (Fin.castAdd m₂) = A := by ext i j; simp
    have e2 : (polyDef_4 A B).submatrix (Fin.natAdd m₁) (Fin.natAdd m₁) = B := by ext i j; simp
    exact ⟨e1 ▸ h.submatrix (Fin.castAdd_injective _ _), e2 ▸ h.submatrix (Fin.natAdd_injective _ _)⟩
  · rintro ⟨hA, hB⟩
    have : polyDef_4 A B = (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      simp [polyDef_4, reindex_apply]
    rw [this]; exact (matrix_linear_prop_of_matrix_lem_292 hA hB).submatrix finSumFinEquiv.symm.injective
theorem matrix_linear_iff_of_matrix_lem_46 {R : Type} [CommRing R] (A : Matrix (Fin m₁) (Fin m₁) R) (B : Matrix (Fin m₂) (Fin m₂) R) :
    (polyDef_4 A B).IsSymm ↔ A.IsSymm ∧ B.IsSymm := by
  constructor
  · intro h
    have : polyDef_4 Aᵀ Bᵀ = polyDef_4 A B := by
      rw [← h.eq]; apply core_arithmetic_eq_of_matrix_lem_678 <;> intro i j <;> simp
    exact ⟨(matrix_linear_eq_of_matrix_lem_508 this).1, (matrix_linear_eq_of_matrix_lem_508 this).2⟩
  · rintro ⟨hA, hB⟩
    show (polyDef_4 A B)ᵀ = polyDef_4 A B
    apply core_arithmetic_eq_of_matrix_lem_678 <;> intro i j <;> simp [hA.apply, hB.apply]
end h_step_hyp_24734

variable {g₁ r₁ g r : ℕ}
theorem matrix_linear_iff_lem_960 (s : ArtinGaloisNs1088 (g₁ + r₁)) (T : ArtinGaloisNs1088 (g + r)) : (zmodDef_96 s T).IsSymm ↔ s.IsSymm ∧ T.IsSymm := by
  constructor
  · intro h
    have := matrix_linear_eq_lem_12146 (h.eq.symm.trans (abs_lt_lem_398 s T)).symm
    exact ⟨this.1, this.2⟩
  · rintro ⟨h1, h2⟩
    show (zmodDef_96 s T)ᵀ = zmodDef_96 s T
    rw [abs_lt_lem_398, h1.eq, h2.eq]

theorem matrix_linear_iff_lem_672 (s : ArtinGaloisNs1088 (g₁ + r₁)) (T : ArtinGaloisNs1088 (g + r)) :
    zmodDef_96 s T ∈ absDef_574 (g₁ + g) (r₁ + r) ↔ s ∈ absDef_574 g₁ r₁ ∧ T ∈ absDef_574 g r := by
  have e : (zmodDef_96 s T).submatrix (Fin.castAdd (r₁ + r)) (Fin.castAdd (r₁ + r)) = polyDef_4 (tau_2 s) (tau_2 T) := matrix_linear_lt_lem_80 s T
  simp only [absDef_574, Set.mem_setOf_eq, absDef_314]
  rw [e, core_arithmetic_eq_of_matrix_lem_342 _ (by simp), matrix_linear_iff_of_matrix_lem_38, matrix_linear_iff_of_matrix_lem_46, matrix_linear_iff_lem_960]
  simp only [tau_2]
  tauto


section IsMatrixLinearExistsPred124
variable {g₁ r₁ g r : ℕ}
theorem matrix_linear_eq_of_matrix_lem_832 {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) ℝ) (B : Matrix (Fin m₂) (Fin m₂) ℝ) (x : Fin (m₁ + m₂) → ℝ) :
    x ⬝ᵥ polyDef_4 A B *ᵥ x = (fun i => x (Fin.castAdd m₂ i)) ⬝ᵥ A *ᵥ (fun i => x (Fin.castAdd m₂ i)) +
      (fun i => x (Fin.natAdd m₁ i)) ⬝ᵥ B *ᵥ (fun i => x (Fin.natAdd m₁ i)) := by
  simp [dotProduct, mulVec, Fin.sum_univ_add]

theorem det_mem_lem_18 {k : ℕ} {τ : ArtinGaloisNs1088 k} (h : τ ∈ absDef_314 k) : IsUnit (τ.map im).det :=
  isUnit_iff_ne_zero.2 (ne_of_gt h.2.det_pos)

theorem matrix_linear_eq_lem_4814 {s : ArtinGaloisNs1088 (g₁ + r₁)} {T : ArtinGaloisNs1088 (g + r)} (hs : s ∈ absDef_574 g₁ r₁) (hT : T ∈ absDef_574 g r) :
    polynomial_rings_eq_lem_2610 (zmodDef_96 s T) = fromRows (polyDef_4 (polynomial_rings_eq_lem_2610 s).toRows₁ (polynomial_rings_eq_lem_2610 T).toRows₁) (polyDef_4 (polynomial_rings_eq_lem_2610 s).toRows₂ (polynomial_rings_eq_lem_2610 T).toRows₂) := by
  have h1 : IsUnit ((tau_2 s).map im).det := det_mem_lem_18 hs.2
  have h2 : IsUnit ((tau_2 T).map im).det := det_mem_lem_18 hT.2
  simp only [polynomial_rings_eq_lem_2610, matrix_linear_lt_lem_80, matrix_linear_lt_lem_396, core_arithmetic_eq_of_matrix_lem_342 _ Complex.zero_re, core_arithmetic_eq_of_matrix_lem_342 _ Complex.zero_im, core_arithmetic_eq_of_matrix_det_lem_40 _ _ h1 h2, core_arithmetic_eq_of_matrix_lem_216,
    core_arithmetic_eq_of_matrix_lem_576, core_arithmetic_eq_of_matrix_lem_886, toRows₁_fromRows, toRows₂_fromRows]

theorem matrix_linear_eq_lem_11180 {s : ArtinGaloisNs1088 (g₁ + r₁)} {T : ArtinGaloisNs1088 (g + r)} (hs : s ∈ absDef_574 g₁ r₁) (hT : T ∈ absDef_574 g r) :
    matrixLinearDef_1370 (zmodDef_96 s T) = polyDef_4 (matrixLinearDef_1370 s) (matrixLinearDef_1370 T) := by
  have e : (polynomial_rings_eq_lem_2610 (zmodDef_96 s T)).toRows₂ = polyDef_4 (polynomial_rings_eq_lem_2610 s).toRows₂ (polynomial_rings_eq_lem_2610 T).toRows₂ := by rw [matrix_linear_eq_lem_4814 hs hT, toRows₂_fromRows]
  simp only [matrixLinearDef_1370, e, matrixMatrixDef_14, core_arithmetic_eq_of_matrix_lem_342 _ Complex.ofReal_zero, core_arithmetic_eq_of_matrix_lem_46, matrix_linear_lt_lem_396, core_arithmetic_eq_of_matrix_lem_216, core_arithmetic_eq_of_matrix_lem_442, core_arithmetic_eq_of_matrix_lem_708, matrix_linear_eq_lem_11626]

theorem matrix_linear_prop_lem_282 {m₁ m₂ : ℕ} {c : ℝ} {τ₁ : ArtinGaloisNs1088 m₁} {τ₂ : ArtinGaloisNs1088 m₂} (h1 : CombinatoricsGraphNs10 c τ₁) (h2 : CombinatoricsGraphNs10 c τ₂)
    (h : polyDef_4 τ₁ τ₂ ∈ absDef_314 (m₁ + m₂)) : CombinatoricsGraphNs10 c (polyDef_4 τ₁ τ₂) := by
  have p1 : ∀ i, 0 < (τ₁ i i).im := fun i => by simpa using h1.1.2.diag_pos (i := i)
  have p2 : ∀ i, 0 < (τ₂ i i).im := fun i => by simpa using h2.1.2.diag_pos (i := i)
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · intro i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using h1.2.1 i
    · simpa using h2.2.1 i
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using h1.2.2.1 i j
    · simpa using (p1 i).le
    · simpa using (p2 i).le
    · simpa using h2.2.2.1 i j
  · intro x
    rw [core_arithmetic_eq_of_matrix_lem_342 _ Complex.zero_im, matrix_linear_eq_of_matrix_lem_832, Fin.sum_univ_add]
    have a1 := h1.2.2.2.1 (fun i => x (Fin.castAdd m₂ i))
    have a2 := h2.2.2.2.1 (fun i => x (Fin.natAdd m₁ i))
    simp only [core_arithmetic_eq_zero_lem_430, matrix_eq_lem_2632]
    linarith [mul_add c (∑ i, (τ₁ i i).im * x (Fin.castAdd m₂ i) ^ 2) (∑ i, (τ₂ i i).im * x (Fin.natAdd m₁ i) ^ 2)]
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using h1.2.2.2.2 i j
    · norm_num
    · norm_num
    · simpa using h2.2.2.2.2 i j

theorem matrix_linear_prop_lem_104 (c : ℝ) (s : ArtinGaloisNs1088 (g₁ + r₁)) (T : ArtinGaloisNs1088 (g + r)) (hs : IsSubmoduleMatrixAbsLePred c s) (hT : IsSubmoduleMatrixAbsLePred c T) :
    IsSubmoduleMatrixAbsLePred c (zmodDef_96 s T) := by
  have hm : zmodDef_96 s T ∈ absDef_574 (g₁ + g) (r₁ + r) := (matrix_linear_iff_lem_672 s T).2 ⟨hs.1, hT.1⟩
  refine ⟨hm, ?_, ?_, ?_⟩
  · rw [matrix_linear_lt_lem_80]; exact matrix_linear_prop_lem_282 hs.2.1 hT.2.1 (matrix_linear_lt_lem_80 s T ▸ hm.2)
  · rw [matrix_linear_eq_lem_4814 hs.1 hT.1]
    intro i j
    rcases i with i | i <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [toRows₁] using hs.2.2.1 (.inl i) j
    · simp
    · simp
    · simpa [toRows₁] using hT.2.2.1 (.inl i) j
    · simpa [toRows₂] using hs.2.2.1 (.inr i) j
    · simp
    · simp
    · simpa [toRows₂] using hT.2.2.1 (.inr i) j
  · rw [matrix_linear_eq_lem_11180 hs.1 hT.1]
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hs.2.2.2 i j
    · simp
    · simp
    · simpa using hT.2.2.2 i j
end IsMatrixLinearExistsPred124

end OptimalSubvarieties.LT.CoreArithmeticNs2556
