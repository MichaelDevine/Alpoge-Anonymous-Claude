import Proofs.Matrix.MatrixDetComplex70

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.LT.AuxNs4376
open Matrix Complex aux_sym_9078

variable {g₁ r₁ g r : ℕ}

theorem aux_sym_9566 (s : aux_sym_3628 (g₁ + r₁)) (T : aux_sym_3628 (g + r)) (x y) :
    aux_sym_2836 s T x y = fromBlocks s 0 0 T ((aux_sym_6586 g₁ r₁ g r).symm x) ((aux_sym_6586 g₁ r₁ g r).symm y) := by
  simp [aux_sym_2836, reindex_apply]
@[simp] theorem aux_eq_lem_5895 (i : Fin g₁) : (aux_sym_6586 g₁ r₁ g r).symm (Fin.castAdd (r₁ + r) (Fin.castAdd g i)) = .inl (Fin.castAdd r₁ i) := by
  rw [Equiv.symm_apply_eq, aux_eq_lem_6045]
@[simp] theorem aux_eq_lem_8161 (j : Fin r₁) : (aux_sym_6586 g₁ r₁ g r).symm (Fin.natAdd (g₁ + g) (Fin.castAdd r j)) = .inl (Fin.natAdd g₁ j) := by
  rw [Equiv.symm_apply_eq, aux_eq_lem_12046]
@[simp] theorem aux_eq_lem_965 (i : Fin g) : (aux_sym_6586 g₁ r₁ g r).symm (Fin.castAdd (r₁ + r) (Fin.natAdd g₁ i)) = .inr (Fin.castAdd r i) := by
  rw [Equiv.symm_apply_eq, aux_eq_lem_16402]
@[simp] theorem aux_eq_lem_14056 (j : Fin r) : (aux_sym_6586 g₁ r₁ g r).symm (Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j)) = .inr (Fin.natAdd g j) := by
  rw [Equiv.symm_apply_eq, aux_eq_lem_8353]

theorem aux_eq_lem_2875 (s : aux_sym_3628 (g₁ + r₁)) (T : aux_sym_3628 (g + r)) : aux_sym_358 (aux_sym_2836 s T) = aux_sym_687 (aux_sym_358 s) (aux_sym_358 T) := by
  apply eq_of_matrix_lem_719 <;> intro i j <;> simp [aux_sym_358, aux_sym_9566]
theorem aux_eq_lem_13861 (s : aux_sym_3628 (g₁ + r₁)) (T : aux_sym_3628 (g + r)) : aux_sym_5578 (aux_sym_2836 s T) = aux_sym_687 (aux_sym_5578 s) (aux_sym_5578 T) := by
  apply eq_of_matrix_lem_719 <;> intro i j <;> simp [aux_sym_5578, aux_sym_9566]
theorem aux_lem_27586 (s : aux_sym_3628 (g₁ + r₁)) (T : aux_sym_3628 (g + r)) :
    (aux_sym_2836 s T).submatrix (Fin.natAdd (g₁ + g)) (Fin.natAdd (g₁ + g)) =
      aux_sym_687 (s.submatrix (Fin.natAdd g₁) (Fin.natAdd g₁)) (T.submatrix (Fin.natAdd g) (Fin.natAdd g)) := by
  apply eq_of_matrix_lem_719 <;> intro i j <;> simp [aux_sym_9566]
theorem aux_eq_lem_12384 (s : aux_sym_3628 (g₁ + r₁)) (T : aux_sym_3628 (g + r)) : (aux_sym_2836 s T)ᵀ = aux_sym_2836 sᵀ Tᵀ := by
  ext x y; simp only [transpose_apply, aux_sym_9566]
  rcases (aux_sym_6586 g₁ r₁ g r).symm x with a | a <;> rcases (aux_sym_6586 g₁ r₁ g r).symm y with b | b <;> simp
theorem aux_eq_lem_14366 {s s' : aux_sym_3628 (g₁ + r₁)} {T T' : aux_sym_3628 (g + r)} (h : aux_sym_2836 s T = aux_sym_2836 s' T') : s = s' ∧ T = T' := by
  constructor
  · ext a b; have := congrFun (congrFun h (aux_sym_6586 g₁ r₁ g r (.inl a))) (aux_sym_6586 g₁ r₁ g r (.inl b))
    simpa [aux_sym_9566] using this
  · ext a b; have := congrFun (congrFun h (aux_sym_6586 g₁ r₁ g r (.inr a))) (aux_sym_6586 g₁ r₁ g r (.inr b))
    simpa [aux_sym_9566] using this


section PD
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
theorem le_of_matrix_lem_147 {k : Type} [Fintype k] {M : Matrix k k ℝ} (hM : M.PosDef) (v : k → ℝ) : 0 ≤ star v ⬝ᵥ M *ᵥ v := by
  by_cases aux_sym_6589 : v = 0
  · simp [aux_sym_6589]
  · exact le_of_lt (hM.dotProduct_mulVec_pos aux_sym_6589)
theorem of_matrix_lem_381 {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (fromBlocks A 0 0 B).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hA.isHermitian.fromBlocks (by simp) hB.isHermitian) ?_
  intro x hx
  have e : star x ⬝ᵥ fromBlocks A 0 0 B *ᵥ x =
      star (fun a => x (Sum.inl a)) ⬝ᵥ A *ᵥ (fun a => x (Sum.inl a)) + star (fun a => x (Sum.inr a)) ⬝ᵥ B *ᵥ (fun a => x (Sum.inr a)) := by
    simp [dotProduct, fromBlocks_mulVec, Fintype.sum_sum_type, mulVec]
  rw [e]
  by_cases hu : (fun a => x (Sum.inl a)) = 0
  · have aux_sym_6589 : (fun a => x (Sum.inr a)) ≠ 0 := by
      intro aux_sym_6589; apply hx; funext c; rcases c with a | a
      · exact congrFun hu a
      · exact congrFun aux_sym_6589 a
    have := hB.dotProduct_mulVec_pos aux_sym_6589; have := le_of_matrix_lem_147 hA (fun a => x (Sum.inl a)); linarith
  · have := hA.dotProduct_mulVec_pos hu; have := le_of_matrix_lem_147 hB (fun a => x (Sum.inr a)); linarith
end PD

section h_step_21887
variable {m₁ m₂ : ℕ}
theorem eq_of_matrix_lem_334 {R : Type} [Zero R] {n₁ n₂ : ℕ} {A A' : Matrix (Fin m₁) (Fin n₁) R} {B B' : Matrix (Fin m₂) (Fin n₂) R}
    (h : aux_sym_687 A B = aux_sym_687 A' B') : A = A' ∧ B = B' := by
  constructor
  · ext i j; have := congrFun (congrFun h (Fin.castAdd m₂ i)) (Fin.castAdd n₂ j); simpa using this
  · ext i j; have := congrFun (congrFun h (Fin.natAdd m₁ i)) (Fin.natAdd n₁ j); simpa using this
theorem iff_of_matrix_lem_26 (A : Matrix (Fin m₁) (Fin m₁) ℝ) (B : Matrix (Fin m₂) (Fin m₂) ℝ) :
    (aux_sym_687 A B).PosDef ↔ A.PosDef ∧ B.PosDef := by
  constructor
  · intro h
    have e1 : (aux_sym_687 A B).submatrix (Fin.castAdd m₂) (Fin.castAdd m₂) = A := by ext i j; simp
    have e2 : (aux_sym_687 A B).submatrix (Fin.natAdd m₁) (Fin.natAdd m₁) = B := by ext i j; simp
    exact ⟨e1 ▸ h.submatrix (Fin.castAdd_injective _ _), e2 ▸ h.submatrix (Fin.natAdd_injective _ _)⟩
  · rintro ⟨hA, hB⟩
    have : aux_sym_687 A B = (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      simp [aux_sym_687, reindex_apply]
    rw [this]; exact (of_matrix_lem_381 hA hB).submatrix finSumFinEquiv.symm.injective
theorem iff_of_matrix_lem_33 {R : Type} [CommRing R] (A : Matrix (Fin m₁) (Fin m₁) R) (B : Matrix (Fin m₂) (Fin m₂) R) :
    (aux_sym_687 A B).IsSymm ↔ A.IsSymm ∧ B.IsSymm := by
  constructor
  · intro h
    have : aux_sym_687 Aᵀ Bᵀ = aux_sym_687 A B := by
      rw [← h.eq]; apply eq_of_matrix_lem_719 <;> intro i j <;> simp
    exact ⟨(eq_of_matrix_lem_334 this).1, (eq_of_matrix_lem_334 this).2⟩
  · rintro ⟨hA, hB⟩
    show (aux_sym_687 A B)ᵀ = aux_sym_687 A B
    apply eq_of_matrix_lem_719 <;> intro i j <;> simp [hA.apply, hB.apply]
end h_step_21887

variable {g₁ r₁ g r : ℕ}
theorem aux_iff_lem_1550 (s : aux_sym_3628 (g₁ + r₁)) (T : aux_sym_3628 (g + r)) : (aux_sym_2836 s T).IsSymm ↔ s.IsSymm ∧ T.IsSymm := by
  constructor
  · intro h
    have := aux_eq_lem_14366 (h.eq.symm.trans (aux_eq_lem_12384 s T)).symm
    exact ⟨this.1, this.2⟩
  · rintro ⟨h1, h2⟩
    show (aux_sym_2836 s T)ᵀ = aux_sym_2836 s T
    rw [aux_eq_lem_12384, h1.eq, h2.eq]

theorem aux_iff_lem_1123 (s : aux_sym_3628 (g₁ + r₁)) (T : aux_sym_3628 (g + r)) :
    aux_sym_2836 s T ∈ aux_sym_10858 (g₁ + g) (r₁ + r) ↔ s ∈ aux_sym_10858 g₁ r₁ ∧ T ∈ aux_sym_10858 g r := by
  have e : (aux_sym_2836 s T).submatrix (Fin.castAdd (r₁ + r)) (Fin.castAdd (r₁ + r)) = aux_sym_687 (aux_sym_358 s) (aux_sym_358 T) := aux_eq_lem_2875 s T
  simp only [aux_sym_10858, Set.mem_setOf_eq, aux_sym_5808]
  rw [e, eq_of_matrix_lem_333 _ (by simp), iff_of_matrix_lem_26, iff_of_matrix_lem_33, aux_iff_lem_1550]
  simp only [aux_sym_358]
  tauto


section aux_sym_2561
variable {g₁ r₁ g r : ℕ}
theorem eq_of_matrix_lem_549 {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) ℝ) (B : Matrix (Fin m₂) (Fin m₂) ℝ) (x : Fin (m₁ + m₂) → ℝ) :
    x ⬝ᵥ aux_sym_687 A B *ᵥ x = (fun i => x (Fin.castAdd m₂ i)) ⬝ᵥ A *ᵥ (fun i => x (Fin.castAdd m₂ i)) +
      (fun i => x (Fin.natAdd m₁ i)) ⬝ᵥ B *ᵥ (fun i => x (Fin.natAdd m₁ i)) := by
  simp [dotProduct, mulVec, Fin.sum_univ_add]

theorem det_lem_43 {k : ℕ} {τ : aux_sym_3628 k} (h : τ ∈ aux_sym_5808 k) : IsUnit (τ.map im).det :=
  isUnit_iff_ne_zero.2 (ne_of_gt h.2.det_pos)

theorem aux_eq_lem_5682 {s : aux_sym_3628 (g₁ + r₁)} {T : aux_sym_3628 (g + r)} (hs : s ∈ aux_sym_10858 g₁ r₁) (hT : T ∈ aux_sym_10858 g r) :
    aux_sym_4028 (aux_sym_2836 s T) = fromRows (aux_sym_687 (aux_sym_4028 s).toRows₁ (aux_sym_4028 T).toRows₁) (aux_sym_687 (aux_sym_4028 s).toRows₂ (aux_sym_4028 T).toRows₂) := by
  have h1 : IsUnit ((aux_sym_358 s).map im).det := det_lem_43 hs.2
  have h2 : IsUnit ((aux_sym_358 T).map im).det := det_lem_43 hT.2
  simp only [aux_sym_4028, aux_eq_lem_2875, aux_eq_lem_13861, eq_of_matrix_lem_333 _ Complex.zero_re, eq_of_matrix_lem_333 _ Complex.zero_im, eq_of_matrix_det_lem_85 _ _ h1 h2, eq_of_matrix_lem_216,
    eq_of_matrix_lem_602, eq_of_matrix_lem_946, toRows₁_fromRows, toRows₂_fromRows]

theorem aux_eq_lem_13141 {s : aux_sym_3628 (g₁ + r₁)} {T : aux_sym_3628 (g + r)} (hs : s ∈ aux_sym_10858 g₁ r₁) (hT : T ∈ aux_sym_10858 g r) :
    aux_sym_9323 (aux_sym_2836 s T) = aux_sym_687 (aux_sym_9323 s) (aux_sym_9323 T) := by
  have e : (aux_sym_4028 (aux_sym_2836 s T)).toRows₂ = aux_sym_687 (aux_sym_4028 s).toRows₂ (aux_sym_4028 T).toRows₂ := by rw [aux_eq_lem_5682 hs hT, toRows₂_fromRows]
  simp only [aux_sym_9323, e, aux_sym_267, eq_of_matrix_lem_333 _ Complex.ofReal_zero, eq_of_matrix_lem_48, aux_eq_lem_13861, eq_of_matrix_lem_216, eq_of_matrix_lem_441, eq_of_matrix_lem_741, aux_lem_27586]

theorem aux_lem_3960 {m₁ m₂ : ℕ} {c : ℝ} {τ₁ : aux_sym_3628 m₁} {τ₂ : aux_sym_3628 m₂} (h1 : AuxNs143 c τ₁) (h2 : AuxNs143 c τ₂)
    (h : aux_sym_687 τ₁ τ₂ ∈ aux_sym_5808 (m₁ + m₂)) : AuxNs143 c (aux_sym_687 τ₁ τ₂) := by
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
    rw [eq_of_matrix_lem_333 _ Complex.zero_im, eq_of_matrix_lem_549, Fin.sum_univ_add]
    have a1 := h1.2.2.2.1 (fun i => x (Fin.castAdd m₂ i))
    have a2 := h2.2.2.2.1 (fun i => x (Fin.natAdd m₁ i))
    simp only [aux_eq_lem_6502, aux_eq_lem_14375]
    linarith [mul_add c (∑ i, (τ₁ i i).im * x (Fin.castAdd m₂ i) ^ 2) (∑ i, (τ₂ i i).im * x (Fin.natAdd m₁ i) ^ 2)]
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using h1.2.2.2.2 i j
    · norm_num
    · norm_num
    · simpa using h2.2.2.2.2 i j

theorem aux_lem_1305 (c : ℝ) (s : aux_sym_3628 (g₁ + r₁)) (T : aux_sym_3628 (g + r)) (hs : auxDef_12497 c s) (hT : auxDef_12497 c T) :
    auxDef_12497 c (aux_sym_2836 s T) := by
  have hm : aux_sym_2836 s T ∈ aux_sym_10858 (g₁ + g) (r₁ + r) := (aux_iff_lem_1123 s T).2 ⟨hs.1, hT.1⟩
  refine ⟨hm, ?_, ?_, ?_⟩
  · rw [aux_eq_lem_2875]; exact aux_lem_3960 hs.2.1 hT.2.1 (aux_eq_lem_2875 s T ▸ hm.2)
  · rw [aux_eq_lem_5682 hs.1 hT.1]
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
  · rw [aux_eq_lem_13141 hs.1 hT.1]
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hs.2.2.2 i j
    · simp
    · simp
    · simpa using hT.2.2.2 i j
end aux_sym_2561

end aux_sym_2832.LT.AuxNs4376
