import Proofs.Convex.ConvexMatrixDet2

set_option autoImplicit false

open Matrix aux_sym_9078

namespace aux_sym_2832

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g r : ℕ}

theorem aux_eq_lem_3072 (i : Fin g) : aux_sym_7858 g r (Sum.inl (Sum.inl i)) = Sum.inl (Fin.castAdd r i) := rfl
theorem aux_eq_lem_5751 (i : Fin g) : aux_sym_7858 g r (Sum.inl (Sum.inr i)) = Sum.inr (Fin.castAdd r i) := rfl
theorem aux_eq_lem_6669 (j : Fin r) : aux_sym_7858 g r (Sum.inr (Sum.inl j)) = Sum.inl (Fin.natAdd g j) := rfl
theorem aux_eq_lem_11879 (j : Fin r) : aux_sym_7858 g r (Sum.inr (Sum.inr j)) = Sum.inr (Fin.natAdd g j) := rfl

theorem eq_of_matrix_lem_383 {R : Type} [Field R] (a : AuxNs196 g R) (v : aux_sym_8656 g r R) (v' : Matrix (Fin r) (aux_sym_6975 g) R)
    (S c d : AuxNs4330 r R) (x y : aux_sym_6975 g ⊕ (Fin r ⊕ Fin r)) :
    aux_sym_7739 a v v' S c d (aux_sym_7858 g r x) (aux_sym_7858 g r y) = fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d) x y := by
  simp [aux_sym_7739, Matrix.reindex_apply]

theorem aux_eq_lem_1003 {R : Type} {A B : AuxNs196 (g + r) R} (h : ∀ x y, A (aux_sym_7858 g r x) (aux_sym_7858 g r y) = B (aux_sym_7858 g r x) (aux_sym_7858 g r y)) :
    A = B := by
  ext i j
  obtain ⟨x, rfl⟩ := (aux_sym_7858 g r).surjective i
  obtain ⟨y, rfl⟩ := (aux_sym_7858 g r).surjective j
  exact h x y

theorem aux_eq_lem_16466 {R : Type} [Field R] (c c' t : R) (a a' : AuxNs196 g R) (v v' : aux_sym_8656 g r R) (S S' : AuxNs4330 r R) :
    aux_sym_241 c a v S + t • aux_sym_241 c' a' v' S' = aux_sym_241 (c + t * c') (a + t • a') (v + t • v') (S + t • S') := by
  refine aux_eq_lem_1003 fun x y => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, aux_sym_241, eq_of_matrix_lem_383, smul_eq_mul]
  rcases x with x | x | x <;> rcases y with y | y | y
  all_goals
    try simp [Matrix.one_apply, Matrix.add_mul, Matrix.smul_mul]
  all_goals
    try (split_ifs <;> ring)
  all_goals
    try ring

theorem aux_eq_lem_3189 {R : Type} [Field R] (c : R) (a : AuxNs196 g R) (v : aux_sym_8656 g r R) (S : AuxNs4330 r R) :
    aux_sym_8626 (aux_sym_241 c a v S) = a := by
  ext i j
  have hi : Sum.map (Fin.castAdd r) (Fin.castAdd r) i = aux_sym_7858 g r (Sum.inl i) := by rcases i with i | i <;> rfl
  have hj : Sum.map (Fin.castAdd r) (Fin.castAdd r) j = aux_sym_7858 g r (Sum.inl j) := by rcases j with j | j <;> rfl
  simp only [aux_sym_8626, Matrix.submatrix_apply, hi, hj, aux_sym_241, eq_of_matrix_lem_383, fromBlocks_apply₁₁]

theorem aux_lem_28612 {R : Type} [Field R] (p q : aux_sym_8656 g r R) : (aux_sym_6869 p q).IsSymm := by
  rw [Matrix.IsSymm, aux_sym_6869, transpose_sub, transpose_mul, transpose_mul, transpose_mul, transpose_mul,
    transpose_transpose, transpose_transpose, J_transpose]
  first | (simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel) | noncomm_ring

theorem aux_iff_lem_521 {R : Type} [Field R] (c c' : R) (a a' : AuxNs196 g R) (v v' : aux_sym_8656 g r R) (S S' : AuxNs4330 r R) :
    aux_sym_241 c a v S = aux_sym_241 c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' := by
  constructor
  · intro h
    have hE : ∀ x y, fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) R)) 0) (fromBlocks (-c • 1) S 0 (c • 1)) x y =
        fromBlocks a' (fromCols 0 v') (fromRows (-(v'ᵀ * J (Fin g) R)) 0) (fromBlocks (-c' • 1) S' 0 (c' • 1)) x y :=
      fun x y => by
        have := congrFun (congrFun h (aux_sym_7858 g r x)) (aux_sym_7858 g r y)
        simpa only [aux_sym_241, eq_of_matrix_lem_383] using this
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hr : r = 0
      · exact Or.inl hr
      · right
        have j : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
        have := hE (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr j))
        simpa using this
    · ext i j; have := hE (Sum.inl i) (Sum.inl j); simpa using this
    · ext i j; have := hE (Sum.inl i) (Sum.inr (Sum.inr j)); simpa using this
    · ext i j; have := hE (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)); simpa using this
  · rintro ⟨hc, rfl, rfl, rfl⟩
    rcases hc with hr | rfl
    · subst hr
      refine aux_eq_lem_1003 fun x y => ?_
      simp only [aux_sym_241, eq_of_matrix_lem_383]
      rcases x with x | x | x <;> rcases y with y | y | y <;> first | rfl | exact x.elim0 | exact y.elim0
    · rfl

theorem sum_eq_lem_829 {R : Type} [Field R] (A B : AuxNs196 (g + r) R) (x y : aux_sym_6975 g ⊕ (Fin r ⊕ Fin r)) :
    (A * B) (aux_sym_7858 g r x) (aux_sym_7858 g r y) = ∑ z : aux_sym_6975 g ⊕ (Fin r ⊕ Fin r), A (aux_sym_7858 g r x) (aux_sym_7858 g r z) * B (aux_sym_7858 g r z) (aux_sym_7858 g r y) := by
  rw [Matrix.mul_apply]
  exact (Fintype.sum_equiv (aux_sym_7858 g r) _ _ fun z => rfl).symm

theorem eq_of_matrix_lem_214 {R : Type} [Field R] (X Y : Matrix (aux_sym_6975 g ⊕ (Fin r ⊕ Fin r)) (aux_sym_6975 g ⊕ (Fin r ⊕ Fin r)) R) :
    reindex (aux_sym_7858 g r) (aux_sym_7858 g r) X * reindex (aux_sym_7858 g r) (aux_sym_7858 g r) Y = reindex (aux_sym_7858 g r) (aux_sym_7858 g r) (X * Y) := by
  simp only [reindex_apply, submatrix_mul_equiv]

theorem eq_of_matrix_lem_724 {R : Type} [Field R] (X Y : Matrix (aux_sym_6975 g ⊕ (Fin r ⊕ Fin r)) (aux_sym_6975 g ⊕ (Fin r ⊕ Fin r)) R) :
    reindex (aux_sym_7858 g r) (aux_sym_7858 g r) X - reindex (aux_sym_7858 g r) (aux_sym_7858 g r) Y = reindex (aux_sym_7858 g r) (aux_sym_7858 g r) (X - Y) := by
  ext i j; simp [reindex_apply]

theorem matrix_eq_zero_lem_25 {R : Type} [Field R] (v : aux_sym_8656 g r R) (w : Matrix (Fin r) (aux_sym_6975 g) R) :
    fromCols (0 : aux_sym_8656 g r R) v * fromRows w (0 : Matrix (Fin r) (aux_sym_6975 g) R) = 0 := by
  ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem aux_eq_lem_7498 {R : Type} [Field R] (a : AuxNs196 g R) (v : aux_sym_8656 g r R) :
    a * fromCols (0 : aux_sym_8656 g r R) v = fromCols 0 (a * v) := by
  ext i (j | j) <;> simp [Matrix.mul_apply]

theorem aux_eq_lem_5191 {R : Type} [Field R] (v : aux_sym_8656 g r R) (P Q D : AuxNs4330 r R) :
    fromCols (0 : aux_sym_8656 g r R) v * fromBlocks P Q 0 D = fromCols 0 (v * D) := by
  ext i (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem matrix_eq_lem_309 {R : Type} [Field R] (w : Matrix (Fin r) (aux_sym_6975 g) R) (a : AuxNs196 g R) :
    fromRows w (0 : Matrix (Fin r) (aux_sym_6975 g) R) * a = fromRows (w * a) 0 := by
  ext (i | i) j <;> simp [Matrix.mul_apply]

theorem matrix_eq_lem_236 {R : Type} [Field R] (P Q D : AuxNs4330 r R) (w : Matrix (Fin r) (aux_sym_6975 g) R) :
    fromBlocks P Q 0 D * fromRows w (0 : Matrix (Fin r) (aux_sym_6975 g) R) = fromRows (P * w) 0 := by
  ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem matrix_eq_lem_240 {R : Type} [Field R] (w : Matrix (Fin r) (aux_sym_6975 g) R) (v : aux_sym_8656 g r R) :
    fromRows w (0 : Matrix (Fin r) (aux_sym_6975 g) R) * fromCols (0 : aux_sym_8656 g r R) v = fromBlocks 0 (w * v) 0 0 := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply]

theorem aux_lem_3042 {R : Type} [Field R] (c c' : R) (a a' : AuxNs196 g R) (v v' : aux_sym_8656 g r R) (S S' : AuxNs4330 r R)
    (ha : aux_sym_2941 a) (ha' : aux_sym_2941 a') :
    aux_sym_241 c a v S * aux_sym_241 c' a' v' S' - aux_sym_241 c' a' v' S' * aux_sym_241 c a v S =
      aux_sym_241 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (aux_sym_6869 v v' + (2 * c') • S - (2 * c) • S') := by
  have h_step_6214 : aᵀ * J (Fin g) R = -(J (Fin g) R * a) := eq_neg_of_add_eq_zero_left ha
  have h_step_25875 : a'ᵀ * J (Fin g) R = -(J (Fin g) R * a') := eq_neg_of_add_eq_zero_left ha'
  have h_step_14446 : -(vᵀ * J (Fin g) R) * a' + (-c) • -(v'ᵀ * J (Fin g) R) -
      (-(v'ᵀ * J (Fin g) R) * a + (-c') • -(vᵀ * J (Fin g) R)) =
      -((a * v' - a' * v + c' • v - c • v')ᵀ * J (Fin g) R) := by
    simp only [transpose_sub, transpose_add, transpose_smul, transpose_mul, Matrix.sub_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_assoc, h_step_6214, h_step_25875, Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_smul]
    first | module | abel | noncomm_ring
  show reindex (aux_sym_7858 g r) (aux_sym_7858 g r) _ * reindex (aux_sym_7858 g r) (aux_sym_7858 g r) _ - reindex (aux_sym_7858 g r) (aux_sym_7858 g r) _ * reindex (aux_sym_7858 g r) (aux_sym_7858 g r) _ =
    reindex (aux_sym_7858 g r) (aux_sym_7858 g r) _
  rw [eq_of_matrix_lem_214, eq_of_matrix_lem_214, eq_of_matrix_lem_724]
  congr 1
  simp only [fromBlocks_multiply]
  rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp only [matrix_eq_zero_lem_25, aux_eq_lem_7498, aux_eq_lem_5191, matrix_eq_lem_309, matrix_eq_lem_236, matrix_eq_lem_240, fromBlocks_multiply]
  congr 1
  · ext i j; simp; abel
  · ext i (j | j) <;> simp [Matrix.mul_smul] <;> ring
  · ext (i | i) j
    · have h1 := congrFun (congrFun h_step_14446 i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at h1
      simp [Matrix.smul_mul] at h1 ⊢
      linear_combination h1
    · simp
  · ext (i | i) (j | j) <;> simp [aux_sym_6869, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc] <;> ring

theorem aux_eq_zero_lem_1436 {R : Type} [Field R] : aux_sym_241 (0 : R) (0 : AuxNs196 g R) (0 : aux_sym_8656 g r R) 0 = 0 := by
  refine aux_eq_lem_1003 fun x y => ?_
  simp only [aux_sym_241, eq_of_matrix_lem_383]
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp

theorem aux_lem_16203 {R : Type} [Field R] : aux_sym_2941 (0 : AuxNs196 g R) := by simp [aux_sym_2941]

theorem aux_eq_lem_1618 {R : Type} [Field R] (t c : R) (a : AuxNs196 g R) (v : aux_sym_8656 g r R) (S : AuxNs4330 r R) :
    t • aux_sym_241 c a v S = aux_sym_241 (t * c) (t • a) (t • v) (t • S) := by
  have := aux_eq_lem_16466 0 c t 0 a 0 v 0 S
  rw [aux_eq_zero_lem_1436, zero_add] at this
  rw [this]; simp

theorem aux_eq_lem_11190 (S : AuxNs4330 r ℚ) :
    fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0 = aux_sym_241 (0 : ℚ) 0 (0 : aux_sym_8656 g r ℚ) S := by
  refine aux_eq_lem_1003 fun x y => ?_
  simp only [aux_sym_241, eq_of_matrix_lem_383]
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
    simp [aux_eq_lem_3072, aux_eq_lem_5751, aux_eq_lem_6669, aux_eq_lem_11879, reindex_apply]

theorem aux_iff_lem_1069 (𝔲 : Sub r) (A : AuxNs196 (g + r) ℚ) : A ∈ aux_decl_215 g 𝔲 ↔ ∃ S ∈ 𝔲, A = aux_sym_241 0 0 0 S := by
  let K : LieSubalgebra ℚ (AuxNs196 (g + r) ℚ) :=
    { carrier := {A | ∃ S ∈ 𝔲, A = aux_sym_241 (0 : ℚ) 0 (0 : aux_sym_8656 g r ℚ) S}
      add_mem' := by
        rintro _ _ ⟨S, hS, rfl⟩ ⟨S', hS', rfl⟩
        refine ⟨S + S', add_mem hS hS', ?_⟩
        have := aux_eq_lem_16466 (0 : ℚ) 0 1 (0 : AuxNs196 g ℚ) 0 (0 : aux_sym_8656 g r ℚ) 0 S S'
        simpa using this
      zero_mem' := ⟨0, zero_mem _, aux_eq_zero_lem_1436.symm⟩
      smul_mem' := by
        rintro t _ ⟨S, hS, rfl⟩
        refine ⟨t • S, Submodule.smul_mem _ t hS, ?_⟩
        rw [aux_eq_lem_1618]; simp
      lie_mem' := by
        rintro _ _ ⟨S, hS, rfl⟩ ⟨S', hS', rfl⟩
        refine ⟨0, zero_mem _, ?_⟩
        rw [Ring.lie_def, aux_lem_3042 _ _ _ _ _ _ _ _ aux_lem_16203 aux_lem_16203]
        simp [aux_sym_6869] }
  have hK : aux_decl_215 g 𝔲 = K := by
    apply le_antisymm
    · refine LieSubalgebra.lieSpan_le.2 ?_
      rintro _ ⟨S, hS, rfl⟩
      exact ⟨S, hS, aux_eq_lem_11190 S⟩
    · rintro _ ⟨S, hS, rfl⟩
      rw [← aux_eq_lem_11190]
      exact LieSubalgebra.subset_lieSpan ⟨S, hS, rfl⟩
  rw [hK]; rfl

theorem iff_of_submodule_lem_17 (ε : Bool) (𝔥 : Lie g) (B : Submodule ℚ (aux_sym_8656 g r ℚ)) (L : Sub r) (hT : AuxNs2322 𝔥 B L) :
    (∀ A, A ∈ mk ε 𝔥 B L ↔ ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = aux_sym_241 c a v S) ∧
      aux_decl_421 (mk ε 𝔥 B L) = 𝔥 ∧ aux_decl_233 (mk ε 𝔥 B L) = B ∧ aux_decl_287 (mk ε 𝔥 B L) = L := by
  obtain ⟨aux_sym_2720, -, hav, h_step_2843⟩ := hT
  let K : LieSubalgebra ℚ (AuxNs196 (g + r) ℚ) :=
    { carrier := {A | ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = aux_sym_241 c a v S}
      add_mem' := by
        rintro _ _ ⟨c, hc, a, ha, v, aux_sym_6589, S, hS, rfl⟩ ⟨c', hc', a', ha', v', hv', S', hS', rfl⟩
        refine ⟨c + c', fun h => by rw [hc h, hc' h, add_zero], a + a', add_mem ha ha', v + v', add_mem aux_sym_6589 hv',
          S + S', add_mem hS hS', ?_⟩
        have := aux_eq_lem_16466 c c' 1 a a' v v' S S'
        simpa using this
      zero_mem' := ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, aux_eq_zero_lem_1436.symm⟩
      smul_mem' := by
        rintro t _ ⟨c, hc, a, ha, v, aux_sym_6589, S, hS, rfl⟩
        refine ⟨t * c, fun h => by rw [hc h, mul_zero], t • a, 𝔥.smul_mem t ha, t • v, Submodule.smul_mem _ t aux_sym_6589,
          t • S, Submodule.smul_mem _ t hS, ?_⟩
        exact aux_eq_lem_1618 t c a v S
      lie_mem' := by
        rintro _ _ ⟨c, hc, a, ha, v, aux_sym_6589, S, hS, rfl⟩ ⟨c', hc', a', ha', v', hv', S', hS', rfl⟩
        refine ⟨0, fun _ => rfl, a * a' - a' * a, ?_, a * v' - a' * v + c' • v - c • v', ?_,
          aux_sym_6869 v v' + (2 * c') • S - (2 * c) • S', ?_, ?_⟩
        · have := 𝔥.lie_mem ha ha'
          rwa [Ring.lie_def] at this
        · exact sub_mem (add_mem (sub_mem (hav a ha v' hv') (hav a' ha' v aux_sym_6589)) (Submodule.smul_mem _ _ aux_sym_6589))
            (Submodule.smul_mem _ _ hv')
        · exact sub_mem (add_mem (h_step_2843 v aux_sym_6589 v' hv') (Submodule.smul_mem _ _ hS)) (Submodule.smul_mem _ _ hS')
        · rw [Ring.lie_def]
          exact aux_lem_3042 c c' a a' v v' S S' (aux_sym_2720 a ha) (aux_sym_2720 a' ha') }
  have hK : mk ε 𝔥 B L = K := by
    apply le_antisymm
    · exact LieSubalgebra.lieSpan_le.2 fun A hA => hA
    · intro A hA
      exact LieSubalgebra.subset_lieSpan hA
  have hmem : ∀ A, A ∈ mk ε 𝔥 B L ↔ ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = aux_sym_241 c a v S := by
    intro A; rw [hK]; rfl
  refine ⟨hmem, ?_, ?_, ?_⟩
  · have h_step_10179 : {a | aux_sym_241 (0 : ℚ) a (0 : aux_sym_8656 g r ℚ) 0 ∈ mk ε 𝔥 B L} = (𝔥 : Set (AuxNs196 g ℚ)) := by
      ext a
      simp only [Set.mem_setOf_eq, hmem, SetLike.mem_coe]
      constructor
      · rintro ⟨c, -, a', ha', v, -, S, -, h⟩
        rw [(aux_iff_lem_521 _ _ _ _ _ _ _ _).1 h |>.2.1]; exact ha'
      · intro ha; exact ⟨0, fun _ => rfl, a, ha, 0, zero_mem _, 0, zero_mem _, rfl⟩
    show LieSubalgebra.lieSpan ℚ _ {a | aux_sym_241 (0 : ℚ) a (0 : aux_sym_8656 g r ℚ) 0 ∈ mk ε 𝔥 B L} = 𝔥
    rw [h_step_10179, LieSubalgebra.lieSpan_eq]
  · have h_step_10179 : {v | aux_sym_241 (0 : ℚ) (0 : AuxNs196 g ℚ) v 0 ∈ mk ε 𝔥 B L} = (B : Set (aux_sym_8656 g r ℚ)) := by
      ext v
      simp only [Set.mem_setOf_eq, hmem, SetLike.mem_coe]
      constructor
      · rintro ⟨c, -, a', -, v', hv', S, -, h⟩
        rw [(aux_iff_lem_521 _ _ _ _ _ _ _ _).1 h |>.2.2.1]; exact hv'
      · intro aux_sym_6589; exact ⟨0, fun _ => rfl, 0, zero_mem _, v, aux_sym_6589, 0, zero_mem _, rfl⟩
    show Submodule.span ℚ {v | aux_sym_241 (0 : ℚ) (0 : AuxNs196 g ℚ) v 0 ∈ mk ε 𝔥 B L} = B
    rw [h_step_10179, Submodule.span_eq]
  · have h_step_10179 : {S | aux_sym_241 (0 : ℚ) (0 : AuxNs196 g ℚ) (0 : aux_sym_8656 g r ℚ) S ∈ mk ε 𝔥 B L} = (L : Set (AuxNs4330 r ℚ)) := by
      ext S
      simp only [Set.mem_setOf_eq, hmem, SetLike.mem_coe]
      constructor
      · rintro ⟨c, -, a', -, v', -, S', hS', h⟩
        rw [(aux_iff_lem_521 _ _ _ _ _ _ _ _).1 h |>.2.2.2]; exact hS'
      · intro hS; exact ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, hS, rfl⟩
    show Submodule.span ℚ {S | aux_sym_241 (0 : ℚ) (0 : AuxNs196 g ℚ) (0 : aux_sym_8656 g r ℚ) S ∈ mk ε 𝔥 B L} = L
    rw [h_step_10179, Submodule.span_eq]

def matrixDef_281 (g r : ℕ) (R : Type) [Field R] : Matrix (aux_sym_6975 g ⊕ (Fin r ⊕ Fin r)) (aux_sym_6975 g ⊕ (Fin r ⊕ Fin r)) R :=
  fromBlocks (J (Fin g) R) 0 0 (fromBlocks (0 : AuxNs4330 r R) (-1) 1 0)

theorem aux_eq_lem_8138 {R : Type} [Field R] (x y : aux_sym_6975 g ⊕ (Fin r ⊕ Fin r)) :
    J (Fin (g + r)) R (aux_sym_7858 g r x) (aux_sym_7858 g r y) = matrixDef_281 g r R x y := by
  have aux_sym_8036 : ∀ (i : Fin g) (j : Fin r), Fin.castAdd r i ≠ Fin.natAdd g j := fun i j h => by
    have := congrArg Fin.val h; simp at this; omega
  have hne' : ∀ (i : Fin g) (j : Fin r), Fin.natAdd g j ≠ Fin.castAdd r i := fun i j h => aux_sym_8036 i j h.symm
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
    simp [matrixDef_281, J, aux_eq_lem_3072, aux_eq_lem_5751, aux_eq_lem_6669, aux_eq_lem_11879, Matrix.one_apply, aux_sym_8036, hne']

theorem aux_eq_lem_10776 {R : Type} [Field R] : J (Fin (g + r)) R = reindex (aux_sym_7858 g r) (aux_sym_7858 g r) (matrixDef_281 g r R) :=
  aux_eq_lem_1003 fun x y => by rw [aux_eq_lem_8138]; simp [reindex_apply]

theorem iff_of_matrix_lem_8 {R : Type} [Field R] (X : Matrix (aux_sym_6975 g ⊕ (Fin r ⊕ Fin r)) (aux_sym_6975 g ⊕ (Fin r ⊕ Fin r)) R) :
    aux_sym_2941 (reindex (aux_sym_7858 g r) (aux_sym_7858 g r) X) ↔ Xᵀ * matrixDef_281 g r R + matrixDef_281 g r R * X = 0 := by
  unfold aux_sym_2941
  rw [aux_eq_lem_10776, transpose_reindex, eq_of_matrix_lem_214, eq_of_matrix_lem_214]
  constructor
  · intro h
    have h2 : reindex (aux_sym_7858 g r) (aux_sym_7858 g r) (Xᵀ * matrixDef_281 g r R + matrixDef_281 g r R * X) = reindex (aux_sym_7858 g r) (aux_sym_7858 g r) 0 := by
      have e0 : (reindex (aux_sym_7858 g r) (aux_sym_7858 g r)) (0 : Matrix (aux_sym_6975 g ⊕ (Fin r ⊕ Fin r)) (aux_sym_6975 g ⊕ (Fin r ⊕ Fin r)) R) = 0 := by
        ext i j; simp [reindex_apply]
      rw [e0, ← h]; ext i j; simp [reindex_apply]
    exact (reindex (aux_sym_7858 g r) (aux_sym_7858 g r)).injective h2
  · intro h
    have h2 : reindex (aux_sym_7858 g r) (aux_sym_7858 g r) (Xᵀ * matrixDef_281 g r R) + reindex (aux_sym_7858 g r) (aux_sym_7858 g r) (matrixDef_281 g r R * X) =
        reindex (aux_sym_7858 g r) (aux_sym_7858 g r) (Xᵀ * matrixDef_281 g r R + matrixDef_281 g r R * X) := by ext i j; simp [reindex_apply]
    rw [h2, h]; ext i j; simp [reindex_apply]

theorem aux_lem_26951 {R : Type} [Field R] (c : R) (a : AuxNs196 g R) (v : aux_sym_8656 g r R) (S : AuxNs4330 r R)
    (ha : aux_sym_2941 a) (hS : S.IsSymm) : aux_sym_2941 (aux_sym_241 c a v S) := by
  have aux_sym_5952 : ∀ m i, J (Fin g) R m i = -J (Fin g) R i m := fun m i => by
    have := congrFun (congrFun (J_transpose (Fin g) R) i) m
    simpa using this
  show aux_sym_2941 (reindex (aux_sym_7858 g r) (aux_sym_7858 g r) _)
  rw [iff_of_matrix_lem_8, matrixDef_281, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  rw [show (0 : Matrix (aux_sym_6975 g ⊕ (Fin r ⊕ Fin r)) (aux_sym_6975 g ⊕ (Fin r ⊕ Fin r)) R) = fromBlocks 0 0 0 0 from
    fromBlocks_zero.symm]
  congr 1
  · simpa [aux_sym_2941] using ha
  · ext i (j | j)
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      have hJ' : ∀ m, J (Fin g) R m i = -J (Fin g) R i m := fun m => aux_sym_5952 m i
      simp only [hJ', mul_neg, Finset.sum_neg_distrib]
      simp only [mul_comm (J (Fin g) R i _)]
      ring
  · ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] <;> ring
  · have hS' : ∀ i j, S j i = S i j := fun i j => by
      have := congrFun (congrFun hS i) j; simpa using this
    ext (i | i) (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hS', eq_comm] <;> ring

theorem aux_eq_lem_8096 {R : Type} [Field R] (M : AuxNs196 (g + r) R) (j : Fin r) (x : aux_sym_6975 g ⊕ (Fin r ⊕ Fin r)) :
    (M *ᵥ low R g j) (aux_sym_7858 g r x) = M (aux_sym_7858 g r x) (aux_sym_7858 g r (Sum.inr (Sum.inl j))) := by
  simp [Matrix.mulVec, dotProduct, low, Pi.single_apply, aux_eq_lem_6669]

theorem aux_eq_lem_7039 {R : Type} [Field R] (c : R) (a : AuxNs196 g R) (v : aux_sym_8656 g r R) (S : AuxNs4330 r R) (j : Fin r) :
    aux_sym_241 c a v S *ᵥ low R g j = -c • low R g j := by
  funext i
  obtain ⟨x, rfl⟩ := (aux_sym_7858 g r).surjective i
  rw [aux_eq_lem_8096, Pi.smul_apply, smul_eq_mul]
  have hl : low R g j (aux_sym_7858 g r x) = if x = Sum.inr (Sum.inl j) then 1 else 0 := by
    rw [show low R g j = Pi.single (aux_sym_7858 g r (Sum.inr (Sum.inl j))) 1 from rfl, Pi.single_apply]
    simp only [(aux_sym_7858 g r).injective.eq_iff]
  rw [hl]
  simp only [aux_sym_241, eq_of_matrix_lem_383]
  rcases x with x | x | x <;> simp [Matrix.one_apply, eq_comm] <;> (try (split_ifs <;> simp))

theorem aux_eq_lem_7690 {R : Type} [Field R] (A : AuxNs196 (g + r) R) (c : R) (hA : aux_sym_2941 A)
    (aux_sym_8976 : ∀ j, A *ᵥ low R g j = -c • low R g j) : ∃ a v S, aux_sym_2941 a ∧ S.IsSymm ∧ A = aux_sym_241 c a v S := by
  have aux_sym_5952 : ∀ m i, J (Fin g) R m i = -J (Fin g) R i m := fun m i => by
    have := congrFun (congrFun (J_transpose (Fin g) R) i) m
    simpa using this
  set X : Matrix (aux_sym_6975 g ⊕ (Fin r ⊕ Fin r)) (aux_sym_6975 g ⊕ (Fin r ⊕ Fin r)) R := A.submatrix (aux_sym_7858 g r) (aux_sym_7858 g r) with hX
  have h_step_34477 : A = reindex (aux_sym_7858 g r) (aux_sym_7858 g r) X := by ext i j; simp [hX, reindex_apply]
  have aux_sym_2720 : Xᵀ * matrixDef_281 g r R + matrixDef_281 g r R * X = 0 := (iff_of_matrix_lem_8 X).1 (h_step_34477 ▸ hA)
  have hcol : ∀ x j, X x (Sum.inr (Sum.inl j)) = if x = Sum.inr (Sum.inl j) then -c else 0 := fun x j => by
    have h1 := congrFun (aux_sym_8976 j) (aux_sym_7858 g r x)
    rw [aux_eq_lem_8096, Pi.smul_apply, smul_eq_mul] at h1
    have hl : low R g j (aux_sym_7858 g r x) = if x = Sum.inr (Sum.inl j) then 1 else 0 := by
      rw [show low R g j = Pi.single (aux_sym_7858 g r (Sum.inr (Sum.inl j))) 1 from rfl, Pi.single_apply]
      simp only [(aux_sym_7858 g r).injective.eq_iff]
    rw [hl] at h1
    simp only [hX, Matrix.submatrix_apply]
    rw [h1]; split_ifs <;> simp
  rw [← Matrix.fromBlocks_toBlocks X, matrixDef_281, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_add] at aux_sym_2720
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at aux_sym_2720
  rw [show (0 : Matrix (aux_sym_6975 g ⊕ (Fin r ⊕ Fin r)) (aux_sym_6975 g ⊕ (Fin r ⊕ Fin r)) R) = fromBlocks 0 0 0 0 from
    fromBlocks_zero.symm, Matrix.fromBlocks_inj] at aux_sym_2720
  obtain ⟨e1, e2, -, aux_sym_755⟩ := aux_sym_2720
  refine ⟨X.toBlocks₁₁, Matrix.of fun i j => X (Sum.inl i) (Sum.inr (Sum.inr j)),
    Matrix.of fun i j => X (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)), e1, ?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun aux_sym_755 (Sum.inr i)) (Sum.inr j)
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₂] at h
    show X (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr i)) = X (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j))
    linear_combination -h
  · rw [h_step_34477]
    show reindex (aux_sym_7858 g r) (aux_sym_7858 g r) X = reindex (aux_sym_7858 g r) (aux_sym_7858 g r) _
    congr 1
    ext (x | x | x) (y | y | y)
    · rfl
    · rw [hcol]; simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    · rfl
    · have h := congrFun (congrFun e2 y) (Sum.inr x)
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] at h
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      have hJ' : ∀ m, J (Fin g) R y m = -J (Fin g) R m y := fun m => aux_sym_5952 y m
      simp only [hJ', mul_neg, neg_mul, Finset.sum_neg_distrib] at h
      simp only [mul_comm (J (Fin g) R _ y)] at h ⊢
      linear_combination -h
    · rw [hcol]
      rcases eq_or_ne x y with rfl | hxy
      · simp [Matrix.one_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      · simp [Matrix.one_apply, hxy, Ne.symm hxy, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    · rfl
    · have h := congrFun (congrFun e2 y) (Sum.inl x)
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, hcol] at h
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      linear_combination h
    · rw [hcol]; simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    · have h := congrFun (congrFun aux_sym_755 (Sum.inl x)) (Sum.inr y)
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₂, hcol] at h
      simp [Matrix.one_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      split_ifs at h ⊢ <;> linear_combination -h

theorem aux_lem_4232 : auxDef_11792 := by
  intro g r
  refine ⟨fun R _ c c' t a a' v v' S S' => ⟨aux_eq_lem_16466 c c' t a a' v v' S S', aux_iff_lem_521 c c' a a' v v' S S',
    aux_eq_lem_3189 c a v S, aux_lem_28612 v v', fun ha ha' => aux_lem_3042 c c' a a' v v' S S' ha ha'⟩,
    fun R _ A c => ⟨fun h => aux_eq_lem_7690 A c h.1 h.2, ?_⟩, fun 𝔲 A => aux_iff_lem_1069 𝔲 A, fun ε 𝔥 B L hT => iff_of_submodule_lem_17 ε 𝔥 B L hT⟩
  rintro ⟨a, v, S, ha, hS, rfl⟩
  exact ⟨aux_lem_26951 c a v S ha hS, aux_eq_lem_7039 c a v S⟩

end aux_sym_2832
