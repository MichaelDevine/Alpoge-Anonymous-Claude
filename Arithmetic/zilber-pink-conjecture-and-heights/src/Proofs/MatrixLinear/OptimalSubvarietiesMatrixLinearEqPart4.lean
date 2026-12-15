import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearNs2262

set_option autoImplicit false

open Matrix MatrixLinearNs2372

namespace OptimalSubvarieties

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g r : ℕ}

theorem matrix_linear_eq_lem_2470 (i : Fin g) : matrix_linear_eq_lem_9940 g r (Sum.inl (Sum.inl i)) = Sum.inl (Fin.castAdd r i) := rfl
theorem matrix_linear_eq_lem_4864 (i : Fin g) : matrix_linear_eq_lem_9940 g r (Sum.inl (Sum.inr i)) = Sum.inr (Fin.castAdd r i) := rfl
theorem matrix_linear_eq_lem_5648 (j : Fin r) : matrix_linear_eq_lem_9940 g r (Sum.inr (Sum.inl j)) = Sum.inl (Fin.natAdd g j) := rfl
theorem matrix_eq_lem_2186 (j : Fin r) : matrix_linear_eq_lem_9940 g r (Sum.inr (Sum.inr j)) = Sum.inr (Fin.natAdd g j) := rfl

theorem matrix_linear_eq_of_matrix_lem_598 {R : Type} [Field R] (a : AbelianHeightsNs14 g R) (v : MatrixLinearNs2262 g r R) (v' : Matrix (Fin r) (artinGaloisDef_1040 g) R)
    (S c d : MatrixLinearNs1734 r R) (x y : artinGaloisDef_1040 g ⊕ (Fin r ⊕ Fin r)) :
    core_arithmetic_eq_lem_17920 a v v' S c d (matrix_linear_eq_lem_9940 g r x) (matrix_linear_eq_lem_9940 g r y) = fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d) x y := by
  simp [core_arithmetic_eq_lem_17920, Matrix.reindex_apply]

theorem matrix_linear_eq_lem_796 {R : Type} {A B : AbelianHeightsNs14 (g + r) R} (h : ∀ x y, A (matrix_linear_eq_lem_9940 g r x) (matrix_linear_eq_lem_9940 g r y) = B (matrix_linear_eq_lem_9940 g r x) (matrix_linear_eq_lem_9940 g r y)) :
    A = B := by
  ext i j
  obtain ⟨x, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i
  obtain ⟨y, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j
  exact h x y

theorem matrix_linear_eq_lem_13970 {R : Type} [Field R] (c c' t : R) (a a' : AbelianHeightsNs14 g R) (v v' : MatrixLinearNs2262 g r R) (S S' : MatrixLinearNs1734 r R) :
    linearRecurrenceDef c a v S + t • linearRecurrenceDef c' a' v' S' = linearRecurrenceDef (c + t * c') (a + t • a') (v + t • v') (S + t • S') := by
  refine matrix_linear_eq_lem_796 fun x y => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, linearRecurrenceDef, matrix_linear_eq_of_matrix_lem_598, smul_eq_mul]
  rcases x with x | x | x <;> rcases y with y | y | y
  all_goals
    try simp [Matrix.one_apply, Matrix.add_mul, Matrix.smul_mul]
  all_goals
    try (split_ifs <;> ring)
  all_goals
    try ring

theorem matrix_linear_eq_lem_2552 {R : Type} [Field R] (c : R) (a : AbelianHeightsNs14 g R) (v : MatrixLinearNs2262 g r R) (S : MatrixLinearNs1734 r R) :
    artin_galois_mem_lem_1100 (linearRecurrenceDef c a v S) = a := by
  ext i j
  have hi : Sum.map (Fin.castAdd r) (Fin.castAdd r) i = matrix_linear_eq_lem_9940 g r (Sum.inl i) := by rcases i with i | i <;> rfl
  have hj : Sum.map (Fin.castAdd r) (Fin.castAdd r) j = matrix_linear_eq_lem_9940 g r (Sum.inl j) := by rcases j with j | j <;> rfl
  simp only [artin_galois_mem_lem_1100, Matrix.submatrix_apply, hi, hj, linearRecurrenceDef, matrix_linear_eq_of_matrix_lem_598, fromBlocks_apply₁₁]

theorem matrix_abs_iff_lem_12 {R : Type} [Field R] (p q : MatrixLinearNs2262 g r R) : (matrixLinearDef_962 p q).IsSymm := by
  rw [Matrix.IsSymm, matrixLinearDef_962, transpose_sub, transpose_mul, transpose_mul, transpose_mul, transpose_mul,
    transpose_transpose, transpose_transpose, J_transpose]
  first | (simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel) | noncomm_ring

theorem matrix_linear_iff_lem_312 {R : Type} [Field R] (c c' : R) (a a' : AbelianHeightsNs14 g R) (v v' : MatrixLinearNs2262 g r R) (S S' : MatrixLinearNs1734 r R) :
    linearRecurrenceDef c a v S = linearRecurrenceDef c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' := by
  constructor
  · intro h
    have hE : ∀ x y, fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) R)) 0) (fromBlocks (-c • 1) S 0 (c • 1)) x y =
        fromBlocks a' (fromCols 0 v') (fromRows (-(v'ᵀ * J (Fin g) R)) 0) (fromBlocks (-c' • 1) S' 0 (c' • 1)) x y :=
      fun x y => by
        have := congrFun (congrFun h (matrix_linear_eq_lem_9940 g r x)) (matrix_linear_eq_lem_9940 g r y)
        simpa only [linearRecurrenceDef, matrix_linear_eq_of_matrix_lem_598] using this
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
      refine matrix_linear_eq_lem_796 fun x y => ?_
      simp only [linearRecurrenceDef, matrix_linear_eq_of_matrix_lem_598]
      rcases x with x | x | x <;> rcases y with y | y | y <;> first | rfl | exact x.elim0 | exact y.elim0
    · rfl

theorem matrix_linear_prop_of_sum_lem_112 {R : Type} [Field R] (A B : AbelianHeightsNs14 (g + r) R) (x y : artinGaloisDef_1040 g ⊕ (Fin r ⊕ Fin r)) :
    (A * B) (matrix_linear_eq_lem_9940 g r x) (matrix_linear_eq_lem_9940 g r y) = ∑ z : artinGaloisDef_1040 g ⊕ (Fin r ⊕ Fin r), A (matrix_linear_eq_lem_9940 g r x) (matrix_linear_eq_lem_9940 g r z) * B (matrix_linear_eq_lem_9940 g r z) (matrix_linear_eq_lem_9940 g r y) := by
  rw [Matrix.mul_apply]
  exact (Fintype.sum_equiv (matrix_linear_eq_lem_9940 g r) _ _ fun z => rfl).symm

theorem matrix_linear_eq_of_matrix_lem_360 {R : Type} [Field R] (X Y : Matrix (artinGaloisDef_1040 g ⊕ (Fin r ⊕ Fin r)) (artinGaloisDef_1040 g ⊕ (Fin r ⊕ Fin r)) R) :
    reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) X * reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) Y = reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) (X * Y) := by
  simp only [reindex_apply, submatrix_mul_equiv]

theorem matrix_linear_eq_of_matrix_lem_1108 {R : Type} [Field R] (X Y : Matrix (artinGaloisDef_1040 g ⊕ (Fin r ⊕ Fin r)) (artinGaloisDef_1040 g ⊕ (Fin r ⊕ Fin r)) R) :
    reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) X - reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) Y = reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) (X - Y) := by
  ext i j; simp [reindex_apply]

theorem matrix_eq_zero_lem_296 {R : Type} [Field R] (v : MatrixLinearNs2262 g r R) (w : Matrix (Fin r) (artinGaloisDef_1040 g) R) :
    fromCols (0 : MatrixLinearNs2262 g r R) v * fromRows w (0 : Matrix (Fin r) (artinGaloisDef_1040 g) R) = 0 := by
  ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem matrix_linear_eq_lem_6392 {R : Type} [Field R] (a : AbelianHeightsNs14 g R) (v : MatrixLinearNs2262 g r R) :
    a * fromCols (0 : MatrixLinearNs2262 g r R) v = fromCols 0 (a * v) := by
  ext i (j | j) <;> simp [Matrix.mul_apply]

theorem matrix_linear_eq_lem_4328 {R : Type} [Field R] (v : MatrixLinearNs2262 g r R) (P Q D : MatrixLinearNs1734 r R) :
    fromCols (0 : MatrixLinearNs2262 g r R) v * fromBlocks P Q 0 D = fromCols 0 (v * D) := by
  ext i (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem matrix_eq_lem_2746 {R : Type} [Field R] (w : Matrix (Fin r) (artinGaloisDef_1040 g) R) (a : AbelianHeightsNs14 g R) :
    fromRows w (0 : Matrix (Fin r) (artinGaloisDef_1040 g) R) * a = fromRows (w * a) 0 := by
  ext (i | i) j <;> simp [Matrix.mul_apply]

theorem matrix_eq_lem_2050 {R : Type} [Field R] (P Q D : MatrixLinearNs1734 r R) (w : Matrix (Fin r) (artinGaloisDef_1040 g) R) :
    fromBlocks P Q 0 D * fromRows w (0 : Matrix (Fin r) (artinGaloisDef_1040 g) R) = fromRows (P * w) 0 := by
  ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem matrix_eq_lem_2086 {R : Type} [Field R] (w : Matrix (Fin r) (artinGaloisDef_1040 g) R) (v : MatrixLinearNs2262 g r R) :
    fromRows w (0 : Matrix (Fin r) (artinGaloisDef_1040 g) R) * fromCols (0 : MatrixLinearNs2262 g r R) v = fromBlocks 0 (w * v) 0 0 := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply]

theorem matrix_linear_eq_lem_1262 {R : Type} [Field R] (c c' : R) (a a' : AbelianHeightsNs14 g R) (v v' : MatrixLinearNs2262 g r R) (S S' : MatrixLinearNs1734 r R)
    (ha : PolynomialRingsNs660 a) (ha' : PolynomialRingsNs660 a') :
    linearRecurrenceDef c a v S * linearRecurrenceDef c' a' v' S' - linearRecurrenceDef c' a' v' S' * linearRecurrenceDef c a v S =
      linearRecurrenceDef 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (matrixLinearDef_962 v v' + (2 * c') • S - (2 * c) • S') := by
  have h_eq_hyp_1068 : aᵀ * J (Fin g) R = -(J (Fin g) R * a) := eq_neg_of_add_eq_zero_left ha
  have h_step_hyp_29296 : a'ᵀ * J (Fin g) R = -(J (Fin g) R * a') := eq_neg_of_add_eq_zero_left ha'
  have h_finrank_le_hyp_46 : -(vᵀ * J (Fin g) R) * a' + (-c) • -(v'ᵀ * J (Fin g) R) -
      (-(v'ᵀ * J (Fin g) R) * a + (-c') • -(vᵀ * J (Fin g) R)) =
      -((a * v' - a' * v + c' • v - c • v')ᵀ * J (Fin g) R) := by
    simp only [transpose_sub, transpose_add, transpose_smul, transpose_mul, Matrix.sub_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_assoc, h_eq_hyp_1068, h_step_hyp_29296, Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_smul]
    first | module | abel | noncomm_ring
  show reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) _ * reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) _ - reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) _ * reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) _ =
    reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) _
  rw [matrix_linear_eq_of_matrix_lem_360, matrix_linear_eq_of_matrix_lem_360, matrix_linear_eq_of_matrix_lem_1108]
  congr 1
  simp only [fromBlocks_multiply]
  rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp only [matrix_eq_zero_lem_296, matrix_linear_eq_lem_6392, matrix_linear_eq_lem_4328, matrix_eq_lem_2746, matrix_eq_lem_2050, matrix_eq_lem_2086, fromBlocks_multiply]
  congr 1
  · ext i j; simp; abel
  · ext i (j | j) <;> simp [Matrix.mul_smul] <;> ring
  · ext (i | i) j
    · have h1 := congrFun (congrFun h_finrank_le_hyp_46 i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at h1
      simp [Matrix.smul_mul] at h1 ⊢
      linear_combination h1
    · simp
  · ext (i | i) (j | j) <;> simp [matrixLinearDef_962, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc] <;> ring

theorem abs_eq_zero_lem_314 {R : Type} [Field R] : linearRecurrenceDef (0 : R) (0 : AbelianHeightsNs14 g R) (0 : MatrixLinearNs2262 g r R) 0 = 0 := by
  refine matrix_linear_eq_lem_796 fun x y => ?_
  simp only [linearRecurrenceDef, matrix_linear_eq_of_matrix_lem_598]
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp

theorem matrix_linear_eq_lem_6930 {R : Type} [Field R] : PolynomialRingsNs660 (0 : AbelianHeightsNs14 g R) := by simp [PolynomialRingsNs660]

theorem matrix_linear_eq_lem_1312 {R : Type} [Field R] (t c : R) (a : AbelianHeightsNs14 g R) (v : MatrixLinearNs2262 g r R) (S : MatrixLinearNs1734 r R) :
    t • linearRecurrenceDef c a v S = linearRecurrenceDef (t * c) (t • a) (t • v) (t • S) := by
  have := matrix_linear_eq_lem_13970 0 c t 0 a 0 v 0 S
  rw [abs_eq_zero_lem_314, zero_add] at this
  rw [this]; simp

theorem matrix_linear_eq_lem_9490 (S : MatrixLinearNs1734 r ℚ) :
    fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0 = linearRecurrenceDef (0 : ℚ) 0 (0 : MatrixLinearNs2262 g r ℚ) S := by
  refine matrix_linear_eq_lem_796 fun x y => ?_
  simp only [linearRecurrenceDef, matrix_linear_eq_of_matrix_lem_598]
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
    simp [matrix_linear_eq_lem_2470, matrix_linear_eq_lem_4864, matrix_linear_eq_lem_5648, matrix_eq_lem_2186, reindex_apply]

theorem matrix_linear_iff_lem_642 (𝔲 : Sub r) (A : AbelianHeightsNs14 (g + r) ℚ) : A ∈ subsetEqualIndicator g 𝔲 ↔ ∃ S ∈ 𝔲, A = linearRecurrenceDef 0 0 0 S := by
  let K : LieSubalgebra ℚ (AbelianHeightsNs14 (g + r) ℚ) :=
    { carrier := {A | ∃ S ∈ 𝔲, A = linearRecurrenceDef (0 : ℚ) 0 (0 : MatrixLinearNs2262 g r ℚ) S}
      add_mem' := by
        rintro _ _ ⟨S, hS, rfl⟩ ⟨S', hS', rfl⟩
        refine ⟨S + S', add_mem hS hS', ?_⟩
        have := matrix_linear_eq_lem_13970 (0 : ℚ) 0 1 (0 : AbelianHeightsNs14 g ℚ) 0 (0 : MatrixLinearNs2262 g r ℚ) 0 S S'
        simpa using this
      zero_mem' := ⟨0, zero_mem _, abs_eq_zero_lem_314.symm⟩
      smul_mem' := by
        rintro t _ ⟨S, hS, rfl⟩
        refine ⟨t • S, Submodule.smul_mem _ t hS, ?_⟩
        rw [matrix_linear_eq_lem_1312]; simp
      lie_mem' := by
        rintro _ _ ⟨S, hS, rfl⟩ ⟨S', hS', rfl⟩
        refine ⟨0, zero_mem _, ?_⟩
        rw [Ring.lie_def, matrix_linear_eq_lem_1262 _ _ _ _ _ _ _ _ matrix_linear_eq_lem_6930 matrix_linear_eq_lem_6930]
        simp [matrixLinearDef_962] }
  have hK : subsetEqualIndicator g 𝔲 = K := by
    apply le_antisymm
    · refine LieSubalgebra.lieSpan_le.2 ?_
      rintro _ ⟨S, hS, rfl⟩
      exact ⟨S, hS, matrix_linear_eq_lem_9490 S⟩
    · rintro _ ⟨S, hS, rfl⟩
      rw [← matrix_linear_eq_lem_9490]
      exact LieSubalgebra.subset_lieSpan ⟨S, hS, rfl⟩
  rw [hK]; rfl

theorem matrix_linear_iff_of_submodule_lem_52 (ε : Bool) (𝔥 : Lie g) (B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)) (L : Sub r) (hT : CoreArithmeticNs1322 𝔥 B L) :
    (∀ A, A ∈ mk ε 𝔥 B L ↔ ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = linearRecurrenceDef c a v S) ∧
      tensorLiouvilleDef_20 (mk ε 𝔥 B L) = 𝔥 ∧ submoduleAbsDef_2 (mk ε 𝔥 B L) = B ∧ core_arithmetic_eq_lem_192 (mk ε 𝔥 B L) = L := by
  obtain ⟨mvpoly_poly_submodule_exists_lem_6, -, hav, h_le_hyp_774⟩ := hT
  let K : LieSubalgebra ℚ (AbelianHeightsNs14 (g + r) ℚ) :=
    { carrier := {A | ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = linearRecurrenceDef c a v S}
      add_mem' := by
        rintro _ _ ⟨c, hc, a, ha, v, core_arithmetic_eq_lem_15176, S, hS, rfl⟩ ⟨c', hc', a', ha', v', hv', S', hS', rfl⟩
        refine ⟨c + c', fun h => by rw [hc h, hc' h, add_zero], a + a', add_mem ha ha', v + v', add_mem core_arithmetic_eq_lem_15176 hv',
          S + S', add_mem hS hS', ?_⟩
        have := matrix_linear_eq_lem_13970 c c' 1 a a' v v' S S'
        simpa using this
      zero_mem' := ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, abs_eq_zero_lem_314.symm⟩
      smul_mem' := by
        rintro t _ ⟨c, hc, a, ha, v, core_arithmetic_eq_lem_15176, S, hS, rfl⟩
        refine ⟨t * c, fun h => by rw [hc h, mul_zero], t • a, 𝔥.smul_mem t ha, t • v, Submodule.smul_mem _ t core_arithmetic_eq_lem_15176,
          t • S, Submodule.smul_mem _ t hS, ?_⟩
        exact matrix_linear_eq_lem_1312 t c a v S
      lie_mem' := by
        rintro _ _ ⟨c, hc, a, ha, v, core_arithmetic_eq_lem_15176, S, hS, rfl⟩ ⟨c', hc', a', ha', v', hv', S', hS', rfl⟩
        refine ⟨0, fun _ => rfl, a * a' - a' * a, ?_, a * v' - a' * v + c' • v - c • v', ?_,
          matrixLinearDef_962 v v' + (2 * c') • S - (2 * c) • S', ?_, ?_⟩
        · have := 𝔥.lie_mem ha ha'
          rwa [Ring.lie_def] at this
        · exact sub_mem (add_mem (sub_mem (hav a ha v' hv') (hav a' ha' v core_arithmetic_eq_lem_15176)) (Submodule.smul_mem _ _ core_arithmetic_eq_lem_15176))
            (Submodule.smul_mem _ _ hv')
        · exact sub_mem (add_mem (h_le_hyp_774 v core_arithmetic_eq_lem_15176 v' hv') (Submodule.smul_mem _ _ hS)) (Submodule.smul_mem _ _ hS')
        · rw [Ring.lie_def]
          exact matrix_linear_eq_lem_1262 c c' a a' v v' S S' (mvpoly_poly_submodule_exists_lem_6 a ha) (mvpoly_poly_submodule_exists_lem_6 a' ha') }
  have hK : mk ε 𝔥 B L = K := by
    apply le_antisymm
    · exact LieSubalgebra.lieSpan_le.2 fun A hA => hA
    · intro A hA
      exact LieSubalgebra.subset_lieSpan hA
  have hmem : ∀ A, A ∈ mk ε 𝔥 B L ↔ ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = linearRecurrenceDef c a v S := by
    intro A; rw [hK]; rfl
  refine ⟨hmem, ?_, ?_, ?_⟩
  · have h_closed_hyp_32 : {a | linearRecurrenceDef (0 : ℚ) a (0 : MatrixLinearNs2262 g r ℚ) 0 ∈ mk ε 𝔥 B L} = (𝔥 : Set (AbelianHeightsNs14 g ℚ)) := by
      ext a
      simp only [Set.mem_setOf_eq, hmem, SetLike.mem_coe]
      constructor
      · rintro ⟨c, -, a', ha', v, -, S, -, h⟩
        rw [(matrix_linear_iff_lem_312 _ _ _ _ _ _ _ _).1 h |>.2.1]; exact ha'
      · intro ha; exact ⟨0, fun _ => rfl, a, ha, 0, zero_mem _, 0, zero_mem _, rfl⟩
    show LieSubalgebra.lieSpan ℚ _ {a | linearRecurrenceDef (0 : ℚ) a (0 : MatrixLinearNs2262 g r ℚ) 0 ∈ mk ε 𝔥 B L} = 𝔥
    rw [h_closed_hyp_32, LieSubalgebra.lieSpan_eq]
  · have h_closed_hyp_32 : {v | linearRecurrenceDef (0 : ℚ) (0 : AbelianHeightsNs14 g ℚ) v 0 ∈ mk ε 𝔥 B L} = (B : Set (MatrixLinearNs2262 g r ℚ)) := by
      ext v
      simp only [Set.mem_setOf_eq, hmem, SetLike.mem_coe]
      constructor
      · rintro ⟨c, -, a', -, v', hv', S, -, h⟩
        rw [(matrix_linear_iff_lem_312 _ _ _ _ _ _ _ _).1 h |>.2.2.1]; exact hv'
      · intro core_arithmetic_eq_lem_15176; exact ⟨0, fun _ => rfl, 0, zero_mem _, v, core_arithmetic_eq_lem_15176, 0, zero_mem _, rfl⟩
    show Submodule.span ℚ {v | linearRecurrenceDef (0 : ℚ) (0 : AbelianHeightsNs14 g ℚ) v 0 ∈ mk ε 𝔥 B L} = B
    rw [h_closed_hyp_32, Submodule.span_eq]
  · have h_closed_hyp_32 : {S | linearRecurrenceDef (0 : ℚ) (0 : AbelianHeightsNs14 g ℚ) (0 : MatrixLinearNs2262 g r ℚ) S ∈ mk ε 𝔥 B L} = (L : Set (MatrixLinearNs1734 r ℚ)) := by
      ext S
      simp only [Set.mem_setOf_eq, hmem, SetLike.mem_coe]
      constructor
      · rintro ⟨c, -, a', -, v', -, S', hS', h⟩
        rw [(matrix_linear_iff_lem_312 _ _ _ _ _ _ _ _).1 h |>.2.2.2]; exact hS'
      · intro hS; exact ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, hS, rfl⟩
    show Submodule.span ℚ {S | linearRecurrenceDef (0 : ℚ) (0 : AbelianHeightsNs14 g ℚ) (0 : MatrixLinearNs2262 g r ℚ) S ∈ mk ε 𝔥 B L} = L
    rw [h_closed_hyp_32, Submodule.span_eq]

def matrixDef_740 (g r : ℕ) (R : Type) [Field R] : Matrix (artinGaloisDef_1040 g ⊕ (Fin r ⊕ Fin r)) (artinGaloisDef_1040 g ⊕ (Fin r ⊕ Fin r)) R :=
  fromBlocks (J (Fin g) R) 0 0 (fromBlocks (0 : MatrixLinearNs1734 r R) (-1) 1 0)

theorem matrix_linear_eq_lem_6998 {R : Type} [Field R] (x y : artinGaloisDef_1040 g ⊕ (Fin r ⊕ Fin r)) :
    J (Fin (g + r)) R (matrix_linear_eq_lem_9940 g r x) (matrix_linear_eq_lem_9940 g r y) = matrixDef_740 g r R x y := by
  have coeff_ne_zero_of_val_lem : ∀ (i : Fin g) (j : Fin r), Fin.castAdd r i ≠ Fin.natAdd g j := fun i j h => by
    have := congrArg Fin.val h; simp at this; omega
  have hne' : ∀ (i : Fin g) (j : Fin r), Fin.natAdd g j ≠ Fin.castAdd r i := fun i j h => coeff_ne_zero_of_val_lem i j h.symm
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
    simp [matrixDef_740, J, matrix_linear_eq_lem_2470, matrix_linear_eq_lem_4864, matrix_linear_eq_lem_5648, matrix_eq_lem_2186, Matrix.one_apply, coeff_ne_zero_of_val_lem, hne']

theorem matrix_iff_lem_118 {R : Type} [Field R] : J (Fin (g + r)) R = reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) (matrixDef_740 g r R) :=
  matrix_linear_eq_lem_796 fun x y => by rw [matrix_linear_eq_lem_6998]; simp [reindex_apply]

theorem matrix_linear_iff_of_matrix_lem_8 {R : Type} [Field R] (X : Matrix (artinGaloisDef_1040 g ⊕ (Fin r ⊕ Fin r)) (artinGaloisDef_1040 g ⊕ (Fin r ⊕ Fin r)) R) :
    PolynomialRingsNs660 (reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) X) ↔ Xᵀ * matrixDef_740 g r R + matrixDef_740 g r R * X = 0 := by
  unfold PolynomialRingsNs660
  rw [matrix_iff_lem_118, transpose_reindex, matrix_linear_eq_of_matrix_lem_360, matrix_linear_eq_of_matrix_lem_360]
  constructor
  · intro h
    have h2 : reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) (Xᵀ * matrixDef_740 g r R + matrixDef_740 g r R * X) = reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) 0 := by
      have e0 : (reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r)) (0 : Matrix (artinGaloisDef_1040 g ⊕ (Fin r ⊕ Fin r)) (artinGaloisDef_1040 g ⊕ (Fin r ⊕ Fin r)) R) = 0 := by
        ext i j; simp [reindex_apply]
      rw [e0, ← h]; ext i j; simp [reindex_apply]
    exact (reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r)).injective h2
  · intro h
    have h2 : reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) (Xᵀ * matrixDef_740 g r R) + reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) (matrixDef_740 g r R * X) =
        reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) (Xᵀ * matrixDef_740 g r R + matrixDef_740 g r R * X) := by ext i j; simp [reindex_apply]
    rw [h2, h]; ext i j; simp [reindex_apply]

theorem matrix_linear_prop_lem_2048 {R : Type} [Field R] (c : R) (a : AbelianHeightsNs14 g R) (v : MatrixLinearNs2262 g r R) (S : MatrixLinearNs1734 r R)
    (ha : PolynomialRingsNs660 a) (hS : S.IsSymm) : PolynomialRingsNs660 (linearRecurrenceDef c a v S) := by
  have matrix_eq_zero_lem_168 : ∀ m i, J (Fin g) R m i = -J (Fin g) R i m := fun m i => by
    have := congrFun (congrFun (J_transpose (Fin g) R) i) m
    simpa using this
  show PolynomialRingsNs660 (reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) _)
  rw [matrix_linear_iff_of_matrix_lem_8, matrixDef_740, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  rw [show (0 : Matrix (artinGaloisDef_1040 g ⊕ (Fin r ⊕ Fin r)) (artinGaloisDef_1040 g ⊕ (Fin r ⊕ Fin r)) R) = fromBlocks 0 0 0 0 from
    fromBlocks_zero.symm]
  congr 1
  · simpa [PolynomialRingsNs660] using ha
  · ext i (j | j)
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      have hJ' : ∀ m, J (Fin g) R m i = -J (Fin g) R i m := fun m => matrix_eq_zero_lem_168 m i
      simp only [hJ', mul_neg, Finset.sum_neg_distrib]
      simp only [mul_comm (J (Fin g) R i _)]
      ring
  · ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] <;> ring
  · have hS' : ∀ i j, S j i = S i j := fun i j => by
      have := congrFun (congrFun hS i) j; simpa using this
    ext (i | i) (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hS', eq_comm] <;> ring

theorem matrix_linear_eq_lem_6946 {R : Type} [Field R] (M : AbelianHeightsNs14 (g + r) R) (j : Fin r) (x : artinGaloisDef_1040 g ⊕ (Fin r ⊕ Fin r)) :
    (M *ᵥ low R g j) (matrix_linear_eq_lem_9940 g r x) = M (matrix_linear_eq_lem_9940 g r x) (matrix_linear_eq_lem_9940 g r (Sum.inr (Sum.inl j))) := by
  simp [Matrix.mulVec, dotProduct, low, Pi.single_apply, matrix_linear_eq_lem_5648]

theorem matrix_linear_eq_lem_6008 {R : Type} [Field R] (c : R) (a : AbelianHeightsNs14 g R) (v : MatrixLinearNs2262 g r R) (S : MatrixLinearNs1734 r R) (j : Fin r) :
    linearRecurrenceDef c a v S *ᵥ low R g j = -c • low R g j := by
  funext i
  obtain ⟨x, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i
  rw [matrix_linear_eq_lem_6946, Pi.smul_apply, smul_eq_mul]
  have hl : low R g j (matrix_linear_eq_lem_9940 g r x) = if x = Sum.inr (Sum.inl j) then 1 else 0 := by
    rw [show low R g j = Pi.single (matrix_linear_eq_lem_9940 g r (Sum.inr (Sum.inl j))) 1 from rfl, Pi.single_apply]
    simp only [(matrix_linear_eq_lem_9940 g r).injective.eq_iff]
  rw [hl]
  simp only [linearRecurrenceDef, matrix_linear_eq_of_matrix_lem_598]
  rcases x with x | x | x <;> simp [Matrix.one_apply, eq_comm] <;> (try (split_ifs <;> simp))

theorem matrix_linear_exists_lem_706 {R : Type} [Field R] (A : AbelianHeightsNs14 (g + r) R) (c : R) (hA : PolynomialRingsNs660 A)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ j, A *ᵥ low R g j = -c • low R g j) : ∃ a v S, PolynomialRingsNs660 a ∧ S.IsSymm ∧ A = linearRecurrenceDef c a v S := by
  have matrix_eq_zero_lem_168 : ∀ m i, J (Fin g) R m i = -J (Fin g) R i m := fun m i => by
    have := congrFun (congrFun (J_transpose (Fin g) R) i) m
    simpa using this
  set X : Matrix (artinGaloisDef_1040 g ⊕ (Fin r ⊕ Fin r)) (artinGaloisDef_1040 g ⊕ (Fin r ⊕ Fin r)) R := A.submatrix (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) with hX
  have h_log_hyp_334 : A = reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) X := by ext i j; simp [hX, reindex_apply]
  have mvpoly_poly_submodule_exists_lem_6 : Xᵀ * matrixDef_740 g r R + matrixDef_740 g r R * X = 0 := (matrix_linear_iff_of_matrix_lem_8 X).1 (h_log_hyp_334 ▸ hA)
  have hcol : ∀ x j, X x (Sum.inr (Sum.inl j)) = if x = Sum.inr (Sum.inl j) then -c else 0 := fun x j => by
    have h1 := congrFun (polynomial_rings_le_of_mvpoly_poly_lem_152 j) (matrix_linear_eq_lem_9940 g r x)
    rw [matrix_linear_eq_lem_6946, Pi.smul_apply, smul_eq_mul] at h1
    have hl : low R g j (matrix_linear_eq_lem_9940 g r x) = if x = Sum.inr (Sum.inl j) then 1 else 0 := by
      rw [show low R g j = Pi.single (matrix_linear_eq_lem_9940 g r (Sum.inr (Sum.inl j))) 1 from rfl, Pi.single_apply]
      simp only [(matrix_linear_eq_lem_9940 g r).injective.eq_iff]
    rw [hl] at h1
    simp only [hX, Matrix.submatrix_apply]
    rw [h1]; split_ifs <;> simp
  rw [← Matrix.fromBlocks_toBlocks X, matrixDef_740, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_add] at mvpoly_poly_submodule_exists_lem_6
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at mvpoly_poly_submodule_exists_lem_6
  rw [show (0 : Matrix (artinGaloisDef_1040 g ⊕ (Fin r ⊕ Fin r)) (artinGaloisDef_1040 g ⊕ (Fin r ⊕ Fin r)) R) = fromBlocks 0 0 0 0 from
    fromBlocks_zero.symm, Matrix.fromBlocks_inj] at mvpoly_poly_submodule_exists_lem_6
  obtain ⟨e1, e2, -, matrix_linear_eq_lem_662⟩ := mvpoly_poly_submodule_exists_lem_6
  refine ⟨X.toBlocks₁₁, Matrix.of fun i j => X (Sum.inl i) (Sum.inr (Sum.inr j)),
    Matrix.of fun i j => X (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)), e1, ?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun matrix_linear_eq_lem_662 (Sum.inr i)) (Sum.inr j)
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₂] at h
    show X (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr i)) = X (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j))
    linear_combination -h
  · rw [h_log_hyp_334]
    show reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) X = reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) _
    congr 1
    ext (x | x | x) (y | y | y)
    · rfl
    · rw [hcol]; simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    · rfl
    · have h := congrFun (congrFun e2 y) (Sum.inr x)
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] at h
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      have hJ' : ∀ m, J (Fin g) R y m = -J (Fin g) R m y := fun m => matrix_eq_zero_lem_168 y m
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
    · have h := congrFun (congrFun matrix_linear_eq_lem_662 (Sum.inl x)) (Sum.inr y)
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₂, hcol] at h
      simp [Matrix.one_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      split_ifs at h ⊢ <;> linear_combination -h

theorem matrix_linear_eq_lem_1744 : IsMatrixLinearIffPred110 := by
  intro g r
  refine ⟨fun R _ c c' t a a' v v' S S' => ⟨matrix_linear_eq_lem_13970 c c' t a a' v v' S S', matrix_linear_iff_lem_312 c c' a a' v v' S S',
    matrix_linear_eq_lem_2552 c a v S, matrix_abs_iff_lem_12 v v', fun ha ha' => matrix_linear_eq_lem_1262 c c' a a' v v' S S' ha ha'⟩,
    fun R _ A c => ⟨fun h => matrix_linear_exists_lem_706 A c h.1 h.2, ?_⟩, fun 𝔲 A => matrix_linear_iff_lem_642 𝔲 A, fun ε 𝔥 B L hT => matrix_linear_iff_of_submodule_lem_52 ε 𝔥 B L hT⟩
  rintro ⟨a, v, S, ha, hS, rfl⟩
  exact ⟨matrix_linear_prop_lem_2048 c a v S ha hS, matrix_linear_eq_lem_6008 c a v S⟩

end OptimalSubvarieties
