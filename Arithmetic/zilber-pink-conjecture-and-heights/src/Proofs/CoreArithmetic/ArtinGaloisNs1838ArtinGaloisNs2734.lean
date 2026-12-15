import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearNs2262
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.ArtinGaloisNs1838
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R : Type}
abbrev ArtinGaloisNs2734 (g r : ℕ) (R : Type) := Matrix (Fin r) (artinGaloisDef_1040 g) R
def coreArithmeticDef_306 (a : AbelianHeightsNs14 g R) (u v : MatrixLinearNs2262 g r R) (w : ArtinGaloisNs2734 g r R) (c S : MatrixLinearNs1734 r R) (x : ArtinGaloisNs2734 g r R) (y d : MatrixLinearNs1734 r R) : AbelianHeightsNs14 (g + r) R :=
  reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) (fromBlocks a (fromCols u v) (fromRows w x) (fromBlocks c S y d))
variable (a a' : AbelianHeightsNs14 g R) (u v u' v' : MatrixLinearNs2262 g r R) (w w' x x' : ArtinGaloisNs2734 g r R) (c S y d c' S' y' d' : MatrixLinearNs1734 r R)
theorem core_arithmetic_eq_lem_7008 (p q) : coreArithmeticDef_306 a u v w c S x y d (matrix_linear_eq_lem_9940 g r p) (matrix_linear_eq_lem_9940 g r q) =
    fromBlocks a (fromCols u v) (fromRows w x) (fromBlocks c S y d) p q := by
  simp only [coreArithmeticDef_306, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem core_arithmetic_eq_lem_2510 {A B : AbelianHeightsNs14 (g + r) R} (h : ∀ p q, A (matrix_linear_eq_lem_9940 g r p) (matrix_linear_eq_lem_9940 g r q) = B (matrix_linear_eq_lem_9940 g r p) (matrix_linear_eq_lem_9940 g r q)) : A = B := by
  ext i j
  obtain ⟨p, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i
  obtain ⟨q, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j
  exact h p q
theorem core_arithmetic_iff_lem_562 : coreArithmeticDef_306 a u v w c S x y d = coreArithmeticDef_306 a' u' v' w' c' S' x' y' d' ↔
    a = a' ∧ (u = u' ∧ v = v') ∧ (w = w' ∧ x = x') ∧ c = c' ∧ S = S' ∧ y = y' ∧ d = d' := by
  simp only [coreArithmeticDef_306, EmbeddingLike.apply_eq_iff_eq, fromBlocks_inj, fromCols_ext_iff, fromRows_ext_iff]
theorem core_arithmetic_exists_lem_930 (A : AbelianHeightsNs14 (g + r) R) : ∃ a u v w c S x y d, A = coreArithmeticDef_306 a u v w c S x y d := by
  obtain ⟨B, rfl⟩ := (reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r)).surjective A
  exact ⟨_, _, _, _, _, _, _, _, _, by
    rw [coreArithmeticDef_306, fromCols_toCols, fromRows_toRows, fromBlocks_toBlocks B.toBlocks₂₂, fromBlocks_toBlocks]⟩
theorem abs_lt_lem_50 : (coreArithmeticDef_306 a u v w c S x y d)ᵀ = coreArithmeticDef_306 aᵀ wᵀ xᵀ uᵀ cᵀ yᵀ vᵀ Sᵀ dᵀ := core_arithmetic_eq_lem_2510 fun p q => by
  rw [transpose_apply, core_arithmetic_eq_lem_7008, core_arithmetic_eq_lem_7008]
  rcases p with p | p | p <;> rcases q with q | q | q <;> rfl
theorem core_arithmetic_eq_lem_10940 {R' : Type} (f : R → R') : (coreArithmeticDef_306 a u v w c S x y d).map f =
    coreArithmeticDef_306 (a.map f) (u.map f) (v.map f) (w.map f) (c.map f) (S.map f) (x.map f) (y.map f) (d.map f) := core_arithmetic_eq_lem_2510 fun p q => by
  rw [map_apply, core_arithmetic_eq_lem_7008, core_arithmetic_eq_lem_7008]
  rcases p with p | p | p <;> rcases q with q | q | q <;> rfl
theorem abs_eq_lem_152 : artin_galois_mem_lem_1100 (coreArithmeticDef_306 a u v w c S x y d) = a := by
  ext (i | i) (j | j)
  exacts [core_arithmetic_eq_lem_7008 _ _ _ _ _ _ _ _ _ (.inl (.inl i)) (.inl (.inl j)), core_arithmetic_eq_lem_7008 _ _ _ _ _ _ _ _ _ (.inl (.inl i)) (.inl (.inr j)),
    core_arithmetic_eq_lem_7008 _ _ _ _ _ _ _ _ _ (.inl (.inr i)) (.inl (.inl j)), core_arithmetic_eq_lem_7008 _ _ _ _ _ _ _ _ _ (.inl (.inr i)) (.inl (.inr j))]
variable [CommRing R]
theorem core_arithmetic_eq_lem_6450 : coreArithmeticDef_306 a u v w c S x y d * coreArithmeticDef_306 a' u' v' w' c' S' x' y' d' =
    coreArithmeticDef_306 (a * a' + (u * w' + v * x')) (a * u' + (u * c' + v * y')) (a * v' + (u * S' + v * d'))
      (w * a' + (c * w' + S * x')) (w * u' + (c * c' + S * y')) (w * v' + (c * S' + S * d'))
      (x * a' + (y * w' + d * x')) (x * u' + (y * c' + d * y')) (x * v' + (y * S' + d * d')) := core_arithmetic_eq_lem_2510 fun p q => by
  rw [Matrix.mul_apply, ← (matrix_linear_eq_lem_9940 g r).sum_comp, core_arithmetic_eq_lem_7008]
  simp only [core_arithmetic_eq_lem_7008]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type (α₁ := Fin r)]
  rcases p with p | p | p <;> rcases q with q | q | q <;> rfl
theorem core_arithmetic_eq_lem_23418 : (1 : AbelianHeightsNs14 (g + r) R) = coreArithmeticDef_306 1 0 0 0 1 0 0 0 1 := by simp [coreArithmeticDef_306]
theorem matrix_eq_lem_956 : J (Fin (g + r)) R = coreArithmeticDef_306 (J (Fin g) R) 0 0 0 0 (-1) 0 1 0 := core_arithmetic_eq_lem_2510 fun p q => by
  have h : ∀ p q : Fin g ⊕ Fin r, (1 : Matrix (Fin (g + r)) (Fin (g + r)) R) (finSumFinEquiv p) (finSumFinEquiv q) =
      (1 : Matrix _ _ R) p q := fun p q => by simp only [one_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [← fromBlocks_one] at h
  rw [core_arithmetic_eq_lem_7008]
  rcases p with (p | p) | p | p <;> rcases q with (q | q) | q | q
  exacts [rfl, congrArg Neg.neg (h (.inl p) (.inl q)), rfl, (congrArg Neg.neg (h (.inl p) (.inr q))).trans neg_zero,
    h (.inl p) (.inl q), rfl, h (.inl p) (.inr q), rfl,
    rfl, (congrArg Neg.neg (h (.inr p) (.inl q))).trans neg_zero, rfl, congrArg Neg.neg (h (.inr p) (.inr q)),
    h (.inr p) (.inl q), rfl, h (.inr p) (.inr q), rfl]
theorem core_arithmetic_iff_lem_58 : (∀ j, coreArithmeticDef_306 a u v w c S x y d *ᵥ low R g j = low R g j) ↔ u = 0 ∧ c = 1 ∧ y = 0 := by
  have h : ∀ (A : AbelianHeightsNs14 (g + r) R) j p, (A *ᵥ low R g j) (matrix_linear_eq_lem_9940 g r p) = A (matrix_linear_eq_lem_9940 g r p) (matrix_linear_eq_lem_9940 g r (.inr (.inl j))) :=
    fun A j p => congrFun (mulVec_single_one A _) _
  have h1 : ∀ j, coreArithmeticDef_306 a u v w c S x y d *ᵥ low R g j = low R g j ↔ ∀ p,
      (coreArithmeticDef_306 a u v w c S x y d *ᵥ low R g j) (matrix_linear_eq_lem_9940 g r p) = (coreArithmeticDef_306 1 0 0 0 1 0 0 0 1 *ᵥ low R g j) (matrix_linear_eq_lem_9940 g r p) := fun j => by
    rw [← core_arithmetic_eq_lem_23418, one_mulVec, funext_iff, (matrix_linear_eq_lem_9940 g r).surjective.forall]
  simp only [h1, h, core_arithmetic_eq_lem_7008]
  refine ⟨fun h => ⟨Matrix.ext fun i j => h j (.inl i), Matrix.ext fun i j => h j (.inr (.inl i)),
    Matrix.ext fun i j => h j (.inr (.inr i))⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩ j (p | p | p) <;> rfl
theorem core_arithmetic_iff_lem_404 (α : AbelianHeightsNs14 (g + r) R) : (α ∈ symplecticGroup (Fin (g + r)) R ∧ ∀ j, α *ᵥ low R g j = low R g j) ↔
    ∃ a ∈ symplecticGroup (Fin g) R, ∃ v S, Sᵀ = S + vᵀ * J (Fin g) R * v ∧
      α = coreArithmeticDef_306 a 0 v (-(vᵀ * J (Fin g) R * a)) 1 S 0 0 1 := by
  simp only [SymplecticGroup.mem_iff']
  constructor
  · obtain ⟨a, u, v, w, c, S, x, y, d, rfl⟩ := core_arithmetic_exists_lem_930 α
    rintro ⟨h, h'⟩
    obtain ⟨rfl, rfl, rfl⟩ := (core_arithmetic_iff_lem_58 ..).1 h'
    simp only [matrix_eq_lem_956, abs_lt_lem_50, core_arithmetic_eq_lem_6450, core_arithmetic_iff_lem_562, transpose_zero, transpose_one, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, neg_eq_zero, neg_inj] at h
    obtain ⟨h1, -, ⟨rfl, h2⟩, -, rfl, -, h3⟩ := h
    simp only [transpose_zero, transpose_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
      neg_zero, add_zero] at h1 h2 h3
    refine ⟨a, h1, v, S, ?_, by rw [eq_neg_of_add_eq_zero_right h2]⟩
    rw [← add_assoc, add_neg_eq_zero] at h3
    rw [← h3, add_comm]
  · rintro ⟨a, h, v, S, hS, rfl⟩
    refine ⟨?_, (core_arithmetic_iff_lem_58 ..).2 ⟨rfl, rfl, rfl⟩⟩
    simp [matrix_eq_lem_956, abs_lt_lem_50, core_arithmetic_eq_lem_6450, core_arithmetic_iff_lem_562, h, hS, J_transpose, Matrix.mul_assoc aᵀ _ v]
theorem matrix_eq_lem_2342 : (vᵀ * J (Fin g) R * v)ᵀ = -(vᵀ * J (Fin g) R * v) := by
  simp only [transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
end
theorem core_arithmetic_eq_lem_22972 {R : Type} [Field R] (γ : AbelianHeightsNs14 g R) (b : MatrixLinearNs2262 g r R) (c : MatrixLinearNs1734 r R) : combinatorics_graph_eq_lem_20 γ b c =
  coreArithmeticDef_306 γ 0 b (-(bᵀ * J (Fin g) R * γ)) 1 (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) 0 0 1 := rfl
theorem core_arithmetic_eq_lem_3338 {R : Type} [Field R] (t : R) (a : AbelianHeightsNs14 g R) (v : MatrixLinearNs2262 g r R) (S : MatrixLinearNs1734 r R) : linearRecurrenceDef t a v S =
  coreArithmeticDef_306 a 0 v (-(vᵀ * J (Fin g) R)) (-t • 1) S 0 0 (t • 1) := rfl
theorem core_arithmetic_eq_of_matrix_lem_42 {k : Type} (v : MatrixLinearNs2262 g r ℤ) (X : Matrix (artinGaloisDef_1040 g) k ℤ) : (vᵀ * J (Fin g) ℤ * X).map (Int.cast : ℤ → ℚ) =
    (v.map (Int.cast : ℤ → ℚ))ᵀ * J (Fin g) ℚ * X.map (Int.cast : ℤ → ℚ) := by
  have matrix_eq_zero_lem_168 : (J (Fin g) ℤ).map (Int.castRingHom ℚ) = J (Fin g) ℚ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [← matrix_eq_zero_lem_168]
  exact (Matrix.map_mul (f := Int.castRingHom ℚ)).trans
    (congrArg (· * X.map (Int.castRingHom ℚ)) (Matrix.map_mul (f := Int.castRingHom ℚ)))
theorem core_arithmetic_eq_lem_9292 (a : AbelianHeightsNs14 g ℤ) (v : MatrixLinearNs2262 g r ℤ) (S : MatrixLinearNs1734 r ℤ) : combinatoricsGraphDef_32 (coreArithmeticDef_306 a 0 v (-(vᵀ * J (Fin g) ℤ * a)) 1 S 0 0 1) =
    combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_32 a) (v.map Int.cast) ((2 : ℚ)⁻¹ • (S + S + vᵀ * J (Fin g) ℤ * v).map Int.cast) := by
  rw [combinatoricsGraphDef_32, core_arithmetic_eq_lem_10940, core_arithmetic_eq_lem_22972, Matrix.map_neg _ Int.cast_neg, core_arithmetic_eq_of_matrix_lem_42, Matrix.map_add _ Int.cast_add,
    Matrix.map_add _ Int.cast_add, core_arithmetic_eq_of_matrix_lem_42]
  simp only [Matrix.map_zero _ Int.cast_zero, Matrix.map_one _ Int.cast_zero Int.cast_one]
  congr 1
  module

theorem core_arithmetic_iff_lem_756 : IsMatrixLinearIffPred122 := by
  intro g r
  have h1 : ∀ (R : Type) [Field R] [CharZero R] (α : AbelianHeightsNs14 (g + r) R),
      (α ∈ symplecticGroup (Fin (g + r)) R ∧ ∀ j, α *ᵥ low R g j = low R g j) ↔
      ∃ γ ∈ symplecticGroup (Fin g) R, ∃ b c, c.IsSymm ∧ α = combinatorics_graph_eq_lem_20 γ b c := fun R _ _ α => by
    rw [core_arithmetic_iff_lem_404]
    refine exists_congr fun γ => and_congr_right' (exists_congr fun b => ⟨?_, ?_⟩)
    · rintro ⟨S, h, rfl⟩
      refine ⟨S + (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b), ?_, by rw [core_arithmetic_eq_lem_22972, add_sub_cancel_right]⟩
      rw [IsSymm, transpose_add, transpose_smul, matrix_eq_lem_2342, h]
      module
    · rintro ⟨c, h, rfl⟩
      refine ⟨_, ?_, core_arithmetic_eq_lem_22972 γ b c⟩
      rw [transpose_sub, transpose_smul, matrix_eq_lem_2342, h.eq]
      module
  refine ⟨fun R _ _ => ⟨h1 R, by simp [core_arithmetic_eq_lem_22972, core_arithmetic_eq_lem_23418], fun γ hγ b c => ?_⟩, ?_, fun γ hγ => ?_, fun γ b x hx => ?_⟩
  · have ideal_zmod_eventually_lem := SymplecticGroup.mem_iff'.1 hγ
    have mvpolyPolyDef_950 : γᵀ * (J (Fin g) R * γ) = J (Fin g) R := by rwa [← Matrix.mul_assoc]
    have core_arithmetic_eq_lem_9840 : ∀ {k : Type} (X : Matrix (artinGaloisDef_1040 g) k R), γᵀ * (J (Fin g) R * (γ * X)) = J (Fin g) R * X := fun X => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ideal_zmod_eventually_lem]
    refine ⟨abs_eq_lem_152 .., fun γ' b' c' => ?_, fun t a v S ha => ?_⟩
    · simp only [core_arithmetic_eq_lem_22972, core_arithmetic_eq_lem_6450, matrixLinearDef_962, transpose_add, transpose_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, core_arithmetic_eq_lem_9840, add_zero, zero_add]
      congr 1 <;> module
    · have hu := SymplecticGroup.symplectic_det hγ
      have a1 : γ * a * γ⁻¹ * γ = γ * a := nonsing_inv_mul_cancel_right _ _ hu
      generalize γ * a * γ⁻¹ = a' at a1 ⊢
      have a2 : a'ᵀ * J (Fin g) R = -(J (Fin g) R * a') := by
        have u1 := (isUnit_iff_isUnit_det _).2 hu
        refine u1.mul_left_inj.1 (((isUnit_transpose _).2 u1).mul_right_inj.1 ?_)
        rw [neg_mul, mul_neg, Matrix.mul_assoc (J _ _), a1, core_arithmetic_eq_lem_9840, Matrix.mul_assoc, ← Matrix.mul_assoc γᵀ,
          ← transpose_mul, a1, transpose_mul, Matrix.mul_assoc, mvpolyPolyDef_950]
        exact eq_neg_of_add_eq_zero_left ha
      have a3 : ∀ {k : Type} (X : Matrix (artinGaloisDef_1040 g) k R), a'ᵀ * (J (Fin g) R * X) = -(J (Fin g) R * (a' * X)) := fun X => by
        rw [← Matrix.mul_assoc, a2, Matrix.neg_mul, Matrix.mul_assoc]
      simp only [core_arithmetic_eq_lem_22972, core_arithmetic_eq_lem_3338, core_arithmetic_eq_lem_6450, matrixLinearDef_962, transpose_add, transpose_sub, transpose_smul, transpose_mul,
        Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, mvpolyPolyDef_950, a3, a1, add_zero,
        zero_add]
      congr 1 <;> module
  · refine ⟨⟨⟨⟨{γ | MatrixLinearNs1276 γ}, fun {γ δ} h h' j => ?_⟩, fun j => one_mulVec _⟩, fun {γ} h j => ?_⟩, fun _ => Iff.rfl⟩
    · rw [Submonoid.coe_mul, ← mulVec_mulVec, h', h]
    · conv_lhs => rw [← h j, mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel]
      exact one_mulVec _
  · obtain ⟨a, ha, v, S, hS, e⟩ := (core_arithmetic_iff_lem_404 γ.1).1 ⟨γ.2, hγ⟩
    have e' := e ▸ core_arithmetic_eq_lem_9292 a v S
    refine ⟨(h1 ℚ _).2 ⟨_, ?_, _, _, IsSymm.smul (IsSymm.map ?_ _) _, e'⟩, ⟨a, ha⟩, v, _, by rw [e, abs_eq_lem_152], e'⟩
    · have matrix_eq_zero_lem_168 : (J (Fin g) ℤ).map (Int.castRingHom ℚ) = J (Fin g) ℚ := by
        ext (i | i) (j | j) <;> simp [J, one_apply]
      have := congrArg (·.map (Int.castRingHom ℚ)) (SymplecticGroup.mem_iff'.1 ha)
      simp only [Matrix.map_mul, matrix_eq_zero_lem_168] at this
      exact SymplecticGroup.mem_iff'.2 this
    · rw [IsSymm, transpose_add, transpose_add, matrix_eq_lem_2342, hS]
      abel
  · obtain ⟨K, hK⟩ : ∃ K, K = bᵀ * J (Fin g) ℤ * b := ⟨_, rfl⟩
    have linear_recurrence_eq_lem_486 : ∀ i j, K j i = -K i j := fun i j => congrFun (congrFun (hK ▸ matrix_eq_lem_2342 b : Kᵀ = -K) i) j
    let n : Fin r → Fin r → ℤ := fun i j => -round (x i j + K i j / 2)
    let S : MatrixLinearNs1734 r ℤ := of fun i j => if i ≤ j then n i j else n j i + K j i
    obtain ⟨p1, p2⟩ := (core_arithmetic_iff_lem_404 _).2 ⟨γ.1, γ.2, b, S, Matrix.ext fun i j => by
      rw [← hK]
      show (if j ≤ i then n j i else n i j + K i j) = (if i ≤ j then n i j else n j i + K j i) + K i j
      have := linear_recurrence_eq_lem_486 i j
      split_ifs with a1 a2 a2
      · obtain rfl := le_antisymm a1 a2
        omega
      · omega
      · rfl
      · exact absurd (le_of_not_ge a1) a2, rfl⟩
    refine ⟨⟨_, p1⟩, p2, _, core_arithmetic_eq_lem_9292 _ b S, fun i j => ?_⟩
    rw [← hK]
    simp only [S, n, Matrix.smul_apply, map_apply, Matrix.add_apply, of_apply, smul_eq_mul]
    split_ifs
    · convert abs_sub_round (x i j + K i j / 2) using 2
      push_cast
      ring
    · rw [linear_recurrence_eq_lem_486 j i, ← hx.apply i j]
      convert abs_sub_round (x j i + K j i / 2) using 2
      push_cast
      ring

end OptimalSubvarieties.ArtinGaloisNs1838
