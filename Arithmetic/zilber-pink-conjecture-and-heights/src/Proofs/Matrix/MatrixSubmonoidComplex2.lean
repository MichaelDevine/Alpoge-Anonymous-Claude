import Proofs.Convex.ConvexMatrixDet2
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_6390
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R : Type}
abbrev aux_sym_9497 (g r : ℕ) (R : Type) := Matrix (Fin r) (aux_sym_6975 g) R
def aux_sym_1136 (a : AuxNs196 g R) (u v : aux_sym_8656 g r R) (w : aux_sym_9497 g r R) (c S : AuxNs4330 r R) (x : aux_sym_9497 g r R) (y d : AuxNs4330 r R) : AuxNs196 (g + r) R :=
  reindex (aux_sym_7858 g r) (aux_sym_7858 g r) (fromBlocks a (fromCols u v) (fromRows w x) (fromBlocks c S y d))
variable (a a' : AuxNs196 g R) (u v u' v' : aux_sym_8656 g r R) (w w' x x' : aux_sym_9497 g r R) (c S y d c' S' y' d' : AuxNs4330 r R)
theorem aux_lem_8961 (p q) : aux_sym_1136 a u v w c S x y d (aux_sym_7858 g r p) (aux_sym_7858 g r q) =
    fromBlocks a (fromCols u v) (fromRows w x) (fromBlocks c S y d) p q := by
  simp only [aux_sym_1136, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem aux_eq_lem_1739 {A B : AuxNs196 (g + r) R} (h : ∀ p q, A (aux_sym_7858 g r p) (aux_sym_7858 g r q) = B (aux_sym_7858 g r p) (aux_sym_7858 g r q)) : A = B := by
  ext i j
  obtain ⟨p, rfl⟩ := (aux_sym_7858 g r).surjective i
  obtain ⟨q, rfl⟩ := (aux_sym_7858 g r).surjective j
  exact h p q
theorem aux_iff_lem_1105 : aux_sym_1136 a u v w c S x y d = aux_sym_1136 a' u' v' w' c' S' x' y' d' ↔
    a = a' ∧ (u = u' ∧ v = v') ∧ (w = w' ∧ x = x') ∧ c = c' ∧ S = S' ∧ y = y' ∧ d = d' := by
  simp only [aux_sym_1136, EmbeddingLike.apply_eq_iff_eq, fromBlocks_inj, fromCols_ext_iff, fromRows_ext_iff]
theorem aux_eq_lem_10997 (A : AuxNs196 (g + r) R) : ∃ a u v w c S x y d, A = aux_sym_1136 a u v w c S x y d := by
  obtain ⟨B, rfl⟩ := (reindex (aux_sym_7858 g r) (aux_sym_7858 g r)).surjective A
  exact ⟨_, _, _, _, _, _, _, _, _, by
    rw [aux_sym_1136, fromCols_toCols, fromRows_toRows, fromBlocks_toBlocks B.toBlocks₂₂, fromBlocks_toBlocks]⟩
theorem aux_eq_lem_1468 : (aux_sym_1136 a u v w c S x y d)ᵀ = aux_sym_1136 aᵀ wᵀ xᵀ uᵀ cᵀ yᵀ vᵀ Sᵀ dᵀ := aux_eq_lem_1739 fun p q => by
  rw [transpose_apply, aux_lem_8961, aux_lem_8961]
  rcases p with p | p | p <;> rcases q with q | q | q <;> rfl
theorem aux_lem_14165 {R' : Type} (f : R → R') : (aux_sym_1136 a u v w c S x y d).map f =
    aux_sym_1136 (a.map f) (u.map f) (v.map f) (w.map f) (c.map f) (S.map f) (x.map f) (y.map f) (d.map f) := aux_eq_lem_1739 fun p q => by
  rw [map_apply, aux_lem_8961, aux_lem_8961]
  rcases p with p | p | p <;> rcases q with q | q | q <;> rfl
theorem aux_eq_lem_1562 : aux_sym_8626 (aux_sym_1136 a u v w c S x y d) = a := by
  ext (i | i) (j | j)
  exacts [aux_lem_8961 _ _ _ _ _ _ _ _ _ (.inl (.inl i)) (.inl (.inl j)), aux_lem_8961 _ _ _ _ _ _ _ _ _ (.inl (.inl i)) (.inl (.inr j)),
    aux_lem_8961 _ _ _ _ _ _ _ _ _ (.inl (.inr i)) (.inl (.inl j)), aux_lem_8961 _ _ _ _ _ _ _ _ _ (.inl (.inr i)) (.inl (.inr j))]
variable [CommRing R]
theorem aux_lem_8365 : aux_sym_1136 a u v w c S x y d * aux_sym_1136 a' u' v' w' c' S' x' y' d' =
    aux_sym_1136 (a * a' + (u * w' + v * x')) (a * u' + (u * c' + v * y')) (a * v' + (u * S' + v * d'))
      (w * a' + (c * w' + S * x')) (w * u' + (c * c' + S * y')) (w * v' + (c * S' + S * d'))
      (x * a' + (y * w' + d * x')) (x * u' + (y * c' + d * y')) (x * v' + (y * S' + d * d')) := aux_eq_lem_1739 fun p q => by
  rw [Matrix.mul_apply, ← (aux_sym_7858 g r).sum_comp, aux_lem_8961]
  simp only [aux_lem_8961]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type (α₁ := Fin r)]
  rcases p with p | p | p <;> rcases q with q | q | q <;> rfl
theorem aux_eq_lem_15142 : (1 : AuxNs196 (g + r) R) = aux_sym_1136 1 0 0 0 1 0 0 0 1 := by simp [aux_sym_1136]
theorem aux_eq_lem_5097 : J (Fin (g + r)) R = aux_sym_1136 (J (Fin g) R) 0 0 0 0 (-1) 0 1 0 := aux_eq_lem_1739 fun p q => by
  have h : ∀ p q : Fin g ⊕ Fin r, (1 : Matrix (Fin (g + r)) (Fin (g + r)) R) (finSumFinEquiv p) (finSumFinEquiv q) =
      (1 : Matrix _ _ R) p q := fun p q => by simp only [one_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [← fromBlocks_one] at h
  rw [aux_lem_8961]
  rcases p with (p | p) | p | p <;> rcases q with (q | q) | q | q
  exacts [rfl, congrArg Neg.neg (h (.inl p) (.inl q)), rfl, (congrArg Neg.neg (h (.inl p) (.inr q))).trans neg_zero,
    h (.inl p) (.inl q), rfl, h (.inl p) (.inr q), rfl,
    rfl, (congrArg Neg.neg (h (.inr p) (.inl q))).trans neg_zero, rfl, congrArg Neg.neg (h (.inr p) (.inr q)),
    h (.inr p) (.inl q), rfl, h (.inr p) (.inr q), rfl]
theorem aux_iff_lem_119 : (∀ j, aux_sym_1136 a u v w c S x y d *ᵥ low R g j = low R g j) ↔ u = 0 ∧ c = 1 ∧ y = 0 := by
  have h : ∀ (A : AuxNs196 (g + r) R) j p, (A *ᵥ low R g j) (aux_sym_7858 g r p) = A (aux_sym_7858 g r p) (aux_sym_7858 g r (.inr (.inl j))) :=
    fun A j p => congrFun (mulVec_single_one A _) _
  have h1 : ∀ j, aux_sym_1136 a u v w c S x y d *ᵥ low R g j = low R g j ↔ ∀ p,
      (aux_sym_1136 a u v w c S x y d *ᵥ low R g j) (aux_sym_7858 g r p) = (aux_sym_1136 1 0 0 0 1 0 0 0 1 *ᵥ low R g j) (aux_sym_7858 g r p) := fun j => by
    rw [← aux_eq_lem_15142, one_mulVec, funext_iff, (aux_sym_7858 g r).surjective.forall]
  simp only [h1, h, aux_lem_8961]
  refine ⟨fun h => ⟨Matrix.ext fun i j => h j (.inl i), Matrix.ext fun i j => h j (.inr (.inl i)),
    Matrix.ext fun i j => h j (.inr (.inr i))⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩ j (p | p | p) <;> rfl
theorem aux_iff_lem_731 (α : AuxNs196 (g + r) R) : (α ∈ symplecticGroup (Fin (g + r)) R ∧ ∀ j, α *ᵥ low R g j = low R g j) ↔
    ∃ a ∈ symplecticGroup (Fin g) R, ∃ v S, Sᵀ = S + vᵀ * J (Fin g) R * v ∧
      α = aux_sym_1136 a 0 v (-(vᵀ * J (Fin g) R * a)) 1 S 0 0 1 := by
  simp only [SymplecticGroup.mem_iff']
  constructor
  · obtain ⟨a, u, v, w, c, S, x, y, d, rfl⟩ := aux_eq_lem_10997 α
    rintro ⟨h, h'⟩
    obtain ⟨rfl, rfl, rfl⟩ := (aux_iff_lem_119 ..).1 h'
    simp only [aux_eq_lem_5097, aux_eq_lem_1468, aux_lem_8365, aux_iff_lem_1105, transpose_zero, transpose_one, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, neg_eq_zero, neg_inj] at h
    obtain ⟨h1, -, ⟨rfl, h2⟩, -, rfl, -, h3⟩ := h
    simp only [transpose_zero, transpose_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
      neg_zero, add_zero] at h1 h2 h3
    refine ⟨a, h1, v, S, ?_, by rw [eq_neg_of_add_eq_zero_right h2]⟩
    rw [← add_assoc, add_neg_eq_zero] at h3
    rw [← h3, add_comm]
  · rintro ⟨a, h, v, S, hS, rfl⟩
    refine ⟨?_, (aux_iff_lem_119 ..).2 ⟨rfl, rfl, rfl⟩⟩
    simp [aux_eq_lem_5097, aux_eq_lem_1468, aux_lem_8365, aux_iff_lem_1105, h, hS, J_transpose, Matrix.mul_assoc aᵀ _ v]
theorem aux_eq_lem_12834 : (vᵀ * J (Fin g) R * v)ᵀ = -(vᵀ * J (Fin g) R * v) := by
  simp only [transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
end
theorem aux_lem_29689 {R : Type} [Field R] (γ : AuxNs196 g R) (b : aux_sym_8656 g r R) (c : AuxNs4330 r R) : aux_sym_175 γ b c =
  aux_sym_1136 γ 0 b (-(bᵀ * J (Fin g) R * γ)) 1 (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) 0 0 1 := rfl
theorem aux_lem_4348 {R : Type} [Field R] (t : R) (a : AuxNs196 g R) (v : aux_sym_8656 g r R) (S : AuxNs4330 r R) : aux_sym_241 t a v S =
  aux_sym_1136 a 0 v (-(vᵀ * J (Fin g) R)) (-t • 1) S 0 0 (t • 1) := rfl
theorem of_matrix_lem_19 {k : Type} (v : aux_sym_8656 g r ℤ) (X : Matrix (aux_sym_6975 g) k ℤ) : (vᵀ * J (Fin g) ℤ * X).map (Int.cast : ℤ → ℚ) =
    (v.map (Int.cast : ℤ → ℚ))ᵀ * J (Fin g) ℚ * X.map (Int.cast : ℤ → ℚ) := by
  have aux_sym_5952 : (J (Fin g) ℤ).map (Int.castRingHom ℚ) = J (Fin g) ℚ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [← aux_sym_5952]
  exact (Matrix.map_mul (f := Int.castRingHom ℚ)).trans
    (congrArg (· * X.map (Int.castRingHom ℚ)) (Matrix.map_mul (f := Int.castRingHom ℚ)))
theorem aux_lem_12007 (a : AuxNs196 g ℤ) (v : aux_sym_8656 g r ℤ) (S : AuxNs4330 r ℤ) : aux_sym_345 (aux_sym_1136 a 0 v (-(vᵀ * J (Fin g) ℤ * a)) 1 S 0 0 1) =
    aux_sym_175 (aux_sym_345 a) (v.map Int.cast) ((2 : ℚ)⁻¹ • (S + S + vᵀ * J (Fin g) ℤ * v).map Int.cast) := by
  rw [aux_sym_345, aux_lem_14165, aux_lem_29689, Matrix.map_neg _ Int.cast_neg, of_matrix_lem_19, Matrix.map_add _ Int.cast_add,
    Matrix.map_add _ Int.cast_add, of_matrix_lem_19]
  simp only [Matrix.map_zero _ Int.cast_zero, Matrix.map_one _ Int.cast_zero Int.cast_one]
  congr 1
  module

theorem aux_sym_7937 : auxDef_12460 := by
  intro g r
  have h1 : ∀ (R : Type) [Field R] [CharZero R] (α : AuxNs196 (g + r) R),
      (α ∈ symplecticGroup (Fin (g + r)) R ∧ ∀ j, α *ᵥ low R g j = low R g j) ↔
      ∃ γ ∈ symplecticGroup (Fin g) R, ∃ b c, c.IsSymm ∧ α = aux_sym_175 γ b c := fun R _ _ α => by
    rw [aux_iff_lem_731]
    refine exists_congr fun γ => and_congr_right' (exists_congr fun b => ⟨?_, ?_⟩)
    · rintro ⟨S, h, rfl⟩
      refine ⟨S + (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b), ?_, by rw [aux_lem_29689, add_sub_cancel_right]⟩
      rw [IsSymm, transpose_add, transpose_smul, aux_eq_lem_12834, h]
      module
    · rintro ⟨c, h, rfl⟩
      refine ⟨_, ?_, aux_lem_29689 γ b c⟩
      rw [transpose_sub, transpose_smul, aux_eq_lem_12834, h.eq]
      module
  refine ⟨fun R _ _ => ⟨h1 R, by simp [aux_lem_29689, aux_eq_lem_15142], fun γ hγ b c => ?_⟩, ?_, fun γ hγ => ?_, fun γ b x hx => ?_⟩
  · have aux_sym_3336 := SymplecticGroup.mem_iff'.1 hγ
    have aux_sym_7167 : γᵀ * (J (Fin g) R * γ) = J (Fin g) R := by rwa [← Matrix.mul_assoc]
    have aux_sym_4350 : ∀ {k : Type} (X : Matrix (aux_sym_6975 g) k R), γᵀ * (J (Fin g) R * (γ * X)) = J (Fin g) R * X := fun X => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_3336]
    refine ⟨aux_eq_lem_1562 .., fun γ' b' c' => ?_, fun t a v S ha => ?_⟩
    · simp only [aux_lem_29689, aux_lem_8365, aux_sym_6869, transpose_add, transpose_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, aux_sym_4350, add_zero, zero_add]
      congr 1 <;> module
    · have hu := SymplecticGroup.symplectic_det hγ
      have a1 : γ * a * γ⁻¹ * γ = γ * a := nonsing_inv_mul_cancel_right _ _ hu
      generalize γ * a * γ⁻¹ = a' at a1 ⊢
      have a2 : a'ᵀ * J (Fin g) R = -(J (Fin g) R * a') := by
        have u1 := (isUnit_iff_isUnit_det _).2 hu
        refine u1.mul_left_inj.1 (((isUnit_transpose _).2 u1).mul_right_inj.1 ?_)
        rw [neg_mul, mul_neg, Matrix.mul_assoc (J _ _), a1, aux_sym_4350, Matrix.mul_assoc, ← Matrix.mul_assoc γᵀ,
          ← transpose_mul, a1, transpose_mul, Matrix.mul_assoc, aux_sym_7167]
        exact eq_neg_of_add_eq_zero_left ha
      have a3 : ∀ {k : Type} (X : Matrix (aux_sym_6975 g) k R), a'ᵀ * (J (Fin g) R * X) = -(J (Fin g) R * (a' * X)) := fun X => by
        rw [← Matrix.mul_assoc, a2, Matrix.neg_mul, Matrix.mul_assoc]
      simp only [aux_lem_29689, aux_lem_4348, aux_lem_8365, aux_sym_6869, transpose_add, transpose_sub, transpose_smul, transpose_mul,
        Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, aux_sym_7167, a3, a1, add_zero,
        zero_add]
      congr 1 <;> module
  · refine ⟨⟨⟨⟨{γ | AuxNs3229 γ}, fun {γ δ} h h' j => ?_⟩, fun j => one_mulVec _⟩, fun {γ} h j => ?_⟩, fun _ => Iff.rfl⟩
    · rw [Submonoid.coe_mul, ← mulVec_mulVec, h', h]
    · conv_lhs => rw [← h j, mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel]
      exact one_mulVec _
  · obtain ⟨a, ha, v, S, hS, e⟩ := (aux_iff_lem_731 γ.1).1 ⟨γ.2, hγ⟩
    have e' := e ▸ aux_lem_12007 a v S
    refine ⟨(h1 ℚ _).2 ⟨_, ?_, _, _, IsSymm.smul (IsSymm.map ?_ _) _, e'⟩, ⟨a, ha⟩, v, _, by rw [e, aux_eq_lem_1562], e'⟩
    · have aux_sym_5952 : (J (Fin g) ℤ).map (Int.castRingHom ℚ) = J (Fin g) ℚ := by
        ext (i | i) (j | j) <;> simp [J, one_apply]
      have := congrArg (·.map (Int.castRingHom ℚ)) (SymplecticGroup.mem_iff'.1 ha)
      simp only [Matrix.map_mul, aux_sym_5952] at this
      exact SymplecticGroup.mem_iff'.2 this
    · rw [IsSymm, transpose_add, transpose_add, aux_eq_lem_12834, hS]
      abel
  · obtain ⟨K, hK⟩ : ∃ K, K = bᵀ * J (Fin g) ℤ * b := ⟨_, rfl⟩
    have aux_sym_5336 : ∀ i j, K j i = -K i j := fun i j => congrFun (congrFun (hK ▸ aux_eq_lem_12834 b : Kᵀ = -K) i) j
    let n : Fin r → Fin r → ℤ := fun i j => -round (x i j + K i j / 2)
    let S : AuxNs4330 r ℤ := of fun i j => if i ≤ j then n i j else n j i + K j i
    obtain ⟨p1, p2⟩ := (aux_iff_lem_731 _).2 ⟨γ.1, γ.2, b, S, Matrix.ext fun i j => by
      rw [← hK]
      show (if j ≤ i then n j i else n i j + K i j) = (if i ≤ j then n i j else n j i + K j i) + K i j
      have := aux_sym_5336 i j
      split_ifs with a1 a2 a2
      · obtain rfl := le_antisymm a1 a2
        omega
      · omega
      · rfl
      · exact absurd (le_of_not_ge a1) a2, rfl⟩
    refine ⟨⟨_, p1⟩, p2, _, aux_lem_12007 _ b S, fun i j => ?_⟩
    rw [← hK]
    simp only [S, n, Matrix.smul_apply, map_apply, Matrix.add_apply, of_apply, smul_eq_mul]
    split_ifs
    · convert abs_sub_round (x i j + K i j / 2) using 2
      push_cast
      ring
    · rw [aux_sym_5336 j i, ← hx.apply i j]
      convert abs_sub_round (x j i + K j i / 2) using 2
      push_cast
      ring

end aux_sym_2832.aux_sym_6390
