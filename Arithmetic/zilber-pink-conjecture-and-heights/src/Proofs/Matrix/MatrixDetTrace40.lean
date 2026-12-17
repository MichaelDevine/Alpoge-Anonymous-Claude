import Proofs.Matrix.MatrixDetTraceLe9
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26
import Proofs.Matrix.MatrixLinearMapRingHom12
set_option autoImplicit false

noncomputable section
namespace aux_sym_6671.R
open Matrix aux_sym_6671.L
open aux_sym_9078 (matrixDef_73 aux_sym_7418)
open scoped Kronecker
variable {n : ℕ} {L : MatrixSumStruct n} {y z : aux_sym_3583 n ℝ}

def auxDef_11512 : Prop := ∀ n (L : MatrixSumStruct n), ∀ y ∈ aux_sym_8060 L, ∀ y' ∈ aux_sym_8060 L,
  ∃ Y, ∃ z ∈ aux_sym_8060 L, aux_sym_2332 L z = aux_sym_2332 L y ∧ y' = NormedSpace.exp (ad L ℝ Y) *ᵥ z
theorem aux_sym_818 (h : y ∈ aux_sym_8060 L) : {z ∈ aux_sym_8060 L | aux_sym_2332 L z = aux_sym_2332 L y}.Finite := by
  have sq : ∀ z, aux_sym_2332 L z = aux_sym_2332 L y → ad L ℝ z * ad L ℝ z = ad L ℝ y * ad L ℝ y := fun z e => by
    rw [← pow_two, ← pow_two]; exact smul_right_injective _ (two_ne_zero' ℝ) (add_left_cancel e)
  have q : ∀ v, aux_sym_2332 L y *ᵥ v = v → v ⬝ᵥ (-(aux_sym_9261 L ℝ * aux_sym_2332 L y)) *ᵥ v = -(ad L ℝ v * ad L ℝ v).trace := fun v e => by
    rw [neg_mulVec, ← mulVec_mulVec, e, dotProduct_neg, trace_eq_lem_82]
  refine aux_lem_6436 (Q := -(aux_sym_9261 L ℝ * aux_sym_2332 L y)) h.2 (fun z p => (q z (p.2 ▸ aux_eq_lem_13542)).trans (by rw [sq z p.2]))
    fun z p w r d => by_contra fun ne => ?_
  have aux_sym_6886 := h.2.dotProduct_mulVec_pos (sub_ne_zero.2 ne)
  have e := q (z - w) (by rw [mulVec_sub, show aux_sym_2332 L y *ᵥ z = z from p.2 ▸ aux_eq_lem_13542, ← r.2, aux_eq_lem_13542])
  have c0 : ad L ℝ z *ᵥ w = 0 := by
    have : ad L ℝ z ^ 3 *ᵥ w = 0 := by
      rw [pow_succ', pow_two, sq z p.2, ← sq w r.2, ← mulVec_mulVec, ← mulVec_mulVec, aux_sym_6513, mulVec_zero, mulVec_zero]
    rwa [p.1.1, neg_mulVec, neg_eq_zero] at this
  have c1 := aux_eq_lem_5927 (L := L) z w
  rw [c0, aux_eq_zero_lem_1359, eq_comm, sub_eq_zero] at c1
  have c2 := (sq w r.2).trans (sq z p.2).symm
  have aux_sym_10146 := p.1.1
  have aux_sym_6327 := r.1.1
  rw [aux_sym_6328] at e
  generalize ad L ℝ z = A, ad L ℝ w = B at *
  have aux_sym_10046 : A * (A * B) = -B := by rw [← mul_assoc, ← c2, ← aux_sym_6327, pow_three']
  obtain ⟨k, -, hk⟩ := trace_card_le_of_matrix_lem (e := (2 : ℝ)⁻¹ • (A * B - A * A)) (by
    have aux_sym_4544 : ∀ X, B * (A * X) = A * (B * X) := fun X => by rw [← mul_assoc, ← c1, mul_assoc]
    rw [pow_three] at aux_sym_10146
    simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_assoc, aux_sym_4544, c2, ← c1, aux_sym_10146, aux_sym_10046, mul_neg]
    module)
  rw [mul_sub, sub_mul, sub_mul, c2, ← c1] at e
  simp only [trace_sub, trace_smul, smul_eq_mul] at e hk
  have aux_sym_5270 : (0 : ℝ) < k := by have := aux_sym_6886.trans_eq e; linarith
  have aux_sym_5336 : (1 : ℝ) ≤ k := by exact_mod_cast aux_sym_5270
  linarith
theorem aux_mem_lem_1171 {g g' : aux_sym_5046 n ℝ} (a : aux_sym_10576 L g) (e : g * g' = 1) (h : y ∈ aux_sym_8060 L) (p : g *ᵥ y ∈ aux_sym_94 L z) {x} (hx : x ∈ aux_sym_94 L y) :
    g *ᵥ x ∈ aux_sym_94 L z := by
  rw [aux_sym_94, connectedComponentIn_eq p]
  have s : g.mulVec '' aux_sym_8060 L ⊆ aux_sym_8060 L := by rintro _ ⟨v, m, rfl⟩; exact a.aux_sym_8060 e m
  exact connectedComponentIn_mono _ s
    (ContinuousOn.image_connectedComponentIn_subset (f := g.mulVec)
      g.mulVecLin.continuous_of_finiteDimensional.continuousOn h ⟨x, hx, rfl⟩)
theorem aux_mem_lem_1555 {g g' : aux_sym_5046 n ℝ} (a : aux_sym_10576 L g) (e : g * g' = 1) (h : y ∈ aux_sym_8060 L) (p : g *ᵥ y ∈ aux_sym_94 L z) {x}
    (hx : x ∈ aux_sym_94 L z) : g' *ᵥ x ∈ aux_sym_94 L y :=
  aux_mem_lem_1171 (a.aux_decl_130 e) (mul_eq_one_comm.1 e) (a.aux_sym_8060 e h)
    (by rw [mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]; exact mem_connectedComponentIn h)
    (by rwa [aux_sym_94, ← connectedComponentIn_eq p])
variable (L) in
def aux_sym_1872 (R : Type) [CommRing R] : Matrix (Fin n) (Fin n × Fin n) R := of fun k p => (L.c p.1 k p.2 : R)
theorem aux_iff_lem_423 {R : Type} [CommRing R] {g : aux_sym_5046 n R} : aux_sym_10576 L g ↔ g * aux_sym_1872 L R = aux_sym_1872 L R * (g ⊗ₖ g) := by
  have e1 : ∀ i k j, (g * ad L R (Pi.single i 1)) k j = (g * aux_sym_1872 L R) k (i, j) := fun i k j => by
    simp [ad, aux_sym_1872, mul_apply, Pi.single_apply]
  have e2 : ∀ i k j, (ad L R (g *ᵥ Pi.single i 1) * g) k j = (aux_sym_1872 L R * (g ⊗ₖ g)) k (i, j) := fun i k j => by
    simp [ad, aux_sym_1872, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right, Finset.sum_mul, mul_assoc, mul_left_comm]
  refine ⟨fun h => by ext k ⟨i, j⟩; rw [← e1, h, e2], fun h x => ?_⟩
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, sum_eq_of_finset_lem_161, aux_sym_8511, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (by ext k j; rw [e1, h, e2])
theorem aux_lem_29620 {g : aux_sym_5046 n ℤ} (h : aux_sym_10576 L g) : aux_sym_10576 L (matrixDef_73 g) := aux_iff_lem_423.2 (by
  ext k p; simpa [mul_apply, aux_sym_1872, matrixDef_73] using congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun (aux_iff_lem_423.1 h) k) p))
theorem aux_sym_4982 (h : y ∈ aux_sym_8060 L) : (aux_sym_2332 L y)ᵀ * aux_sym_9261 L ℝ = aux_sym_9261 L ℝ * aux_sym_2332 L y := by
  rw [← mul_one (_ * aux_sym_9261 L ℝ), ← aux_eq_lem_5418 h.1, ← mul_assoc, (aux_lem_19859 h.1).aux_sym_9261 (aux_eq_lem_5418 h.1)]
theorem aux_eq_lem_15369 (aux_sym_7098 : aux_sym_9078.aux_sym_9301) (aux_sym_4813 : aux_sym_9078.aux_sym_7618) (D : AuxStruct54) {c : ℝ} (hc : 0 < c) :
    {β | ∃ P y, D.aux_sym_22 P c y ∧ β = P⁻¹.1 * aux_sym_1872 D.L ℤ * (P.1 ⊗ₖ P.1)}.Finite := by
  have m0 : 0 < min c (c ^ 2) := by positivity
  have aux_sym_6806 : matrixDef_73 (aux_sym_9261 D.L ℤ) = aux_sym_9261 D.L ℝ := by ext; simp [matrixDef_73, aux_sym_9261]
  have aux_sym_2730 : ∀ A : aux_sym_5046 D.n ℤ, matrixDef_73 (A ⊗ₖ A) = matrixDef_73 A ⊗ₖ matrixDef_73 A := fun A => by ext; simp [matrixDef_73]
  obtain ⟨d, K', d0, hK⟩ : ∃ (d : ℤ) (K' : Matrix _ _ ℤ), d ≠ 0 ∧ (aux_sym_9261 D.L ℝ ⊗ₖ aux_sym_9261 D.L ℝ) * matrixDef_73 K' = (d : ℝ) • 1 :=
    ⟨(aux_sym_9261 D.L ℤ ⊗ₖ aux_sym_9261 D.L ℤ).det, adjugate (aux_sym_9261 D.L ℤ ⊗ₖ aux_sym_9261 D.L ℤ), by
      have : (aux_sym_9261 D.L ℤ).det ≠ 0 := fun e => det_ne_zero_lem_7 (R := ℝ) D.mem (by rw [← aux_sym_6806, matrixDef_73, ← Int.cast_det, e, Int.cast_zero])
      rw [det_kronecker]; positivity, by
      rw [← aux_sym_6806, ← aux_sym_2730, ← eq_of_matrix_lem_87, mul_adjugate]
      generalize (aux_sym_9261 D.L ℤ ⊗ₖ aux_sym_9261 D.L ℤ).det = e
      ext a b; simp only [matrixDef_73, map_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp⟩
  obtain ⟨A, hA⟩ : ∃ A, A = fromBlocks 0 (-(K' * (aux_sym_1872 D.L ℤ)ᵀ * aux_sym_9261 D.L ℤ)) (d • aux_sym_1872 D.L ℤ) 0 := ⟨_, rfl⟩
  obtain ⟨C, H⟩ := aux_sym_6198 aux_sym_4813 ((Fin D.n × Fin D.n) ⊕ Fin D.n) m0
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (|(matrixDef_73 A * matrixDef_73 A).trace| + 1))
  refine (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-N : ℤ) N).subset ?_
  rintro _ ⟨P, y, ⟨hy, χ, w⟩, rfl⟩ i j
  have p := aux_sym_122.aux_sym_4841 hy
  have aux_sym_2416 := ((aux_sym_7098 _ _ c _ χ hc w).2 _ χ w).1
  have aux_sym_9490 := ((aux_sym_7098 _ _ _ _ _ m0 ((aux_sym_7098 _ Unit _ _ _ (pow_pos hc 2) aux_sym_2416).1 _ m0 (min_le_right _ _))).2 _ χ
    ((aux_sym_7098 _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have q : D.aux_sym_6532 y = -((aux_sym_2332 D.L y)ᵀ * aux_sym_9261 D.L ℝ) := by rw [aux_sym_4982 p]; rfl
  have aux_sym_4960 : (D.aux_sym_6532 y)ᵀ = D.aux_sym_6532 y := (aux_sym_122.aux_lem_24295 hy).1
  have a1 : ((d : ℝ) • aux_sym_1872 D.L ℝ)ᵀ * D.aux_sym_6532 y = (D.aux_sym_6532 y ⊗ₖ D.aux_sym_6532 y) * -(matrixDef_73 K' * (aux_sym_1872 D.L ℝ)ᵀ * aux_sym_9261 D.L ℝ) := by
    rw [q, show ∀ X : aux_sym_5046 D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (matrixDef_73 K'),
      hK, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (aux_sym_1872 D.L ℝ), ← aux_iff_lem_423.1 (aux_lem_19859 p.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have := (H (fromBlocks (D.aux_sym_6532 y ⊗ₖ D.aux_sym_6532 y) 0 0 (D.aux_sym_6532 y)) A (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1)
    (fromBlocks (P⁻¹.1 ⊗ₖ P⁻¹.1) 0 0 P⁻¹.1) _ _ (by
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, Units.mul_inv,
        one_kronecker_one, fromBlocks_one]) (by
      rw [show matrixDef_73 (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1) = fromBlocks (matrixDef_73 P.1 ⊗ₖ matrixDef_73 P.1) 0 0 (matrixDef_73 P.1) by
        ext (a | a) (b | b) <;> simp [matrixDef_73]]
      simpa only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, mul_kronecker_mul, kroneckerMap_transpose, matrixDef_73] using aux_sym_9490) (by
      have := (aux_sym_122.aux_lem_24295 hy).det_pos
      rw [det_fromBlocks_zero₂₁, det_kronecker]; positivity) (by
      have a2 := congrArg transpose a1
      rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, aux_sym_4960, transpose_transpose] at a2
      rw [show matrixDef_73 A = fromBlocks 0 (-(matrixDef_73 K' * (aux_sym_1872 D.L ℝ)ᵀ * aux_sym_9261 D.L ℝ)) ((d : ℝ) • aux_sym_1872 D.L ℝ) 0 by
        rw [hA, ← aux_sym_6806]; ext (a | a) (b | b) <;> simp [matrixDef_73, aux_sym_1872, mul_apply, -zsmul_eq_mul]]
      simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, a1, a2]) (by positivity) ((le_abs_self _).trans (lt_add_one _).le) (.inr i) (.inl j)).trans hN
  simp only [hA, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_apply₂₁,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le, abs_mul] at this
  exact abs_le.1 ((le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d0)).trans this)

end aux_sym_6671.R
