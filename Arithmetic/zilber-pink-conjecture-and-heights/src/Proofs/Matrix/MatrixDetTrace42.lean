import Proofs.Padic.PadicMatrixDet6
import Proofs.Matrix.MatrixSubmoduleLinearMap31

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4230.C
open Matrix aux_sym_6671.L aux_sym_6671.R aux_sym_6671.E.AuxNs4262
open aux_sym_9078 (matrixDef_73 aux_sym_7418)
open scoped Kronecker
variable {n : ℕ} {L L' : MatrixSumStruct n}

section
variable {R : Type} [CommRing R] {g g' : aux_sym_5046 n R}
variable (L L') in
def AuxNs138 (g : aux_sym_5046 n R) : Prop := ∀ x, g * ad L R x = ad L' R (g *ᵥ x) * g
theorem aux_eq_lem_12782 (g : aux_sym_5046 n R) (i k j) : (ad L R (g *ᵥ Pi.single i 1) * g) k j = (aux_sym_1872 L R * (g ⊗ₖ g)) k (i, j) := by
  simp [ad, aux_sym_1872, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right, Finset.sum_mul, mul_assoc, mul_left_comm]
theorem aux_iff_lem_354 : AuxNs138 L L' g ↔ g * aux_sym_1872 L R = aux_sym_1872 L' R * (g ⊗ₖ g) := by
  have e1 : ∀ i k j, (g * ad L R (Pi.single i 1)) k j = (g * aux_sym_1872 L R) k (i, j) := fun i k j => by
    simp [ad, aux_sym_1872, mul_apply, Pi.single_apply]
  refine ⟨fun h => by ext k ⟨i, j⟩; rw [← e1, h, aux_eq_lem_12782], fun h x => ?_⟩
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, sum_eq_of_finset_lem_161, aux_sym_8511, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (by ext k j; rw [e1, h, aux_eq_lem_12782])
theorem AuxNs138.aux_eq_lem_13733 (h : AuxNs138 L L' g) (e : g * g' = 1) (x : aux_sym_3583 n R) : ad L' R (g *ᵥ x) = g * ad L R x * g' := by
  rw [h, mul_assoc, e, mul_one]
theorem AuxNs138.aux_sym_9261 (h : AuxNs138 L L' g) (e : g * g' = 1) : gᵀ * aux_sym_9261 L' R * g = aux_sym_9261 L R := aux_lem_10768 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, trace_eq_lem_82, trace_eq_lem_82, h.aux_eq_lem_13733 e v, ← mul_assoc,
    ← mul_assoc, ← h, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem det_mem_of_subring_lem {S : Subring R} (h : AuxStruct101 S g) : g.det ∈ S := by
  rw [det_apply']
  exact S.sum_mem fun σ _ => S.mul_mem (intCast_mem S _) (S.prod_mem fun i _ => h _ _)
end
theorem AuxNs138.aux_sym_8060 {g g' : aux_sym_5046 n ℝ} (a : AuxNs138 L L' g) (e : g * g' = 1) {y : aux_sym_3583 n ℝ} (h : y ∈ aux_sym_8060 L) : g *ᵥ y ∈ aux_sym_8060 L' := by
  have e' := mul_eq_one_comm.1 e
  refine ⟨?_, ?_⟩
  · rw [a.aux_eq_lem_13733 e]
    linear_combination (norm := noncomm_ring) g * h.1 * g' + g * ad L ℝ y * e' * ad L ℝ y * g' * g * ad L ℝ y * g' +
      g * ad L ℝ y * ad L ℝ y * e' * ad L ℝ y * g'
  · have := h.2.conjTranspose_mul_mul_same (B := g') (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e'))
    change (g'ᵀ * -(aux_sym_6671.aux_sym_9261 L ℝ * aux_sym_2332 L y) * g').PosDef at this
    change (-(aux_sym_6671.aux_sym_9261 L' ℝ * aux_sym_2332 L' (g *ᵥ y))).PosDef
    have t : aux_sym_2332 L' (g *ᵥ y) = g * aux_sym_2332 L y * g' := by
      simp only [aux_sym_2332, a.aux_eq_lem_13733 e, two_smul]
      linear_combination (norm := noncomm_ring) 2 * (g * ad L ℝ y * e' * ad L ℝ y * g') - e
    convert this using 1
    rw [t, ← a.aux_sym_9261 e]
    simp only [mul_neg, neg_mul, ← mul_assoc]
    rw [← transpose_mul, e, transpose_one, one_mul]
theorem AuxNs138.aux_sym_152 {α α' : aux_sym_5046 n ℚ} (a : AuxNs138 L L' α) (e : α * α' = 1) : AuxNs138 L L' (aux_sym_4062 α) ∧ aux_sym_4062 α * aux_sym_4062 α' = 1 :=
  ⟨aux_iff_lem_354.2 (by ext k p; simpa [mul_apply, aux_sym_1872, aux_sym_4062] using congrArg (Rat.cast : ℚ → ℝ) (congrFun₂ (aux_iff_lem_354.1 a) k p)),
    (map_mul (aux_decl_38 ℝ) α α').symm.trans (by rw [e, map_one])⟩
theorem AuxNs138.aux_sym_369 {α α' : aux_sym_5046 n ℚ} (a : AuxNs138 L L' α) (e : α * α' = 1) {J J'} (h : J ∈ aux_sym_6671.aux_sym_8060 L) (h' : J' ∈ aux_sym_6671.aux_sym_8060 L') (p : aux_sym_4062 α *ᵥ J ∈ aux_sym_94 L' J') :
    AuxStruct54.AuxNs199 ⟨n, L, J, h⟩ ⟨n, L', J', h'⟩ α := by
  refine ⟨(rank_of_isUnit α (IsUnit.of_mul_eq_one _ e)).trans (Fintype.card_fin n), rfl, a, fun x hx => ?_⟩
  change aux_sym_4062 α *ᵥ x ∈ aux_sym_94 L' J'
  rw [aux_sym_94, connectedComponentIn_eq p]
  have s : (aux_sym_4062 α).mulVec '' aux_sym_6671.aux_sym_8060 L ⊆ aux_sym_6671.aux_sym_8060 L' := by rintro _ ⟨v, m, rfl⟩; exact (a.aux_sym_152 e).1.aux_sym_8060 (a.aux_sym_152 e).2 m
  exact connectedComponentIn_mono _ s (ContinuousOn.image_connectedComponentIn_subset (f := (aux_sym_4062 α).mulVec)
    (aux_sym_4062 α).mulVecLin.continuous_of_finiteDimensional.continuousOn h ⟨x, hx, rfl⟩)

theorem aux_decl_596 {e e' : aux_sym_5046 n ℚ} (i : e * e' = 1) {β : Matrix (Fin n) (Fin n × Fin n) ℤ}
    (h : ∀ k p, (β k p : ℚ) = (e' * aux_sym_1872 L ℚ * (e ⊗ₖ e)) k p) : ∃ L', aux_sym_1872 L' ℤ = β ∧ AuxNs138 L L' e' := by
  obtain ⟨c, hc⟩ : ∃ c : Fin n → aux_sym_5046 n ℤ, ∀ i k j, c i k j = β k (i, j) := ⟨fun i => of fun k j => β k (i, j), fun _ _ _ => rfl⟩
  have c2 : ∀ i, (c i).map (Int.cast : ℤ → ℚ) = e' * (ad L ℚ (e *ᵥ Pi.single i 1) * e) := fun i => Matrix.ext fun k j => by
    rw [map_apply, hc, h, Matrix.mul_assoc, mul_apply, mul_apply]
    simp only [aux_eq_lem_12782]
  have aux_sym_10448 : ∀ x : aux_sym_3583 n ℚ, ∑ i, x i • (c i).map (Int.cast : ℤ → ℚ) = e' * (ad L ℚ (e *ᵥ x) * e) := fun x => by
    rw [congrArg e.mulVec (pi_eq_sum_univ' x)]
    simp only [aux_eq_lem_15803, map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, c2]
  have hw : ∀ i j, (fun a => (c i a j : ℚ)) = e' *ᵥ ad L ℚ (e *ᵥ Pi.single i 1) *ᵥ e *ᵥ Pi.single j 1 := fun i j => by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← c2, mulVec_single_one]; rfl
  have k : ∀ X, e * (e' * X) = X := fun X => by rw [← mul_assoc, i, one_mul]
  refine ⟨⟨c, fun i j a => ?_, fun i j => Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_⟩, Matrix.ext fun k p => hc _ _ _, fun x => ?_⟩
  · have := hw i j
    rw [aux_eq_lem_10312, mulVec_neg, ← hw] at this
    exact_mod_cast show (c i a j : ℚ) = -(c j a i : ℚ) from congrFun this a
  · have s : (∑ a, c i a j • c a).map (Int.cast : ℤ → ℚ) = ∑ a, (c i a j : ℚ) • (c a).map (Int.cast : ℤ → ℚ) :=
      Matrix.ext fun p q => by simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
    have t : (c i * c j - c j * c i).map (Int.cast : ℤ → ℚ) = (c i).map (Int.cast : ℤ → ℚ) * (c j).map (Int.cast : ℤ → ℚ) -
        (c j).map (Int.cast : ℤ → ℚ) * (c i).map (Int.cast : ℤ → ℚ) := Matrix.ext fun p q => by simp [mul_apply]
    refine t.trans (Eq.trans ?_ (s.trans (aux_sym_10448 _)).symm)
    rw [hw, mulVec_mulVec _ e, ‹e * e' = 1›, one_mulVec, aux_eq_lem_5927, c2, c2]
    simp only [mul_sub, sub_mul, mul_assoc, k]
  · refine Eq.trans ?_ (congrArg (· * e') (aux_sym_10448 _)).symm
    rw [mulVec_mulVec, i, one_mulVec, mul_assoc, mul_assoc, i, mul_one]

theorem trace_of_matrix_det_lem (h : (aux_sym_9261 L ℝ).det ≠ 0) {K : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} {d : ℝ} (hK : (aux_sym_9261 L ℝ ⊗ₖ aux_sym_9261 L ℝ) * K = d • 1) :
    (fromBlocks 0 (-(K * (aux_sym_1872 L ℝ)ᵀ * aux_sym_9261 L ℝ)) (d • aux_sym_1872 L ℝ) 0 * fromBlocks 0 (-(K * (aux_sym_1872 L ℝ)ᵀ * aux_sym_9261 L ℝ)) (d • aux_sym_1872 L ℝ) 0).trace =
      2 * d ^ 2 * n := by
  obtain ⟨M, m⟩ : ∃ M, M * aux_sym_9261 L ℝ = 1 := ⟨_, nonsing_inv_mul _ h.isUnit⟩
  obtain rfl : K = d • (M ⊗ₖ M) := by
    rw [← Matrix.one_mul K, ← one_kronecker_one, ← m, mul_kronecker_mul, Matrix.mul_assoc, hK, Matrix.mul_smul, Matrix.mul_one]
  have g : ∀ i j i' j', ((aux_sym_1872 L ℝ)ᵀ * aux_sym_9261 L ℝ * aux_sym_1872 L ℝ) (i, j) (i', j') =
      -(aux_sym_9261 L ℝ * (ad L ℝ (Pi.single i 1) * ad L ℝ (Pi.single i' 1))) j j' := fun i j i' j' => by
    rw [← mul_assoc, ← Matrix.neg_apply, ← neg_mul, ← eq_neg_of_add_eq_zero_left (aux_eq_zero_lem_1453 _)]
    simp [ad, aux_sym_1872, mul_apply, Pi.single_apply]
  have g2 : ∀ i i', ∑ j', ∑ j, M j' j * ((aux_sym_1872 L ℝ)ᵀ * aux_sym_9261 L ℝ * aux_sym_1872 L ℝ) (i, j) (i', j') = -aux_sym_9261 L ℝ i i' := fun i i' => by
    have := trace_eq_lem_82 (L := L) (R := ℝ) (Pi.single i 1) (Pi.single i' 1)
    rw [single_dotProduct, one_mul, mulVec_single_one, ← Matrix.one_mul (_ * _), ← m, Matrix.mul_assoc] at this
    simp only [g, mul_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg this.symm
  have t : ((M ⊗ₖ M) * ((aux_sym_1872 L ℝ)ᵀ * aux_sym_9261 L ℝ * aux_sym_1872 L ℝ)).trace = -n := by
    generalize (aux_sym_1872 L ℝ)ᵀ * aux_sym_9261 L ℝ * aux_sym_1872 L ℝ = G at g2
    have := congrArg trace m
    rw [trace_one, Fintype.card_fin] at this
    rw [← this]
    simp only [trace, diag, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, mul_assoc, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
    simp only [← Finset.mul_sum, g2, mul_neg]
  have tb : ∀ (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (B : aux_sym_5046 n ℝ), (fromBlocks A 0 0 B).trace = A.trace + B.trace := fun A B => by
    simp [trace]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, tb]
  rw [trace_mul_comm (d • aux_sym_1872 L ℝ)]
  simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, trace_neg, trace_smul, Matrix.mul_assoc, smul_eq_mul] at t ⊢
  rw [t]; ring

theorem det_le_lem_9 (aux_sym_7098 : aux_sym_9078.aux_sym_9301) (aux_sym_4813 : aux_sym_9078.aux_sym_7618) (n : ℕ) (Δ : ℤ) {c : ℝ} (hc : 0 < c) : ∃ N : ℕ, ∀ D : AuxStruct54, D.n = n → (aux_sym_9261 D.L ℤ).det = Δ →
    ∀ P y, D.aux_sym_22 P c y → ∀ i j, |(P⁻¹.1 * aux_sym_1872 D.L ℤ * (P.1 ⊗ₖ P.1)) i j| ≤ N := by
  have m0 : 0 < min c (c ^ 2) := by positivity
  obtain ⟨C, H⟩ := aux_sym_6198 aux_sym_4813 ((Fin n × Fin n) ⊕ Fin n) m0
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (|2 * ((Δ ^ n * Δ ^ n : ℤ) : ℝ) ^ 2 * n| + 1))
  refine ⟨N, ?_⟩
  rintro D rfl rfl P y ⟨hy, χ, w⟩ i j
  have aux_sym_6806 : matrixDef_73 (aux_sym_9261 D.L ℤ) = aux_sym_9261 D.L ℝ := by ext; simp [matrixDef_73, aux_sym_9261]
  have aux_sym_2730 : ∀ A : aux_sym_5046 D.n ℤ, matrixDef_73 (A ⊗ₖ A) = matrixDef_73 A ⊗ₖ matrixDef_73 A := fun A => by ext; simp [matrixDef_73]
  obtain ⟨d, K', d1, d0, hK⟩ : ∃ (d : ℤ) (K' : Matrix _ _ ℤ), d = (aux_sym_9261 D.L ℤ).det ^ D.n * (aux_sym_9261 D.L ℤ).det ^ D.n ∧ d ≠ 0 ∧
      (aux_sym_9261 D.L ℝ ⊗ₖ aux_sym_9261 D.L ℝ) * matrixDef_73 K' = (d : ℝ) • 1 :=
    ⟨(aux_sym_9261 D.L ℤ ⊗ₖ aux_sym_9261 D.L ℤ).det, adjugate (aux_sym_9261 D.L ℤ ⊗ₖ aux_sym_9261 D.L ℤ), by rw [det_kronecker, Fintype.card_fin], by
      have : (aux_sym_9261 D.L ℤ).det ≠ 0 := fun e => det_ne_zero_lem_7 (R := ℝ) D.mem (by rw [← aux_sym_6806, matrixDef_73, ← Int.cast_det, e, Int.cast_zero])
      rw [det_kronecker]; positivity, by
      rw [← aux_sym_6806, ← aux_sym_2730, ← eq_of_matrix_lem_87, mul_adjugate]
      generalize (aux_sym_9261 D.L ℤ ⊗ₖ aux_sym_9261 D.L ℤ).det = e
      ext a b; simp only [matrixDef_73, map_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp⟩
  obtain ⟨A, hA⟩ : ∃ A, A = fromBlocks 0 (-(K' * (aux_sym_1872 D.L ℤ)ᵀ * aux_sym_9261 D.L ℤ)) (d • aux_sym_1872 D.L ℤ) 0 := ⟨_, rfl⟩
  have eA : matrixDef_73 A = fromBlocks 0 (-(matrixDef_73 K' * (aux_sym_1872 D.L ℝ)ᵀ * aux_sym_9261 D.L ℝ)) ((d : ℝ) • aux_sym_1872 D.L ℝ) 0 := by
    rw [hA, ← aux_sym_6806]; ext (a | a) (b | b) <;> simp [matrixDef_73, aux_sym_1872, mul_apply, -zsmul_eq_mul]
  rw [← d1, ← trace_of_matrix_det_lem (det_ne_zero_lem_7 D.mem) hK, ← eA] at hN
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
      rw [eA]
      simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, a1, a2]) (by positivity) ((le_abs_self _).trans (lt_add_one _).le) (.inr i) (.inl j)).trans hN
  simp only [hA, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_apply₂₁,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le, abs_mul] at this
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d0)).trans this


theorem aux_decl_542 (aux_sym_3555 : aux_sym_9078.auxDef_12687) (aux_sym_1247 : aux_sym_9078.AuxNs459) (aux_sym_7098 : aux_sym_9078.aux_sym_9301) (aux_sym_4813 : aux_sym_9078.aux_sym_7618) (n : ℕ) (Δ : ℤ) : ∃ 𝒟 : Set (MatrixSumStruct n × aux_sym_3583 n ℝ), 𝒟.Finite ∧
    ∀ (L : MatrixSumStruct n) J (h : J ∈ aux_sym_8060 L), (aux_sym_9261 L ℤ).det = Δ →
      ∃ p ∈ 𝒟, ∃ (h' : p.2 ∈ aux_sym_8060 p.1) (κ : aux_sym_5527 n), AuxStruct54.AuxNs199 ⟨n, L, J, h⟩ ⟨n, p.1, p.2, h'⟩ (aux_sym_5088 κ) := by
  obtain ⟨c, hc, H⟩ := aux_lem_14144 aux_sym_3555 aux_sym_1247 n
  obtain ⟨N, hN⟩ := det_le_lem_9 aux_sym_7098 aux_sym_4813 n Δ hc
  choose! y hy using fun (L : MatrixSumStruct n) (h : (aux_sym_8060 L).Nonempty) => h
  have f : {L : MatrixSumStruct n | (aux_sym_8060 L).Nonempty ∧ ∀ i j, |aux_sym_1872 L ℤ i j| ≤ N}.Finite := Set.Finite.of_finite_image (f := fun L => aux_sym_1872 L ℤ)
    ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-N : ℤ) N).subset
      (Set.image_subset_iff.2 fun L u i j => abs_le.1 (u.2 i j))) (by
      rintro ⟨c, _, _⟩ - ⟨c', _, _⟩ - e
      obtain rfl : c = c' := funext fun i => Matrix.ext fun k j => congrFun₂ e k (i, j)
      rfl)
  refine ⟨_, f.biUnion fun L u => (aux_sym_818 (hy L u.1)).image (Prod.mk L), fun L J h d => ?_⟩
  have m : J ∈ AuxStruct54.X ⟨n, L, J, h⟩ := mem_connectedComponentIn h
  obtain ⟨P, χ, w⟩ := H _ (aux_sym_122.aux_lem_24295 m)
  obtain ⟨L', e, a⟩ := aux_decl_596 (L := L) (aux_eq_lem_10532 (R := ℚ) P).1 (β := P⁻¹.1 * aux_sym_1872 L ℤ * (P.1 ⊗ₖ P.1)) fun k p => by
    simp only [mul_apply, aux_sym_1872, of_apply, map_apply, kroneckerMap_apply, Int.cast_sum, Int.cast_mul, Int.cast_id]
  have i := (aux_eq_lem_10532 (R := ℚ) P).2
  have p := (a.aux_sym_152 i).1.aux_sym_8060 (a.aux_sym_152 i).2 h
  obtain ⟨Y, -, z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_sym_1814 (hy L' ⟨_, p⟩) p
  exact ⟨(L', z), Set.mem_biUnion (x := L') ⟨⟨_, p⟩, e ▸ hN ⟨n, L, J, h⟩ rfl d P J ⟨m, χ, w⟩⟩ ⟨z, ⟨aux_sym_7014, aux_sym_619⟩, rfl⟩, aux_sym_7014, P⁻¹,
    a.aux_sym_369 i h aux_sym_7014 (aux_sym_2634 ▸ exp_mem_lem_9 Y (mem_connectedComponentIn aux_sym_7014))⟩

theorem norm_le_lem_206 (ℓ : ℕ) [Fact ℓ.Prime] {J₀} (h₀ : J₀ ∈ aux_sym_8060 L) (g : aux_sym_5046 n ℚ_[ℓ]) (u : IsUnit g) (a : aux_sym_10576 L g) : ∃ (L' : MatrixSumStruct n) (J : aux_sym_3583 n ℝ)
    (h : J ∈ aux_sym_8060 L') (e : ℕ) (A A' : aux_sym_5046 n ℤ) (α : aux_sym_5046 n ℚ), AuxStruct54.AuxNs199 ⟨n, L, J₀, h₀⟩ ⟨n, L', J, h⟩ α ∧ (aux_sym_9261 L' ℤ).det = (aux_sym_9261 L ℤ).det ∧
      A.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α ∧ A'.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α⁻¹ ∧
      (∀ i k, ‖(α.map Rat.cast * g⁻¹ : aux_sym_5046 n ℚ_[ℓ]) i k‖ ≤ 1) ∧ ∀ i k, ‖(g * α⁻¹.map Rat.cast : aux_sym_5046 n ℚ_[ℓ]) i k‖ ≤ 1 := by
  have i := mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 u)
  obtain ⟨e, e', j, s, s', b, b'⟩ := aux_sym_5846 i
  replace b := padic_norm_iff_lem_2.1 b
  replace b' := padic_norm_iff_lem_2.1 b'
  have j' := mul_eq_one_comm.1 j
  choose β hβ using fun k p => eq_of_norm_lem_14 (aux_mem_lem_2282 (L := L) (T := 0) s s' (.inl (k, p))) (by
    have := aux_mem_lem_2282 (L := L) (T := 0) b b' (.inl (k, p))
    rwa [aux_eq_lem_8490 a (mul_eq_one_comm.1 i) (by ext; simp [mulVec, dotProduct]), ← eq_of_ring_hom_lem_105] at this)
  obtain ⟨L', -, a'⟩ := aux_decl_596 (L := L) j (β := of β) fun k p => (hβ k p).symm
  have p := (a'.aux_sym_152 j').1.aux_sym_8060 (a'.aux_sym_152 j').2 h₀
  have dg : ‖g.det‖ = 1 := by
    have := congrArg det (a.aux_sym_9261 i)
    rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (det_ne_zero_lem_7 h₀)] at this
    rcases mul_self_eq_one_iff.1 this with v | v <;> simp [v]
  have dq : ∀ X : aux_sym_5046 n ℚ, (aux_decl_38 ℚ_[ℓ] X).det = (X.det : ℚ) := fun X => ((Rat.castHom ℚ_[ℓ]).map_det X).symm
  obtain ⟨z, hz⟩ := eq_of_norm_lem_14 (det_mem_of_subring_lem s) (by
    have : ‖_‖ ≤ 1 := det_mem_of_subring_lem b
    rwa [det_mul, norm_mul, dg, one_mul, dq] at this)
  obtain ⟨z', hz'⟩ := eq_of_norm_lem_14 (det_mem_of_subring_lem s') (by
    have : ‖_‖ ≤ 1 := det_mem_of_subring_lem b'
    rwa [det_mul, norm_mul, det_nonsing_inv, Ring.inverse_eq_inv, norm_inv, dg, inv_one, mul_one, dq] at this)
  have ex : ∀ X : aux_sym_5046 n ℚ, AuxStruct101 (aux_sym_5249 ℓ) X → ∀ᶠ m : ℕ in Filter.atTop, ∃ A : aux_sym_5046 n ℤ, A.map (Int.cast : ℤ → ℚ) = (ℓ ^ m : ℚ) • X := fun X h => by
    choose k w hw using h
    filter_upwards [Filter.eventually_all.2 fun p => Filter.eventually_all.2 fun q => Filter.eventually_ge_atTop (k p q)] with m hm
    refine ⟨of fun p q => ℓ ^ (m - k p q) * w p q, Matrix.ext fun p q => ?_⟩
    rw [map_apply, of_apply, Int.cast_mul, ← hw, Int.cast_pow, Int.cast_natCast, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hm p q)]
    rfl
  obtain ⟨m, ⟨A, hA⟩, A', hA'⟩ := ((ex e' s').and (ex e s)).exists
  refine ⟨L', _, p, m, A, A', e', a'.aux_sym_369 j' h₀ p (mem_connectedComponentIn p), ?_, hA, ?_⟩
  · have k : ∀ L : MatrixSumStruct n, (aux_sym_9261 L ℚ).det = (aux_sym_9261 L ℤ).det := fun L => by rw [Int.cast_det]; rfl
    have t := congrArg det (a'.aux_sym_9261 j')
    have t' := congrArg det j
    rw [det_mul, hz, hz', det_one] at t'
    rw [det_mul, det_mul, det_transpose, hz', k, k] at t
    norm_cast at t t'
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' t' with v | v <;> simpa [v.2]       using t
  · rw [inv_eq_left_inv j]
    exact ⟨hA', b', b⟩
end aux_sym_6671.aux_sym_4230.C
