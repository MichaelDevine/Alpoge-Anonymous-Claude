import Proofs.Matrix.MatrixSubmoduleRingHom4
import Proofs.Measure.MeasureMatrixSubmodule2
set_option autoImplicit false

namespace aux_sym_9716.P.MatrixRingHomNs2
open Matrix aux_sym_9078 aux_sym_9078.AuxNs6879 Sum
section
variable {ι κ μ ι' κ' μ' ι'' h_step_54886 μ'' R R' : Type} [CommRing R] [CommRing R'] (e : ι ⊕ κ ≃ μ) (e' : ι' ⊕ κ' ≃ μ') (e'' : ι'' ⊕ h_step_54886 ≃ μ'')
  (A A' : Matrix ι ι' R) (B B' : Matrix κ κ' R)
def aux_sym_3452 : Matrix μ μ' R := (fromBlocks A 0 0 B).submatrix e.symm e'.symm
theorem aux_eq_lem_12761 {f : R → R'} (h : f 0 = 0) : (aux_sym_3452 e e' A B).map f = aux_sym_3452 e e' (A.map f) (B.map f) := by
  rw [aux_sym_3452, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ h, Matrix.map_zero _ h, aux_sym_3452]
theorem aux_eq_lem_10782 : (aux_sym_3452 e e' A B)ᵀ = aux_sym_3452 e' e Aᵀ Bᵀ := by rw [aux_sym_3452, transpose_submatrix, fromBlocks_transpose]; rfl
theorem aux_eq_lem_8524 : aux_sym_3452 e e' A B + aux_sym_3452 e e' A' B' = aux_sym_3452 e e' (A + A') (B + B') :=
  congrArg (submatrix · e.symm e'.symm) ((fromBlocks_add A 0 0 B A' 0 0 B').trans (by rw [add_zero, add_zero]))
theorem aux_lem_14133 (c : R) : c • aux_sym_3452 e e' A B = aux_sym_3452 e e' (c • A) (c • B) :=
  congrArg (submatrix · e.symm e'.symm) ((fromBlocks_smul c A 0 0 B).trans (by rw [smul_zero, smul_zero]))
theorem aux_eq_lem_3898 : -aux_sym_3452 e e' A B = aux_sym_3452 e e' (-A) (-B) := by simpa using aux_lem_14133 e e' A B (-1)
theorem aux_lem_11511 : aux_sym_3452 e e' (0 : Matrix ι ι' R) 0 = 0 := by simp [aux_sym_3452]
theorem aux_lem_13714 {N : R} (a : ∀ i j, N ∣ (A - A') i j) (b : ∀ i j, N ∣ (B - B') i j) (i : μ) (j : μ') : N ∣ (aux_sym_3452 e e' A B - aux_sym_3452 e e' A' B') i j := by
  rw [Matrix.sub_apply, aux_sym_3452, aux_sym_3452, submatrix_apply, submatrix_apply]
  rcases e.symm i with i | i <;> rcases e'.symm j with j | j
  exacts [a i j, by simp, by simp, b i j]
variable [Fintype ι'] [Fintype κ'] [Fintype μ']
theorem aux_eq_lem_13952 (C : Matrix ι' ι'' R) (D : Matrix κ' h_step_54886 R) : aux_sym_3452 e e' A B * aux_sym_3452 e' e'' C D = aux_sym_3452 e e'' (A * C) (B * D) := by
  simp [aux_sym_3452, fromBlocks_multiply]
theorem aux_decl_262 (x y : μ' → R) : x ⬝ᵥ y = x ∘ e' ∘ inl ⬝ᵥ y ∘ e' ∘ inl + x ∘ e' ∘ inr ⬝ᵥ y ∘ e' ∘ inr := (e'.sum_comp _).symm.trans (Fintype.sum_sum_type _)
theorem aux_sym_317 (y : μ' → R) : (aux_sym_3452 e e' A B *ᵥ y) ∘ e ∘ inl = A *ᵥ y ∘ e' ∘ inl ∧ (aux_sym_3452 e e' A B *ᵥ y) ∘ e ∘ inr = B *ᵥ y ∘ e' ∘ inr := by
  constructor <;> funext i <;> simp [aux_sym_3452, submatrix_mulVec_equiv, fromBlocks_mulVec, Function.comp_def]
variable [DecidableEq ι'] [DecidableEq κ'] [DecidableEq μ']
theorem aux_eq_lem_6714 : aux_sym_3452 e' e' (1 : Matrix ι' ι' R) 1 = 1 := by simp [aux_sym_3452]
end
variable {g g' G : ℕ} (ε : Fin g ⊕ Fin g' ≃ Fin G) {τ : aux_sym_3628 g} {τ' : aux_sym_3628 g'}
def aux_sym_2758 : aux_sym_6975 g ⊕ aux_sym_6975 g' ≃ aux_sym_6975 G := (Equiv.sumSumSumComm _ _ _ _).trans (ε.sumCongr ε)
theorem eq_of_matrix_lem_636 {R : Type} [CommRing R] (a b c d : Matrix (Fin g) (Fin g) R) (a' b' c' d' : Matrix (Fin g') (Fin g') R) :
    aux_sym_3452 (aux_sym_2758 ε) (aux_sym_2758 ε) (fromBlocks a b c d) (fromBlocks a' b' c' d') = fromBlocks (aux_sym_3452 ε ε a a') (aux_sym_3452 ε ε b b') (aux_sym_3452 ε ε c c') (aux_sym_3452 ε ε d d') := by
  ext (i | i) (j | j) <;> obtain ⟨i | i, rfl⟩ := ε.surjective i <;> obtain ⟨j | j, rfl⟩ := ε.surjective j <;> simp [aux_sym_3452, aux_sym_2758]
theorem aux_eq_lem_13816 (R : Type) [CommRing R] : J (Fin G) R = aux_sym_3452 (aux_sym_2758 ε) (aux_sym_2758 ε) (J (Fin g) R) (J (Fin g') R) := by
  rw [J, J, J, eq_of_matrix_lem_636, ← aux_eq_lem_3898, aux_eq_lem_6714, aux_lem_11511]
variable (h : τ ∈ aux_sym_5808 g) (h' : τ' ∈ aux_sym_5808 g')
include h h'
theorem aux_sym_178 : aux_sym_3452 ε ε τ τ' ∈ aux_sym_5808 G := by
  refine ⟨(aux_eq_lem_10782 _ _ _ _).trans (by rw [h.1, h'.1]), ?_⟩
  rw [aux_eq_lem_12761 _ _ _ _ Complex.zero_im]
  refine .of_dotProduct_mulVec_pos ((aux_eq_lem_10782 _ _ _ _).trans (congrArg₂ _ h.2.1 h'.2.1)) fun x n => ?_
  rw [aux_decl_262 ε, (aux_sym_317 _ _ _ _ _).1, (aux_sym_317 _ _ _ _ _).2]
  by_cases z : x ∘ ε ∘ inl = 0
  · exact add_pos_of_nonneg_of_pos (h.2.posSemidef.dotProduct_mulVec_nonneg _) (h'.2.dotProduct_mulVec_pos fun z' =>
      n (funext (ε.surjective.forall.2 (Sum.rec (congrFun z) (congrFun z')))))
  · exact add_pos_of_pos_of_nonneg (h.2.dotProduct_mulVec_pos z) (h'.2.posSemidef.dotProduct_mulVec_nonneg _)
theorem aux_sym_7631 : aux_sym_822 (aux_sym_3452 ε ε τ τ') = aux_sym_3452 (aux_sym_2758 ε) (aux_sym_2758 ε) (aux_sym_822 τ) (aux_sym_822 τ') := by
  have : (aux_sym_3452 ε ε (τ.map Complex.im) (τ'.map Complex.im))⁻¹ = aux_sym_3452 ε ε _ _ := inv_eq_right_inv (by
    rw [aux_eq_lem_13952, mul_nonsing_inv _ h.2.det_pos.ne'.isUnit, mul_nonsing_inv _ h'.2.det_pos.ne'.isUnit, aux_eq_lem_6714])
  simp only [aux_sym_822, eq_of_matrix_lem_636, aux_eq_lem_12761 _ _ _ _ Complex.zero_im, aux_eq_lem_12761 _ _ _ _ Complex.zero_re, this, aux_eq_lem_13952, aux_eq_lem_8524, aux_eq_lem_3898]
theorem aux_sym_8693 (y : aux_sym_6975 G → ℚ) : aux_sym_5344 (aux_sym_3452 ε ε τ τ') y = aux_sym_5344 τ (y ∘ aux_sym_2758 ε ∘ inl) * aux_sym_5344 τ' (y ∘ aux_sym_2758 ε ∘ inr) := by
  rw [aux_eq_lem_7111, aux_eq_lem_7111, aux_eq_lem_7111, auxDef_12410, auxDef_12410, auxDef_12410, tsum_mul_tsum_of_summable_norm (norm_of_complex_lem_19 h _) (norm_of_complex_lem_19 h' _),
    ← ((ε.arrowCongr (.refl ℤ)).symm.trans (.sumArrowEquivProdArrow _ _ _)).tsum_eq]
  refine tsum_congr fun n => Eq.trans (congrArg ex ?_) (aux_lem_32162 _ _)
  rw [aux_decl_262 ε, aux_decl_262 ε (_ - _), aux_decl_262 ε (_ ∘ inr), (aux_sym_317 _ _ _ _ _).1, (aux_sym_317 _ _ _ _ _).2, add_div, add_div, add_add_add_comm (_ / 2), add_add_add_comm]
  rfl
omit h h'
theorem aux_sym_6215 {σ : ℂ ≃+* ℂ} {u : ℕ → AuxNs196 g ℤ} {u' : ℕ → AuxNs196 g' ℤ} (m : AuxNs1714 σ τ τ u) (m' : AuxNs1714 σ τ' τ' u') :
    AuxNs1714 σ (aux_sym_3452 ε ε τ τ') (aux_sym_3452 ε ε τ τ') fun N => aux_sym_3452 (aux_sym_2758 ε) (aux_sym_2758 ε) (u N) (u' N) := by
  obtain ⟨⟨c, c0, v⟩, c', h_step_5013, v'⟩ := And.intro m.val m'.val
  refine ⟨aux_sym_178 ε m.src m'.src, aux_sym_178 ε m.src m'.src, fun N N' a b => aux_lem_13714 _ _ _ _ _ _ (m.aux_sym_6375 N N' a b) (m'.aux_sym_6375 N N' a b), fun N a => (m.mul N a).imp fun k p => ⟨p.1, ?_⟩,
    c * c', mul_ne_zero c0 h_step_5013, fun N N' a b y => ?_⟩
  · obtain ⟨k', q, r⟩ := m'.mul N a
    rw [aux_eq_lem_13816 ε, aux_eq_lem_10782, aux_eq_lem_13952, aux_eq_lem_13952, aux_lem_14133]
    refine aux_lem_13714 _ _ _ _ _ _ p.2 fun i j => ?_
    simpa only [sub_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_add_sub_cancel] using dvd_add (r i j) (((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (zmod_eq_lem_229 a (p.1.symm.trans q))).mul_right (J (Fin g') ℤ i j))
  · rw [aux_sym_8693 ε m.src m'.src, aux_sym_8693 ε m.src m'.src, map_mul, mul_mul_mul_comm]
    exact congrArg₂ _ ((v N N' a b (y ∘ aux_sym_2758 ε ∘ inl)).trans (by rw [← (aux_sym_317 (aux_sym_2758 ε) _ _ (u' N') y).1]; rfl)) ((v' N N' a b (y ∘ aux_sym_2758 ε ∘ inr)).trans (by rw [← (aux_sym_317 (aux_sym_2758 ε) _ (u N') _ y).2]; rfl))
end aux_sym_9716.P.MatrixRingHomNs2
