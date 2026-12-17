import Proofs.Matrix.MatrixTraceFinrank

set_option autoImplicit false
noncomputable section
namespace aux_sym_2859
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev aux_decl_224 {R : Type} (x : ι × ι → R) (j : ι) : ι → R := fun i => x (i, j)

theorem eq_of_matrix_lem_247 {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × ι → R) (j : ι) : aux_decl_224 (aux_sym_2926 A *ᵥ x) j = A *ᵥ aux_decl_224 x j := by
  ext i
  simp [aux_sym_2926, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]

theorem sum_eq_lem_702 (E : Matrix ι ι ℤ) (x y : ι × ι → ℝ) : aux_sym_165 (aux_sym_2926 E) x y = ∑ j, aux_sym_165 E (aux_decl_224 x j) (aux_decl_224 y j) := by
  have : (aux_sym_2926 E).map (Int.cast : ℤ → ℝ) = aux_sym_2926 (E.map Int.cast) := blockDiagonal_map _ _ Int.cast_zero
  simp only [aux_sym_165, this, ← eq_of_matrix_lem_247, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem sum_eq_of_matrix_lem_23 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (x : ι × ι → ℝ) :
    aux_sym_1914 (aux_sym_2926 E) (aux_sym_2926 J) x = ∑ j, aux_sym_1914 E J (aux_decl_224 x j) := by simp only [aux_sym_1914, sum_eq_lem_702, eq_of_matrix_lem_247]

theorem prod_eq_of_matrix_lem (E : Matrix ι ι ℤ) (x y : ι × ι → ℝ) :
    aux_sym_2758 (aux_sym_165 (aux_sym_2926 E) x y / 2) = ∏ j, aux_sym_2758 (aux_sym_165 E (aux_decl_224 x j) (aux_decl_224 y j) / 2) := by
  simp only [aux_sym_2758, sum_eq_lem_702, Finset.sum_div, ofReal_sum, Finset.mul_sum, exp_sum]

theorem aux_lem_10748 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (y p : ι × ι → ℝ) :
    aux_sym_1065 (aux_sym_2926 E) y (aux_sym_9569 θ) p = ∏ j, aux_sym_1065 E (aux_decl_224 y j) θ (aux_decl_224 p j) := by
  simp only [aux_sym_1065, prod_eq_of_matrix_lem, Finset.prod_mul_distrib]
  rfl

theorem eq_of_matrix_lem_139 {R : Type} [CommRing R] {A : Matrix ι ι R} (h : A * A = -1) : aux_sym_2926 A * aux_sym_2926 A = -1 := by
  rw [aux_sym_2926, ← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_neg]
  exact congrArg _ (funext fun _ => h)

theorem aux_lem_15216 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (h : aux_sym_7951 E J) : aux_sym_7951 (aux_sym_2926 E) (aux_sym_2926 J) where
  aux_sym_3752 := by
    rw [aux_sym_2926, blockDiagonal_transpose, ← blockDiagonal_neg]
    exact congrArg _ (funext fun _ => h.aux_sym_3752)
  aux_sym_3790 := by
    rw [aux_sym_2926, det_blockDiagonal, Finset.prod_const]
    exact h.aux_sym_3790.pow _
  sq := eq_of_matrix_lem_139 h.sq
  sym x y := by simp only [sum_eq_lem_702, eq_of_matrix_lem_247, h.sym (aux_decl_224 x _)]
  pos x hx := by
    obtain ⟨⟨i, j⟩, hp⟩ := Function.ne_iff.1 hx
    rw [sum_eq_of_matrix_lem_23]
    refine Finset.sum_pos' (fun l _ => ?_) ⟨j, Finset.mem_univ _, h.pos _ fun h => hp (congrFun h i)⟩
    obtain e | e := eq_or_ne (aux_decl_224 x l) 0
    exacts [by simp [e, aux_sym_1914, aux_sym_165], (h.pos _ e).le]

omit [DecidableEq ι] in
theorem norm_exp_le_lem_31 {f : ι → ℂ} {η : ℝ} (h : ∀ j, ‖f j‖ ≤ Real.exp η) :
    ‖∏ j, f j‖ ≤ Real.exp (Fintype.card ι * η) := by
  rw [norm_prod, Real.exp_nat_mul, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h j

theorem aux_lem_30049 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ} (T : aux_sym_4578 E J θ) : aux_sym_4578 (aux_sym_2926 E) (aux_sym_2926 J) (aux_sym_9569 θ) := by
  refine ⟨aux_lem_15216 T.aux_sym_5331, ⟨continuous_finset_prod _ fun j _ => T.aux_sym_5811.cont.comp (by fun_prop), fun q w => ?_⟩,
    fun a => ?_, fun x => Finset.prod_congr rfl fun j _ => T.even (aux_decl_224 x j), fun h => T.ne (funext fun x => ?_)⟩
  · convert Differentiable.fun_finset_prod (u := Finset.univ) fun j _ => T.aux_sym_5811.aux_sym_6188 (aux_decl_224 q j) (aux_decl_224 w j) using 2 with t
    rw [aux_lem_10748, sum_eq_of_matrix_lem_23, Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_div, ofReal_sum, exp_sum]
    simp only [aux_sym_13, ← eq_of_matrix_lem_247]
    rfl
  · have : ∀ j, ∃ s : ℂ, s ^ 2 = 1 ∧ aux_sym_1065 E (aux_decl_224 (aux_sym_529 a) j) θ = s • θ := fun j =>
      (T.aux_sym_5201 (aux_decl_224 a j)).elim (fun h => ⟨1, by simp, h.trans (by simp)⟩) fun h => ⟨-1, by simp, h.trans (by simp)⟩
    choose s s1 hs using this
    have e : aux_sym_1065 (aux_sym_2926 E) (aux_sym_529 a) (aux_sym_9569 θ) = (∏ j, s j) • aux_sym_9569 θ := funext fun p => by
      simp only [aux_lem_10748, hs, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
      rfl
    rw [e]
    exact (sq_eq_one_iff.1 (by simp [← Finset.prod_pow, s1] : (∏ j, s j) ^ 2 = 1)).imp
      (by rw [·, one_smul]) (by rw [·, neg_one_smul])
  · obtain ⟨j, -, h⟩ := Finset.prod_eq_zero_iff.1 (congrFun h fun p => x p.1)
    exact h

theorem aux_sym_6133 : aux_sym_8961 := by
  refine fun ι _ _ E J θ => ⟨fun x y => ⟨?_, aux_eq_lem_1134 x y⟩, aux_lem_15216, fun h => ⟨eq_of_matrix_lem_139 h.1, fun p q => ?_⟩, aux_lem_30049,
    fun k η D => ⟨mul_nonneg (Nat.cast_nonneg _) D.nonneg, fun N a aux_sym_3759 => .prod _ fun j _ => D.int N (aux_decl_224 a j) aux_sym_3759,
      fun σ N a aux_sym_3759 => ?_, fun x => norm_exp_le_lem_31 fun j => D.sup _, fun a => prod_mem fun j _ => D.mem (aux_decl_224 a j),
      D.ne.elim fun a h => ⟨fun p => a p.1, Finset.prod_ne_zero_iff.2 fun _ _ => h⟩⟩,
    fun N σ u ⟨⟨κ, e, h⟩, h'⟩ => ⟨⟨∏ _j : ι, κ, fun p => e p.1, fun a => ?_⟩, fun a b => ?_⟩⟩
  · rw [sum_eq_lem_702, Matrix.mul_assoc]
    simp [aux_sym_165, Matrix.trace, mul_apply, dotProduct, mulVec, aux_sym_5049, aux_sym_4062, aux_sym_3395]
  · rw [aux_sym_2926, blockDiagonal_apply]
    split_ifs
    exacts [h.2 _ _, by simp]
  · rw [aux_sym_9569, map_prod]
    exact norm_exp_le_lem_31 fun j => D.conj σ N (aux_decl_224 a j) aux_sym_3759
  · rw [aux_sym_9569, map_prod, aux_lem_10748, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (h (aux_decl_224 a j)).trans (by rw [← eq_of_matrix_lem_247]; rfl)
  · rw [prod_eq_of_matrix_lem, prod_eq_of_matrix_lem, map_prod]
    exact Finset.prod_congr rfl fun j _ => (h' (aux_decl_224 a j) (aux_decl_224 b j)).trans (by rw [← eq_of_matrix_lem_247, ← eq_of_matrix_lem_247]; rfl)

end aux_sym_2859
