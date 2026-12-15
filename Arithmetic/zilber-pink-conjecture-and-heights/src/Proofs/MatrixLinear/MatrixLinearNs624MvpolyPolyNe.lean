import Proofs.MatrixLinear.MatrixLinearNs826MatrixDetPrime
import Proofs.MatrixLinear.MatrixLinearNs1062PolyExists24
import Proofs.MatrixLinear.PureShimuraAbsLe2318
import Proofs.CoreArithmetic.LArtinGalois720

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.MatrixLinearNs624
open Matrix Filter Topology PureShimura.L
variable {D : PolynomialRingsNs280}

theorem mvpoly_poly_ne_zero_of_finrank_compact_lem (s1 : MatrixLinearNs2372.ArtinGaloisNs46) (witt_subspace_eq_lem_2272 : MatrixLinearNs2372.MatrixLinearNs2454) (witt_subspace_le_lem_560 : MatrixLinearNs2372.MatrixLinearNs1934) (P P' : matrixLinearDef_768 D.n) {c : ℝ} (c0 : 0 < c) :
    {γ | IsMatrixLinearEqPred634 D.L D.y₀ γ ∧ ∃ y, D.PolynomialRingsNs6 P c y ∧ D.PolynomialRingsNs6 P' c (arithmeticAction γ y)}.Finite := by
  obtain ⟨C, hC⟩ := witt_subspace_le_lem_560 (Fin D.n ⊕ Fin D.n) c c0
  obtain ⟨c', -, pd⟩ := s1 (Fin D.n ⊕ Fin D.n) c c0
  refine ((WittSubspaceNs26.abs_le_lem_2318 (C * (D.n + D.n + 1 : ℕ))).preimage (f := fun γ : matrixLinearDef_768 D.n => (P'⁻¹ * γ * P).1)
    (Units.val_injective.comp ((mul_left_injective P).comp (mul_right_injective P'⁻¹))).injOn).subset ?_
  rintro γ ⟨a, y, ⟨-, χ, w⟩, -, χ', w'⟩ i j
  have e : (artinGaloisDef_1108 ℝ (P'⁻¹ * γ * P))ᵀ * ((artinGaloisDef_1108 ℝ P')ᵀ * D.exp_norm_exists_lem_6 (arithmeticAction γ y) * artinGaloisDef_1108 ℝ P') * artinGaloisDef_1108 ℝ (P'⁻¹ * γ * P) =
      (artinGaloisDef_1108 ℝ P)ᵀ * D.exp_norm_exists_lem_6 y * artinGaloisDef_1108 ℝ P := by
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, ← matrix_eq_lem_940, mul_assoc P'⁻¹, mul_inv_cancel_left, matrix_eq_lem_940, transpose_mul,
      show D.exp_norm_exists_lem_6 (arithmeticAction γ y) = -(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L (artinGaloisDef_1108 ℝ γ *ᵥ y)) from rfl, MatrixLinearNs2814.matrixDef_210 (matrix_linear_eq_lem_11240 a) (matrix_linear_eq_lem_8980 γ).1,
      show D.exp_norm_exists_lem_6 y = -(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L y) from rfl]
    linear_combination (norm := noncomm_ring) -((artinGaloisDef_1108 ℝ P)ᵀ * det_ne_zero_lem_166 (R := ℝ) a * matrixDef_210 D.L y * artinGaloisDef_1108 ℝ P) -
      (artinGaloisDef_1108 ℝ P)ᵀ * (artinGaloisDef_1108 ℝ γ)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ * artinGaloisDef_1108 ℝ γ * matrixDef_210 D.L y * (matrix_linear_eq_lem_8980 (R := ℝ) γ).2 * artinGaloisDef_1108 ℝ P
  have W := ((witt_subspace_eq_lem_2272 _ _ c _ _ c0 w).2 _ _ w').2
  have u := (pd _ _ W).1.det_pos.ne'.isUnit
  change |((P'⁻¹ * γ * P).1 i j : ℝ)| ≤ _
  generalize P'⁻¹ * γ * P = δ at e ⊢
  generalize (artinGaloisDef_1108 ℝ P)ᵀ * D.exp_norm_exists_lem_6 y * artinGaloisDef_1108 ℝ P = Q at e W u
  generalize (artinGaloisDef_1108 ℝ P')ᵀ * D.exp_norm_exists_lem_6 (arithmeticAction γ y) * artinGaloisDef_1108 ℝ P' = Q' at e W u
  have core_arithmetic_le_lem_4728 := (matrix_linear_eq_lem_8980 (R := ℝ) δ).1
  have z : MatrixLinearNs2372.matrixMatrixDef_80 (fromBlocks 0 δ⁻¹.1 δ.1 0) = fromBlocks 0 (artinGaloisDef_1108 ℝ δ⁻¹) (artinGaloisDef_1108 ℝ δ) 0 := by
    rw [MatrixLinearNs2372.matrixMatrixDef_80, fromBlocks_map, Matrix.map_zero _ Int.cast_zero]
  have k : (MatrixLinearNs2372.matrixMatrixDef_80 (fromBlocks 0 δ⁻¹.1 δ.1 0))ᵀ * fromBlocks Q 0 0 Q' = fromBlocks Q 0 0 Q' * MatrixLinearNs2372.matrixMatrixDef_80 (fromBlocks 0 δ⁻¹.1 δ.1 0) := by
    rw [z, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
      show (artinGaloisDef_1108 ℝ δ)ᵀ * Q' = Q * artinGaloisDef_1108 ℝ δ⁻¹ by rw [← e, mul_assoc, core_arithmetic_le_lem_4728, mul_one], show (artinGaloisDef_1108 ℝ δ⁻¹)ᵀ * Q = Q' * artinGaloisDef_1108 ℝ δ by
        rw [← e, ← mul_assoc, ← mul_assoc, ← transpose_mul, core_arithmetic_le_lem_4728, transpose_one, one_mul]]
    simp
  refine hC _ _ _ {fromBlocks 0 δ⁻¹.1 δ.1 0} W (by positivity) ?_ _ rfl ?_ (.inr i) (.inl j)
  · rintro _ rfl
    rw [k, mul_assoc (fromBlocks Q 0 0 Q'), z, fromBlocks_multiply 0, core_arithmetic_le_lem_4728, (matrix_linear_eq_lem_8980 δ).2]
    simp only [mul_zero, zero_mul, add_zero, zero_add, fromBlocks_one, mul_one, mul_nonsing_inv _ u, trace_one]
    simp
  · rw [mul_assoc, k, nonsing_inv_mul_cancel_left _ _ u]
    exact Submodule.subset_span ⟨_, rfl, rfl⟩

theorem matrix_linear_eventually_lem_110 {P : matrixLinearDef_768 D.n} {c : ℝ} (c0 : 0 < c) {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : D.PolynomialRingsNs6 P c y) : ∀ᶠ x in 𝓝 y, x ∈ D.X → D.PolynomialRingsNs6 P (c / 2) x := by
  obtain ⟨-, χ, -, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := h
  have cm : Continuous fun x => (artinGaloisDef_1108 ℝ P)ᵀ * D.exp_norm_exists_lem_6 x * artinGaloisDef_1108 ℝ P := (continuous_const.mul (continuous_const.mul
    (continuous_const.add ((cont_det_mem_lem.pow 2).const_smul (2 : ℝ)))).neg).mul continuous_const
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (((cm.matrix_elem i j).abs.const_mul (c / 2)).tendsto y).eventually_le_const
    (u := χ i) (by linarith [abelianHeightsDef_260 i, complexAnalyticDef_38 i j]), (isCompact_sphere (0 : IsPolynomialRingsEqPred490 D.n ℝ) 1).eventually_forall_of_forall_eventually
    (x₀ := y) (P := fun x m => c / 2 * ∑ i, χ i * m i ^ 2 < m ⬝ᵥ ((artinGaloisDef_1108 ℝ P)ᵀ * D.exp_norm_exists_lem_6 x * artinGaloisDef_1108 ℝ P) *ᵥ m) fun m s =>
      (isOpen_lt (by fun_prop) (continuous_snd.dotProduct ((cm.comp continuous_fst).matrix_mulVec continuous_snd))).mem_nhds
        (lt_of_lt_of_le (mul_lt_mul_of_pos_right (half_lt_self c0) ((Function.ne_iff.1 (Metric.ne_of_mem_sphere s one_ne_zero)).elim
          fun i z => Finset.sum_pos' (fun i _ => mul_nonneg (abelianHeightsDef_260 i).le (sq_nonneg _))
            ⟨i, Finset.mem_univ i, mul_pos (abelianHeightsDef_260 i) (sq_pos_of_ne_zero z)⟩)) (complexAnalyticDef_128 m))] with x a b m
  refine ⟨m, χ, isHermitian_conjTranspose_mul_mul _ (matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 m)).1, abelianHeightsDef_260, a, fun v => ?_⟩
  by_cases d : v = 0
  · simp [d]
  have := b _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) d))
  have k : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 d)
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at this
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left (le_trans (le_of_eq ?_) this.le) k) k
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id]; ring

theorem artin_galois_prop_of_abs_lem (s1 : MatrixLinearNs2372.ArtinGaloisNs46) (witt_subspace_eq_lem_2272 : MatrixLinearNs2372.MatrixLinearNs2454) (witt_subspace_le_lem_560 : MatrixLinearNs2372.MatrixLinearNs1934) (red : IsArtinGaloisExistsPred504) : FinitelyGeneratedOfDegree := fun D M m0 => by
  obtain ⟨c, PP, c0, r⟩ := red D
  have l1 : ∀ γ, γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1 ↔ IsMatrixLinearEqPred634 D.L D.y₀ γ := fun γ => ((card_abs_eq_lem_4 D 1).1 γ).trans (and_iff_left fun _ _ => one_dvd _)
  have artin_galois_mem_lem_526 := PP.finite_toSet.biUnion fun P _ => PP.finite_toSet.biUnion fun P' _ => mvpoly_poly_ne_zero_of_finrank_compact_lem s1 witt_subspace_eq_lem_2272 witt_subspace_le_lem_560 P P' (half_pos c0)
  have : Group.FG (D.core_arithmetic_eq_of_matrix_lem_476 1) := (Group.fg_iff_subgroup_fg _).2 ((Subgroup.fg_iff _).2 ⟨_, le_antisymm ((Subgroup.closure_le _).2
      (Set.iUnion₂_subset fun _ _ => Set.iUnion₂_subset fun _ _ γ a => (l1 γ).2 a.1)) fun γ a => by_contra fun z => by
    generalize hH : Subgroup.closure (G := matrixLinearDef_768 D.n) _ = H at z
    let V := interior {x | x ∈ D.X → ∃ P ∈ PP, D.PolynomialRingsNs6 P (c / 2) x}
    have o : ∀ p : matrixLinearDef_768 D.n → Prop, IsOpen (⋃ δ ∈ {δ | δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1 ∧ p δ}, arithmeticAction δ ⁻¹' V) := fun p => isOpen_biUnion fun δ _ =>
      isOpen_interior.preimage (continuous_const.matrix_mulVec continuous_id)
    have q : ∀ y ∈ D.X, ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1, arithmeticAction δ y ∈ V := fun y hy => (r y hy).imp fun δ ⟨b, P, p, k⟩ =>
      ⟨(l1 δ).2 (((card_abs_eq_lem_4 D 3).1 δ).1 b).1, mem_interior_iff_mem_nhds.2 ((matrix_linear_eventually_lem_110 c0 k).mono fun x u v => ⟨P, p, u v⟩)⟩
    obtain ⟨β, b, k⟩ := q _ (mem_connectedComponentIn D.mem)
    have x := WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 ((l1 β).1 b) (mem_connectedComponentIn D.mem)
    obtain ⟨y, hy, u, v⟩ := (isPreconnected_connectedComponentIn : IsPreconnected D.X) _ _ (o (· ∈ H)) (o (· ∉ H))
      (fun y hy => (q y hy).elim fun δ k => (em (δ ∈ H)).imp (fun e => Set.mem_biUnion ⟨k.1, e⟩ k.2)
        fun e => Set.mem_biUnion ⟨k.1, e⟩ k.2)
      ⟨_, x, Set.mem_biUnion (x := 1) ⟨one_mem _, one_mem _⟩ (by rwa [Set.mem_preimage, WittSubspaceNs26.core_arithmetic_eq_lem_248])⟩
      ⟨_, WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 ((l1 _).1 (inv_mem a)) x, Set.mem_biUnion (x := γ) ⟨a, z⟩ (by
        rwa [Set.mem_preimage, ← WittSubspaceNs26.core_arithmetic_eq_lem_24950, mul_inv_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248])⟩
    obtain ⟨δ, ⟨d1, d2⟩, d3⟩ := Set.mem_iUnion₂.1 u
    obtain ⟨ε, ⟨e1, e2⟩, matrix_linear_eq_lem_9940⟩ := Set.mem_iUnion₂.1 v
    obtain ⟨P, p, p'⟩ := interior_subset d3 (WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 ((l1 δ).1 d1) hy)
    obtain ⟨P', s, s'⟩ := interior_subset matrix_linear_eq_lem_9940 (WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 ((l1 ε).1 e1) hy)
    refine e2 ((H.mul_mem_cancel_right (inv_mem d2)).1 (hH.le (Subgroup.subset_closure (Set.mem_biUnion p (Set.mem_biUnion s
      ⟨(l1 _).1 (mul_mem e1 (inv_mem d1)), _, p', ?_⟩)))))
    rwa [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel_right], artin_galois_mem_lem_526⟩)
  have : NeZero M := ⟨m0.ne'⟩
  have : ((D.core_arithmetic_eq_of_matrix_lem_476 M).subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 1)).FiniteIndex := Subgroup.finiteIndex_of_le
    (H := ((GeneralLinearGroup.map (Int.castRingHom (ZMod M))).comp (D.core_arithmetic_eq_of_matrix_lem_476 1).subtype).ker) fun γ k =>
      ((card_abs_eq_lem_4 D M).1 γ).2 ⟨(l1 γ).1 γ.2, fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (by
        rw [show ((γ.1.1 i j : ℤ) : ZMod M) = (1 : CoreArithmeticNs1920 D.n (ZMod M)) i j from congrArg (fun g : GL _ _ => g.1 i j) k]
        simp [one_apply])⟩
  exact (Group.fg_iff_subgroup_fg _).1 (Group.fg_of_surjective (f := (Subgroup.subgroupOfEquivOfLe
    fun γ k => (l1 γ).2 (((card_abs_eq_lem_4 D M).1 γ).1 k).1).toMonoidHom) (MulEquiv.surjective _))

end PureShimura.MatrixLinearNs826.MatrixLinearNs624
