import Proofs.MvPolynomial.MvpolyMatrixTrace4
import Proofs.Matrix.MatrixTraceDerivLe
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLe3
import Proofs.Matrix.MatrixSubgroupFinset

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.MatrixSubmoduleNs4
open Matrix Filter Topology aux_sym_6671.L
variable {D : AuxStruct54}

theorem aux_sym_807 (s1 : aux_sym_9078.AuxNs238) (aux_sym_7098 : aux_sym_9078.aux_sym_9301) (aux_sym_4813 : aux_sym_9078.aux_sym_7618) (P P' : aux_sym_5527 D.n) {c : ℝ} (c0 : 0 < c) :
    {γ | auxDef_4889 D.L D.y₀ γ ∧ ∃ y, D.aux_sym_22 P c y ∧ D.aux_sym_22 P' c (aux_sym_47 γ y)}.Finite := by
  obtain ⟨C, hC⟩ := aux_sym_4813 (Fin D.n ⊕ Fin D.n) c c0
  obtain ⟨c', -, pd⟩ := s1 (Fin D.n ⊕ Fin D.n) c c0
  refine ((aux_sym_122.aux_lem_31526 (C * (D.n + D.n + 1 : ℕ))).preimage (f := fun γ : aux_sym_5527 D.n => (P'⁻¹ * γ * P).1)
    (Units.val_injective.comp ((mul_left_injective P).comp (mul_right_injective P'⁻¹))).injOn).subset ?_
  rintro γ ⟨a, y, ⟨-, χ, w⟩, -, χ', w'⟩ i j
  have e : (aux_sym_7426 ℝ (P'⁻¹ * γ * P))ᵀ * ((aux_sym_7426 ℝ P')ᵀ * D.aux_sym_6532 (aux_sym_47 γ y) * aux_sym_7426 ℝ P') * aux_sym_7426 ℝ (P'⁻¹ * γ * P) =
      (aux_sym_7426 ℝ P)ᵀ * D.aux_sym_6532 y * aux_sym_7426 ℝ P := by
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, ← aux_eq_lem_4990, mul_assoc P'⁻¹, mul_inv_cancel_left, aux_eq_lem_4990, transpose_mul,
      show D.aux_sym_6532 (aux_sym_47 γ y) = -(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L (aux_sym_7426 ℝ γ *ᵥ y)) from rfl, aux_sym_10576.aux_sym_2332 (aux_eq_lem_13218 a) (aux_eq_lem_10532 γ).1,
      show D.aux_sym_6532 y = -(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L y) from rfl]
    linear_combination (norm := noncomm_ring) -((aux_sym_7426 ℝ P)ᵀ * aux_eq_lem_15457 (R := ℝ) a * aux_sym_2332 D.L y * aux_sym_7426 ℝ P) -
      (aux_sym_7426 ℝ P)ᵀ * (aux_sym_7426 ℝ γ)ᵀ * aux_sym_9261 D.L ℝ * aux_sym_7426 ℝ γ * aux_sym_2332 D.L y * (aux_eq_lem_10532 (R := ℝ) γ).2 * aux_sym_7426 ℝ P
  have W := ((aux_sym_7098 _ _ c _ _ c0 w).2 _ _ w').2
  have u := (pd _ _ W).1.det_pos.ne'.isUnit
  change |((P'⁻¹ * γ * P).1 i j : ℝ)| ≤ _
  generalize P'⁻¹ * γ * P = δ at e ⊢
  generalize (aux_sym_7426 ℝ P)ᵀ * D.aux_sym_6532 y * aux_sym_7426 ℝ P = Q at e W u
  generalize (aux_sym_7426 ℝ P')ᵀ * D.aux_sym_6532 (aux_sym_47 γ y) * aux_sym_7426 ℝ P' = Q' at e W u
  have aux_sym_7635 := (aux_eq_lem_10532 (R := ℝ) δ).1
  have z : aux_sym_9078.matrixDef_73 (fromBlocks 0 δ⁻¹.1 δ.1 0) = fromBlocks 0 (aux_sym_7426 ℝ δ⁻¹) (aux_sym_7426 ℝ δ) 0 := by
    rw [aux_sym_9078.matrixDef_73, fromBlocks_map, Matrix.map_zero _ Int.cast_zero]
  have k : (aux_sym_9078.matrixDef_73 (fromBlocks 0 δ⁻¹.1 δ.1 0))ᵀ * fromBlocks Q 0 0 Q' = fromBlocks Q 0 0 Q' * aux_sym_9078.matrixDef_73 (fromBlocks 0 δ⁻¹.1 δ.1 0) := by
    rw [z, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
      show (aux_sym_7426 ℝ δ)ᵀ * Q' = Q * aux_sym_7426 ℝ δ⁻¹ by rw [← e, mul_assoc, aux_sym_7635, mul_one], show (aux_sym_7426 ℝ δ⁻¹)ᵀ * Q = Q' * aux_sym_7426 ℝ δ by
        rw [← e, ← mul_assoc, ← mul_assoc, ← transpose_mul, aux_sym_7635, transpose_one, one_mul]]
    simp
  refine hC _ _ _ {fromBlocks 0 δ⁻¹.1 δ.1 0} W (by positivity) ?_ _ rfl ?_ (.inr i) (.inl j)
  · rintro _ rfl
    rw [k, mul_assoc (fromBlocks Q 0 0 Q'), z, fromBlocks_multiply 0, aux_sym_7635, (aux_eq_lem_10532 δ).2]
    simp only [mul_zero, zero_mul, add_zero, zero_add, fromBlocks_one, mul_one, mul_nonsing_inv _ u, trace_one]
    simp
  · rw [mul_assoc, k, nonsing_inv_mul_cancel_left _ _ u]
    exact Submodule.subset_span ⟨_, rfl, rfl⟩

theorem eventually_nhds_mem_lem_3 {P : aux_sym_5527 D.n} {c : ℝ} (c0 : 0 < c) {y : aux_sym_3583 D.n ℝ} (h : D.aux_sym_22 P c y) : ∀ᶠ x in 𝓝 y, x ∈ D.X → D.aux_sym_22 P (c / 2) x := by
  obtain ⟨-, χ, -, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := h
  have cm : Continuous fun x => (aux_sym_7426 ℝ P)ᵀ * D.aux_sym_6532 x * aux_sym_7426 ℝ P := (continuous_const.mul (continuous_const.mul
    (continuous_const.add ((continuous_lem_83.pow 2).const_smul (2 : ℝ)))).neg).mul continuous_const
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (((cm.matrix_elem i j).abs.const_mul (c / 2)).tendsto y).eventually_le_const
    (u := χ i) (by linarith [aux_sym_3055 i, aux_sym_2416 i j]), (isCompact_sphere (0 : aux_sym_3583 D.n ℝ) 1).eventually_forall_of_forall_eventually
    (x₀ := y) (P := fun x m => c / 2 * ∑ i, χ i * m i ^ 2 < m ⬝ᵥ ((aux_sym_7426 ℝ P)ᵀ * D.aux_sym_6532 x * aux_sym_7426 ℝ P) *ᵥ m) fun m s =>
      (isOpen_lt (by fun_prop) (continuous_snd.dotProduct ((cm.comp continuous_fst).matrix_mulVec continuous_snd))).mem_nhds
        (lt_of_lt_of_le (mul_lt_mul_of_pos_right (half_lt_self c0) ((Function.ne_iff.1 (Metric.ne_of_mem_sphere s one_ne_zero)).elim
          fun i z => Finset.sum_pos' (fun i _ => mul_nonneg (aux_sym_3055 i).le (sq_nonneg _))
            ⟨i, Finset.mem_univ i, mul_pos (aux_sym_3055 i) (sq_pos_of_ne_zero z)⟩)) (aux_sym_9490 m))] with x a b m
  refine ⟨m, χ, isHermitian_conjTranspose_mul_mul _ (aux_lem_13689 (aux_sym_10142 m)).1, aux_sym_3055, a, fun v => ?_⟩
  by_cases d : v = 0
  · simp [d]
  have := b _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) d))
  have k : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 d)
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at this
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left (le_trans (le_of_eq ?_) this.le) k) k
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id]; ring

theorem aux_lem_433 (s1 : aux_sym_9078.AuxNs238) (aux_sym_7098 : aux_sym_9078.aux_sym_9301) (aux_sym_4813 : aux_sym_9078.aux_sym_7618) (red : auxDef_12687) : AuxNs317 := fun D M m0 => by
  obtain ⟨c, PP, c0, r⟩ := red D
  have l1 : ∀ γ, γ ∈ D.aux_sym_5807 1 ↔ auxDef_4889 D.L D.y₀ γ := fun γ => ((aux_lem_8125 D 1).1 γ).trans (and_iff_left fun _ _ => one_dvd _)
  have aux_sym_4494 := PP.finite_toSet.biUnion fun P _ => PP.finite_toSet.biUnion fun P' _ => aux_sym_807 s1 aux_sym_7098 aux_sym_4813 P P' (half_pos c0)
  have : Group.FG (D.aux_sym_5807 1) := (Group.fg_iff_subgroup_fg _).2 ((Subgroup.fg_iff _).2 ⟨_, le_antisymm ((Subgroup.closure_le _).2
      (Set.iUnion₂_subset fun _ _ => Set.iUnion₂_subset fun _ _ γ a => (l1 γ).2 a.1)) fun γ a => by_contra fun z => by
    generalize hH : Subgroup.closure (G := aux_sym_5527 D.n) _ = H at z
    let V := interior {x | x ∈ D.X → ∃ P ∈ PP, D.aux_sym_22 P (c / 2) x}
    have o : ∀ p : aux_sym_5527 D.n → Prop, IsOpen (⋃ δ ∈ {δ | δ ∈ D.aux_sym_5807 1 ∧ p δ}, aux_sym_47 δ ⁻¹' V) := fun p => isOpen_biUnion fun δ _ =>
      isOpen_interior.preimage (continuous_const.matrix_mulVec continuous_id)
    have q : ∀ y ∈ D.X, ∃ δ ∈ D.aux_sym_5807 1, aux_sym_47 δ y ∈ V := fun y hy => (r y hy).imp fun δ ⟨b, P, p, k⟩ =>
      ⟨(l1 δ).2 (((aux_lem_8125 D 3).1 δ).1 b).1, mem_interior_iff_mem_nhds.2 ((eventually_nhds_mem_lem_3 c0 k).mono fun x u v => ⟨P, p, u v⟩)⟩
    obtain ⟨β, b, k⟩ := q _ (mem_connectedComponentIn D.mem)
    have x := aux_sym_122.aux_sym_7798 ((l1 β).1 b) (mem_connectedComponentIn D.mem)
    obtain ⟨y, hy, u, v⟩ := (isPreconnected_connectedComponentIn : IsPreconnected D.X) _ _ (o (· ∈ H)) (o (· ∉ H))
      (fun y hy => (q y hy).elim fun δ k => (em (δ ∈ H)).imp (fun e => Set.mem_biUnion ⟨k.1, e⟩ k.2)
        fun e => Set.mem_biUnion ⟨k.1, e⟩ k.2)
      ⟨_, x, Set.mem_biUnion (x := 1) ⟨one_mem _, one_mem _⟩ (by rwa [Set.mem_preimage, aux_sym_122.aux_sym_324])⟩
      ⟨_, aux_sym_122.aux_sym_7798 ((l1 _).1 (inv_mem a)) x, Set.mem_biUnion (x := γ) ⟨a, z⟩ (by
        rwa [Set.mem_preimage, ← aux_sym_122.aux_sym_10662, mul_inv_cancel, aux_sym_122.aux_sym_324])⟩
    obtain ⟨δ, ⟨d1, d2⟩, d3⟩ := Set.mem_iUnion₂.1 u
    obtain ⟨ε, ⟨e1, e2⟩, aux_sym_7858⟩ := Set.mem_iUnion₂.1 v
    obtain ⟨P, p, p'⟩ := interior_subset d3 (aux_sym_122.aux_sym_7798 ((l1 δ).1 d1) hy)
    obtain ⟨P', s, s'⟩ := interior_subset aux_sym_7858 (aux_sym_122.aux_sym_7798 ((l1 ε).1 e1) hy)
    refine e2 ((H.mul_mem_cancel_right (inv_mem d2)).1 (hH.le (Subgroup.subset_closure (Set.mem_biUnion p (Set.mem_biUnion s
      ⟨(l1 _).1 (mul_mem e1 (inv_mem d1)), _, p', ?_⟩)))))
    rwa [← aux_sym_122.aux_sym_10662, inv_mul_cancel_right], aux_sym_4494⟩)
  have : NeZero M := ⟨m0.ne'⟩
  have : ((D.aux_sym_5807 M).subgroupOf (D.aux_sym_5807 1)).FiniteIndex := Subgroup.finiteIndex_of_le
    (H := ((GeneralLinearGroup.map (Int.castRingHom (ZMod M))).comp (D.aux_sym_5807 1).subtype).ker) fun γ k =>
      ((aux_lem_8125 D M).1 γ).2 ⟨(l1 γ).1 γ.2, fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (by
        rw [show ((γ.1.1 i j : ℤ) : ZMod M) = (1 : aux_sym_5046 D.n (ZMod M)) i j from congrArg (fun g : GL _ _ => g.1 i j) k]
        simp [one_apply])⟩
  exact (Group.fg_iff_subgroup_fg _).1 (Group.fg_of_surjective (f := (Subgroup.subgroupOfEquivOfLe
    fun γ k => (l1 γ).2 (((aux_lem_8125 D M).1 γ).1 k).1).toMonoidHom) (MulEquiv.surjective _))

end aux_sym_6671.aux_sym_2962.MatrixSubmoduleNs4
