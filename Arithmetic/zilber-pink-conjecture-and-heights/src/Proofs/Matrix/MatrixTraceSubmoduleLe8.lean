import Proofs.Matrix.MatrixSubmoduleLinearMap89
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_6390
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {m n : Type} (K : Type) [Field K] [CharZero K]
omit [CharZero K] in
theorem le_of_matrix_submodule_lem_2 {A B : Submodule ℚ (Matrix m n ℚ)} (h : A ≤ B) : aux_sym_9204 K A ≤ aux_sym_9204 K B := Submodule.span_mono (Set.image_mono h)
theorem of_matrix_submodule_lem_6 {U A B : Submodule ℚ (Matrix m n ℚ)} (h : U ≤ A ⊔ B) : aux_sym_9204 K U ≤ aux_sym_9204 K A ⊔ aux_sym_9204 K B :=
  of_matrix_lem_314 K (s := A ∪ B) (by rwa [Submodule.span_union, Submodule.span_eq, Submodule.span_eq]) _ fun x hx => hx.elim
    (fun h => Submodule.mem_sup_left (Submodule.subset_span ⟨x, h, rfl⟩))
    fun h => Submodule.mem_sup_right (Submodule.subset_span ⟨x, h, rfl⟩)
omit [CharZero K] in
theorem aux_lem_6210 {L : Submodule ℚ (Matrix n n ℚ)} (h : ∀ S ∈ L, S.IsSymm) : ∀ Y ∈ aux_sym_9204 K L, Y.IsSymm :=
  of_matrix_submodule_lem_3 (LinearMap.eqLocus (transposeLinearEquiv n n K K).toLinearMap LinearMap.id) LinearMap.id
    fun S hS => (h S hS).map _
end
theorem aux_lem_24205 (v : aux_sym_8656 g r ℚ) (S : AuxNs4330 r ℚ) : IsNilpotent (aux_sym_241 0 0 v S) :=
  IsNilpotent.map (r := fromBlocks 0 (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℚ)) 0)
    (fromBlocks (-(0 : ℚ) • 1) S 0 ((0 : ℚ) • 1))) ⟨3, by
      simp [pow_succ, fromBlocks_multiply, fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromRows_mul_fromCols,
        fromBlocks_mul_fromRows]⟩ (reindexAlgEquiv ℚ ℚ (aux_sym_7858 g r))
theorem aux_eq_zero_lem_206 (l1 : AuxNs382) {𝔩 : Lie g} {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (h : ∀ A ∈ 𝔩, aux_sym_822 τ * toR A = toR A * aux_sym_822 τ) :
    aux_sym_9078.aux_sym_5355 𝔩 τ = 0 := by
  have : aux_sym_4713 𝔩 ⊓ aux_sym_19 τ = ⊥ := eq_bot_iff.2 fun Y hY => by
    have h1 : aux_sym_822 τ * Y = Y * aux_sym_822 τ := of_matrix_submodule_lem_3 (U := 𝔩.toSubmodule)
      (LinearMap.eqLocus (LinearMap.mulLeft ℝ (aux_sym_822 τ)) (LinearMap.mulRight ℝ (aux_sym_822 τ))) LinearMap.id h Y hY.1
    have h2 : aux_sym_822 τ * Y + Y * aux_sym_822 τ = 0 := hY.2
    rw [← h1, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h2
    have h3 := congrArg (aux_sym_822 τ * ·) h2
    simpa only [← Matrix.mul_assoc, ((l1 g).1 τ hτ).1, neg_one_mul, mul_zero, neg_eq_zero, Submodule.mem_bot] using h3
  rw [aux_sym_9078.aux_sym_5355, this, finrank_bot]
def aux_sym_165 (g r : ℕ) (R : Type) [Field R] : LinearMap.BilinForm R (aux_sym_8656 g r R) :=
  LinearMap.mk₂ R (fun x y => (xᵀ * (J (Fin g) R * y)).trace) (fun _ _ _ => by simp [Matrix.add_mul])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp [Matrix.mul_add]) fun _ _ _ => by simp
theorem aux_eq_lem_11662 {R : Type} [Field R] (x y : aux_sym_8656 g r R) : aux_sym_165 g r R x y = -aux_sym_165 g r R y x := by
  simp only [aux_sym_165, LinearMap.mk₂_apply]
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.mul_neg,
    Matrix.neg_mul, trace_neg, Matrix.mul_assoc]
theorem aux_eq_lem_16085 {R : Type} [Field R] {a : AuxNs196 g R} (h : aux_sym_2941 a) (x y : aux_sym_8656 g r R) :
    aux_sym_165 g r R x (a * y) = -aux_sym_165 g r R (a * x) y := by
  simp only [aux_sym_165, LinearMap.mk₂_apply]
  rw [← Matrix.mul_assoc (J _ _), eq_neg_of_add_eq_zero_right h, transpose_mul]
  simp only [Matrix.neg_mul, Matrix.mul_neg, trace_neg, Matrix.mul_assoc]
theorem of_submodule_lem_24 (l1 : AuxNs382) {B : Submodule ℚ (aux_sym_8656 g r ℚ)} {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g)
    (h : ∀ b ∈ B, aux_sym_822 τ * aux_sym_4062 b ∈ aux_sym_9204 ℝ B) : IsCompl B ((aux_sym_165 g r ℚ).orthogonal B) := by
  refine (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun x y h => by rw [aux_eq_lem_11662, h, neg_zero]).2
    (Submodule.disjoint_def.2 fun x hx hx' => ?_)
  have h1 : aux_sym_165 g r ℝ (aux_sym_4062 x) (aux_sym_822 τ * aux_sym_4062 x) = 0 := of_matrix_submodule_lem_3 ⊥ (aux_sym_165 g r ℝ (aux_sym_4062 x)) (fun y hy => by
    have h2 : aux_sym_165 g r ℚ x y = 0 := by rw [aux_eq_lem_11662, show aux_sym_165 g r ℚ y x = 0 from hx' y hy, neg_zero]
    have h3 := (AddMonoidHom.map_trace (Rat.castHom ℝ) (xᵀ * (J (Fin g) ℚ * y))).symm.trans
      ((congrArg (Rat.castHom ℝ) h2).trans (map_zero _))
    rw [Matrix.map_mul, Matrix.map_mul, ← aux_eq_lem_13354 ℚ, show (aux_sym_10749 ℚ (J (Fin g) ℤ)).map (Rat.castHom ℝ) = _ from eq_of_matrix_lem_758 ℝ _,
      aux_eq_lem_13354] at h3
    exact h3) _ (h x hx)
  have hp := ((l1 g).1 τ hτ).2.2.1
  have h2 : ∑ j, ((aux_sym_4062 x)ᵀ * (aux_sym_9137 τ * aux_sym_4062 x)) j j = 0 := by
    show ((aux_sym_4062 x)ᵀ * (aux_sym_9137 τ * aux_sym_4062 x)).trace = 0
    rw [aux_sym_9137, Matrix.neg_mul, Matrix.mul_neg, trace_neg, Matrix.mul_assoc, neg_eq_zero]
    exact h1
  ext i j
  by_contra aux_sym_8036
  exact (hp.dotProduct_mulVec_pos (x := (aux_sym_4062 x)ᵀ j) fun e => aux_sym_8036 (Rat.cast_eq_zero.1 (congrFun e i))).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hp.posSemidef.dotProduct_mulVec_nonneg ((aux_sym_4062 x)ᵀ j)).1 h2 j
      (Finset.mem_univ j))

theorem aux_le_lem_2618 (l1 : AuxNs382) (aux_sym_3490 : aux_sym_1764) (t0 : aux_sym_8380) (m1 : auxDef_11792) (aux_sym_9946 : auxDef_13014) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_6905 : finrankComplexDef_5) (aux_sym_5558 : auxDef_2417) {𝔮 𝔟 : Lie (g + r)}
    {𝔲 : Sub r} {T : aux_sym_3628 (g + r)} (hA : aux_sym_7570 𝔮 T) (hw : aux_sym_237 g r ∈ 𝔮) (h1 : 𝔟 ≤ 𝔮) (h2 : 𝔮 ≤ 𝔟.normalizer) (h3 : aux_decl_215 g 𝔲 ≤ 𝔟) :
    ∃ h_step_15204 aux_sym_2540, 𝔲 ≤ aux_sym_2540 ∧ AuxNs386 𝔮 𝔟 h_step_15204 aux_sym_2540 ∧ ((∀ x ∈ aux_decl_233 𝔮, ∀ y ∈ aux_decl_233 𝔮, aux_sym_6869 x y ∈ 𝔲) → aux_sym_2540 = 𝔲) := by
  have aux_sym_9366 := hA.2.1
  have pb : ∀ A ∈ 𝔟, auxDef_2505 A := fun A h => aux_sym_9366 A (h1 h)
  obtain ⟨aux_sym_2003, -, eq, -⟩ := (aux_sym_6905 g r T hA.1).2.2.1 𝔮 aux_sym_9366 (𝔮.le_normalizer hw)
  replace eq := eq hw
  have nb : ∀ T, aux_sym_7570 𝔮 T → aux_sym_5787 𝔟 T := fun T h =>
    (((aux_sym_8362 g r).2.2 T h.1).2.2.2.1 𝔟 pb).2 ((((aux_sym_8362 g r).2.2 T h.1).2.1 𝔮 h.2.2).trans h2)
  have gb : ∀ T, aux_sym_7570 𝔮 T → (aux_sym_9078.aux_sym_5787 (aux_decl_421 𝔟) (aux_sym_358 T) ∧ ∀ b ∈ aux_decl_233 𝔟, aux_sym_822 (aux_sym_358 T) * aux_sym_4062 b ∈ aux_sym_9204 ℝ (aux_decl_233 𝔟)) ∧ _ := fun T h =>
    have a := (aux_sym_6905 g r T h.1).2.2.1 𝔟 pb (h2 hw)
    have b := ((aux_sym_6905 g r T h.1).2.1 _ _ _ a.1).2.1 (a.2.2.2 (nb T h)).1
    ⟨⟨b.1, fun x hx => (b.2.1 x hx).1⟩, (a.2.2.2 (nb T h)).2.1⟩
  have cp := of_submodule_lem_24 l1 hA.1.2 (gb T hA).1.2
  have aux_sym_7842 : aux_decl_421 𝔟 ≤ aux_decl_421 𝔮 := fun _ h => (aux_iff_lem_178 m1 aux_sym_9366).2 (h1 ((aux_iff_lem_178 m1 pb).1 h))
  have aux_sym_4613 : aux_decl_233 𝔟 ≤ aux_decl_233 𝔮 := fun _ h => (aux_iff_lem_2098 m1).2 (h1 ((aux_iff_lem_2098 m1).1 h))
  have aux_sym_9722 : aux_decl_287 𝔟 ≤ aux_decl_287 𝔮 := fun _ h => (aux_iff_lem_1600 m1).2 (h1 ((aux_iff_lem_1600 m1).1 h))
  have h_step_19864 : 𝔲 ≤ aux_decl_287 𝔟 := fun S h => (aux_iff_lem_1600 m1).2 (h3 (((m1 g r).2.2.1 𝔲 _).2 ⟨S, h, rfl⟩))
  obtain ⟨L, L1, L2, aux_sym_6390, aux_sym_1764, aux_sym_3740⟩ : ∃ L : Sub r, 𝔲 ≤ L ∧ L ≤ aux_decl_287 𝔮 ∧ aux_decl_287 𝔮 ≤ L ⊔ aux_decl_287 𝔟 ∧ (∀ x ∈ aux_decl_233 𝔮, ∀ y ∈ aux_decl_233 𝔮, aux_sym_6869 x y ∈ L) ∧
      ((∀ x ∈ aux_decl_233 𝔮, ∀ y ∈ aux_decl_233 𝔮, aux_sym_6869 x y ∈ 𝔲) → L ⊓ aux_decl_287 𝔟 = 𝔲) := by
    by_cases hP : ∀ x ∈ aux_decl_233 𝔮, ∀ y ∈ aux_decl_233 𝔮, aux_sym_6869 x y ∈ 𝔲
    · obtain ⟨L, a1, a2⟩ := IsModularLattice.exists_inf_eq_and_sup_eq h_step_19864 aux_sym_9722
      have a3 : 𝔲 ≤ L := a1.ge.trans inf_le_right
      exact ⟨L, a3, le_sup_right.trans a2.le, a2.ge.trans (sup_comm _ _).le, fun x hx y hy => a3 (hP x hx y hy),
        fun _ => (inf_comm _ _).trans a1⟩
    · exact ⟨_, h_step_19864.trans aux_sym_9722, le_rfl, le_sup_left, aux_sym_2003.2.2.2, fun h => absurd h hP⟩
  obtain ⟨t, -, ht⟩ := t0 g (aux_decl_421 𝔟)
  obtain ⟨𝔷, aux_sym_7014, aux_sym_619⟩ := (aux_sym_3490 g).2.2.2.1 {t}
  simp only [Set.forall_mem_singleton] at aux_sym_7014 aux_sym_619
  have tr : AuxNs2322 (aux_decl_421 𝔮 ⊓ 𝔷) (aux_decl_233 𝔮 ⊓ (aux_sym_165 g r ℚ).orthogonal (aux_decl_233 𝔟)) L := ⟨fun a h => aux_sym_2003.1 a h.1, fun S h => aux_sym_2003.2.1 S (L2 h),
    fun a ha v aux_sym_6589 => ⟨aux_sym_2003.2.2.1 a ha.1 v aux_sym_6589.1, fun x hx => by
      have h4 := (𝔟.mem_normalizer_iff _).1 (h2 ((aux_iff_lem_178 m1 aux_sym_9366).1 ha.1)) _ ((aux_iff_lem_2098 m1).1 hx)
      rw [aux_lem_16282 _ _ _ _ _ _ m1 (aux_sym_2003.1 a ha.1) aux_lem_26010] at h4
      have h5 := (aux_sym_6678 m1 pb (h2 hw) h4).2.1
      simp only [Matrix.mul_zero, smul_zero, sub_zero, add_zero, zero_smul] at h5
      exact (aux_eq_lem_16085 (aux_sym_2003.1 a ha.1) x v).trans (neg_eq_zero.2 (aux_sym_6589.2 _ h5))⟩, fun x hx y hy => aux_sym_1764 x hx.1 y hy.1⟩
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 true _ _ _ tr
  have le : mk true (aux_decl_421 𝔮 ⊓ 𝔷) (aux_decl_233 𝔮 ⊓ (aux_sym_165 g r ℚ).orthogonal (aux_decl_233 𝔟)) L ≤ 𝔮 := fun A hA => by
    obtain ⟨c, hc, a, ha, v, aux_sym_6589, S, hS, e⟩ := (hm A).1 hA
    exact eq.ge ((((m1 g r).2.2.2 true _ _ _ aux_sym_2003).1 A).2 ⟨c, hc, a, ha.1, v, aux_sym_6589.1, S, L2 hS, e⟩)
  have hw' := mem_of_submodule_lem_47 m1 tr true
  have aux_sym_5150 := fun T h => ((aux_sym_6905 g r T h).2.1 _ _ _ tr).1.2
  clear hm
  generalize mk true (aux_decl_421 𝔮 ⊓ 𝔷) (aux_decl_233 𝔮 ⊓ (aux_sym_165 g r ℚ).orthogonal (aux_decl_233 𝔟)) L = h_step_15204 at *
  refine ⟨h_step_15204, L ⊓ aux_decl_287 𝔟, le_inf L1 h_step_19864, ⟨⟨h1, h2, le, fun A hA => ?_⟩, fun T h => ?_⟩, aux_sym_3740⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 _ A).1 hA
    exact ⟨(aux_iff_lem_1600 m1).1 (e2.ge hS.1), (aux_iff_lem_1600 m1).1 hS.2⟩
  obtain ⟨a0, a1, a2⟩ := ((aux_sym_6905 g r T h.1).2.1 _ _ _ aux_sym_2003).1.1 (eq ▸ h :)
  obtain ⟨τ', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := ht _ (gb T h).1.1
  obtain ⟨x, hx, v', hv', ev⟩ := Submodule.mem_sup.1 (of_matrix_submodule_lem_6 ℝ (A := aux_decl_233 𝔟) (B := aux_decl_233 𝔮 ⊓ (aux_sym_165 g r ℚ).orthogonal (aux_decl_233 𝔟))
    (by rw [inf_comm, ← sup_inf_assoc_of_le _ aux_sym_4613, cp.sup_eq_top, top_inf_eq]) a1)
  obtain ⟨s', hs', y, hy, aux_sym_4847⟩ := Submodule.mem_sup.1 (of_matrix_submodule_lem_6 ℂ aux_sym_6390 a2)
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046, -⟩ := (aux_sym_9946 g r).2.1 τ' aux_sym_8407.1 v' s' (aux_lem_6210 ℂ tr.2.1 _ hs')
  have d1 : aux_sym_7570 h_step_15204 (aux_sym_283 τ' v' s') := aux_sym_5150 _ c1 (by
    rw [c2, aux_sym_10146, aux_sym_10046]
    refine ⟨⟨aux_sym_8407.1, tr.1, ?_⟩, hv', hs'⟩
    have := (aux_sym_3490 g).1 {aux_decl_421 𝔮, 𝔷}
    rw [sInf_pair, iInf_pair] at this
    rw [this]
    exact ⟨sub_add_cancel (aux_sym_822 τ') (aux_sym_822 (aux_sym_358 T)) ▸ (aux_sym_4713 (aux_decl_421 𝔮)).add_mem (le_of_matrix_submodule_lem_2 ℝ (A := (aux_decl_421 𝔟).toSubmodule) aux_sym_7842 aux_sym_8407.2)
      a0.2.2, (aux_sym_619 _).2 aux_sym_6691⟩)
  have d2 : aux_sym_283 τ' v' s' ∈ aux_sym_179 𝔟 T := by
    rw [(gb T h).2]
    refine ⟨c1, c2.symm ▸ aux_sym_8407, ?_, ?_⟩
    · rw [aux_sym_10146, ← ev, sub_add_cancel_right]
      exact neg_mem hx
    · rw [aux_sym_10046, ← aux_sym_4847, sub_add_cancel_left]
      exact neg_mem hy
  have d3 := ((aux_sym_5558 g r _ _ (((aux_sym_8362 g r).2.2 _ c1).2.2.1 _ d1).1).2.2.2.1 𝔟 ((aux_sym_5558 g r 𝔟 T (nb T h)).2.1 _ d2).1).1
  have aux_sym_5663 := (((aux_sym_6905 g r _ c1).2.2.1 _ d3.2.1 ((LieSubalgebra.mem_normalizer_iff _ _).2 fun A hA =>
    ⟨(h_step_15204.mem_normalizer_iff _).1 hw' A hA.1, (𝔟.mem_normalizer_iff _).1 (h2 hw) A hA.2⟩)).2.2.2 d3).2.2
  have f1 : aux_decl_233 (h_step_15204 ⊓ 𝔟) = ⊥ := eq_bot_iff.2 fun v aux_sym_6589 => cp.disjoint.le_bot
    ⟨(aux_iff_lem_2098 m1).2 ((aux_iff_lem_2098 m1).1 aux_sym_6589).2, (e1.le ((aux_iff_lem_2098 m1).2 ((aux_iff_lem_2098 m1).1 aux_sym_6589).1)).2⟩
  have f2 : aux_decl_287 (h_step_15204 ⊓ 𝔟) = L ⊓ aux_decl_287 𝔟 := Submodule.ext fun S => by
    rw [← e2, Submodule.mem_inf, aux_iff_lem_1600 m1, aux_iff_lem_1600 m1, aux_iff_lem_1600 m1, LieSubalgebra.mem_inf]
  rw [f1, f2, c2, finrank_bot, aux_eq_zero_lem_206 l1 aux_sym_8407.1 fun A hA => by
    have := (aux_iff_lem_178 m1 d3.2.1).1 hA
    exact aux_sym_5404 A ((aux_iff_lem_178 m1 pb).2 this.2) ((aux_sym_7014 A).1 (e0.le ((aux_iff_lem_178 m1 d1.2.1).2 this.1)).2)] at aux_sym_5663
  exact ⟨_, d2, d1, by omega⟩

theorem aux_sym_120 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_3490 : aux_sym_1764) (t0 : aux_sym_8380) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_4723 : auxDef_8349)
    (aux_sym_6905 : finrankComplexDef_5) (aux_sym_5558 : auxDef_2417) : SL := by
  intro g r 𝔮 𝔟 𝔲 T hA h1 h2 h3
  obtain ⟨⟨v₀, s₀, hs, hw⟩, -⟩ := aux_sym_6905 g r T hA.1
  have aux_sym_9366 := aux_lem_23128 aux_sym_1112 (one_mem _) v₀ hs
  have hu := det_lem_19 aux_sym_9366
  obtain ⟨pq', aux_sym_1945, -, aux_sym_10106⟩ := aux_sym_4723 g r _ aux_sym_9366
  obtain ⟨h_step_41492, aux_sym_8218⟩ := exists_of_det_lem_2 hu 𝔮
  obtain ⟨h_step_10040, aux_sym_3044⟩ := exists_of_det_lem_2 hu 𝔟
  have A1 := ((aux_sym_10106 _ _ aux_sym_8218).2.2 T hA.1).2.1 hA
  obtain ⟨h_step_7430, aux_sym_2540, aux_sym_5336, ⟨⟨-, -, aux_sym_5555, aux_sym_3657⟩, aux_sym_9236⟩, aux_sym_4183⟩ := aux_le_lem_2618 l1 aux_sym_3490 t0 m1 aux_sym_9946 aux_sym_8362 aux_sym_6905 aux_sym_5558 A1
    (((aux_sym_8362 g r).2.2 _ A1.1).2.1 _ A1.2.2 hw) ((iff_of_det_lem_3 hu aux_sym_3044 aux_sym_8218).1 h1) ((iff_of_det_lem_3 hu aux_sym_8218 (aux_lem_9751 hu aux_sym_3044)).1 h2)
    ((iff_of_det_lem_3 hu (aux_sym_1945 𝔲) aux_sym_3044).1 h3)
  obtain ⟨𝔨, aux_sym_3549⟩ := aux_exists_lem_379 hu h_step_7430
  have ci : aux_sym_8668 (aux_sym_175 1 v₀ s₀) (𝔨 ⊓ 𝔟) (h_step_7430 ⊓ h_step_10040) := fun A => and_congr (aux_sym_3549 A) (aux_sym_3044 A)
  refine ⟨𝔨, aux_sym_2540, aux_sym_5336, ⟨⟨h1, h2, (iff_of_det_lem_3 hu aux_sym_3549 aux_sym_8218).2 aux_sym_5555, (iff_of_det_lem_3 hu (aux_sym_1945 aux_sym_2540) ci).2 aux_sym_3657⟩, fun T h => ?_⟩,
    fun hP => aux_sym_4183 fun x hx y hy => ?_⟩
  · obtain ⟨X, a1, a2, a3⟩ := aux_sym_9236 _ (((aux_sym_10106 _ _ aux_sym_8218).2.2 T h.1).2.1 h)
    rw [← ((aux_sym_10106 _ _ aux_sym_3044).2.2 T h.1).2.2.1] at a1
    obtain ⟨T', a1, rfl⟩ := a1
    have aux_sym_6438 := (((aux_sym_4723 g r _ pq').2.2.2 _ _ (aux_lem_2776 hu aux_sym_3549)).2.2 _ a2.1).2.1 a2
    have aux_sym_6135 := aux_eq_lem_14895 aux_sym_1247 aux_sym_3185 aux_sym_4723 pq' a1.1
    rw [nonsing_inv_nonsing_inv _ hu] at aux_sym_6135
    exact ⟨T', a1, aux_sym_6135 ▸ aux_sym_6438, ((aux_sym_10106 _ _ ci).2.2 T' a1.1).2.2.2.symm.trans a3⟩
  · have aux_sym_1749 : ∀ x ∈ aux_decl_233 h_step_41492, ∃ S, aux_sym_241 0 0 x S ∈ 𝔮 := fun x hx => by
      obtain ⟨v', S', aux_sym_8407, -, aux_sym_6691⟩ := aux_decl_16 m1 aux_sym_1112 (one_mem _) v₀ hs hA.2.1 aux_sym_8218 ((aux_iff_lem_2098 m1).1 hx)
      rw [(aux_sym_6691 rfl rfl).1, Matrix.mul_zero, Matrix.zero_mul, inv_one, Matrix.one_mul] at aux_sym_8407
      exact ⟨S', aux_sym_8407⟩
    obtain ⟨S, hS⟩ := aux_sym_1749 x hx
    obtain ⟨S', hS'⟩ := aux_sym_1749 y hy
    obtain ⟨Z, aux_sym_5944, e⟩ := ((m1 g r).2.2.1 𝔲 _).1 (hP _ hS _ hS' (aux_lem_24205 _ _) (aux_lem_24205 _ _)
      ((m1 g r).1 ℚ 0 0 0 0 0 x x S S).2.2.1 ((m1 g r).1 ℚ 0 0 0 0 0 y y S' S').2.2.1)
    have := ((aux_lem_4175 _ _ _ _ _ _ _ _ m1).1 ((aux_lem_16282 0 0 x y S S' m1 aux_lem_26010 aux_lem_26010).symm.trans e)).2.2.2
    simp only [mul_zero, zero_smul, add_zero, sub_zero] at this
    exact this ▸ aux_sym_5944

end aux_sym_2832.aux_sym_6390
