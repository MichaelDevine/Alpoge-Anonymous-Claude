import Proofs.Convex.ConvexMatrixDet2

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_10416.T
open Matrix Complex aux_sym_9078
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g r : ℕ}

theorem aux_sym_1751 (A B : AuxNs196 G ℚ) : toC (A * B) = toC A * toC B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem aux_eq_lem_3985 : toC (1 : AuxNs196 G ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem aux_sym_2869 (A B : AuxNs196 G ℤ) : aux_sym_345 (A * B) = aux_sym_345 A * aux_sym_345 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem aux_eq_lem_9282 : aux_sym_345 (1 : AuxNs196 G ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem aux_sym_324 (T : aux_sym_3628 G) : complexDef_601 1 T = T := by
  rw [complexDef_601, show (1 : AuxNs196 G ℚ).map (Rat.cast : ℚ → ℂ) = fromBlocks 1 0 0 1 from aux_eq_lem_3985.trans fromBlocks_one.symm,
    toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp
theorem aux_decl_16 {M : Type} [Monoid M] {a b : M} (h : b * a = 1) (A : M) : b * (a * A * b) * a = A := by
  rw [← mul_assoc, ← mul_assoc, h, one_mul, mul_assoc, h, mul_one]
theorem aux_sym_828 {M : Type} [Monoid M] {a b : M} (h : b * a = 1) (A B : M) : a * A * b * (a * B * b) = a * (A * B) * b := by
  rw [mul_assoc (a * A), ← mul_assoc b, ← mul_assoc b, h, one_mul, ← mul_assoc, mul_assoc a]

theorem mem_of_submodule_lem_117 {K : Type} [Field K] {s : Set (AuxNs196 G K)} {U : Submodule K (AuxNs196 G K)} (a b : AuxNs196 G K)
    (h : ∀ A ∈ s, a * A * b ∈ U) {X : AuxNs196 G K} (hX : X ∈ Submodule.span K s) : a * X * b ∈ U :=
  (Submodule.span_le (p := U.comap (LinearMap.mulLeftRight K (a, b)))).2 h hX

theorem mem_of_complex_lem_102 {𝔩 h_step_24355 : Lie G} {a b : AuxNs196 G ℚ} (h : ∀ A ∈ 𝔩, a * A * b ∈ h_step_24355) {X : AuxNs196 G ℂ} (hX : X ∈ aux_sym_13 𝔩) :
    toC a * X * toC b ∈ aux_sym_13 h_step_24355 := mem_of_submodule_lem_117 _ _ (by
  rintro _ ⟨A, hA, rfl⟩
  exact Submodule.subset_span ⟨_, h A hA, by rw [aux_sym_1751, aux_sym_1751]⟩) hX

theorem aux_eq_lem_9145 {α : AuxNs196 (g + r) ℚ} (h : aux_decl_405 α) : aux_decl_405 α⁻¹ ∧ α * α⁻¹ = 1 ∧ α⁻¹ * α = 1 := by
  have h1 := SymplecticGroup.symplectic_det h.1
  refine ⟨⟨?_, fun j => ?_⟩, mul_nonsing_inv _ h1, nonsing_inv_mul _ h1⟩
  · exact SymplecticGroup.coe_inv' (⟨α, h.1⟩ : symplecticGroup (Fin (g + r)) ℚ) ▸ Subtype.property _
  · conv_lhs => rw [← h.2 j, mulVec_mulVec, nonsing_inv_mul _ h1, one_mulVec]

theorem aux_lem_9487 {α A : AuxNs196 (g + r) ℚ} (h : aux_decl_405 α) (hA : auxDef_2505 A) : auxDef_2505 (α * A * α⁻¹) := by
  obtain ⟨h1, h2, -⟩ := aux_eq_lem_9145 h
  obtain ⟨h3, c, h4⟩ := hA
  refine ⟨?_, c, fun j => by rw [← mulVec_mulVec, ← mulVec_mulVec, h1.2, h4, mulVec_smul, h.2]⟩
  have h5 := SymplecticGroup.mem_iff'.1 h.1
  have aux_sym_10106 : αᵀ * J (Fin (g + r)) ℚ = J (Fin (g + r)) ℚ * α⁻¹ := by
    conv_rhs => rw [← h5, mul_assoc, h2, mul_one]
  have h7 : J (Fin (g + r)) ℚ * α = α⁻¹ᵀ * J (Fin (g + r)) ℚ := by
    conv_rhs => rw [← h5, mul_assoc, ← mul_assoc, ← transpose_mul, h2, transpose_one, one_mul]
  have h_step_21241 := congrArg (fun X => α⁻¹ᵀ * X * α⁻¹) h3
  simp only [mul_add, add_mul, mul_zero, zero_mul] at h_step_21241
  rw [aux_sym_2941, transpose_mul, transpose_mul, mul_assoc, mul_assoc, aux_sym_10106, ← mul_assoc (J _ _), ← mul_assoc (J _ _), h7, ← h_step_21241]
  simp only [mul_assoc]

theorem aux_decl_336 {A : AuxNs196 G ℂ} (h : A.det ≠ 0) (B : Matrix (aux_sym_6975 G) (Fin G) ℂ) : A⁻¹ * (A * B) = B ∧ A * (A⁻¹ * B) = B := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ h.isUnit, mul_nonsing_inv _ h.isUnit, Matrix.one_mul]
  exact ⟨rfl, rfl⟩

theorem eq_of_det_complex_lem_3 {T T' : aux_sym_3628 (g + r)} (h : (aux_sym_7649 T).det ≠ 0) (h' : (aux_sym_7649 T').det ≠ 0) {a : AuxNs196 (g + r) ℂ}
    (H : aux_sym_8744 T' * a = a * aux_sym_8744 T) : ∃ Y : aux_sym_3628 (g + r), a * aux_sym_1179 T = aux_sym_1179 T' * Y := by
  have h1 : ∀ T : aux_sym_3628 (g + r), aux_sym_1179 T = aux_sym_7649 T * fromRows (1 : aux_sym_3628 (g + r)) (0 : aux_sym_3628 (g + r)) := fun T => by
    rw [aux_sym_7649, fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have h2 : aux_sym_8744 T * aux_sym_1179 T = I • aux_sym_1179 T := by
    rw [aux_sym_8744, h1, Matrix.mul_assoc, (aux_decl_336 h _).1, Matrix.mul_assoc, ← Matrix.mul_smul]
    congr 1
    ext (i | i) j <;> simp [fromBlocks_mul_fromRows]
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (aux_sym_6975 (g + r)) (Fin (g + r)) ℂ, a * aux_sym_1179 T = aux_sym_7649 T' * Y := ⟨_, (aux_decl_336 h' _).2.symm⟩
  have h3 : (fromBlocks (I • 1) 0 0 (-I • 1) : AuxNs196 (g + r) ℂ) * Y = I • Y := by
    have := congrArg (· * aux_sym_1179 T) H
    simp only [Matrix.mul_assoc] at this
    rw [h2, Matrix.mul_smul, hY, aux_sym_8744, Matrix.mul_assoc, (aux_decl_336 h' _).1, Matrix.mul_assoc,
      ← Matrix.mul_smul] at this
    rw [← (aux_decl_336 h' (I • Y)).1, ← this, (aux_decl_336 h' _).1]
  refine ⟨Y.toRows₁, ?_⟩
  have h4 : Y.toRows₂ = 0 := by
    rw [← fromRows_toRows Y, fromBlocks_mul_fromRows] at h3
    ext i j
    have := congrFun (congrFun h3 (.inr i)) j
    simpa [neg_eq_iff_add_eq_zero, ← two_mul] using this
  rw [hY, h1, Matrix.mul_assoc, fromRows_mul, Matrix.one_mul, Matrix.zero_mul, ← h4, fromRows_toRows]

theorem aux_le_lem_9829 {T T' : aux_sym_3628 (g + r)} (h : (aux_sym_7649 T).det ≠ 0) (h' : (aux_sym_7649 T').det ≠ 0) {a b : AuxNs196 (g + r) ℚ} (aux_sym_1303 : a * b = 1)
    (H : aux_sym_8744 T' * toC a = toC a * aux_sym_8744 T) (H' : aux_sym_8744 T * toC b = toC b * aux_sym_8744 T') {𝔩 h_step_24355 : Lie (g + r)}
    (hl : ∀ A ∈ h_step_24355, b * A * a ∈ 𝔩) : aux_sym_5355 h_step_24355 T' ≤ aux_sym_5355 𝔩 T := by
  obtain ⟨Y, hY⟩ := eq_of_det_complex_lem_3 h h' H
  obtain ⟨Y', hY'⟩ := eq_of_det_complex_lem_3 h' h H'
  obtain ⟨k, hk⟩ : ∃ k : aux_sym_3628 (g + r), aux_sym_9036 T' * toC a = k * aux_sym_9036 T := by
    have h1 : aux_sym_9036 T' * toC a * aux_sym_1179 T = 0 := by
      rw [Matrix.mul_assoc, hY, ← Matrix.mul_assoc, aux_sym_9036, aux_sym_1179, fromCols_mul_fromRows]; simp
    generalize aux_sym_9036 T' * toC a = M at h1
    refine ⟨M.toCols₁, ?_⟩
    rw [← fromCols_toCols M, aux_sym_1179, fromCols_mul_fromRows, Matrix.mul_one] at h1
    rw [aux_sym_9036, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← eq_neg_of_add_eq_zero_right h1, fromCols_toCols]
  refine le_trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
    (Submodule.finrank_map_le (LinearMap.mulLeftRight ℂ (k, Y')) _)
  rintro _ ⟨A, hA, rfl⟩
  refine ⟨_, Submodule.subset_span ⟨_, hl A hA, rfl⟩, ?_⟩
  show k * (aux_sym_9036 T * toC (b * A * a) * aux_sym_1179 T) * Y' = aux_sym_9036 T' * toC A * aux_sym_1179 T'
  conv_rhs => rw [← aux_decl_16 aux_sym_1303 A, aux_sym_1751, aux_sym_1751, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hk, Matrix.mul_assoc _ (toC b), hY']
  simp only [Matrix.mul_assoc]

theorem aux_mem_lem_703 (h5 : finrankComplexIInfDef) {T T' : aux_sym_3628 (g + r)} (hT : T' ∈ aux_sym_10858 g r) {a b : AuxNs196 (g + r) ℚ} (aux_sym_1303 : a * b = 1)
    (aux_sym_10261 : b * a = 1) (H : aux_sym_8744 T = toC b * aux_sym_8744 T' * toC a) {𝔲 : Sub r} (hu : ∀ A ∈ aux_decl_215 g 𝔲, a * A * b = A) :
    ∀ A ∈ aux_sym_2974 𝔲 T, a * A * b ∈ aux_sym_2974 𝔲 T' := by
  let 𝔨 : Lie (g + r) :=
    { (aux_sym_2974 𝔲 T').toSubmodule.comap (LinearMap.mulLeftRight ℚ (a, b)) with
      lie_mem' := fun {A B} (hA : a * A * b ∈ aux_sym_2974 𝔲 T') (hB : a * B * b ∈ aux_sym_2974 𝔲 T') => by
        have := (aux_sym_2974 𝔲 T').lie_mem hA hB
        rw [Ring.lie_def, aux_sym_828 aux_sym_10261, aux_sym_828 aux_sym_10261, ← sub_mul, ← mul_sub] at this
        exact this }
  refine (sup_le (sInf_le ?_) fun A hA => ?_ : aux_sym_2974 𝔲 T ≤ 𝔨)
  · show aux_sym_8744 T ∈ aux_sym_13 𝔨
    rw [H]
    refine mem_of_complex_lem_102 (fun A hA => ?_) ((h5 g r).2.2 T' hT).1.2.2
    show a * (b * A * a) * b ∈ aux_sym_2974 𝔲 T'
    rw [aux_decl_16 aux_sym_1303]
    exact (le_sup_left : aux_decl_364 T' ≤ _) hA
  · show a * A * b ∈ aux_sym_2974 𝔲 T'
    rw [hu A hA]
    exact (le_sup_right : aux_decl_215 g 𝔲 ≤ _) hA

theorem aux_lem_9072 (h1 : auxDef_11792) (h2 : auxDef_12460) (h4 : auxDef_11251) (h5 : finrankComplexIInfDef) : auxDef_8349 := by
  intro g r α hα
  obtain ⟨hβ, aux_sym_1303, aux_sym_10261⟩ := aux_eq_lem_9145 hα
  have aux_sym_2863 : toC α * toC α⁻¹ = 1 := by rw [← aux_sym_1751, aux_sym_1303, aux_eq_lem_3985]
  have aux_sym_1006 : toC α⁻¹ * toC α = 1 := by rw [← aux_sym_1751, aux_sym_10261, aux_eq_lem_3985]
  have hg : ∀ T ∈ aux_sym_10858 g r, complexDef_601 α T ∈ aux_sym_10858 g r ∧ aux_sym_8744 (complexDef_601 α T) = toC α * aux_sym_8744 T * toC α⁻¹ := fun T hT =>
    ⟨((h4 g r T hT).2.2.2 α hα).1, by rw [((h4 g r T hT).2.2.2 α hα).2.1, inv_eq_right_inv aux_sym_2863]⟩
  obtain ⟨γ, hγ, b, c, -, he⟩ := (((h2 g r).1 ℚ).1 α).1 hα
  have h_step_16731 := (((h2 g r).1 ℚ).2.2 γ hγ b c).2.2
  rw [← he] at h_step_16731
  have hu : ∀ 𝔲 : Sub r, ∀ A ∈ aux_decl_215 g 𝔲, α * A * α⁻¹ = A := fun 𝔲 A hA => by
    obtain ⟨S, -, rfl⟩ := ((h1 g r).2.2.1 𝔲 A).1 hA
    rw [h_step_16731 0 0 0 S (by simp [aux_sym_2941]), mul_assoc, aux_sym_1303, mul_one]
    simp [aux_sym_6869]
  have hu' : ∀ 𝔲 : Sub r, ∀ A ∈ aux_decl_215 g 𝔲, α⁻¹ * A * α = A := fun 𝔲 A hA => by
    conv_lhs => rw [← hu 𝔲 A hA, aux_decl_16 aux_sym_10261]
  have hp : ∀ A, auxDef_2505 A → aux_sym_8626 (α * A * α⁻¹) = γ * aux_sym_8626 A * γ⁻¹ := by
    rintro A ⟨a1, t, a2⟩
    obtain ⟨a, v, S, a3, -, rfl⟩ := ((h1 g r).2.1 ℚ A (-t)).1 ⟨a1, by simpa using a2⟩
    rw [h_step_16731 _ a v S a3, mul_assoc, aux_sym_1303, mul_one, ((h1 g r).1 ℚ _ 0 0 _ 0 _ 0 _ 0).2.2.1,
      ((h1 g r).1 ℚ _ 0 0 _ 0 _ 0 _ 0).2.2.1]
  have aux_sym_4629 : ∀ 𝔩 h_step_24355 : Lie (g + r), aux_sym_8668 α 𝔩 h_step_24355 ↔ (∀ A ∈ 𝔩, α * A * α⁻¹ ∈ h_step_24355) ∧ ∀ A ∈ h_step_24355, α⁻¹ * A * α ∈ 𝔩 :=
    fun 𝔩 h_step_24355 => ⟨fun h => ⟨fun A hA => (h A).1 hA, fun A hA => (h _).2 ((aux_decl_16 aux_sym_1303 A).symm ▸ hA)⟩,
      fun h A => ⟨h.1 A, fun hA => aux_decl_16 aux_sym_10261 A ▸ h.2 _ hA⟩⟩
  refine ⟨hβ, fun 𝔲 => (aux_sym_4629 _ _).2 ⟨fun A hA => (hu 𝔲 A hA).symm ▸ hA, fun A hA => (hu' 𝔲 A hA).symm ▸ hA⟩,
    fun 𝔲 T hT => (aux_sym_4629 _ _).2 ⟨aux_mem_lem_703 h5 (hg T hT).1 aux_sym_1303 aux_sym_10261 (by rw [(hg T hT).2, aux_decl_16 aux_sym_1006]) (hu 𝔲),
      aux_mem_lem_703 h5 hT aux_sym_10261 aux_sym_1303 (hg T hT).2 (hu' 𝔲)⟩, fun 𝔩 h_step_24355 hc => ?_⟩
  obtain ⟨c1, c2⟩ := (aux_sym_4629 _ _).1 hc
  have par : (∀ A ∈ 𝔩, auxDef_2505 A) → ∀ A ∈ h_step_24355, auxDef_2505 A := fun h A hA => aux_decl_16 aux_sym_1303 A ▸ aux_lem_9487 hα (h _ (c2 A hA))
  refine ⟨?_, fun A hA hP => ⟨c1 A hA.1, ?_⟩, fun T hT => ⟨fun h => ⟨(hg T hT).1, par h.2.1, fun A hA => ?_⟩,
    fun h => ⟨(hg T hT).1, par h.2.1, (hg T hT).2 ▸ mem_of_complex_lem_102 c1 h.2.2⟩, Set.Subset.antisymm ?_ fun T' hT' => ?_, ?_⟩⟩
  · rintro δ rfl N ⟨δ', d1, d2⟩
    obtain ⟨P, hP⟩ := (h2 g r).2.1
    have d3 : AuxNs3229 δ := fun j => funext fun i => by
      have := congrFun (hα.2 j) i
      simp only [low, mulVec_single_one, col_apply, aux_sym_345, map_apply, Pi.single_apply] at this ⊢
      exact_mod_cast this
    have aux_sym_5663 : aux_sym_345 δ⁻¹.1 = (aux_sym_345 δ.1)⁻¹ := (inv_eq_right_inv (by
      rw [← aux_sym_2869, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, aux_eq_lem_9282])).symm
    refine ⟨δ' * δ⁻¹, (hP _).1 (mul_mem ((hP _).2 d1) (inv_mem ((hP _).2 d3))), fun A hA => ?_⟩
    rw [← aux_decl_16 aux_sym_1303 A]
    refine mem_of_submodule_lem_117 _ _ ?_ (d2 (c2 A hA))
    rintro A ⟨a1, B, a2, a3⟩
    refine Submodule.subset_span ⟨c1 A a1, B, a2, ?_⟩
    rw [_root_.mul_inv_rev, inv_inv, Submonoid.coe_mul, Submonoid.coe_mul, aux_sym_2869, aux_sym_2869, aux_sym_5663, a3, ← mul_assoc,
      mul_assoc (aux_sym_345 δ'.1) _ (_ * _), mul_assoc (aux_sym_345 δ'.1) (_ * _), aux_decl_16 aux_sym_10261]
  · rw [hp A (hP A hA.1)]
    refine mem_of_submodule_lem_117 _ _ ?_ hA.2
    rintro _ ⟨A, hA, B, hB, rfl⟩
    refine Submodule.subset_span ⟨_, c1 A hA, _, c1 B hB, ?_⟩
    rw [aux_sym_828 aux_sym_10261, aux_sym_828 aux_sym_10261, ← sub_mul, ← mul_sub, hp _ (hP (A * B - B * A) (𝔩.lie_mem hA hB))]
  · have := mem_of_complex_lem_102 c1 (h.2.2 _ (c2 A hA))
    rwa [mul_sub, sub_mul, ← aux_sym_828 aux_sym_1006, ← aux_sym_828 aux_sym_1006, ← (hg T hT).2, ← aux_sym_1751, ← aux_sym_1751, aux_decl_16 aux_sym_1303] at this
  · rintro _ ⟨T', hT', rfl⟩
    refine ⟨(hg T' hT'.1).1, ?_⟩
    rw [(hg T' hT'.1).2, (hg T hT).2, ← sub_mul, ← mul_sub]
    exact mem_of_complex_lem_102 c1 hT'.2
  · obtain ⟨a1, a2, a3⟩ := (h4 g r T' hT'.1).2.2.2 _ hβ
    refine ⟨_, ⟨a1, ?_⟩, by rw [← a3 α hα, aux_sym_1303, aux_sym_324]⟩
    have := mem_of_complex_lem_102 c2 hT'.2
    rwa [mul_sub, sub_mul, (hg T hT).2, aux_decl_16 aux_sym_1006, ← inv_eq_right_inv aux_sym_1006, ← a2] at this
  · have a1 := (h4 g r T hT).1
    have a2 := (h4 g r _ (hg T hT).1).1
    have a3 : aux_sym_8744 (complexDef_601 α T) * toC α = toC α * aux_sym_8744 T := by rw [(hg T hT).2, mul_assoc, aux_sym_1006, mul_one]
    have aux_sym_6438 : aux_sym_8744 T * toC α⁻¹ = toC α⁻¹ * aux_sym_8744 (complexDef_601 α T) := by
      rw [(hg T hT).2, ← mul_assoc, ← mul_assoc, aux_sym_1006, one_mul]
    exact le_antisymm (aux_le_lem_9829 a1 a2 aux_sym_1303 a3 aux_sym_6438 c2) (aux_le_lem_9829 a2 a1 aux_sym_10261 aux_sym_6438 a3 c1)

end aux_sym_2832.aux_sym_10416.T
