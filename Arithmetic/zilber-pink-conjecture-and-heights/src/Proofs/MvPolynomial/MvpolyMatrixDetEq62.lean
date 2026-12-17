import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDetDefs4
import Proofs.Matrix.MatrixDetLinearMap13
import Proofs.MvPolynomial.MvpolyPolyMatrix79
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_eq_lem_2925 {g r : ℕ} {R : Type} [Field R] (x y : aux_sym_8656 g r R) : aux_sym_6869 x (y - x) = aux_sym_6869 x y := by
  simp only [aux_sym_6869, transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
  abel

theorem complex_of_matrix_lem_11 {m n : Type} {L : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℝ} (h : x ∈ aux_sym_9204 ℝ L) : aux_sym_267 x ∈ aux_sym_9204 ℂ L := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    exact Submodule.subset_span ⟨a, ha, by ext i j; simp [aux_sym_267]⟩
  | zero => exact (show aux_sym_267 (0 : Matrix m n ℝ) = 0 by ext i j; simp [aux_sym_267]) ▸ Submodule.zero_mem _
  | add y z _ _ hy hz => exact (show aux_sym_267 y + aux_sym_267 z = aux_sym_267 (y + z) by ext i j; simp [aux_sym_267]) ▸ Submodule.add_mem _ hy hz
  | smul t y _ hy => exact (show (t : ℂ) • aux_sym_267 y = aux_sym_267 (t • y) by ext i j; simp [aux_sym_267]) ▸ Submodule.smul_mem _ _ hy

theorem aux_eq_lem_12640 {G : ℕ} (γ : aux_sym_5458 G) : aux_sym_345 γ.1 * aux_sym_345 γ⁻¹.1 = 1 := by
  have : (γ.1 * γ⁻¹.1).map (Int.castRingHom ℚ) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [Matrix.map_mul] at this
  exact this
theorem aux_eq_lem_16242 {G : ℕ} (γ : aux_sym_5458 G) : (aux_sym_345 γ.1)⁻¹ = aux_sym_345 γ⁻¹.1 := Matrix.inv_eq_right_inv (aux_eq_lem_12640 γ)

theorem aux_lem_9487 {g r : ℕ} {β β' Y : AuxNs196 (g + r) ℚ} (h : aux_decl_405 β) (h' : aux_decl_405 β') (hb : β * β' = 1) (hY : auxDef_2505 Y) :
    auxDef_2505 (β * Y * β') := by
  obtain ⟨h1, c, h2⟩ := hY
  refine ⟨?_, c, fun j => by rw [← mulVec_mulVec, ← mulVec_mulVec, h'.2, h2, mulVec_smul, h.2]⟩
  have aux_sym_5952 := SymplecticGroup.mem_iff'.1 h.1
  have e1 : βᵀ * J (Fin (g + r)) ℚ = J (Fin (g + r)) ℚ * β' := by
    conv_rhs => rw [← aux_sym_5952, Matrix.mul_assoc, hb, Matrix.mul_one]
  have e2 : J (Fin (g + r)) ℚ * β = β'ᵀ * J (Fin (g + r)) ℚ := by
    conv_rhs => rw [← aux_sym_5952, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hb, transpose_one, Matrix.one_mul]
  unfold aux_sym_2941 at h1 ⊢
  calc _ = β'ᵀ * Yᵀ * (βᵀ * J _ ℚ) + J _ ℚ * β * Y * β' := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = β'ᵀ * (Yᵀ * J _ ℚ + J _ ℚ * Y) * β' := by
        rw [e1, e2]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]

section
variable {g r : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (aux_sym_953 (g + r) d e)}
  {Γ : Subgroup (aux_sym_5458 (g + r))}
def aux_sym_4952 (X : MvpolySubgroupComplexStruct h S Γ g r) (x : complexDef_360 (g + r)) : aux_sym_3628 (g + r) := aux_sym_283 (sym (X.pr x)) (X.v x) (aux_sym_267 (X.s₁ x) + I • aux_sym_267 (X.s₂ x))
def AuxNs223 (X : MvpolySubgroupComplexStruct h S Γ g r) (v : aux_sym_8656 g r ℚ) (s : AuxNs4330 r ℚ) : Prop := s.IsSymm ∧
  (∀ p ∈ S, sym p.2.1 = complexDef_601 (aux_sym_175 1 v s) (aux_sym_4952 X p.2.1)) ∧
    ∀ γ : Γ, aux_sym_345 γ.1.1 * aux_sym_175 1 v s = aux_sym_175 1 v s * aux_sym_175 (aux_sym_2041 ℚ (X.π γ)) (X.b γ) (X.c γ)
theorem aux_lem_16746 (X : MvpolySubgroupComplexStruct h S Γ g r) {p : aux_sym_953 (g + r) d e} (hp : p ∈ S) :
    (aux_sym_267 (X.s₁ p.2.1) + I • aux_sym_267 (X.s₂ p.2.1)).IsSymm :=
  ((X.ran p hp).2.2.2.1.map _).add (((X.ran p hp).2.2.2.2.map _).smul I)
theorem aux_lem_23128 (aux_sym_7937 : auxDef_12460) (v : aux_sym_8656 g r ℚ) {s : AuxNs4330 r ℚ} (hs : s.IsSymm) : aux_decl_405 (aux_sym_175 1 v s) :=
  (((aux_sym_7937 g r).1 ℚ).1 _).2 ⟨1, one_mem _, v, s, hs, rfl⟩

theorem aux_exists_lem_446 (aux_sym_1247 : AuxNs459) (h_step_13451 : auxDef_11792) (aux_sym_7937 : auxDef_12460) (h_step_42815 : auxDef_13014) (aux_sym_4137 : auxDef_11251) {X Y : MvpolySubgroupComplexStruct h S Γ g r} {v v₀ : aux_sym_8656 g r ℚ}
    {s : AuxNs4330 r ℚ} (hT : aux_sym_1065 X Y v₀) (hF : AuxNs223 X v s) : ∃ v' s', AuxNs223 Y v' s' := by
  have hmul := ((aux_sym_7937 g r).1 ℚ).2.2
  have e0 := (hmul 1 (one_mem _) v s).2.1 1 v₀ 0
  rw [Matrix.mul_one] at e0
  have hpr : Y.pr = X.pr := congrArg AuxStruct325.pr hT.1
  have hπ : Y.π = X.π := congrArg AuxStruct325.π hT.1
  refine ⟨v + (1 : AuxNs196 g ℚ) * v₀, s + 0 + (2 : ℚ)⁻¹ • aux_sym_6869 v ((1 : AuxNs196 g ℚ) * v₀),
    (hF.1.add isSymm_zero).add (((h_step_13451 g r).1 ℚ 0 0 0 0 0 v ((1 : AuxNs196 g ℚ) * v₀) 0 0).2.2.2.1.smul _),
    fun p hp => ?_, fun γ => ?_⟩
  · obtain ⟨hm, -, -, -, hact⟩ := (h_step_42815 g r).2.1 _ (Y.aux_sym_5420 p hp).2 (Y.v p.2.1) _ (aux_lem_16746 Y hp)
    rw [← e0, aux_sym_4952, ((aux_sym_4137 g r _ hm).2.2.2 _ (aux_lem_23128 aux_sym_7937 v₀ isSymm_zero)).2.2 _ (aux_lem_23128 aux_sym_7937 v hF.1),
      hact 1 (one_mem _) v₀ 0 isSymm_zero, hF.2.1 p hp, aux_sym_4952, ((aux_sym_1247 g).2.2.1 _).1, hpr,
      show toR (1 : AuxNs196 g ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mul,
      (hT.2.1 _).1, (hT.2.1 _).2.1, (hT.2.1 _).2.2, sub_add_cancel, aux_eq_lem_2925]
    congr 2
    ext i j
    simp [aux_sym_267, aux_sym_4062]
    ring
  · rw [← e0, ← Matrix.mul_assoc, hF.2.2, Matrix.mul_assoc, Matrix.mul_assoc,
      (hmul (aux_sym_2041 ℚ (X.π γ)) ((aux_sym_1247 g).2.1 (X.π γ)).1 _ _).2.1, (hmul 1 (one_mem _) _ _).2.1 (aux_sym_2041 ℚ (Y.π γ)), hπ, (hT.2.2 γ).1,
      (hT.2.2 γ).2]
    simp only [Matrix.one_mul, Matrix.mul_one, aux_eq_lem_2925]
    congr 2 <;> abel
end

theorem aux_lem_11098 : auxDef_9454 := by
  intro aux_sym_1247 aux_sym_6849 h_step_13451 aux_sym_7937 h_step_42815 aux_sym_4137 h_step_38166 aux_sym_8434 aux_sym_4079 mon aux_sym_10867 aux_sym_8575 aux_sym_3853 aux_sym_8035 aux_sym_3055 aux_sym_2416 span g r d e _ _ h S Γ hM
  obtain ⟨X, hX1, hX2⟩ := aux_sym_8035 g r d e h S Γ hM
  obtain ⟨v₀, Y, B, y, hT, hW⟩ := aux_sym_3055 _ g r d e h S Γ hM.aux_sym_5928 hM.conn X
  obtain ⟨𝔫, aux_sym_1930⟩ := mon _ d e h S Γ hM.aux_sym_5928 hM.conn g Y.toAuxStruct325
  obtain ⟨v₁, Z, L, hT', aux_sym_5944, -⟩ := aux_sym_2416 _ g r d e h S Γ hM.aux_sym_5928 hM.conn Y B y hW 𝔫 aux_sym_1930
  have h_step_49954 : ∀ p ∈ S, sym (X.pr p.2.1) = aux_sym_358 (sym p.2.1) := fun p hp => by
    rw [(hX1 _).1]; exact aux_eq_lem_13595 (hM.mem p hp).2.1
  have hF0 : AuxNs223 X 0 0 := by
    refine ⟨isSymm_zero, fun p hp => ?_, fun γ => ?_⟩
    · rw [((aux_sym_7937 g r).1 ℚ).2.1, ((aux_sym_1247 _).2.2.1 _).1, aux_sym_4952, h_step_49954 p hp, (hX1 _).2.1, (hX1 _).2.2.1, (hX1 _).2.2.2]
      conv_lhs => rw [← ((h_step_42815 g r).1 _ (hM.mem p hp)).1]
      congr 1
      ext i j
      simp [aux_sym_267, mul_comm I]
    · rw [((aux_sym_7937 g r).1 ℚ).2.1, Matrix.mul_one, Matrix.one_mul]
      exact (hX2 γ).2
  obtain ⟨_, _, aux_sym_2568⟩ := aux_exists_lem_446 aux_sym_1247 h_step_13451 aux_sym_7937 h_step_42815 aux_sym_4137 hT hF0
  obtain ⟨v, s, hs, aux_sym_2202, h_step_39981⟩ := aux_exists_lem_446 aux_sym_1247 h_step_13451 aux_sym_7937 h_step_42815 aux_sym_4137 hT' aux_sym_2568
  have hper : Z.toAuxStruct325 = X.toAuxStruct325 := hT'.1.trans hT.1
  have hτ : ∀ p ∈ S, aux_sym_358 (sym p.2.1) = sym (Z.pr p.2.1) := fun p hp => by
    rw [show Z.pr = X.pr from congrArg AuxStruct325.pr hper, h_step_49954 p hp]
  have hα := aux_lem_23128 aux_sym_7937 v hs
  set α := aux_sym_175 1 v s with h_step_54590
  have hu : IsUnit α.det := SymplecticGroup.symplectic_det hα.1
  obtain ⟨𝔩, h_step_16956⟩ := (aux_sym_6849 _ α hα.1).1 (mk false 𝔫 B L)
  obtain ⟨aux_sym_1068, e0, e1, e2⟩ := (h_step_13451 g r).2.2.2 false 𝔫 B L aux_sym_5944.aux_sym_9805
  have hn := aux_sym_5944.mon
  have h_step_15835 : ∀ p ∈ S, aux_sym_9078.aux_sym_5787 𝔫 (sym (Z.pr p.2.1)) := fun p hp => ⟨(Z.aux_sym_5420 p hp).2, hn.sp, fun A hA =>
    hn.normal _ ⟨p, hp, rfl⟩ _ (Submodule.subset_span ⟨A, hA, rfl⟩)⟩
  have h_step_6991 : ∀ p ∈ S, ∀ q ∈ S, sym (Z.pr q.2.1) ∈ aux_sym_9078.aux_sym_179 𝔫 (sym (Z.pr p.2.1)) := fun p hp q hq =>
    ⟨(Z.aux_sym_5420 q hq).2, hn.diff _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩⟩
  have hc : ∀ p ∈ S, aux_sym_4952 Z p.2.1 ∈ aux_sym_10858 g r ∧ aux_sym_358 (aux_sym_4952 Z p.2.1) = sym (Z.pr p.2.1) ∧ aux_sym_4028 (aux_sym_4952 Z p.2.1) = Z.v p.2.1 ∧
      aux_sym_9323 (aux_sym_4952 Z p.2.1) = aux_sym_267 (Z.s₁ p.2.1) + I • aux_sym_267 (Z.s₂ p.2.1) := fun p hp => by
    obtain ⟨a, b, c, d, -⟩ := (h_step_42815 g r).2.1 _ (Z.aux_sym_5420 p hp).2 (Z.v p.2.1) _ (aux_lem_16746 Z hp)
    exact ⟨a, b, c, d⟩
  have h_step_28412 : ∀ p ∈ S, aux_sym_2832.aux_sym_5787 (mk false 𝔫 B L) (aux_sym_4952 Z p.2.1) := fun p hp => by
    rw [((aux_sym_8434 g r _ (hc p hp).1).2.1 𝔫 B L aux_sym_5944.aux_sym_9805).2, (hc p hp).2.1, (hc p hp).2.2.1]
    exact ⟨h_step_15835 p hp, aux_sym_5944.aux_sym_9307 p hp⟩
  have hww : aux_sym_237 g r ∈ (mk false 𝔫 B L).normalizer := by
    rw [LieSubalgebra.mem_normalizer_iff]
    intro A hA
    obtain ⟨c, hc0, a, ha, x, hx, T, hT, rfl⟩ := (aux_sym_1068 A).1 hA
    rw [hc0 rfl, Ring.lie_def, aux_sym_237, ((h_step_13451 g r).1 ℚ 1 0 0 0 a 0 x 0 T).2.2.2.2 (by simp [aux_sym_2941]) (aux_sym_5944.aux_sym_9805.1 a ha), aux_sym_1068]
    refine ⟨0, fun _ => rfl, _, ?_, _, ?_, _, ?_, rfl⟩
    · simp
    · simpa using hx
    · simpa [aux_sym_6869] using L.smul_mem 2 hT
  have hws : ∀ p ∈ S, ∀ q ∈ S, aux_sym_4952 Z q.2.1 ∈ aux_sym_2832.aux_sym_179 (mk false 𝔫 B L) (aux_sym_4952 Z p.2.1) := fun p hp q hq => by
    rw [(((aux_sym_8434 g r _ (hc p hp).1).2.2.1 _ (h_step_28412 p hp).2.1 hww).2.2.2 (h_step_28412 p hp)).2.1, e0, e1, e2]
    obtain ⟨a1, a2, a3, aux_sym_6438⟩ := hc q hq
    obtain ⟨-, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := hc p hp
    obtain ⟨d1, d2, d3⟩ := aux_sym_5944.aux_sym_3635 q hq p hp
    refine ⟨a1, by rw [a2, aux_sym_6691]; exact h_step_6991 p hp q hq, by rw [a3, aux_sym_5404]; exact d1, ?_⟩
    rw [aux_sym_6438, aux_sym_9087]
    convert Submodule.add_mem _ (complex_of_matrix_lem_11 d2) (Submodule.smul_mem _ I (complex_of_matrix_lem_11 d3)) using 1
    ext i j
    simp [aux_sym_267]
    ring
  obtain ⟨h_step_31583, aux_sym_1012⟩ := aux_sym_3853 _ d e h S Γ hM.aux_sym_5928 hM.conn g Z.toAuxStruct325 𝔫 hn
  refine ⟨𝔩, 𝔫, ?_, fun A hA => ?_, ⟨v, s, B, L, hs, aux_sym_5944.aux_sym_9805, h_step_16956⟩, h_step_31583, fun γ hγ => ⟨hM.aux_sym_5410 γ hγ, ?_, fun A => ?_⟩,
    fun 𝔪 hm => hn.least 𝔪 ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨aux_sym_5336, -, aux_sym_3657, -⟩ := ((h_step_38166 g r α hα).2.2.2 _ _ h_step_16956).2.2 _ (hc p hp).1
    rw [← aux_sym_2202 p hp] at aux_sym_5336 aux_sym_3657
    refine ⟨aux_sym_5336 (h_step_28412 p hp), ?_, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact aux_sym_3657 ▸ ⟨_, hws p hp q hq, (aux_sym_2202 q hq).symm⟩
    · rw [hτ p hp]
      exact ⟨h_step_15835 p hp, fun 𝔪 hm => aux_sym_10867 _ d e h S Γ hM.aux_sym_5928 hM.conn g Z.toAuxStruct325 𝔫 hn p hp 𝔪
        (by rw [aux_eq_lem_14156] at hm; exact hm)⟩
    · rintro _ ⟨q, hq, rfl⟩
      rw [hτ p hp, hτ q hq]
      exact h_step_6991 p hp q hq
  · have h1 : α * α⁻¹ = 1 := mul_nonsing_inv _ hu
    have h2 : α⁻¹ * α = 1 := nonsing_inv_mul _ hu
    have hk : ∀ Y : AuxNs196 (g + r) ℚ, α * (α⁻¹ * Y * α) * α⁻¹ = Y := fun Y => by
      simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
      rw [Matrix.mul_assoc, h1, Matrix.mul_one]
    obtain ⟨c, hc0, a, ha, x, hx, T, hT, h_step_37854⟩ := (aux_sym_1068 _).1 ((h_step_16956 (α⁻¹ * A * α)).2 (by rwa [hk]))
    rw [hc0 rfl] at h_step_37854
    obtain ⟨s', t, hst⟩ := span g r Γ Z.π Z.b Z.c B L aux_sym_5944.aux_sym_2096 a (aux_sym_5944.aux_sym_9805.1 a ha)
      ((aux_sym_8575 _ d e h S Γ hM.aux_sym_5928 hM.conn g Z.toAuxStruct325).2 𝔫 hn a ha) x hx T hT
    refine ⟨s'.card, fun j => t (s'.equivFin.symm j), fun j => (s'.equivFin.symm j).1.1,
      fun j => (s'.equivFin.symm j).1.2, fun Y hY => ?_⟩
    have h3 := congrArg (fun W => α * W * α⁻¹) (hst _ (aux_lem_9487 (h_step_38166 g r α hα).1 hα h2 hY))
    have h4 : ∀ γ : Γ, aux_sym_175 (aux_sym_2041 ℚ (Z.π γ)) (Z.b γ) (Z.c γ) = α⁻¹ * aux_sym_345 γ.1.1 * α := fun γ => by
      rw [Matrix.mul_assoc, h_step_39981, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    have h5 : ∀ P Q : AuxNs196 (g + r) ℚ, α⁻¹ * P * α * (α⁻¹ * Q * α) = α⁻¹ * (P * Q) * α := fun P Q => by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc α, h1, Matrix.one_mul]
    have aux_sym_10106 : ∀ γ : Γ, (α⁻¹ * aux_sym_345 γ.1.1 * α)⁻¹ = α⁻¹ * aux_sym_345 γ.1⁻¹.1 * α := fun γ =>
      Matrix.inv_eq_right_inv (by rw [h5, aux_eq_lem_12640, Matrix.mul_one, h2])
    simp only [← h_step_37854, h4, aux_sym_10106, h5, Matrix.mul_sub, Matrix.sub_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, hk] at h3
    rw [h3, ← Finset.sum_coe_sort, ← s'.equivFin.symm.sum_comp]
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hM.aux_sym_5928.aux_sym_940 _ hγ p hp, ((aux_sym_4079 _ _).2 _ ((hM.aux_sym_5928.mem p hp).2 _ hγ)).2.1⟩
  · have h1 : aux_sym_8626 γ.1 = (Z.π ⟨γ, hγ⟩).1 := by
      rw [show Z.π = X.π from congrArg AuxStruct325.π hper]; exact (hX2 ⟨γ, hγ⟩).1.symm
    rw [h1, aux_eq_lem_16242]
    refine ⟨aux_sym_1012 ⟨γ, hγ⟩ A, fun hA => ?_⟩
    have h2 := aux_sym_1012 (⟨γ, hγ⟩ : Γ)⁻¹ _ hA
    have h3 := aux_eq_lem_12640 (Z.π ⟨γ, hγ⟩)⁻¹
    rw [inv_inv] at h3
    rw [map_inv, auxDef_13176, inv_inv] at h2
    change aux_sym_345 _ * _ * aux_sym_345 _ ∈ 𝔫 at h2
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, h3, Matrix.one_mul, Matrix.mul_assoc, h3, Matrix.mul_one] at h2
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have := hm _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩
    rwa [hτ p hp, hτ q hq] at this

end aux_sym_2832.aux_sym_5475
