import Proofs.Matrix.MatrixSubmoduleLinearMap119
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_7279
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_10005 AuxNs1675 AuxStruct17 AuxStruct302 AuxNs457 Eqv auxDef_6215)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open aux_sym_9078.aux_sym_6091.G

def aux_sym_10622 (T : aux_sym_3628 (g + r)) : aux_sym_2832.aux_sym_8656 g r ℂ := fromRows (aux_sym_5578 T) 0
def aux_sym_5369 (P : Fin r → Fin r → AuxNs196 g ℂ) (b : aux_sym_2832.aux_sym_8656 g r ℂ) (T : aux_sym_3628 (g + r)) : Matrix (Fin g) (Fin r) ℂ :=
  aux_sym_9036 (aux_sym_358 T) * (aux_sym_10622 T - b - AuxNs283 P (aux_sym_10622 T - b))
def aux_sym_4354 (P : Fin r → Fin r → AuxNs196 g ℂ) (b : aux_sym_2832.aux_sym_8656 g r ℂ) (c : AuxNs4330 r ℂ) (T : aux_sym_3628 (g + r)) : AuxNs4330 r ℂ :=
  T.submatrix (Fin.natAdd g) (Fin.natAdd g) - c + (2 : ℂ)⁻¹ • aux_sym_6869 (aux_sym_10622 T - b) (AuxNs283 P (aux_sym_10622 T - b) + b)

theorem aux_eq_lem_2231 (τ : aux_sym_3628 g) (v : aux_sym_2832.aux_sym_8656 g r ℝ) (s : aux_sym_3628 r) : aux_sym_5578 (aux_sym_283 τ v s) = aux_sym_9036 τ * aux_sym_267 v := by
  ext i j
  simp [aux_sym_5578, aux_sym_283]
theorem aux_eq_lem_2620 (v : aux_sym_2832.aux_sym_8656 g r ℝ) : aux_sym_267 v = fromRows (aux_sym_267 v.toRows₁) (aux_sym_267 v.toRows₂) := by ext (i | i) j <;> rfl
theorem complex_eq_lem_189 {τ : aux_sym_3628 g} (h : τ.IsSymm) : aux_sym_9036 τ = (aux_sym_1179 τ)ᵀ * J (Fin g) ℂ := by
  rw [aux_sym_1179, transpose_fromRows, Matrix.J, fromCols_mul_fromBlocks, h.eq, aux_sym_9036]
  simp
theorem aux_sym_954 (l1 : AuxNs382) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) {x : AuxNs196 g ℝ} (hx : aux_sym_822 τ * x = x * aux_sym_822 τ) :
    aux_sym_9036 τ * aux_sym_267 x * aux_sym_1179 τ = 0 := by
  obtain ⟨-, h2, -, -, h5⟩ := (l1 g).1 τ h
  have e1 : aux_sym_267 (aux_sym_822 τ) * aux_sym_1179 τ = I • aux_sym_1179 τ := (h5 _).2 rfl
  have e2 : (aux_sym_267 (aux_sym_822 τ))ᵀ * J (Fin g) ℂ = -(J (Fin g) ℂ * aux_sym_267 (aux_sym_822 τ)) := by
    have := congrArg aux_sym_267 h2
    rw [aux_lem_14232, aux_lem_7235, aux_lem_7235, show aux_sym_267 (J (Fin g) ℝ) = J (Fin g) ℂ from aux_sym_6333 ofRealHom,
      show aux_sym_267 (0 : AuxNs196 g ℝ) = 0 by ext; simp [aux_sym_267]] at this
    exact eq_neg_of_add_eq_zero_left this
  have aux_sym_7858 : aux_sym_9036 τ * aux_sym_267 (aux_sym_822 τ) = -(I • aux_sym_9036 τ) := by
    rw [complex_eq_lem_189 h.1, ← Matrix.smul_mul, ← transpose_smul, ← e1, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, e2,
      Matrix.mul_neg, neg_neg]
  have aux_sym_755 := congrArg (fun y => aux_sym_9036 τ * aux_sym_267 y * aux_sym_1179 τ) hx
  simp only [aux_lem_7235] at aux_sym_755
  rw [← Matrix.mul_assoc, aux_sym_7858, ← Matrix.mul_assoc, Matrix.mul_assoc _ (aux_sym_267 (aux_sym_822 τ)), e1, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, neg_eq_iff_add_eq_zero, ← add_smul] at aux_sym_755
  exact (smul_eq_zero.1 aux_sym_755).resolve_left (by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero)

theorem aux_sym_3431 (l1 : AuxNs382) (aux_sym_9946 : auxDef_13014) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (P : Fin r → Fin r → AuxNs196 g ℚ)
    (hP : ∀ j k, aux_sym_822 (aux_sym_358 T) * aux_sym_4062 (P j k) = aux_sym_4062 (P j k) * aux_sym_822 (aux_sym_358 T)) (b : aux_sym_2832.aux_sym_8656 g r ℂ) (c : AuxNs4330 r ℂ) :
    aux_sym_5369 (fun j k => aux_decl_38 (P j k)) b T = aux_sym_9036 (aux_sym_358 T) * (aux_sym_267 (aux_sym_4028 T) - b - matrixLinearMapRingHomDef_16 (fun j k => aux_decl_38 (P j k)) (aux_sym_267 (aux_sym_4028 T) - b)) ∧
    (matrixLinearMapRingHomDef_16 (fun j k => aux_decl_38 (P j k)) (aux_sym_267 (aux_sym_4028 T) - b) = aux_sym_267 (aux_sym_4028 T) - b → ∃ f, aux_sym_4354 (fun j k => aux_decl_38 (P j k)) b c T =
      aux_sym_9323 T - (c + (2 : ℂ)⁻¹ • matrixLinearMapDef_5 ℂ b (aux_sym_267 (aux_sym_4028 T))) -
        (2 : ℂ)⁻¹ • matrixLinearMapDef_5 ℂ (aux_sym_267 (aux_sym_4028 T) - b) (matrixLinearMapRingHomDef_16 (fun j k => aux_decl_38 (P j k)) f)) := by
  have hτ : aux_sym_358 T ∈ aux_sym_5808 g := hT.2
  have hz : aux_sym_5578 T = aux_sym_9036 (aux_sym_358 T) * aux_sym_267 (aux_sym_4028 T) := by
    conv_lhs => rw [← ((aux_sym_9946 g r).1 T hT).1]
    exact aux_eq_lem_2231 _ _ _
  have h1 : aux_sym_10622 T = aux_sym_267 (aux_sym_4028 T) - aux_sym_1179 (aux_sym_358 T) * aux_sym_267 (aux_sym_4028 T).toRows₂ := by
    rw [aux_sym_10622, hz, aux_sym_9036, aux_sym_1179, fromRows_mul]
    conv_lhs => rw [aux_eq_lem_2620, fromCols_mul_fromRows]
    ext (i | i) j
    · simp only [fromRows_apply_inl, Matrix.one_mul, Matrix.neg_mul, Matrix.sub_apply, ← sub_eq_add_neg]; rfl
    · simp only [fromRows_apply_inr, Matrix.one_mul, Matrix.sub_apply, Matrix.zero_apply]; exact (sub_self _).symm
  have h2 : aux_sym_9036 (aux_sym_358 T) * (aux_sym_1179 (aux_sym_358 T) * aux_sym_267 (aux_sym_4028 T).toRows₂) = 0 := by
    rw [← Matrix.mul_assoc, aux_sym_9036, aux_sym_1179, fromCols_mul_fromRows]
    simp
  have h3 : aux_sym_9036 (aux_sym_358 T) * matrixLinearMapRingHomDef_16 (fun j k => aux_decl_38 (P j k)) (aux_sym_1179 (aux_sym_358 T) * aux_sym_267 (aux_sym_4028 T).toRows₂) = 0 := by
    change aux_sym_9036 (aux_sym_358 T) * AuxNs283 _ _ = 0
    simp only [AuxNs283, Matrix.mul_sum, ← Matrix.mul_assoc, ← eq_of_matrix_lem_310, aux_sym_954 l1 hτ (hP _ _), Matrix.zero_mul,
      Finset.sum_const_zero]
  have h4 : T.submatrix (Fin.natAdd g) (Fin.natAdd g) = aux_sym_9323 T - (2 : ℂ)⁻¹ • matrixLinearMapDef_5 ℂ (aux_sym_10622 T) (aux_sym_267 (aux_sym_4028 T)) := by
    rw [← aux_eq_lem_16168, aux_sym_6869, aux_sym_10622, aux_eq_lem_2620, eq_of_matrix_lem_484, eq_of_matrix_lem_484, aux_sym_9323]
    simp
  have h5 : matrixLinearMapDef_5 ℂ (aux_sym_1179 (aux_sym_358 T) * aux_sym_267 (aux_sym_4028 T).toRows₂)
      (matrixLinearMapRingHomDef_16 (fun j k => aux_decl_38 (P j k)) (aux_sym_1179 (aux_sym_358 T) * aux_sym_267 (aux_sym_4028 T).toRows₂)) = 0 :=
    aux_eq_zero_lem_1303 (by rw [transpose_mul, Matrix.mul_assoc _ (aux_sym_1179 _)ᵀ, ← complex_eq_lem_189 hτ.1, Matrix.mul_assoc, h3, Matrix.mul_zero])
  have aux_sym_10106 : aux_sym_10622 T - b = aux_sym_267 (aux_sym_4028 T) - b - aux_sym_1179 (aux_sym_358 T) * aux_sym_267 (aux_sym_4028 T).toRows₂ := by rw [h1]; abel
  refine ⟨?_, fun h => ⟨aux_sym_1179 (aux_sym_358 T) * aux_sym_267 (aux_sym_4028 T).toRows₂, ?_⟩⟩
  · change aux_sym_9036 _ * (_ - matrixLinearMapRingHomDef_16 _ _) = _
    rw [aux_sym_10106, map_sub _ (aux_sym_267 (aux_sym_4028 T) - b)]
    simp only [Matrix.mul_sub, h2, h3, sub_zero]
  · change _ - c + _ • matrixLinearMapDef_5 ℂ _ (matrixLinearMapRingHomDef_16 _ _ + b) = _
    rw [h4, aux_sym_10106, map_sub (matrixLinearMapRingHomDef_16 _) (aux_sym_267 (aux_sym_4028 T) - b), h, h1]
    simp only [map_sub, map_add, LinearMap.sub_apply, aux_eq_zero_lem_964, h5]
    module

theorem aux_lem_29216 (aux_sym_9946 : auxDef_13014) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (x : aux_sym_2832.aux_sym_8656 g r ℝ) {X η : ℝ} (hX : 2 ≤ X) (hg : (g : ℝ) ≤ X)
    (hη : 0 ≤ η) (hc : aux_sym_5701 X (aux_sym_822 τ)) (hz : aux_sym_5701 η (aux_sym_9036 τ * aux_sym_267 x)) : aux_sym_5701 (X ^ 3 * η) (aux_sym_267 x) := by
  obtain ⟨-, h1, h2, -⟩ := (aux_sym_9946 g r).2.1 τ h x 0 isSymm_zero
  rw [aux_sym_4028, h1, aux_eq_lem_2231, ← Matrix.mul_assoc] at h2
  have a1 : aux_sym_5701 η ((aux_sym_9036 τ * aux_sym_267 x).map re) := fun i j => (abs_re_le_norm _).trans (hz i j)
  have a2 : aux_sym_5701 η ((aux_sym_9036 τ * aux_sym_267 x).map im) := fun i j => (abs_im_le_norm _).trans (hz i j)
  have a3 : Fintype.card (Fin g) * (X * η) ≤ X * (X * η) :=
    mul_le_mul_of_nonneg_right (by simpa using hg) (by positivity)
  have aux_sym_6438 : η + X * (X * η) ≤ X ^ 3 * η := by
    have : 1 + X * X ≤ X ^ 3 := by nlinarith
    nlinarith
  refine iff_of_matrix_lem_45.2 ?_
  rw [← h2]
  rintro (i | i) j
  · exact (aux_lem_3376 a1 (aux_lem_9406 (x := τ.map re * (τ.map im)⁻¹) (fun a b => hc (.inl a) (.inl b)) a2) i j).trans
      (by linarith)
  · exact (aux_lem_14407 (aux_lem_9406 (x := (τ.map im)⁻¹) (fun a b => hc (.inr a) (.inl b)) a2) i j).trans (by linarith)

theorem of_complex_card_lem_3 {X : ℝ} (hX : 2 ≤ X) (hg : (Fintype.card (aux_sym_6975 g) : ℝ) ≤ X) (hr : (Fintype.card (Fin r) : ℝ) ≤ X)
    {P : Fin r → Fin r → AuxNs196 g ℂ} {b : aux_sym_2832.aux_sym_8656 g r ℂ} {c : AuxNs4330 r ℂ} {T : aux_sym_3628 (g + r)} (hP : ∀ j k, aux_sym_5701 (X ^ 1) (P j k))
    (hb : aux_sym_5701 (X ^ 1) b) (hc : aux_sym_5701 (X ^ 1) c) (hT : aux_sym_5701 (X ^ 1) T) : aux_sym_5701 (X ^ 10) (aux_sym_5369 P b T) ∧ aux_sym_5701 (X ^ 14) (aux_sym_4354 P b c T) := by
  have h0 : (1 : ℝ) ≤ X ^ 1 := by linarith [pow_one X]
  have hz : aux_sym_5701 (X ^ 1) (aux_sym_10622 T) := by
    rintro (i | i) j
    · exact hT _ _
    · exact norm_zero.le.trans (by linarith)
  have hy : aux_sym_5701 (X ^ 2) (aux_sym_10622 T - b) := aux_lem_804 (aux_lem_3376 hz hb) (aux_le_lem_8938 hX 1)
  have hs : ∀ j k : Fin r, aux_sym_5701 (X ^ 0) (single k j (1 : ℂ)) := fun j k a b => by
    simp only [single, Matrix.of_apply]
    split_ifs <;> simp
  have ha : aux_sym_5701 (X ^ 7) (AuxNs283 P (aux_sym_10622 T - b)) :=
    sum_of_matrix_complex_lem_6 hX hr fun j => sum_of_matrix_complex_lem_6 hX hr fun k => aux_lem_2835 hX hr (aux_lem_2835 hX hg (hP j k) hy) (hs j k)
  have ho : aux_sym_5701 (X ^ 1) (aux_sym_9036 (aux_sym_358 T)) := by
    rintro i (j | j)
    · exact (aux_lem_5066 i j).trans h0
    · exact (norm_neg _).le.trans (hT _ _)
  have aux_sym_5952 : aux_sym_5701 (X ^ 0) (J (Fin g) ℂ) := by
    rw [pow_zero]
    rintro (i | i) (j | j)
    · exact norm_zero.le.trans zero_le_one
    · exact aux_lem_14407 aux_lem_5066 i j
    · exact aux_lem_5066 i j
    · exact norm_zero.le.trans zero_le_one
  have hq : aux_sym_5701 (X ^ 8) (AuxNs283 P (aux_sym_10622 T - b) + b) := aux_lem_804 (aux_lem_4824 ha (of_matrix_complex_lem_79 hX hb (by norm_num))) (aux_le_lem_8938 hX 7)
  have hk : aux_sym_5701 (X ^ 13) (aux_sym_6869 (aux_sym_10622 T - b) (AuxNs283 P (aux_sym_10622 T - b) + b)) :=
    aux_lem_804 (aux_lem_3376 (aux_lem_2835 hX hg (aux_lem_2835 hX hg (of_matrix_lem_127 hq) aux_sym_5952) hy) (aux_lem_2835 hX hg (aux_lem_2835 hX hg (of_matrix_lem_127 hy) aux_sym_5952) hq))
      (aux_le_lem_8938 hX 12)
  refine ⟨aux_lem_2835 hX hg ho (aux_lem_804 (aux_lem_3376 (of_matrix_complex_lem_79 hX hy (by norm_num)) ha) (aux_le_lem_8938 hX 7)),
    aux_lem_804 (aux_lem_4824 (of_matrix_complex_lem_79 hX (aux_lem_804 (aux_lem_3376 (fun i j => hT _ _) hc) (aux_le_lem_8938 hX 1)) (by norm_num))
      fun i j => le_trans ?_ (hk i j)) (aux_le_lem_8938 hX 13)⟩
  rw [Matrix.smul_apply, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)

theorem of_complex_lem_435 (P : Fin r → Fin r → AuxNs196 g ℂ) (b : aux_sym_2832.aux_sym_8656 g r ℂ) (c : AuxNs4330 r ℂ) : aux_sym_5237 (aux_sym_5369 P b) ∧ aux_sym_5237 (aux_sym_4354 P b c) := by
  have hz : aux_sym_5237 (aux_sym_10622 : aux_sym_3628 (g + r) → _) := by
    rintro (i | i) j
    · exact fun _ h => h _ _
    · exact fun _ _ => differentiable_const _
  have hy := hz.aux_sym_60 (aux_sym_5237.const b)
  have ha : aux_sym_5237 fun T : aux_sym_3628 (g + r) => AuxNs283 P (aux_sym_10622 T - b) :=
    aux_sym_5237.aux_sym_39 fun j => aux_sym_5237.aux_sym_39 fun k => ((aux_sym_5237.const (P j k)).mul hy).mul (aux_sym_5237.const _)
  have ho : aux_sym_5237 fun T : aux_sym_3628 (g + r) => aux_sym_9036 (aux_sym_358 T) := by
    rintro i (j | j)
    · exact fun _ _ => differentiable_const _
    · exact fun _ h => (h _ _).neg
  have hq := ha.add (aux_sym_5237.const b)
  exact ⟨ho.mul (hy.aux_sym_60 ha), ((aux_sym_5237.sub' _ _).aux_sym_60 (aux_sym_5237.const c)).add
    ((((hq.aux_sym_79.mul (aux_sym_5237.const _)).mul hy).aux_sym_60 ((hy.aux_sym_79.mul (aux_sym_5237.const _)).mul hq)).smul _)⟩

theorem aux_decl_282 (aux_sym_1247 : AuxNs459) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251) (aux_sym_4723 : auxDef_8349) (aux_sym_6905 : finrankComplexDef_5) : complexDef_560 := by
  intro g r b c 𝔥 B L 𝔮 hc ht hj T hT
  obtain ⟨e0, hs, -⟩ := (aux_sym_9946 g r).1 T hT
  have hα : aux_decl_405 (aux_sym_175 1 b c) := (((aux_sym_1112 g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
  have hs' : (aux_sym_9323 T - aux_sym_267 (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (aux_sym_4028 T))).IsSymm := by
    refine hs.sub (IsSymm.map ((hc.map _).add (IsSymm.smul ?_ _)) _)
    simp only [Matrix.IsSymm, aux_sym_6869, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  obtain ⟨a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := (aux_sym_9946 g r).2.1 (aux_sym_358 T) hT.2 (aux_sym_4028 T - aux_sym_4062 b) _ hs'
  have e1 := aux_sym_6135 1 (one_mem _) b c hc
  have t1 : toR (1 : AuxNs196 g ℚ) = 1 := Matrix.map_one _ (by simp) (by simp)
  rw [((aux_sym_1247 g).2.2.1 _).1, t1, Matrix.one_mul, sub_add_cancel, aux_eq_lem_16168 _ (aux_sym_4028 T - aux_sym_4062 b), map_sub, aux_eq_zero_lem_964, sub_zero, ← aux_eq_lem_16168,
    sub_add_cancel, e0] at e1
  have e2 := (((aux_sym_6905 g r _ a1).2.1 𝔥 B L ht).1)
  rw [a2, a3, aux_sym_6438] at e2
  rw [← e2]
  have hu : IsUnit (aux_sym_175 1 b c).det := SymplecticGroup.symplectic_det hα.1
  constructor
  · intro h
    have hi := (aux_sym_4723 g r _ hα).1
    have := (((aux_sym_4723 g r _ hi).2.2.2 𝔮 (mk true 𝔥 B L) fun A => by
      rw [hj, nonsing_inv_nonsing_inv _ hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
        Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]).2.2 T hT).2.1 h
    rw [← congrArg (complexDef_601 (aux_sym_175 1 b c)⁻¹) e1, ← ((aux_sym_3185 g r _ a1).2.2.2 _ hα).2.2 _ hi, nonsing_inv_mul _ hu,
      ((aux_sym_1247 (g + r)).2.2.1 _).1] at this
    exact this
  · intro h
    have := (((aux_sym_4723 g r _ hα).2.2.2 _ _ hj).2.2 _ a1).2.1 h
    rwa [e1] at this

end aux_sym_2832.aux_sym_7288.aux_sym_7279
