import Proofs.MvPolynomial.MvpolyMatrixComplexEqZero2
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_6091
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14)
open MvPolynomial (eval)
open aux_sym_2832.aux_sym_7288.aux_sym_7279 (aux_sym_1455 aux_sym_5883)
variable {g r : ℕ}

theorem aux_le_lem_3249 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_9858 : aux_sym_448) (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 1 ≤ K ∧ ∀ τ ∈ aux_sym_5808 g,
    ∀ (γ : aux_sym_5458 g) (B : ℝ), 1 ≤ B → aux_sym_5701 B (aux_sym_822 τ) → AuxNs143 c (aux_sym_47 γ.1 τ) → aux_sym_5701 (K * B) (aux_sym_2041 ℝ γ) := by
  obtain ⟨c', h', aux_sym_9858⟩ := aux_sym_9858 g c hc
  have aux_sym_5336 : 0 < c⁻¹ / c' := by positivity
  have aux_sym_5555 : 0 < c'⁻¹ / c' := by positivity
  refine ⟨1 + c⁻¹ / c' + c'⁻¹ / c', by linarith, fun τ hτ γ B hB hb hr => ?_⟩
  obtain ⟨⟨-, -, aux_sym_9490, -⟩, -⟩ := aux_sym_9858 _ hr
  have aux_sym_3129 : ∀ i, 0 < (aux_sym_47 γ.1 τ i i).im := fun i => hc.trans_le (hr.2.1 i)
  have yb : ∀ i, (aux_sym_47 γ.1 τ i i).im ≤ c'⁻¹ * B := fun i => by
    have e : aux_sym_2041 ℝ γ *ᵥ aux_sym_2041 ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = Pi.single (.inl i) 1 := by
      rw [mulVec_mulVec, ← aux_eq_lem_12344, mul_inv_cancel, aux_eq_lem_1697, one_mulVec]
    obtain ⟨a, ha⟩ : ∃ a, γ⁻¹.1 a (.inl i) ≠ 0 := by
      by_contra h0
      push Not at h0
      rw [show aux_sym_2041 ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = 0 from funext fun a => by simp only [mulVec_single_one, col_apply, aux_sym_2041, map_apply, h0, Int.cast_zero, Pi.zero_apply], mulVec_zero] at e
      simpa using congrFun e (.inl i)
    have a1 := (aux_le_lem_7512 l1 τ hτ B hb (aux_sym_2041 ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1) a).2
    rw [← aux_eq_lem_6098 aux_sym_1247 γ τ hτ, e, aux_eq_lem_5456, mulVec_single_one] at a1
    have a2 : (1 : ℝ) ≤ (γ⁻¹.1 a (.inl i) : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs ha)
    have a3 : c' * aux_sym_9137 (aux_sym_47 γ.1 τ) (.inl i) (.inl i) ≤ (aux_sym_47 γ.1 τ i i).im⁻¹ :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) h'.le).trans (aux_sym_9490 (.inl i) (.inl i))
    have aux_sym_6438 : c' ≤ B * (aux_sym_47 γ.1 τ i i).im⁻¹ := by
      nlinarith [mul_le_mul_of_nonneg_left (a2.trans a1) h'.le, mul_le_mul_of_nonneg_left a3 (zero_le_one.trans hB)]
    rw [← div_eq_mul_inv, le_div_iff₀ (aux_sym_3129 i)] at aux_sym_6438
    rwa [le_inv_mul_iff₀ h']
  have aux_sym_1323 : aux_sym_5701 ((1 + c⁻¹ / c' + c'⁻¹ / c') * B) (aux_sym_9137 (aux_sym_47 γ.1 τ)) := by
    rintro (i | i) j
    · have := (le_div_iff₀' h').2 ((aux_sym_9490 (.inl i) j).trans (inv_anti₀ hc (hr.2.1 i)))
      exact this.trans (by nlinarith)
    · have := (le_div_iff₀' h').2 ((aux_sym_9490 (.inr i) j).trans (yb i))
      exact this.trans (by rw [mul_div_right_comm]; nlinarith)
  have aux_sym_1492 := aux_lem_16835 _ _ aux_sym_1323
  rw [aux_sym_9137, mul_neg, ← mul_assoc, J_squared, neg_one_mul, neg_neg] at aux_sym_1492
  have := aux_lem_13246 l1 τ _ hr.1 _ 1 (aux_sym_2041 ℝ γ) zero_le_one (fun p q => (hb p q).trans (by nlinarith)) aux_sym_1492
    (fun x => by rw [aux_eq_lem_6098 aux_sym_1247 γ τ hτ, one_pow, one_mul]) 1 le_rfl
  rwa [one_mul, mul_one] at this

theorem aux_eq_lem_11817 (aux_sym_1247 : AuxNs459) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) {γ : aux_sym_5458 (g + r)} (hγ : AuxNs3229 γ) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) :
    ∃ (γ₀ : aux_sym_5458 g) (b : aux_sym_2832.aux_sym_8656 g r ℚ) (c : AuxNs4330 r ℚ), aux_sym_345 γ.1 = aux_sym_175 (aux_sym_345 γ₀.1) b c ∧ aux_sym_358 (aux_sym_47 γ.1 T) = aux_sym_47 γ₀.1 (aux_sym_358 T) ∧
      aux_sym_4062 b = aux_sym_4028 (aux_sym_47 γ.1 T) - aux_sym_2041 ℝ γ₀ * aux_sym_4028 T ∧
      aux_sym_4062 c = (aux_sym_9323 (aux_sym_47 γ.1 T)).map re - (aux_sym_9323 T).map re - (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (aux_sym_2041 ℝ γ₀ * aux_sym_4028 T) := by
  obtain ⟨p, γ₀, -, -, e1, -⟩ := (aux_sym_1112 g r).2.2.1 γ hγ
  obtain ⟨α, h0, b, c, hc, e⟩ := (((aux_sym_1112 g r).1 ℚ).1 _).1 p
  obtain rfl : aux_sym_345 γ₀.1 = α := (congrArg aux_sym_345 e1).trans ((congrArg aux_sym_8626 e).trans (((aux_sym_1112 g r).1 ℚ).2.2 α h0 b c).1)
  obtain ⟨t1, t2, -⟩ := (aux_sym_9946 g r).1 T hT
  have e2 : toR (aux_sym_345 γ₀.1) = aux_sym_2041 ℝ γ₀ := by ext i j; simp [toR, aux_sym_345, aux_sym_2041]
  have k := ((aux_sym_9946 g r).2.1 (aux_sym_358 T) hT.2 (aux_sym_4028 T) _ t2).2.2.2.2 _ h0 b c hc
  rw [t1, ← e, ← (aux_sym_1247 _).1, e2] at k
  obtain ⟨-, aux_sym_8753, aux_sym_10939, u4, -⟩ := (aux_sym_9946 g r).2.1 _ (((aux_sym_1247 g).2.2.2 _ h0).2 (aux_sym_358 T) hT.2).1 (aux_sym_2041 ℝ γ₀ * aux_sym_4028 T + aux_sym_4062 b)
    (aux_sym_9323 T + aux_sym_267 (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (aux_sym_2041 ℝ γ₀ * aux_sym_4028 T))) (t2.add (IsSymm.map (IsSymm.add (hc.map _) (IsSymm.smul (by
      simp only [IsSymm, aux_sym_6869, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc]
      abel) _)) _))
  rw [← k] at aux_sym_8753 aux_sym_10939 u4
  refine ⟨γ₀, b, c, e, by rw [aux_sym_8753, (aux_sym_1247 g).1], by rw [aux_sym_10939, add_sub_cancel_left], ?_⟩
  rw [u4]
  generalize (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (aux_sym_2041 ℝ γ₀ * aux_sym_4028 T) = x
  ext i j
  simp [aux_sym_267]

theorem aux_lem_11431 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_9858 : aux_sym_448) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) : aux_sym_5883 := by
  intro g r c hc
  obtain ⟨K, hK, H⟩ := aux_le_lem_3249 l1 aux_sym_1247 aux_sym_9858 g hc
  let ι := {x : aux_sym_3628 (g + r) × aux_sym_5458 (g + r) × ℝ // x.1 ∈ aux_sym_10858 g r ∧ 2 ≤ x.2.2 ∧ aux_sym_1455 x.2.2 x.1 ∧ AuxNs3229 x.2.1 ∧
    auxDef_12497 c (aux_sym_47 x.2.1.1 x.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : ∀ i, 2 ≤ B i := fun i => i.2.2.1
  choose γ₀ b s e1 e2 aux_sym_7858 aux_sym_755 using fun i : ι => aux_eq_lem_11817 aux_sym_1247 aux_sym_1112 aux_sym_9946 i.2.2.2.2.1 i.2.1
  have p1 : aux_sym_5904 B fun i => aux_sym_2041 ℝ (γ₀ i) := aux_sym_5904.of_matrix_lem_32 ((aux_sym_207.const hB K).mul (aux_sym_207.aux_decl_6 hB)) fun i =>
    H _ i.2.1.2 _ _ (one_le_two.trans (hB i)) i.2.2.2.1.1 (by have := i.2.2.2.2.2.2.1; rwa [e2 i] at this)
  have p2 := p1.mul hB (aux_sym_5904.of_matrix_lem_32 (aux_sym_207.aux_decl_6 hB) fun i : ι => i.2.2.2.1.2.1)
  have aux_sym_838 : aux_sym_5904 B fun i => aux_sym_4062 (b i) := ((aux_sym_5904.of_matrix_lem_32 (F := fun i : ι => aux_sym_4028 (aux_sym_47 i.1.2.1.1 i.1.1)) (aux_sym_207.const hB 1)
    fun i => i.2.2.2.2.2.2.2.1).aux_sym_60 hB p2).congr aux_sym_7858
  have aux_sym_2364 : aux_sym_5904 B fun i => (aux_sym_9323 (aux_sym_47 i.1.2.1.1 i.1.1)).map re := aux_sym_5904.of_matrix_lem_32 (aux_sym_207.const hB 1) fun i => i.2.2.2.2.2.2.2.2
  have aux_sym_7726 : aux_sym_5904 B fun i => aux_sym_4062 (s i) := ((aux_sym_2364.aux_sym_60 hB (aux_sym_5904.of_matrix_lem_32 (aux_sym_207.aux_decl_6 hB) fun i : ι => i.2.2.2.1.2.2).aux_sym_152).aux_sym_60 hB
    ((((p2.aux_sym_79.mul hB (aux_sym_5904.const hB _)).mul hB aux_sym_838).aux_sym_60 hB ((aux_sym_838.aux_sym_79.mul hB (aux_sym_5904.const hB _)).mul hB p2)).smul hB _)).congr aux_sym_755
  have aux_sym_1323 : aux_sym_5904 B fun i => aux_sym_345 (γ₀ i).1 := fun p q => (p1 p q).aux_sym_224 fun i =>
    ((Int.norm_cast_rat _).trans (Int.norm_cast_real _).symm).le
  have aux_sym_4257 : aux_sym_5904 B b := fun p q => (aux_sym_838 p q).aux_sym_224 fun i => (Rat.norm_cast_real _).ge
  have aux_sym_4065 : aux_sym_5904 B s := fun p q => (aux_sym_7726 p q).aux_sym_224 fun i => (Rat.norm_cast_real _).ge
  have aux_sym_3922 := aux_sym_4257.aux_sym_79.mul hB (aux_sym_5904.const hB (J (Fin g) ℚ))
  have h_step_35026 : aux_sym_5904 B fun i => aux_sym_175 (aux_sym_345 (γ₀ i).1) (b i) (s i) := aux_sym_5904.sub' (aux_sym_5904.aux_sym_97 aux_sym_1323 (aux_sym_5904.aux_sym_3327 (aux_sym_5904.const hB 0) aux_sym_4257)
    (by rintro (p | p) q; exacts [(aux_sym_3922.mul hB aux_sym_1323).aux_sym_191 p q, aux_sym_207.const hB 0])
    (aux_sym_5904.aux_sym_97 (aux_sym_5904.const hB 1) (aux_sym_4065.aux_sym_60 hB ((aux_sym_3922.mul hB aux_sym_4257).smul hB _)) (aux_sym_5904.const hB 0) (aux_sym_5904.const hB 1))) _ _
  have aux_sym_1366 : aux_sym_5904 B fun i => i.1.2.1.1 := fun p q => ((h_step_35026.congr e1) p q).aux_sym_224 fun i => (Int.norm_cast_rat _).ge
  have h_step_5413 : aux_sym_5904 B fun i => i.1.2.1⁻¹.1 := ((aux_sym_5904.const hB _).mul hB aux_sym_1366.aux_sym_79).mul hB (aux_sym_5904.const hB _)
  obtain ⟨e, he⟩ := (aux_sym_5904.aux_sym_3327 aux_sym_1366 h_step_5413).aux_sym_2926 hB
  exact ⟨e, fun T h1 γ B h2 h3 h4 h5 => ⟨fun p q => he ⟨(T, γ, B), h1, h2, h3, h4, h5⟩ p (.inl q),
    fun p q => he ⟨(T, γ, B), h1, h2, h3, h4, h5⟩ p (.inr q)⟩⟩

end aux_sym_2832.aux_sym_7288
