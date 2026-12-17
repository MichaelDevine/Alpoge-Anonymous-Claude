import Proofs.Convex.ConvexMatrixDetEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.R
open Matrix Complex aux_sym_6671.L
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9036 aux_sym_1179 toR aux_sym_345 matrixDef_73 aux_sym_2941 aux_sym_2528 aux_lem_18853 aux_lem_15994)
open aux_sym_9078.AuxNs6879 (aux_sym_267)
open W (aux_sym_1830 AuxNs173 aux_sym_4831 aux_sym_1372 aux_sym_816 AuxNs5263 auxDef_194 matrixDef_334)
open aux_sym_10665 (aux_decl_156 aux_sym_6806 aux_sym_364)
open aux_sym_10665.P (aux_sym_8370 aux_eq_lem_1843 aux_decl_255 aux_lt_lem_909 aux_sym_4150 det_complex_eq_lem_14 aux_sym_92 E aux_lem_5700 aux_decl_406)
variable {D : AuxStruct54} {g B : ℕ} {q : ℚ} {l : aux_sym_5046 D.n ℚ} {r : Fin D.n → AuxNs196 g ℚ} {τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g} {x x' y v : aux_sym_3583 D.n ℝ} {ξ : aux_sym_3583 D.n ℂ}

theorem complex_eq_lem_607 (M : aux_sym_5046 D.n ℂ) : aux_sym_9261 D.L ℂ * aux_sym_92 D M = Mᴴ * aux_sym_9261 D.L ℂ := mul_nonsing_inv_cancel_left _ _ aux_sym_10665.P.aux_sym_5271
theorem aux_sym_7541 {b : aux_sym_3583 D.n ℝ} (h : b ∈ Lie.aux_decl_65 D.L D.y₀) {s : ℕ} {t : Fin s → ℝ} {c : Fin s → aux_sym_3583 D.n ℝ} (f : Lie.AuxStruct153 D.L D.y₀ b t c)
    (q : ∀ a, 0 < 1 - t a ^ 2) : aux_decl_156 D (Lie.AuxNs3026 D.L D.y₀ b) = ∏ a, (1 - t a ^ 2) ^ (c a ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ c a) := by
  obtain ⟨B, hB⟩ := aux_sym_10665.P.aux_sym_288 (D := D)
  have e := aux_lem_29705 _ D.L _ D.mem b h s t c f B hB
  have a := det_complex_eq_lem_14 hB (aux_sym_92 D (Lie.aux_sym_1440 D.L (Lie.aux_sym_6817 D.L D.y₀ b)) * Lie.aux_sym_1440 D.L (Lie.aux_sym_6817 D.L D.y₀ b))
  rw [Matrix.mul_assoc (aux_sym_92 _ _), ← Matrix.mul_assoc _ (aux_sym_92 _ _), Matrix.mul_assoc _ _ (aux_sym_92 _ _), complex_eq_lem_607,
    ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul, e] at a
  rw [aux_lem_5700, E, ((aux_lem_31058 D _ aux_sym_4150).2.2 b h).1]
  refine (congrArg norm (mul_right_cancel₀ (aux_sym_2281.MatrixDetNs56.aux_decl_156 hB) a)).trans ?_
  rw [norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (q i) _).le)]
theorem prod_lem_28 {ι κ : Type} [Fintype κ] [DecidableEq κ] (e : ι → Matrix κ κ ℝ) (u : ι → ℝ) (h1 : ∀ a, e a * e a = e a)
    (h2 : ∀ a b, a ≠ b → e a * e b = 0) (s : Finset ι) : (1 - ∑ a ∈ s, u a • e a).det = ∏ a ∈ s, (1 - u a) ^ (e a).trace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have z : e a * ∑ b ∈ s, u b • e b = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun b hb => by rw [mul_smul_comm, h2 a b (ne_of_mem_of_not_mem hb ha).symm, smul_zero]
    have i : aux_sym_267 (e a) * aux_sym_267 (e a) = aux_sym_267 (e a) := by rw [← map_mul, h1]
    have t : (e a).trace = (aux_sym_267 (e a)).rank := ofReal_injective (by
      rw [ofReal_natCast, ← aux_sym_2281.MatrixDetNs56.trace_lem_5 i]; exact AddMonoidHom.map_trace ofRealHom _)
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, t, Real.rpow_natCast,
      show 1 - (u a • e a + ∑ b ∈ s, u b • e b) = (1 - u a • e a) * (1 - ∑ b ∈ s, u b • e b) by
        linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -u a • z, det_mul]
    congr 1
    refine ofReal_injective ((ofRealHom.map_det _).trans ?_)
    push_cast
    rw [← det_eq_of_matrix_complex_lem_5 i, map_sub, map_one]
    exact congrArg (fun M : Matrix κ κ ℂ => (1 - M).det) (Matrix.ext fun i j => ofReal_mul _ _)
theorem aux_eq_lem_15162 (hy : y ∈ D.X) (p : v ∈ D.pp y) : aux_sym_8639 D y v = v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v := by
  rw [aux_sym_8639, show D.aux_sym_6532 y = -(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L y) from rfl, neg_mulVec, ← mulVec_mulVec, (aux_iff_lem_1958 (aux_sym_10142 hy)).1 p, mulVec_neg, neg_neg]
theorem aux_sym_6395 {κ : Type} [Fintype κ] [DecidableEq κ] {A : aux_sym_3583 D.n ℝ → Matrix κ κ ℂ} (a : ∀ i j, D.aux_sym_8435 fun x => A x i j) :
    D.aux_sym_8435 fun x => (A x).det := by
  simp only [det_apply']
  exact AuxStruct23.aux_sym_5526 (R := AuxStruct23.aux_sym_5811 D) fun σ _ => mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ (AuxStruct23.prod_lem_85 fun i _ => a _ _)
theorem aux_sym_4852 (M : aux_sym_5046 D.n ℂ) : D.aux_sym_8435 (D.aux_sym_9256 M) :=
  (AuxStruct23.aux_lem_9062 (AuxStruct23.aux_sym_4794 aux_lem_25823 aux_lem_31058) (AuxStruct23.aux_sym_6753 aux_lem_25823 aux_lem_31058 (AuxStruct23.aux_sym_4794 aux_lem_25823 aux_lem_31058)) D).1 M
theorem aux_decl_187 (hy : y ∈ D.X) : 0 < aux_decl_156 D y := aux_lt_lem_909 aux_lem_6194 aux_lem_11768 hy

variable (h : aux_sym_8690 D l r τ B q)
include h
theorem aux_sym_19 (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) (b : aux_sym_1372 l *ᵥ v = v) (p : v ∈ D.pp y) :
    aux_sym_3178 r v * aux_sym_822 (τ y) = -(aux_sym_822 (τ y) * aux_sym_3178 r v) ∧ aux_sym_3178 r (ad D.L ℝ y *ᵥ v) = aux_sym_822 (τ y) * aux_sym_3178 r v := by
  have e1 := aux_eq_lem_3631 h hy b
  have e2 := aux_eq_lem_3631 h hy (aux_eq_lem_14110 h hy.2 b)
  have j := ((aux_lem_18853 g).1 _ (aux_sym_178 h hy)).1
  rw [aux_eq_lem_12914 hy.1 p, map_neg] at e2
  generalize aux_sym_822 (τ y) = J, aux_sym_3178 r v = A, aux_sym_3178 r (ad D.L ℝ y *ᵥ v) = R at e1 e2 j
  have a : J * A * J = A := by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2⁻¹ : ℝ) • (j * A + A * j - (J * e1 - e1 * J + (2 : ℝ) • e2))
  have c : A * J = -(J * A) := by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) j * A * J - J * a
  exact ⟨c, by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (-2⁻¹ : ℝ) • (e1 + c)⟩
theorem det_norm_le_lem_2 (hx : x ∈ aux_sym_4831 D (aux_sym_1372 l)) (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ * ‖D.aux_sym_9256 (aux_sym_6806 D y) x‖ ^ 2 = aux_decl_156 D y * aux_decl_156 D x ∧
    ‖(τ x - aux_sym_2528 (τ y)).det‖ ^ 2 * ρ ^ (2 * q : ℝ) = 4 ^ g * (((τ y).map im).det * ((τ x).map im).det) := by
  obtain ⟨b, m, e, aux_sym_8738⟩ := aux_decl_26 hy.1 hx.1
  have s1 : Lie.Sub D.L (LinearMap.eqLocus (aux_sym_1372 l).mulVecLin LinearMap.id) := fun u a v b => aux_eq_lem_14110 h a b
  have fb : aux_sym_1372 l *ᵥ b = b := (((aux_lem_25823 _ D.L y (aux_sym_10142 hy.1)).2.2.2.2.2.2 b m).2.2 _ s1 (s1 y hy.2)).1 (e ▸ sub_mem hx.2 hy.2)
  obtain ⟨s, t, c, f, ht, aux_sym_3081⟩ := aux_lem_14089 _ D.L y (aux_sym_10142 hy.1) b m.1
  replace aux_sym_3081 : ∀ a, aux_sym_1372 l *ᵥ c a = c a := aux_sym_3081 _ s1 (s1 y hy.2) fb
  have pc : ∀ a, c a ∈ D.pp y := fun a => (aux_lem_31058 D y hy.1).2.1.le (f.pos a).2.2.1
  have t1 : ∀ i, 0 < 1 - t i ^ 2 := fun i => sub_pos.2 (pow_lt_one₀ (f.pos i).1.le (ht.1 m i) two_ne_zero)
  have aux_sym_5270 : ∀ a, 0 ≤ c a ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ c a := fun a =>
    aux_eq_lem_15162 hy.1 (pc a) ▸ (aux_lem_13689 (aux_sym_10142 hy.1)).posSemidef.dotProduct_mulVec_nonneg (c a)
  have aux_sym_8744 := (congrArg (aux_decl_156 (aux_sym_8370 hy.1)) e).symm.trans (aux_sym_7541 (D := aux_sym_8370 hy.1) m f t1)
  have aux_sym_6713 := aux_decl_187 (D := aux_sym_8370 hy.1) ((aux_eq_lem_1843 hy.1).ge hx.1)
  refine ⟨_, aux_sym_6713, aux_sym_8744.trans_le (Finset.prod_le_one₀ (fun a _ => (Real.rpow_pos_of_pos (t1 a) _).le) fun a _ =>
    Real.rpow_le_one (t1 a).le (sub_le_self _ (sq_nonneg _)) (aux_sym_5270 a)), aux_decl_255 aux_lem_6194 aux_lem_11768 hy.1 hx.1, ?_⟩
  have j := ((aux_lem_18853 g).1 _ (aux_sym_178 h hy)).1
  have lie : ∀ u v, aux_sym_1372 l *ᵥ u = u → aux_sym_1372 l *ᵥ v = v → aux_sym_3178 r (ad D.L ℝ u *ᵥ v) = aux_sym_3178 r u * aux_sym_3178 r v - aux_sym_3178 r v * aux_sym_3178 r u :=
    fun u v a b => (h.lie u v a b).2.symm
  have aux_sym_5420 := fun a => (aux_sym_19 h hy (aux_sym_3081 a) (pc a)).1
  have r1 : ∀ a, aux_sym_3178 r (ad D.L ℝ (c a) *ᵥ y) = aux_sym_3178 r (c a) * aux_sym_822 (τ y) := fun a => by
    rw [aux_eq_lem_10312, map_neg, (aux_sym_19 h hy (aux_sym_3081 a) (pc a)).2, aux_sym_5420]
  have aux_sym_9003 : ∀ a a', a ≠ a' → aux_sym_3178 r (c a) * aux_sym_3178 r (c a') = 0 := fun a a' d => by
    have aux_sym_5336 := lie _ _ (aux_sym_3081 a) (aux_sym_3081 a')
    have aux_sym_5555 := lie _ _ (aux_sym_3081 a) (aux_eq_lem_14110 h (aux_sym_3081 a') hy.2)
    rw [show ad D.L ℝ _ *ᵥ _ = 0 from (f.aux_sym_4253 a a' d).1, map_zero] at aux_sym_5336
    rw [show ad D.L ℝ _ *ᵥ ad D.L ℝ _ *ᵥ y = 0 from (f.aux_sym_4253 a a' d).2, map_zero, r1] at aux_sym_5555
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2⁻¹ : ℝ) • (aux_sym_5555 * aux_sym_822 (τ y) - aux_sym_3178 r (c a') * aux_sym_5420 a * aux_sym_822 (τ y) + aux_sym_5336 * aux_sym_822 (τ y) * aux_sym_822 (τ y)) +
      aux_sym_3178 r (c a) * aux_sym_3178 r (c a') * j
  have aux_sym_6212 : ∀ a, (4 : ℝ) • aux_sym_3178 r (c a) ^ 3 = aux_sym_3178 r (c a) := fun a => by
    have k := congrArg (aux_sym_3178 r) (f.pos a).2.2.2
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, lie _ _ (aux_sym_3081 a) (aux_eq_lem_14110 h (aux_sym_3081 a) (aux_eq_lem_14110 h (aux_sym_3081 a) hy.2)),
      lie _ _ (aux_sym_3081 a) (aux_eq_lem_14110 h (aux_sym_3081 a) hy.2), r1] at k
    have := aux_sym_5420 a
    generalize aux_sym_822 (τ y) = J, aux_sym_3178 r (c a) = A at k j this
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((4 : ℝ) • A ^ 3 - A) * j - (k + (3 : ℝ) • (A * A * this) - A * this * A) * J
  obtain ⟨a1, a2⟩ := aux_sym_19 h hy fb ((aux_lem_31058 D y hy.1).2.1.le m.1)
  have aux_sym_1133 : (1 + (2 : ℝ) • aux_sym_3178 r b).det ^ 2 = (aux_decl_156 (aux_sym_8370 hy.1) x ^ (2 * q : ℝ)) ^ 2 := by
    have d0 : (aux_sym_822 (τ y)).det ≠ 0 := left_ne_zero_of_mul (by rw [← det_mul, j, det_neg]; simp)
    have d1 : (1 + (2 : ℝ) • aux_sym_3178 r b).det = (1 - (2 : ℝ) • aux_sym_3178 r b).det := mul_left_cancel₀ d0 (by
      rw [mul_comm _ (det (1 - _)), ← det_mul, ← det_mul]
      exact congrArg det (by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • a1))
    have d2 : aux_sym_3178 r b * aux_sym_3178 r b = ∑ a, t a ^ 2 • aux_sym_3178 r (c a) ^ 2 := by
      rw [f.sum, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => (Finset.sum_eq_single a (fun a' _ d => ?_) (by simp)).trans ?_ <;>
        simp only [map_smul, smul_mul_smul_comm, sq]
      rw [aux_sym_9003 _ _ d.symm, smul_zero]
    rw [sq, ← Real.rpow_mul_natCast aux_sym_6713.le, aux_sym_8744, ← Real.finsetProd_rpow _ _ fun a _ => (Real.rpow_pos_of_pos (t1 a) _).le]
    nth_rw 1 [d1]
    rw [← det_mul, show (1 - (2 : ℝ) • aux_sym_3178 r b) * (1 + (2 : ℝ) • aux_sym_3178 r b) = 1 - ∑ a, t a ^ 2 • (4 : ℝ) • aux_sym_3178 r (c a) ^ 2 by
      simp only [smul_comm _ (4 : ℝ), ← Finset.smul_sum, ← d2]; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module), prod_lem_28 _ _ (fun a => by
        linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (4 : ℝ) • (aux_sym_6212 a * aux_sym_3178 r (c a))) fun a a' d => by
        linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (16 : ℝ) • (aux_sym_3178 r (c a) * aux_sym_9003 a a' d * aux_sym_3178 r (c a'))]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Real.rpow_mul (t1 a).le, trace_smul, ← aux_eq_lem_11820, (h.aux_sym_752 y hy _ (aux_sym_3081 a)).1 (pc a), aux_eq_lem_15162 hy.1 (pc a), smul_eq_mul]
    congr 1
    push_cast
    ring
  obtain ⟨W, aux_sym_3055, aux_sym_2416⟩ := aux_sym_8472 h hx hy
  have aux_sym_3129 := (aux_sym_178 h hy).2.det_pos
  have x0 := (aux_sym_178 h hx).2.det_pos
  have v := aux_sym_10069 (M := 1 + (2 : ℝ) • aux_sym_3178 r b) (Eq.trans (by
    rw [aux_sym_8738, Lie.aux_sym_6817, map_add (aux_sym_9299 r), map_smul, ← aux_eq_lem_2764, ← aux_eq_lem_2764, Lie.aux_sym_1028, a2, ← neg_eq_iff_eq_neg.2 a1, map_add, map_one, complex_eq_lem_452,
      map_neg, map_mul]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_assoc, (aux_sym_7358 (aux_sym_178 h hy)).2.1, Matrix.mul_smul, smul_neg,
      smul_smul, I_mul_I]
    module) aux_sym_3055)
  have n := congrArg (fun M => ‖det M‖) aux_sym_2416
  simp only [det_mul, norm_mul, aux_eq_lem_1978, norm_pow, norm_I, Complex.norm_ofNat, mul_one, norm_real, Real.norm_of_nonneg aux_sym_3129.le] at n
  rw [← (pow_left_inj₀ (nonneg_of_mul_nonneg_left (v ▸ by positivity) aux_sym_3129) (by positivity) two_ne_zero).1 aux_sym_1133,
    show (4 : ℝ) ^ g = 2 ^ g * 2 ^ g by rw [← mul_pow]; norm_num]
  refine mul_right_cancel₀ aux_sym_3129.ne' ?_
  linear_combination ‖(τ x - aux_sym_2528 (τ y)).det‖ ^ 2 * v +
    ((τ x).map im).det * (‖(τ x - aux_sym_2528 (τ y)).det‖ * ‖W.det‖ + 2 ^ g * ((τ y).map im).det) * n
theorem aux_sym_5181 (k : aux_sym_8323) (σ : aux_sym_3628 g) : ∃ f, D.aux_sym_8435 f ∧ ∀ x ∈ aux_sym_4831 D (aux_sym_1372 l), (τ x - σ).det = f x := by
  choose f a b using aux_sym_5811 h k
  exact ⟨fun x => (of fun i j => f i j x - σ i j).det, aux_sym_6395 fun i j => sub_mem (S := Subring _) (H := AuxStruct23.aux_sym_5811 D) (a i j)
    ⟨_, differentiableOn_const (σ i j), fun _ _ => rfl⟩, fun x hx => congrArg det (Matrix.ext fun i j => congrArg (· - _) (b i j x hx))⟩
omit h in
theorem aux_sym_1543 (k : aux_sym_8323) : auxDef_3082 := fun n g q => by
  refine ⟨max (2 * q.num).toNat 1, q.den, by omega, q.den_pos, fun D l r τ B _ _ h => ?_⟩
  obtain e | ⟨y, hy⟩ := (aux_sym_4831 D (aux_sym_1372 l)).eq_empty_or_nonempty
  · exact ⟨0, zero_mem (AuxStruct23.aux_sym_5811 D), by simp [e]⟩
  have e : (2 * q : ℝ) * q.den = (max (2 * q.num).toNat 1 : ℕ) := by
    have := Rat.num_pos.2 h.inv.2.2.2.2
    rw [show ((max (2 * q.num).toNat 1 : ℕ) : ℝ) = ((2 * q.num : ℤ) : ℝ) from mod_cast (by omega), mul_assoc]
    have := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num q)
    push_cast at this ⊢
    rw [this]
  generalize max (2 * q.num).toNat 1 = p, q.den = b at e
  obtain ⟨f, f1, f2⟩ := aux_sym_5181 h k (aux_sym_2528 (τ y))
  have aux_sym_5270 := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  refine ⟨fun x => (√(aux_decl_156 D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b) : ℝ) * f x ^ b / D.aux_sym_9256 (aux_sym_6806 D y) x ^ p,
    aux_sym_10665.P.aux_lem_2751 ((AuxStruct23.aux_sym_5811 D).mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ ((AuxStruct23.aux_sym_5811 D).pow_mem f1 b)) (aux_sym_4852 _) aux_sym_5270 p, fun x hx => ?_⟩
  obtain ⟨ρ, aux_sym_9724, -, n1, aux_sym_6544⟩ := det_norm_le_lem_2 h hx hy
  have aux_sym_3129 := (aux_sym_178 h hy).2.det_pos
  have aux_sym_6713 := aux_decl_187 hy.1
  have aux_sym_5336 := norm_pos_iff.2 (aux_sym_5270 x hx.1)
  replace aux_sym_6544 := congrArg (· ^ b) aux_sym_6544
  replace n1 := congrArg (· ^ p) n1
  simp only [mul_pow, ← Real.rpow_mul_natCast aux_sym_9724.le, e, Real.rpow_natCast] at n1 aux_sym_6544
  rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, norm_real, div_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), mul_pow]
  field_simp
  linear_combination (‖D.aux_sym_9256 (aux_sym_6806 D y) x‖ ^ 2) ^ p * aux_sym_6544 - (‖(τ x - aux_sym_2528 (τ y)).det‖ ^ 2) ^ b * n1
variable (k : aux_sym_8323) {𝒥 : aux_sym_3583 D.n ℝ → ℂ} {C : ℝ} {p b : ℕ} (a : D.aux_sym_8435 𝒥) (C0 : 0 < C)
  (e : ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), ‖𝒥 y‖ ^ 2 * aux_decl_156 D y ^ p = C * ((τ y).map im).det ^ b)
include C0 e
theorem aux_sym_9316 (hx : x ∈ aux_sym_4831 D (aux_sym_1372 l)) : 𝒥 x ≠ 0 := fun z => by
  have := e x hx
  have x0 := (aux_sym_178 h hx).2.det_pos
  rw [z, norm_zero, zero_pow two_ne_zero, zero_mul] at this
  exact absurd this (by positivity)
include k a
theorem aux_sym_5331 (hx : x ∈ aux_sym_4831 D (aux_sym_1372 l)) (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) :
    𝒥 x * star (𝒥 y) * D.aux_sym_9256 (aux_sym_6806 D y) x ^ p * ((2 * I) ^ g) ^ b = C * (τ x - aux_sym_2528 (τ y)).det ^ b := by
  obtain ⟨f, f1, f2⟩ := aux_sym_5181 h k (aux_sym_2528 (τ y))
  have aux_sym_5270 := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  have aux_sym_3129 := (aux_sym_178 h hy).2.det_pos
  have aux_sym_6713 := aux_decl_187 hy.1
  have n : ∀ x ∈ aux_sym_4831 D (aux_sym_1372 l), 𝒥 x * D.aux_sym_9256 (aux_sym_6806 D y) x ^ p ≠ 0 ∧ f x ^ b ≠ 0 ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ (x = y → ρ = 1) ∧
      ‖𝒥 x * D.aux_sym_9256 (aux_sym_6806 D y) x ^ p / f x ^ b‖ ^ 2 = C * aux_decl_156 D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b * ρ ^ (2 * q * b - p : ℝ) :=
    fun x hx => by
      obtain ⟨ρ, aux_sym_9724, h_step_16186, n1, aux_sym_6544⟩ := det_norm_le_lem_2 h hx hy
      have d := det_ne_zero_lem_38 h hx hy
      refine ⟨mul_ne_zero (aux_sym_9316 h C0 e hx) (pow_ne_zero _ (aux_sym_5270 x hx.1)), f2 x hx ▸ pow_ne_zero _ d, ρ, aux_sym_9724, h_step_16186, fun z => ?_, ?_⟩
      · rw [z, show ‖D.aux_sym_9256 (aux_sym_6806 D y) y‖ = aux_decl_156 D y from rfl, sq] at n1
        exact (mul_eq_right₀ (mul_pos aux_sym_6713 aux_sym_6713).ne').1 n1
      replace aux_sym_6544 := congrArg (· ^ b) aux_sym_6544
      replace n1 := congrArg (· ^ p) n1
      have := norm_pos_iff.2 d
      simp only [mul_pow] at n1 aux_sym_6544
      rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, Real.rpow_sub aux_sym_9724, Real.rpow_mul_natCast aux_sym_9724.le, Real.rpow_natCast, mul_pow]
      field_simp
      linear_combination ‖𝒥 x‖ ^ 2 * (4 ^ g) ^ b * ((τ y).map im).det ^ b * n1 +
        aux_decl_156 D y ^ p * (4 ^ g) ^ b * ((τ y).map im).det ^ b * e x hx - C * aux_decl_156 D y ^ p * aux_sym_6544
  have a1 : D.aux_sym_8435 fun x => 𝒥 x * D.aux_sym_9256 (aux_sym_6806 D y) x ^ p := (AuxStruct23.aux_sym_5811 D).mul_mem a ((AuxStruct23.aux_sym_5811 D).pow_mem (aux_sym_4852 _) p)
  have a2 : D.aux_sym_8435 fun x => f x ^ b := (AuxStruct23.aux_sym_5811 D).pow_mem f1 b
  obtain ⟨aux_sym_2778, y2, _, -, -, h_step_28263, aux_sym_9215⟩ := n y hy
  rw [h_step_28263 rfl, Real.one_rpow] at aux_sym_9215
  have c : 𝒥 x * D.aux_sym_9256 (aux_sym_6806 D y) x ^ p / f x ^ b = 𝒥 y * D.aux_sym_9256 (aux_sym_6806 D y) y ^ p / f y ^ b := by
    obtain z | z := le_total 0 (2 * q * b - p : ℝ)
    · refine aux_sym_2745 h k hy a1 a2 (fun x hx => ?_) hx
      obtain ⟨-, aux_sym_9368, ρ, aux_sym_9724, h_step_16186, -, aux_sym_647⟩ := n x hx
      exact ⟨aux_sym_9368, pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 (aux_sym_647 ▸ aux_sym_9215 ▸
        mul_le_mul_of_nonneg_left (Real.rpow_le_one aux_sym_9724.le h_step_16186 z) (by positivity))⟩
    · rw [← inv_div, ← inv_div (f y ^ b)]
      refine congrArg Inv.inv (aux_sym_2745 h k hy a2 a1 (fun x hx => ?_) hx)
      obtain ⟨x1, -, ρ, aux_sym_9724, h_step_16186, -, aux_sym_647⟩ := n x hx
      refine ⟨x1, ?_⟩
      rw [← inv_div, ← inv_div _ (f y ^ b), norm_inv, norm_inv]
      exact inv_anti₀ (norm_pos_iff.2 (div_ne_zero aux_sym_2778 y2)) (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1
        (aux_sym_647 ▸ aux_sym_9215 ▸ mul_le_mul_of_nonneg_left (Real.one_le_rpow_of_pos_of_le_one_of_nonpos aux_sym_9724 h_step_16186 z) (by positivity)))
  have aux_sym_5223 := congrArg ofReal (e y hy)
  rw [div_eq_div_iff (n x hx).2.1 y2, ← f2 x hx, ← f2 y hy, aux_eq_lem_1978, (k D y hy.1).2.1, mul_pow] at c
  generalize ((τ y).map im).det = Y at c aux_sym_5223 aux_sym_3129
  push_cast at aux_sym_5223
  rw [← mul_conj', starRingEnd_apply] at aux_sym_5223
  refine mul_right_cancel₀ (pow_ne_zero b (ofReal_ne_zero.2 aux_sym_3129.ne')) ?_
  linear_combination star (𝒥 y) * c + (τ x - aux_sym_2528 (τ y)).det ^ b * aux_sym_5223

end aux_sym_6671.aux_sym_10278.R
