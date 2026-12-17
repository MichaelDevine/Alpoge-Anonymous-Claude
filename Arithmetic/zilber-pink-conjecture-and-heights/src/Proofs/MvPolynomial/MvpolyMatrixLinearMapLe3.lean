import Proofs.MvPolynomial.MvpolyMatrixDet245
import Proofs.MvPolynomial.MvpolyPolyMatrix181
import Proofs.General.AuxLeLemmas198
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2
import Proofs.Matrix.MatrixDetTraceEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxNs6027
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix MvPolynomial Complex Filter Topology
open scoped Real
variable {D : AuxStruct54} {a b r q m M R R' : ℕ}

theorem aux_sym_4426 {y : aux_sym_3583 D.n ℝ} (h : y ∈ D.X) (x : aux_sym_3583 D.n ℝ) : 0 ≤ x ⬝ᵥ D.aux_sym_6532 y *ᵥ x :=
  (connectedComponentIn_subset _ _ h).2.posSemidef.dotProduct_mulVec_nonneg x
theorem le_of_complex_lem_99 {y : aux_sym_3583 D.n ℝ} (h : y ∈ D.X) (e : aux_sym_3583 D.n ℂ) : 0 ≤ aux_sym_228 D y e :=
  (add_nonneg (aux_sym_4426 h fun i => (e i).re) (aux_sym_4426 h fun i => (e i).im)).trans_eq (by
    simp [aux_sym_228, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib])
theorem aux_lem_28044 (h : AuxStruct92 D b) (l : b ≤ R) : AuxStruct92 D R where
  aux_sym_10448 := ⟨le_trans h.aux_sym_10448.1 l, h.aux_sym_10448.2.1.trans l, fun i j k => (h.aux_sym_10448.2.2 i j k).trans (Nat.cast_le.2 l)⟩
  aux_sym_5608 β z ρ u n t v x := by
    have p : ‖t - z‖ < ρ := mem_ball_iff_norm.1 v
    have k : (ρ / (ρ - ‖t - z‖)) ^ b ≤ (ρ / (ρ - ‖t - z‖)) ^ R :=
      pow_le_pow_right₀ ((one_le_div (sub_pos.2 p)).2 (sub_le_self _ (norm_nonneg _))) l
    exact (h.aux_sym_5608 β z ρ u n t v x).imp
      (·.trans (mul_le_mul_of_nonneg_right k (aux_sym_4426 (u (Metric.mem_ball_self ((norm_nonneg _).trans_lt p))) x)))
      (·.trans (mul_le_mul_of_nonneg_right k (aux_sym_4426 (u v) x)))
  aux_sym_10015 y u y₁ v e := (h.aux_sym_10015 y u y₁ v e).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (le_of_complex_lem_99 u _))
theorem aux_lem_16562 {N : Fin a → aux_sym_3583 D.n ℚ} (h : auxDef_2385 R N) (l : R ≤ R') : auxDef_2385 R' N :=
  ⟨h.1.trans l, fun i j => AuxNs924.aux_sym_8505 (h.2.1 i j) l, h.2.2⟩
theorem aux_lem_14130 {n : ℕ} {γ : aux_sym_5527 n} (h : aux_sym_4990 R γ) (l : R ≤ R') : aux_sym_4990 R' γ := fun i j =>
  (h i j).imp (·.trans (Nat.cast_le.2 l)) (·.trans (Nat.cast_le.2 l))
theorem aux_lem_12521 {P : aux_sym_5527 D.n} {c c' : ℝ} {y : aux_sym_3583 D.n ℝ} (h : D.aux_sym_22 P c y) (l : c' ≤ c) : D.aux_sym_22 P c' y :=
  ⟨h.1, h.2.imp fun _ w => ⟨w.1, w.2.1, fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (w.2.2.1 i j), fun v =>
    (mul_le_mul_of_nonneg_right l (Finset.sum_nonneg fun i _ => mul_nonneg (w.2.1 i).le (sq_nonneg _))).trans (w.2.2.2 v)⟩⟩
theorem aux_eq_zero_lem_259 {N : aux_sym_3583 D.n ℚ} (h : ad D.L ℚ N * ad D.L ℚ N * ad D.L ℚ N = 0) : (D.e2 (aux_sym_135 (aux_sym_8218 N)) - 1) ^ 3 = 0 := by
  have e : ad D.L ℂ (aux_sym_135 (aux_sym_8218 N)) = (Rat.castHom ℂ).mapMatrix (ad D.L ℚ N) := by
    ext i j; simp [ad, aux_sym_135, aux_sym_8218, Matrix.sum_apply]
  have z : ad D.L ℂ (aux_sym_135 (aux_sym_8218 N)) ^ 3 = 0 := by rw [e, ← map_pow, pow_three', h, map_zero]
  rw [AuxStruct54.e2]
  generalize ad D.L ℂ (aux_sym_135 (aux_sym_8218 N)) = U at z
  rw [show 1 + U + (2 : ℂ)⁻¹ • U ^ 2 - 1 = U * (1 + (2 : ℂ)⁻¹ • U) by rw [mul_add, mul_one, mul_smul_comm, sq]; abel,
    ((Commute.one_right U).add_right ((Commute.refl U).smul_right _)).mul_pow, z, zero_mul]

section
variable {κ : Type} {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {c c' : ℕ → ℕ → ℕ}
theorem aux_lem_16931 {𝔉 h_step_26666 : aux_sym_3583 D.n ℝ → Prop} (h : aux_sym_4729.F.complexDistFinsetDef_2 D θ 𝔉 c) (u : ∀ y, h_step_26666 y → 𝔉 y) (l : ∀ δ e, c δ e ≤ c' δ e) :
    aux_sym_4729.F.complexDistFinsetDef_2 D θ h_step_26666 c' := fun δ e W e0 w T S v t s k =>
  h δ e W e0 w T S v t (fun p x => ⟨(s p x).1, u _ (s p x).2.1, (s p x).2.2⟩)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 (l δ e)) (Real.rpow_nonneg (zero_le_one.trans t) _)).trans_lt k)
theorem exists_of_card_lem_6 {ι : Type} [Fintype ι] {𝔉 : ι → aux_sym_3583 D.n ℝ → Prop} (h : ∀ i, aux_sym_4729.F.complexDistFinsetDef_2 D θ (𝔉 i) c) (k : Fintype.card ι ≤ R) :
    aux_sym_4729.F.complexDistFinsetDef_2 D θ (fun y => ∃ i, 𝔉 i y) fun δ e => R * c δ e := by
  classical
  intro δ e W e0 w T S v t s lt
  obtain ⟨i, hi⟩ : ∃ i, c δ e * T ^ (1 / (e : ℝ)) < (S.filter (𝔉 i)).card := by
    by_contra! n
    have h1 : S.card ≤ ∑ i, (S.filter (𝔉 i)).card := (Finset.card_le_card fun p x => (s p x).2.1.elim fun i z =>
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨x, z⟩⟩).trans Finset.card_biUnion_le
    have h2 : (S.card : ℝ) ≤ ∑ _i : ι, c δ e * T ^ (1 / (e : ℝ)) :=
      (Nat.cast_le.2 h1).trans ((Nat.cast_sum _ _).trans_le (Finset.sum_le_sum fun i _ => n i))
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h2
    refine lt.not_ge (h2.trans ?_)
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 k) (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (zero_le_one.trans t) _))
  obtain ⟨p, x, p', x', z⟩ := h i δ e W e0 w T _ v t
    (fun p x => let ⟨x, z⟩ := Finset.mem_filter.1 x; ⟨(s p x).1, z, (s p x).2.2⟩) hi
  exact ⟨p, (Finset.mem_filter.1 x).1, p', (Finset.mem_filter.1 x').1, z⟩
theorem aux_lem_2729 : aux_sym_4729.F.complexDistFinsetDef_2 D θ (fun _ => False) c :=
  aux_lem_16931 (exists_of_card_lem_6 (R := 1) (c := c) (ι := Empty) (𝔉 := fun _ _ => False) (·.elim) (by simp)) (fun _ => False.elim) fun _ _ => (one_mul _).le
end

theorem aux_le_lem_6580 (k : ℕ) (l : a ≤ b) : aux_sym_8248 k a ≤ aux_sym_8248 k b := k.rec l fun _ => Nat.pow_le_pow_right two_pos
theorem aux_le_lem_7277 {j k : ℕ} (l : j ≤ k) : aux_sym_8248 j a ≤ aux_sym_8248 k a := monotone_nat_of_le_succ (f := (aux_sym_8248 · a)) (fun _ => Nat.lt_two_pow_self.le) l
theorem aux_lem_8076 {k : ℕ} (u : a ≤ aux_sym_8248 k R) (v : b ≤ aux_sym_8248 k R) : a * b ≤ aux_sym_8248 (k + 2) R :=
  (Nat.mul_le_mul (u.trans Nat.lt_two_pow_self.le) (v.trans Nat.lt_two_pow_self.le)).trans ((pow_add _ _ _).ge.trans
    (Nat.pow_le_pow_right two_pos ((two_mul _).ge.trans (Nat.mul_le_pow (by decide) _))))
theorem exp_le_lem_224 {B C : ℕ} {u v σ : ℝ} (u0 : 0 ≤ u) (v0 : 0 ≤ v) (s0 : 0 ≤ σ) (aux_sym_10729 : 1 ≤ B) (hu : u ≤ B * Real.exp (B * σ))
    (aux_sym_6589 : v ≤ B * Real.exp (B * σ)) (h : (b * (3 * B)) ^ b ≤ C) (h' : b * B ≤ C) : aux_sym_9569 b (u + v) ≤ C * Real.exp (C * σ) := by
  have o : 1 ≤ B * Real.exp (B * σ) := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 aux_sym_10729) (Real.one_le_exp (by positivity))
  calc aux_sym_9569 b (u + v) ≤ (b * (3 * (B * Real.exp (B * σ)))) ^ b :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) b.cast_nonneg) b
    _ = ((b * (3 * B)) ^ b : ℕ) * Real.exp ((b * B : ℕ) * σ) := by
        push_cast; rw [mul_assoc (b : ℝ) B σ, Real.exp_nat_mul (B * σ) b, ← mul_pow]; congr 1; ring
    _ ≤ _ := mul_le_mul (Nat.cast_le.2 h) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h') s0)) (Real.exp_pos _).le
        C.cast_nonneg

theorem aux_decl_162 : aux_sym_2849 (3 / 4) a ⊆ aux_sym_2849 1 a := fun _ h j => lt_trans (by norm_num) (h j)
theorem aux_sym_3409 : aux_sym_8115 a ⊆ aux_sym_2849 (3 / 4) a := fun _ h j => lt_trans (by norm_num) (h j).2
theorem norm_exp_eq_lem (z : V a) (j : Fin a) : ‖aux_sym_2758 z j‖ = Real.exp (-(2 * π) * (z j).im) := by rw [aux_sym_2758, norm_exp]; simp
theorem aux_mem_lem_2597 {z : V a} (h : z ∈ aux_sym_2849 (3 / 4) a) : aux_sym_2758 z ∈ aux_sym_6279 900 a := fun j => ⟨exp_ne_zero _, by
  rw [norm_exp_eq_lem]
  have aux_sym_10106 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  have : Real.exp 1 ^ 6 ≤ 3 ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 6
  refine (Real.exp_le_exp.2 (show _ ≤ (6 : ℝ) by nlinarith [h j, Real.pi_le_four, Real.pi_pos])).trans_lt ?_
  linarith⟩
theorem aux_lem_1643 : Set.MapsTo aux_sym_2758 (aux_sym_2849 (3 / 4) a) (aux_sym_6279 1000 a) := fun _ h => aux_subset_lem_139 (by norm_num) (aux_mem_lem_2597 h)
theorem aux_le_lem_3914 {x : V a} (h : x ∈ AuxStruct101 a) : ∃ z : V a, (∀ j, |(z j).re| < 1 ∧ 0 ≤ (z j).im) ∧ aux_sym_2758 z = x := by
  have p := Real.pi_pos
  refine ⟨fun j => ⟨arg (x j) / (2 * π), -Real.log ‖x j‖ / (2 * π)⟩, fun j => ⟨?_, ?_⟩, funext fun j => ?_⟩
  · show |arg (x j) / (2 * π)| < 1
    rw [abs_div, abs_of_pos Real.two_pi_pos, div_lt_one Real.two_pi_pos]
    linarith [abs_arg_le_pi (x j)]
  · exact div_nonneg (neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) (h j).2)) Real.two_pi_pos.le
  · refine Eq.trans (congrArg exp (Complex.ext ?_ ?_)) (exp_log (h j).1)
    · simp [log_re]; field_simp
    · simp [log_im]; field_simp
def aux_decl_190 (z : V a) : V a →L[ℂ] V a := .pi fun j => aux_sym_2758 z j • (2 * π * I : ℂ) • .proj j
theorem deriv_lem_8 (z : V a) : HasFDerivAt aux_sym_2758 (aux_decl_190 z) z := hasFDerivAt_pi.2 fun j => ((hasFDerivAt_apply j z).const_mul (2 * π * I : ℂ)).cexp
theorem complex_analytic_lem_114 (z : V a) : AnalyticAt ℂ aux_sym_2758 z := analyticAt_pi_iff.2 fun j =>
  (analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt z)).cexp'
theorem aux_eq_lem_7407 (z : V a) (j : Fin a) : aux_decl_190 z (Pi.single j 1) = (2 * π * I * aux_sym_2758 z j) • Pi.single j 1 := funext fun i => by
  rcases eq_or_ne i j with rfl | h
  · simp [aux_decl_190, mul_comm]
  · simp [aux_decl_190, h]
theorem aux_injective_lem_120 (z : V a) : Function.Injective (aux_decl_190 z) := fun _ _ h => funext fun j =>
  mul_left_cancel₀ two_pi_I_ne_zero (mul_left_cancel₀ (exp_ne_zero _) (congrFun h j))
theorem aux_lem_19921 {φ : V a → V r} {z : V a} (d : DifferentiableAt ℂ φ (aux_sym_2758 z)) (i : Function.Injective (fderiv ℂ φ (aux_sym_2758 z))) (v : V r) :
    ∀ᶠ w in 𝓝[≠] z, φ (aux_sym_2758 w) ≠ v :=
  (d.hasFDerivAt.comp z (deriv_lem_8 z)).eventually_ne
    ((((fderiv ℂ φ (aux_sym_2758 z)).comp (aux_decl_190 z)).toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 (i.comp (aux_injective_lem_120 z)))).imp fun _ h => h.2)
theorem aux_le_lem_8296 {z : V a} (u : z ∈ aux_sym_2849 (3 / 4) a) (j : Fin a) : 0 ≤ (z j).im + 1 := by linarith [u j]
theorem aux_lem_20000 {z : V a} (u : z ∈ aux_sym_2849 (3 / 4) a) {x : ℝ} (h : x * ∏ j, ‖aux_sym_2758 z j‖ ^ R ≤ R') (l : R' ≤ b) (l' : 8 * R ≤ b) :
    x ≤ b * Real.exp (b * ∑ j, ((z j).im + 1)) := by
  simp only [norm_exp_eq_lem, ← Real.exp_nat_mul, ← Real.exp_sum] at h
  rw [← le_mul_inv_iff₀ (Real.exp_pos _), ← Real.exp_neg] at h
  refine h.trans (mul_le_mul (Nat.cast_le.2 l) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le b.cast_nonneg)
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l') (aux_le_lem_8296 u j))
  have : 2 * π * (z j).im ≤ 8 * ((z j).im + 1) := by nlinarith [aux_le_lem_8296 u j, Real.pi_le_four, Real.pi_pos]
  have := mul_le_mul_of_nonneg_left this (R.cast_nonneg (α := ℝ))
  push_cast; linarith
theorem norm_exp_le_lem {z : V a} (u : z ∈ aux_sym_2849 (3 / 4) a) (v : ∀ j, |(z j).re| ≤ 1) (l : R * 3 ^ R ≤ b) (l' : R ≤ b) :
    R * (1 + ‖z‖) ^ R ≤ b * Real.exp (b * ∑ j, ((z j).im + 1)) := by
  have s0 : 0 ≤ ∑ j, ((z j).im + 1) := Finset.sum_nonneg fun j _ => aux_le_lem_8296 u j
  have n : ‖z‖ ≤ 2 + ∑ j, ((z j).im + 1) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
    have := Finset.single_le_sum (f := fun j => (z j).im + 1) (fun j _ => aux_le_lem_8296 u j) (Finset.mem_univ j)
    have : |(z j).im| ≤ (z j).im + 2 := abs_le.2 ⟨by linarith [u j], by linarith⟩
    linarith [norm_le_abs_re_add_abs_im (z j), v j]
  generalize ∑ j, ((z j).im + 1) = σ at s0 n
  calc R * (1 + ‖z‖) ^ R ≤ R * (3 * Real.exp σ) ^ R :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp σ]) R) R.cast_nonneg
    _ = (R * 3 ^ R : ℕ) * Real.exp (R * σ) := by push_cast; rw [Real.exp_nat_mul, mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul (Nat.cast_le.2 l) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l') s0)) (Real.exp_pos _).le
        b.cast_nonneg

theorem complex_lem_354 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : aux_sym_298.AuxStruct68 D) {y : E → aux_sym_3583 D.n ℝ} {z : E} {f : aux_sym_3583 D.n ℝ → ℂ}
    (u : ∀ᶠ w in 𝓝 z, y w ∈ D.X) (n : AnalyticAt ℂ (fun w => D.co D.y₀ (y w)) z) (h : aux_sym_2962.complexEventuallyNhdsDef_25 D f (y z)) :
    AnalyticAt ℂ (fun w => f (y w)) z := by
  obtain ⟨φ, p, k⟩ := h
  obtain ⟨L, hL⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have e : ∀ x ∈ D.X, L (D.co D.y₀ x) = c.cd x := fun x v => (congrArg L (c.bij.2 x v).2.2).symm.trans (LinearMap.congr_fun hL (c.cd x))
  have t : ContinuousAt y z := by
    refine ContinuousAt.congr (f := fun w => c.pt (L (D.co D.y₀ (y w)))) ?_ (u.mono fun w v => (congrArg c.pt (e _ v)).trans (c.bij.2 _ v).2.1)
    refine ContinuousAt.comp' (g := c.pt) (f := fun w => L (D.co D.y₀ (y w))) ?_
      (ContinuousAt.comp' (g := L) L.continuous_of_finiteDimensional.continuousAt n.continuousAt)
    exact (c.aux_sym_5420.1 _ ((e _ u.self_of_nhds).symm ▸ (c.bij.2 _ u.self_of_nhds).1)).continuousAt
  exact (AnalyticAt.comp (f := fun w => D.co D.y₀ (y w)) p n).congr (((tendsto_nhdsWithin_iff.2 ⟨t, u⟩).eventually k).mono fun w v => v.symm)

end aux_sym_4729.AuxNs475.AuxNs6027
