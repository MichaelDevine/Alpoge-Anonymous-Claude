module
public import Proofs.Matrix.MatrixDetZmodEqZero4
public import Proofs.Matrix.MatrixDetRingHomLe6
public import Proofs.NumberField.NumberFieldMatrixDet44
public import Proofs.NumberField.NumberFieldMatrixLinearMap14
public import Proofs.Topology.ComplexEventuallyFilterLe2

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

private theorem le_of_dist_lem_25 {w : ℍ} (hw : w ∈ Metric.ball complexDef_263 (1 / 5)) :
    w ∈ ModularGroup.fd ∧ 1 ≤ w.im ∧ w.im ≤ 2 := by
  have hd := dist_coe_le w complexDef_263
  have aux_sym_6739 : complexDef_263.im = 3 / 2 := by simp [complexDef_263, UpperHalfPlane.im]
  have aux_sym_8919 : complexDef_263.re = 0 := by simp [complexDef_263, UpperHalfPlane.re]
  have he : exp (dist w complexDef_263) ≤ 5 / 4 := by
    have h1 := Real.one_sub_le_exp_neg (1 / 5)
    have h2 : exp (1 / 5) * exp (-(1 / 5)) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_le_exp.2 (Metric.mem_ball.1 hw).le
    nlinarith [Real.exp_pos (1 / 5 : ℝ)]
  rw [aux_sym_6739, dist_eq_norm] at hd
  have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hd)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans hd)
  simp only [Complex.sub_re, Complex.sub_im, coe_re, coe_im, aux_sym_6739, aux_sym_8919] at h1 h2
  refine ⟨⟨?_, abs_le.2 ⟨by linarith, by linarith⟩⟩, by linarith, by linarith⟩
  rw [Complex.normSq_apply, coe_re, coe_im]
  nlinarith [mul_self_nonneg w.re]

private theorem norm_log_le_lem_6 (aux_sym_5952 : complexDef_569) (hS : normLogDef_3) (z : ℍ) :
    log⁺ ‖aux_sym_10519 z‖ ≤ 7 * iSupDef_5 z + 100 := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  obtain ⟨g₀, hg₀⟩ := ModularGroup.exists_max_im z
  have h1 : (g • z).im ≤ iSupDef_5 z :=
    le_ciSup (f := fun γ : SL(2, ℤ) => (γ • z).im) ⟨_, by rintro _ ⟨γ, rfl⟩; exact hg₀ γ⟩ g
  have h2 := (abs_le.1 (hS _ hg)).2
  rw [(aux_sym_5952.2 _ _).2 ⟨g, rfl⟩]
  nlinarith [Real.pi_lt_d2, (g • z).im_pos]

private theorem norm_lem_12 (g : SL(2, ℤ)) (z : ℍ) :
    ‖ModularForm.discriminant (g • z)‖ * (g • z).im ^ 6 =
      ‖ModularForm.discriminant z‖ * z.im ^ 6 := by
  have hg : (g : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨g, rfl⟩
  have hΔ : ModularForm.discriminant (g • z) = denom g z ^ (12 : ℤ) * ModularForm.discriminant z :=
    SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hg z
  have hd : ‖denom g z‖ ≠ 0 := norm_ne_zero_iff.2 (denom_ne_zero g z)
  rw [hΔ, ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq, norm_mul, norm_zpow]
  field_simp

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : auxDef_10244 p}
  {F : matrixZmodDef_42 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : matrixZmodDef_42 p}

private theorem complex_norm_le_lem_112 (aux_sym_5952 : complexDef_569) (hH : complexLogSumDef_2)
    (hD : expLogFinsetDef_3) (hS : normLogDef_3) {b : ℝ} (hb : 1 ≤ b) (M : ℕ) (τ : ℍ) {w : ℍ}
    (hw : w ∈ ModularGroup.fd) (aux_sym_5848 : w.im ≤ 2) :
    ∑ k ∈ Finset.Icc 1 M, exp (-(k : ℝ) / b) * ∑ x ∈ finsetDef_423 k,
        log⁺ ‖aux_sym_10519 τ - aux_sym_10519 (ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2))‖ ≤
      b ^ 2 * (2 * (log⁺ ‖aux_sym_10519 τ‖ + 101) + 14 * 10 ^ 5 * log (2 * b)) := by
  have h_step_35628 : 0 ≤ log⁺ ‖aux_sym_10519 τ‖ := Real.posLog_nonneg
  have h_step_12338 : ∀ k ∈ Finset.Icc 1 M, exp (-(k : ℝ) / b) * ∑ x ∈ finsetDef_423 k,
      log⁺ ‖aux_sym_10519 τ - aux_sym_10519 (ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2))‖ ≤
        (log⁺ ‖aux_sym_10519 τ‖ + 101) * (((finsetDef_423 k).card : ℝ) * exp (-(k : ℝ) / b)) +
          7 * 10 ^ 4 * ((ArithmeticFunction.sigma 1 k : ℝ) * log (2 * k) * exp (-(k : ℝ) / b)) := by
    intro k hk
    have aux_sym_6640 := (Finset.mem_Icc.1 hk).1
    have aux_sym_2202 := hH k aux_sym_6640 w hw aux_sym_5848 (fun x => ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2)) (by
      intro x hx
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hx
      have ha : 0 < x.1 := Nat.pos_of_ne_zero fun h => by rw [h] at h1; omega
      have hd : 0 < x.2.2 := by omega
      have aux_sym_6739 : 0 < ((x.1 * (w : ℂ) + x.2.1) / x.2.2).im := by
        have := w.im_pos
        simp only [Complex.div_natCast_im, Complex.add_im, Complex.mul_im, Complex.natCast_re,
          coe_im, Complex.natCast_im, zero_mul, add_zero]
        positivity
      rw [ofComplex_apply_of_im_pos aux_sym_6739])
    have hx : ∀ x ∈ finsetDef_423 k,
        log⁺ ‖aux_sym_10519 τ - aux_sym_10519 (ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2))‖ ≤
          (log⁺ ‖aux_sym_10519 τ‖ + 101) + 7 * iSupDef_5 (ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2)) := by
      intro x _
      have h1 := Real.posLog_norm_add_le (aux_sym_10519 τ)
        (-aux_sym_10519 (ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2)))
      rw [norm_neg, ← sub_eq_add_neg] at h1
      linarith [norm_log_le_lem_6 aux_sym_5952 hS (ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2)),
        Real.log_two_lt_d9]
    have hsum := Finset.sum_le_sum hx
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    nlinarith [exp_pos (-(k : ℝ) / b)]
  refine (Finset.sum_le_sum h_step_12338).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left (exp_finset_le_lem_7 (b := b) (by linarith) M)
    (show 0 ≤ log⁺ ‖aux_sym_10519 τ‖ + 101 by linarith)
  have h2 := hD b hb (M + 1)
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.add_one_pos M),
    Finset.Ico_add_one_right_eq_Icc] at h2
  simp only [ArithmeticFunction.map_zero, Nat.cast_zero, zero_mul, zero_add] at h2
  linarith

private theorem zmod_log_le_lem_14 (hL : matrixZmodPrimeDef_15) (hp : 37 ≤ p) (g : SL(2, ZMod p)) :
    ∃ s : Finset SL(2, ℤ),
      ⌈((p : ℝ) ^ 160) ^ 2 / (1000 * p ^ 3 * log ((p : ℝ) ^ 160) ^ 2)⌉₊ ≤ s.card ∧
      ∀ γ ∈ s, SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ = g ∧
        ∀ i j, |(γ i j : ℝ)| ≤ (p : ℝ) ^ 160 := by
  have h1 : ∀ e f, e ≤ 5 * f → 2 ^ e ≤ p ^ f := fun e f he =>
    calc 2 ^ e ≤ 2 ^ (5 * f) := Nat.pow_le_pow_right two_pos he
      _ = (2 ^ 5) ^ f := pow_mul 2 5 f
      _ ≤ p ^ f := Nat.pow_le_pow_left (by omega) f
  have h := hL p g (p ^ 160) (Nat.pow_le_pow_right (by omega) (by omega)) (h1 800 160 (by omega))
  generalize hT : p ^ 160 = T at h
  have hT' : (p : ℝ) ^ 160 = T := by rw [← hT, Nat.cast_pow]
  rw [hT']
  set S := (Fintype.piFinset fun _ : Fin 2 => Fintype.piFinset fun _ : Fin 2 =>
    Finset.Icc (-(T : ℤ)) T).filter
    fun M => (Matrix.of M).det = 1 ∧ (Matrix.of M).map (Int.cast : ℤ → ZMod p) = g
  refine ⟨S.subtype fun M => (Matrix.of M).det = 1, ?_, fun γ hγ => ?_⟩
  · refine le_trans ?_ (Finset.card_subtype _ S).ge
    rw [Finset.filter_true_of_mem fun M hM => (Finset.mem_filter.1 hM).2.1]
    exact Nat.ceil_le.2 h
  · obtain ⟨h2, -, h3⟩ := Finset.mem_filter.1 (Finset.mem_subtype.1 hγ)
    refine ⟨Subtype.ext h3, fun i j => ?_⟩
    have h4 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 h2 i) j)
    exact_mod_cast abs_le.2 h4

private theorem zmod_log_le_lem_8 (hp : 37 ≤ p) {k : ℝ} (hk : 0 ≤ k) :
    expLogDef_6 k ((p : ℝ) ^ 160)
      ⌈((p : ℝ) ^ 160) ^ 2 / (1000 * p ^ 3 * log ((p : ℝ) ^ 160) ^ 2)⌉₊
      (Fintype.card SL(2, ZMod p)) ≤ 10 ^ 15 * k * log p ^ 3 := by
  have hp' : (37 : ℝ) ≤ p := by exact_mod_cast hp
  have hL : 1 ≤ log (p : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hM := Nat.le_ceil (((p : ℝ) ^ 160) ^ 2 / (1000 * p ^ 3 * log ((p : ℝ) ^ 160) ^ 2))
  have hn := zmod_card_le_lem_11 (p := p)
  have he : exp 4 ≤ 81 := by
    have h : exp 4 = exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    exact (pow_le_pow_left₀ (exp_pos 1).le (Real.exp_one_lt_d9.le.trans
      (show _ ≤ (3 : ℝ) by norm_num)) 4).trans (by norm_num)
  unfold expLogDef_6
  generalize ⌈((p : ℝ) ^ 160) ^ 2 / (1000 * p ^ 3 * log ((p : ℝ) ^ 160) ^ 2)⌉₊ = M at hM ⊢
  rw [Real.log_pow] at hM ⊢
  have hT : 0 < ((p : ℝ) ^ 160) ^ 2 := by positivity
  generalize ((p : ℝ) ^ 160) ^ 2 = U at hM hT ⊢
  generalize log (p : ℝ) = L at hM hL ⊢
  push_cast at hM ⊢
  calc _ ≤ 100 * 81 * k * U * (325 * L) /
        (U / (1000 * p ^ 3 * (160 * L) ^ 2) * (p ^ 3 / 2)) := by
        gcongr <;> linarith
    _ = (100 * 81 * 325 * 2000 * 25600) * k * L ^ 3 := by
        field_simp
        ring
    _ ≤ _ := by
        gcongr
        norm_num

private theorem AuxNs6518.of_complex_lem_6 {A a : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (h : AuxNs6518 p A f φ) (ha : A ≤ p * a) :
    IsBoundedAtImInfty fun τ => f τ * ModularForm.discriminant τ ^ a := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1
    (Metric.isBounded_range_of_tendsto _ (h.2 UpperHalfPlane.I).summable.tendsto_atTop_zero)
  refine isBoundedAtImInfty_iff.2 ⟨B * 2 * 4 ^ a, 1 + p, fun τ hτ => ?_⟩
  have hq : ‖qParam p τ‖ ≤ ‖qParam p (UpperHalfPlane.I : ℍ)‖ * (1 / 2) := by
    have h2 : exp (-1) ≤ 1 / 2 := Real.exp_neg_one_lt_d9.le.trans (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    rw [norm_qParam, norm_qParam, ← Real.exp_add, Real.exp_le_exp, coe_im, coe_im, I_im,
      div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    nlinarith [Real.pi_gt_three]
  have h1 : ‖qParam p τ ^ A * f τ‖ ≤ B * 2 := by
    refine (h.2 τ).norm_le_of_bounded (hasSum_geometric_two.mul_left B) fun k => ?_
    have h2 := hB _ ⟨k, rfl⟩
    rw [norm_mul, norm_pow] at h2 ⊢
    calc _ ≤ ‖φ k‖ * (‖qParam p (UpperHalfPlane.I : ℍ)‖ * (1 / 2)) ^ k := by gcongr
      _ = ‖φ k‖ * ‖qParam p (UpperHalfPlane.I : ℍ)‖ ^ k * (1 / 2) ^ k := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by gcongr
  have h2 : exp (-2 * π * τ.im) ^ a ≤ ‖qParam p τ‖ ^ A := by
    have h3 : (A : ℝ) ≤ p * a := by exact_mod_cast ha
    rw [norm_qParam, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp, coe_im,
      ← mul_div_assoc, le_div_iff₀ hp]
    nlinarith [mul_pos Real.pi_pos τ.im_pos]
  rw [norm_mul, norm_pow] at h1 ⊢
  calc _ ≤ ‖f τ‖ * (4 * exp (-2 * π * τ.im)) ^ a := by
        gcongr
        exact norm_exp_le_lem_25 τ (by linarith)
    _ ≤ ‖f τ‖ * (4 ^ a * ‖qParam p τ‖ ^ A) := by
        rw [mul_pow]
        gcongr
    _ = ‖qParam p τ‖ ^ A * ‖f τ‖ * 4 ^ a := by ring
    _ ≤ _ := by gcongr

variable {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → aux_sym_540 p}
  {m : matrixZmodDef_42 p → Fin r → Fin r → aux_sym_540 p} {R : matrixZmodDef_42 p → ℍ → ℍ → ℂ}

private theorem AuxNs4997.zmod_norm_le_of_det_lem (aux_sym_5952 : complexDef_569) (hH : complexLogSumDef_2)
    (hD : expLogFinsetDef_3) (hS : normLogDef_3)
    (H : AuxNs5506 t N₀ m₀ c F) (hp : 37 ≤ p) (ht : t ≠ 0)
    (h : AuxNs4997 c m₀ N₀ t A r b β n m R) (hψ : ψ.det = t) (τ : ℍ) {w : ℍ}
    (hw : w ∈ ModularGroup.fd) (aux_sym_5848 : w.im ≤ 2) :
    log⁺ ‖∏ g : SL(2, ZMod p), R ((g⁻¹).1 * ψ) τ w‖ ≤
      Fintype.card SL(2, ZMod p) * (10 ^ 19 * N₀ * (log⁺ ‖aux_sym_10519 τ‖ + log p)) := by
  have hbij := det_zmod_eq_lem_2 ht hψ
  have hp' : (37 : ℝ) ≤ p := by exact_mod_cast hp
  have hs : (6 : ℝ) ≤ √p := Real.le_sqrt_of_sq_le (by linarith)
  have hss : √(p : ℝ) ^ 2 = p := Real.sq_sqrt (by linarith)
  have hL : 1 ≤ log (p : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h_step_35628 : 0 ≤ log⁺ ‖aux_sym_10519 τ‖ := Real.posLog_nonneg
  have hn := zmod_card_le_lem_11 (p := p)
  have hcard : ((Finset.univ.filter fun φ : matrixZmodDef_42 p => φ.det = t ∧ φ 1 0 = 0).card : ℝ) ≤
      Fintype.card SL(2, ZMod p) := by
    rw [Nat.cast_le, ← Finset.card_univ, Finset.card_nbij _ hbij.1 hbij.2.1 hbij.2.2]
    exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ hφ => hφ.1)
  rw [Finset.prod_nbij (g := fun φ => R φ τ w) _ hbij.1 hbij.2.1 hbij.2.2 fun _ _ => rfl,
    h.prod_eq aux_sym_5952 H ht, norm_mul, norm_pow, Complex.norm_natCast]
  refine Real.posLog_mul.trans ?_
  rw [Real.posLog_pow, Real.log_of_nat_eq_posLog, norm_prod]
  set u : ℕ → ℝ := fun k => ∑ x ∈ finsetDef_423 k,
    log⁺ ‖aux_sym_10519 τ - aux_sym_10519 (ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2))‖ with hu
  have hsum : ∀ e : ℝ, 1 ≤ e → 2 * e ≤ p ^ 2 → ∑ k ∈ Finset.Icc 1 m₀, exp (-(k : ℝ) / e) * u k ≤
      e ^ 2 * (10 ^ 7 * (log⁺ ‖aux_sym_10519 τ‖ + log p)) := fun e he aux_sym_5187 => by
    refine (complex_norm_le_lem_112 aux_sym_5952 hH hD hS he m₀ τ hw aux_sym_5848).trans ?_
    have h1 := Real.log_le_log (by linarith) aux_sym_5187
    rw [Real.log_pow] at h1
    push_cast at h1
    gcongr
    linarith
  have h1 := hsum √p (by linarith) (by nlinarith)
  have h2 := hsum (2 * (p * √p)) (by nlinarith) (by nlinarith)
  rw [mul_pow, mul_pow, hss] at h2
  rw [hss] at h1
  have h3 : log⁺ (∏ k ∈ Finset.Icc 1 m₀, ‖∏ x ∈ finsetDef_423 k,
      (aux_sym_10519 τ - aux_sym_10519 (ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2))) ^
        (24 * aux_sym_1679 c t !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat‖) ≤
      ∑ k ∈ Finset.Icc 1 m₀, 3 * 10 ^ 10 * N₀ * (p ^ 2 * (exp (-(k : ℝ) / √p) * u k) +
        exp (-(k : ℝ) / (2 * (p * √p))) * u k) := by
    refine (Real.posLog_prod _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [norm_prod, ← mul_assoc, ← add_mul, ← mul_assoc, hu, Finset.mul_sum]
    refine (Real.posLog_prod _ _).trans (Finset.sum_le_sum fun x hx => ?_)
    rw [norm_pow, Real.posLog_pow]
    refine mul_le_mul_of_nonneg_right (H.exp_le_of_matrix_det_lem hp ht hk ?_) Real.posLog_nonneg
    rw [Matrix.det_fin_two_of, ← (Finset.mem_filter.1 hx).2.1]
    simp
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h3
  refine (add_le_add le_rfl h3).trans ?_
  push_cast
  generalize (Fintype.card SL(2, ZMod p) : ℝ) = G at hn hcard ⊢
  have hG : 0 ≤ G := le_trans (Nat.cast_nonneg _) hcard
  calc _ ≤ 12 * N₀ * G * (log⁺ ‖aux_sym_10519 τ‖ + log p) +
        3 * 10 ^ 10 * N₀ * (5 * p ^ 3 * (10 ^ 7 * (log⁺ ‖aux_sym_10519 τ‖ + log p))) := by
        gcongr
        · linarith
        · nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (p : ℝ))]
    _ ≤ 12 * N₀ * G * (log⁺ ‖aux_sym_10519 τ‖ + log p) +
        3 * 10 ^ 10 * N₀ * (5 * (2 * G) * (10 ^ 7 * (log⁺ ‖aux_sym_10519 τ‖ + log p))) := by gcongr
    _ = G * ((12 + 3 * 10 ^ 18) * N₀ * (log⁺ ‖aux_sym_10519 τ‖ + log p)) := by ring
    _ ≤ _ := by
        gcongr
        norm_num

private theorem AuxNs4997.of_det_lem_25 (h : AuxNs4997 c m₀ N₀ t A r b β n m R)
    (hψ : ψ.det = t) (τ : ℍ) :
    MDiff (fun z => R ψ τ z * ModularForm.discriminant z ^ (10 ^ 8 * (N₀ / 50000))) ∧
      IsBoundedAtImInfty fun z => R ψ τ z * ModularForm.discriminant z ^ (10 ^ 8 * (N₀ / 50000)) := by
  have ha : A ≤ p * (10 ^ 8 * (N₀ / 50000)) := h.pole.trans_eq (by ring)
  generalize 10 ^ 8 * (N₀ / 50000) = a at ha ⊢
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.2.ne'
  have e : (fun z => R ψ τ z * ModularForm.discriminant z ^ a) = ∑ i, ∑ i',
      ((n : ℂ)⁻¹ * (m ψ i i' * b i τ)) • fun z => b i' z * ModularForm.discriminant z ^ a := by
    funext z
    rw [← inv_mul_cancel_left₀ hn (R ψ τ z), h.tensor ψ τ z hψ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
      mul_assoc]
  have hΔ : MDiff ModularForm.discriminant := CuspForm.discriminant.holo'
  rw [e]
  refine ⟨?_, ?_⟩
  · exact .sum fun i _ => .sum fun i' _ => .const_smul _ ((h.expansion i').1.mul (hΔ.pow a))
  · exact Submodule.sum_mem (Filter.boundedFilterSubmodule ℂ atImInfty) fun i _ =>
      Submodule.sum_mem (Filter.boundedFilterSubmodule ℂ atImInfty) fun i' _ =>
        Submodule.smul_mem (Filter.boundedFilterSubmodule ℂ atImInfty) _
          ((h.expansion i').of_complex_lem_6 ha)

private theorem AuxNs4997.aux_le_lem_6907 (hI : complexDistExpDef) (hL : matrixZmodPrimeDef_15)
    (hp : 37 ≤ p) (h : AuxNs4997 c m₀ N₀ t A r b β n m R) (hψ : ψ.det = t) (τ : ℍ)
    {a : ℕ} (ha : a = 10 ^ 8 * (N₀ / 50000)) : ∃ w ∈ Metric.ball complexDef_263 (1 / 5), ∀ z : ℍ,
      (‖R ψ τ z‖ * (‖ModularForm.discriminant z‖ * z.im ^ 6) ^ a) ^ Fintype.card SL(2, ZMod p) ≤
        ‖∏ g : SL(2, ZMod p), R ((g⁻¹).1 * ψ) τ w‖ *
          ((‖ModularForm.discriminant w‖ * w.im ^ 6) ^ a) ^ Fintype.card SL(2, ZMod p) *
          exp (Fintype.card SL(2, ZMod p) * (6 * a * (|log z.im| + 10 ^ 15 * log p ^ 3))) := by
  have hp' : (37 : ℝ) ≤ p := by exact_mod_cast hp
  have aux_sym_6395 : ∀ g : SL(2, ZMod p), (g.1 * ψ).det = t := fun g => by
    rw [Matrix.det_mul, g.2, one_mul, hψ]
  have hnorm : ∀ (φ : matrixZmodDef_42 p) (z : ℍ),
      aux_sym_6391 (6 * a : ℕ) (fun z => R φ τ z * ModularForm.discriminant z ^ a) z =
        ‖R φ τ z‖ * (‖ModularForm.discriminant z‖ * z.im ^ 6) ^ a := fun φ z => by
    rw [aux_sym_6391, Real.rpow_natCast, norm_mul, norm_pow, mul_pow, pow_mul, mul_assoc]
  obtain ⟨w, hw, hb⟩ := hI SL(2, ZMod p) (SpecialLinearGroup.map (Int.castRingHom (ZMod p)))
    (fun g z => R ((g⁻¹).1 * ψ) τ z * ModularForm.discriminant z ^ a) (6 * a : ℕ) ((p : ℝ) ^ 160)
    ⌈((p : ℝ) ^ 160) ^ 2 / (1000 * p ^ 3 * log ((p : ℝ) ^ 160) ^ 2)⌉₊
    (fun g => ha ▸ (h.of_det_lem_25 (aux_sym_6395 _) τ).1)
    (fun g => ha ▸ (h.of_det_lem_25 (aux_sym_6395 _) τ).2) (Nat.cast_nonneg _)
    (one_le_pow₀ (by linarith))
    (Nat.ceil_pos.2 (by
      have := Real.log_pos (one_lt_pow₀ (show (1 : ℝ) < p by linarith) (n := 160) (by norm_num))
      positivity))
    (fun g γ z => by
      set γ' := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
      have h1 := (h.aux_sym_7223 _ γ γ τ z (aux_sym_6395 (g * γ')⁻¹)).1
      have h2 : γ.1.map ((↑) : ℤ → ZMod p) * (((g * γ')⁻¹).1 * ψ) = (g⁻¹).1 * ψ := by
        rw [← mul_assoc]
        congr 1
        change (γ' * (g * γ')⁻¹).1 = _
        rw [_root_.mul_inv_rev, mul_inv_cancel_left]
      rw [hnorm, hnorm, norm_lem_12, ← h1, h2])
    (zmod_log_le_lem_14 hL hp)
  refine ⟨w, hw, fun z => ?_⟩
  have h1 := hb 1 z
  simp only [hnorm] at h1
  rw [inv_one, show (1 : SL(2, ZMod p)).1 * ψ = ψ from one_mul ψ, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ← norm_prod] at h1
  refine h1.trans ?_
  have h2 := zmod_log_le_lem_8 hp (Nat.cast_nonneg (6 * a))
  gcongr
  push_cast at h2 ⊢
  linarith

private theorem AuxNs4997.norm_log_le_of_det_lem (aux_sym_5952 : complexDef_569) (hI : complexDistExpDef)
    (hL : matrixZmodPrimeDef_15) (hH : complexLogSumDef_2) (hD : expLogFinsetDef_3)
    (hS : normLogDef_3) (H : AuxNs5506 t N₀ m₀ c F) (hp : 37 ≤ p) (ht : t ≠ 0)
    (h : AuxNs4997 c m₀ N₀ t A r b β n m R) (hψ : ψ.det = t) (τ₁ : ℍ) {τ₂ : ℍ}
    (hτ : τ₂ ∈ ModularGroup.fd) : log ‖R ψ τ₁ τ₂‖ ≤
      10 ^ 30 * ((N₀ / 50000 : ℕ) : ℝ) * (log⁺ ‖aux_sym_10519 τ₁‖ + log⁺ ‖aux_sym_10519 τ₂‖ + log p ^ 3) := by
  have hp' : (37 : ℝ) ≤ p := by exact_mod_cast hp
  have aux_sym_9303 : 1 ≤ log (p : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have aux_sym_7299 : log (p : ℝ) ≤ log p ^ 3 := le_self_pow₀ aux_sym_9303 (by norm_num)
  have hJ₁ : 0 ≤ log⁺ ‖aux_sym_10519 τ₁‖ := Real.posLog_nonneg
  have h_step_18401 : 0 ≤ log⁺ ‖aux_sym_10519 τ₂‖ := Real.posLog_nonneg
  rcases (norm_nonneg (R ψ τ₁ τ₂)).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    positivity
  obtain ⟨w, hw, hb⟩ := h.aux_le_lem_6907 hI hL hp hψ τ₁ rfl
  obtain ⟨hw0, hw1, aux_sym_5848⟩ := le_of_dist_lem_25 hw
  have hP := h.zmod_norm_le_of_det_lem aux_sym_5952 hH hD hS H hp ht hψ τ₁ hw0 aux_sym_5848
  have hN₀ : (N₀ : ℝ) ≤ 100000 * (N₀ / 50000 : ℕ) := by
    have := h.pos.1
    exact_mod_cast (by omega : N₀ ≤ 100000 * (N₀ / 50000))
  have hG : (0 : ℝ) < Fintype.card SL(2, ZMod p) := by exact_mod_cast Fintype.card_pos
  have h1 := hb τ₂
  generalize Fintype.card SL(2, ZMod p) = G at hP hG h1
  generalize N₀ / 50000 = N at hN₀ h1 ⊢
  have hy : 1 / 2 ≤ τ₂.im := by
    nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ, τ₂.im_pos]
  have aux_sym_10764 : ‖ModularForm.discriminant w‖ * w.im ^ 6 ≤ exp 255 := by
    have h2 : exp (-2 * π * w.im) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    calc _ ≤ (4 * 1 * 2 ^ 6 : ℝ) := by
          gcongr
          exact (norm_exp_le_lem_25 w (by linarith)).trans (by gcongr)
      _ ≤ exp 255 := by linarith [Real.add_one_le_exp 255]
  have aux_sym_8976 : exp (-2 * π * τ₂.im - 3 + 6 * log τ₂.im) ≤
      ‖ModularForm.discriminant τ₂‖ * τ₂.im ^ 6 := by
    rw [Real.exp_add, show 6 * log τ₂.im = log (τ₂.im ^ 6) by rw [Real.log_pow]; norm_num,
      Real.exp_log (pow_pos τ₂.im_pos 6), Real.exp_sub]
    gcongr
    refine le_trans ?_ (norm_le_lem_171 τ₂ hy)
    gcongr
    linarith [Real.add_one_le_exp 3]
  have aux_sym_8200 : ‖∏ g : SL(2, ZMod p), R ((g⁻¹).1 * ψ) τ₁ w‖ ≤
      exp (G * (10 ^ 19 * N₀ * (log⁺ ‖aux_sym_10519 τ₁‖ + log p))) :=
    (Real.le_exp_log _).trans (Real.exp_le_exp.2 ((le_max_right _ _).trans hP))
  have h2 : (exp (log ‖R ψ τ₁ τ₂‖) * exp (-2 * π * τ₂.im - 3 + 6 * log τ₂.im) ^ (10 ^ 8 * N)) ^ G ≤
      exp (G * (10 ^ 19 * N₀ * (log⁺ ‖aux_sym_10519 τ₁‖ + log p))) * (exp 255 ^ (10 ^ 8 * N)) ^ G *
        exp (G * (6 * (10 ^ 8 * N : ℕ) * (|log τ₂.im| + 10 ^ 15 * log p ^ 3))) := by
    rw [Real.exp_log h0]
    have h_step_4790 : 0 ≤ ‖ModularForm.discriminant w‖ * w.im ^ 6 :=
      mul_nonneg (norm_nonneg _) (pow_nonneg w.im_pos.le 6)
    have hR := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (pow_nonneg (Real.exp_pos _).le _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le aux_sym_8976 (10 ^ 8 * N))
        (norm_nonneg (R ψ τ₁ τ₂))) G
    have hW := pow_le_pow_left₀ (pow_nonneg h_step_4790 _) (pow_le_pow_left₀ h_step_4790 aux_sym_10764 (10 ^ 8 * N)) G
    refine hR.trans (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul aux_sym_8200 hW
      (pow_nonneg (pow_nonneg h_step_4790 _) _) (Real.exp_pos _).le) (Real.exp_pos _).le))
  simp only [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, ← mul_add] at h2
  have h3 := le_of_mul_le_mul_left h2 hG
  have h4 : |log τ₂.im| ≤ log τ₂.im + 2 := by
    have h5 := Real.log_le_log (by norm_num) hy
    rw [one_div, Real.log_inv] at h5
    exact abs_le.2 ⟨by linarith [Real.log_two_lt_d9], by linarith⟩
  have h5 := (abs_le.1 (hS τ₂ hτ)).1
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  clear h1 h2 aux_sym_8200 aux_sym_10764 aux_sym_8976 hP hb
  push_cast at h3
  nlinarith [mul_le_mul_of_nonneg_left h4 hN, mul_le_mul_of_nonneg_left h5 hN,
    mul_le_mul_of_nonneg_left aux_sym_7299 hN, mul_le_mul_of_nonneg_left aux_sym_9303 hN, mul_nonneg hN hJ₁,
    mul_nonneg hN h_step_18401, mul_le_mul_of_nonneg_right hN₀ (show 0 ≤ log⁺ ‖aux_sym_10519 τ₁‖ + log p by linarith)]

theorem AuxNs4997.size (aux_sym_5952 : complexDef_569) (hI : complexDistExpDef) (hL : matrixZmodPrimeDef_15)
    (hH : complexLogSumDef_2) (hD : expLogFinsetDef_3) (hS : normLogDef_3)
    (H : AuxNs5506 t N₀ m₀ c F) (hp : 37 ≤ p) (ht : t ≠ 0)
    (h : AuxNs4997 c m₀ N₀ t A r b β n m R) (ψ : matrixZmodDef_42 p) (τ₁ τ₂ : ℍ) (hψ : ψ.det = t) :
    log ‖R ψ τ₁ τ₂‖ ≤
      10 ^ 30 * ((N₀ / 50000 : ℕ) : ℝ) * (log⁺ ‖aux_sym_10519 τ₁‖ + log⁺ ‖aux_sym_10519 τ₂‖ + log p ^ 3) := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ₂
  have aux_sym_6395 : (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = t := by
    rw [Matrix.det_mul, hψ]
    exact (congrArg (· * t) (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g).2).trans
      (one_mul t)
  rw [← (h.aux_sym_7223 ψ g g τ₁ τ₂ hψ).1, (aux_sym_5952.2 τ₂ _).2 ⟨g, rfl⟩]
  exact h.norm_log_le_of_det_lem aux_sym_5952 hI hL hH hD hS H hp ht aux_sym_6395 τ₁ hg

end AuxNs3019
