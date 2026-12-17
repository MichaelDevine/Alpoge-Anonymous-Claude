import Proofs.Matrix.MatrixFinrankPrime
import Proofs.General.AuxLeLemmas198
import Proofs.Polynomial.PolyAevalEvalLe
import Proofs.Polynomial.PolyMatrixDet97

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_4937
open Matrix Complex Metric aux_sym_6671.L aux_sym_6671.Z.aux_sym_4567
open aux_sym_6671.aux_sym_10665 (aux_sym_4497)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_10278 (aux_sym_9701)
open aux_sym_9078.F (aux_sym_138)
local notation "w250094" => (Polynomial.X : Polynomial ℕ)
set_option maxSynthPendingDepth 3
variable {D : AuxStruct54}
theorem le_of_norm_lem_17 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (c : AuxStruct68 D) (_ : D.n ≤ aux_sym_6930) (_ : c.N ≤ aux_sym_6930) (aux_sym_6407 : aux_sym_4729.AuxNs5415.auxDef_2418 D aux_sym_6930 c) (hS : ∀ g, aux_sym_4497 D g → ∀ i j,
    |g i j| ≤ aux_sym_6930 * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ aux_sym_6930 * (1 + ‖g *ᵥ D.y₀‖)) (hB : ∀ i j, ‖c.B i j‖ ≤ aux_sym_6930) :
    ∃ k ≤ aux_sym_4729.A 30 aux_sym_6930, aux_sym_4729.AuxNs4961.aux_sym_2926 (fun _ : True => aux_decl_567 c) k := by
  obtain ⟨Φ, T, ε0, K0, aux_sym_10781, h_step_2794, h_step_33610, h_step_37803⟩ := aux_sym_6407
  have : aux_sym_6930 ≤ aux_sym_6930 := le_rfl
  obtain ⟨k, aux_sym_5336, hk⟩ := aux_sym_4729.AuxNs4961.aeval_eval_le_lem (4 * aux_sym_3095 ^ 2 + 2 * (D.n * (aux_sym_6930 * aux_sym_3095) * (D.n * (D.n * (2 * aux_sym_3095 ^ 2) + 1) ^ D.n * (aux_sym_6930 * aux_sym_3095))) *
    (4 * aux_sym_3095 ^ 2) * (aux_sym_6930 + aux_sym_6930 * aux_sym_3095) + D.n * (D.n.factorial * aux_sym_3095 ^ D.n) * (D.n * (aux_sym_6930 * aux_sym_3095) * (c.N * aux_sym_6930 *
      (aux_sym_3095 * (c.N * (c.N.factorial * (6 * aux_sym_3095) ^ c.N) * D.n)))))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at hk
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at aux_sym_5336
  refine ⟨k, aux_sym_5336.trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675), fun κ _ θ V y E Y m a E2 h aux_sym_2778 aux_sym_6754 aux_sym_6281 ha li sp hu => ?_⟩
  replace hk := hk E E2
  have aux_sym_10280 : 1 ≤ E := one_le_two.trans E2
  have aux_sym_5432 : 0 < E := one_pos.trans_le aux_sym_10280
  have aux_sym_5737 : 0 < E ^ k := pow_pos aux_sym_5432 k
  generalize E ^ k = W at hk aux_sym_5737 ⊢
  obtain ⟨g, g', aux_sym_5026, ra', e, hg⟩ := aux_eq_lem_9659 h.1
  have e' := mul_eq_one_comm.1 e
  have gb : ∀ i j, ‖g.map ofReal i j‖ ≤ (aux_sym_6930 : ℝ) * E ∧ ‖g'.map ofReal i j‖ ≤ (aux_sym_6930 : ℝ) * E := fun i j => by
    have s := hS g aux_sym_5026 i j
    have t := mul_le_mul (le_refl (aux_sym_6930 : ℝ)) aux_sym_2778 (by positivity) K0.le
    rw [hg, inv_eq_right_inv e] at s
    exact ⟨(norm_real _).trans_le (s.1.trans t), (norm_real _).trans_le (s.2.trans t)⟩
  choose G q μ hc using fun l => (ha l).2.2
  have hT : ((Y : ℝ) + 1) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by positivity) aux_sym_6754 2
  obtain ⟨P, aux_sym_6520, h_step_10668⟩ := aux_decl_611 (V := V) (y := y) (fun l => complex_lem_81 (hc l) hT l) Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at aux_sym_6520 h_step_10668
  have aux_sym_3413 := (AuxStruct302.const (by positivity) fun i j => (gb i j).2).mul ((aux_sym_6520.mono (K' := (D.n * (2 * E ^ 2) + 1) ^ D.n)
    ((pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) m).trans (pow_le_pow_right₀
      (le_add_of_nonneg_left (by positivity)) aux_sym_6281))).mul (AuxStruct302.const (by positivity) fun i j => (gb i j).1))
  have eA : ∀ w : Fin m → ℂ, g'.map ofReal * ((∑ l, (w l * μ l) • ad D.L ℂ fun i => (a l i : ℂ)) * g.map ofReal) =
      ad D.L ℂ (g'.map ofReal *ᵥ ∑ l, (w l * μ l) • fun i => (a l i : ℂ)) := fun w => by
    rw [aux_sym_10576.aux_eq_lem_13733 (aux_lem_24750 ra'.1).2 (aux_eq_lem_5421 e'), sum_eq_of_finset_lem_161, mul_assoc]
    simp only [aux_sym_8511]
  simp only [one_mul, zero_mul, mul_zero, zero_add, add_zero, aux_eq_lem_5421 e', eA] at aux_sym_3413
  have aux_sym_7579 := aux_sym_3413.aux_sym_2926.1
  generalize D.n * ((aux_sym_6930 : ℝ) * E) * (D.n * (D.n * (2 * E ^ 2) + 1) ^ D.n * ((aux_sym_6930 : ℝ) * E)) = R at aux_sym_3413 hk aux_sym_7579
  obtain ⟨i₀, I₀, u1, aux_sym_8753, aux_sym_10939⟩ := hu g aux_sym_5026 hg
  obtain ⟨U, hU⟩ : ∃ U, U = fun v => aux_sym_138 θ i₀ (g *ᵥ c.pt v) ∘ I₀ := ⟨_, rfl⟩
  rw [← hU] at u1 aux_sym_10939
  have ub : ∀ v ∈ ball (c.cd D.y₀) E⁻¹, ‖U v‖ ≤ 3 := fun v aux_sym_6589 => (pi_norm_le_iff_of_nonneg zero_le_three).2 fun i => by
    rw [hU]; exact (norm_le_pi_norm (aux_sym_138 θ i₀ (g *ᵥ c.pt v)) (I₀ i)).trans (aux_sym_8753 v aux_sym_6589).2
  have t1 : 0 ≤ E ^ 2 := by positivity
  have t2 : 0 ≤ 2 * R * (4 * E ^ 2) * (aux_sym_6930 : ℝ)⁻¹⁻¹ := by positivity
  have aux_sym_9222 : 0 ≤ (aux_sym_6930 : ℝ) * (2 * R * (4 * E ^ 2)) * E := by positivity
  obtain ⟨J, aux_sym_5952⟩ : ∃ J : ℝ, J = D.n * ((aux_sym_6930 : ℝ) * E) * (c.N * (aux_sym_6930 : ℝ) * (E * (c.N * (c.N.factorial * (6 * E) ^ c.N)))) := ⟨_, rfl⟩
  have aux_sym_9461 : 0 ≤ J := by rw [aux_sym_5952]; positivity
  have aux_sym_8421 : 0 ≤ D.n * (D.n.factorial * E ^ D.n) * (J * D.n) := by positivity
  replace hk : 4 * E ^ 2 + 2 * R * (4 * E ^ 2) * (aux_sym_6930 : ℝ)⁻¹⁻¹ + (aux_sym_6930 : ℝ) * (2 * R * (4 * E ^ 2)) * E + D.n * (D.n.factorial * E ^ D.n) * (J * D.n) ≤ W :=
    le_of_eq_of_le (by rw [aux_sym_5952, inv_inv]; ring) hk
  obtain ⟨c1, c2, aux_sym_10146⟩ := aux_sym_158 aux_sym_3413 (by positivity) ε0 K0 aux_sym_10781 h_step_2794 (inv_pos.2 aux_sym_5432) u1.differentiableOn aux_sym_5737 (by rw [inv_inv]; linarith only [hk, t2, aux_sym_9222, aux_sym_8421])
    (by rw [div_inv_eq_mul]; linarith only [hk, t1, aux_sym_9222, aux_sym_8421]) (by rw [div_inv_eq_mul, inv_inv]; linarith only [hk, t1, t2, aux_sym_8421])
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : aux_sym_3583 D.n ℂ →ₗ[ℂ] Fin c.N → ℂ, ∀ ξ, fderiv ℂ U (c.cd D.y₀) (T (g'.map ofReal *ᵥ ξ)) = Λ ξ :=
    ⟨(fderiv ℂ U (c.cd D.y₀)).toLinearMap ∘ₗ T ∘ₗ (g'.map ofReal).mulVecLin, fun _ => rfl⟩
  simp only [(h_step_33610 _).1, hΛ] at aux_sym_10146
  have lb : ∀ ξ ∈ D.slice V y, ‖ξ‖ ≤ J * ‖Λ ξ‖ := fun ξ ⟨_, x, hx⟩ => by
    have p1 : D.pm y *ᵥ ξ = ξ := by rw [← hx]; exact aux_sym_2902.Ab.aux_eq_lem_4174 h.1 x
    have p2 := aux_sym_2902.Ab.aux_eq_lem_10161 ra'.1 y
    rw [← hg, mulVec_mulVec, e', one_mulVec, hg] at p2
    have aux_sym_838 : g.map ofReal *ᵥ c.B *ᵥ T (g'.map ofReal *ᵥ ξ) = ξ := by
      rw [(h_step_33610 _).2, mulVec_mulVec ξ, ← p2, ← mulVec_mulVec, p1, mulVec_mulVec, aux_eq_lem_5421 e, one_mulVec]
    have aux_sym_8407 := norm_card_le_of_matrix_lem_2 (by positivity) (fun i j => (gb i j).1) (c.B *ᵥ T (g'.map ofReal *ᵥ ξ))
    have aux_sym_6691 := norm_card_le_of_matrix_lem_2 K0.le hB (T (g'.map ofReal *ᵥ ξ))
    have aux_sym_5404 := complex_deriv_le_of_det_lem aux_sym_10280 u1.differentiableOn ub aux_sym_10939 (T (g'.map ofReal *ᵥ ξ))
    rw [aux_sym_838, Fintype.card_fin] at aux_sym_8407
    rw [Fintype.card_fin] at aux_sym_6691
    rw [hΛ] at aux_sym_5404
    exact (aux_sym_8407.trans (mul_le_mul_of_nonneg_left (aux_sym_6691.trans (mul_le_mul_of_nonneg_left aux_sym_5404 (by positivity))) (by positivity))).trans_eq
      (by rw [aux_sym_5952]; ring)
  obtain ⟨I', hI⟩ := aux_sym_1445 _ (finrank_complex_eq_lem_5 h) Λ fun ξ m z => norm_le_zero_iff.1 ((lb ξ m).trans_eq (by rw [z, norm_zero, mul_zero]))
  have en : (D.aux_sym_5355 V y : ℝ) ≤ D.n := Nat.cast_le.2 ((finrank_complex_eq_lem_5 h).symm.trans_le ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ)))
  refine ⟨m, Fin.cons i₀ (I₀ ∘ I'), fun z => U (Φ (aux_sym_262 (g'.map ofReal * (P z * g.map ofReal)))) ∘ I', aux_sym_6281,
    differentiableOn_pi.2 fun i => differentiableOn_pi.1 c2 (I' i), fun z hz => (pi_norm_le_iff_of_nonneg zero_le_three).2 fun i =>
      (norm_le_pi_norm _ (I' i)).trans (ub _ (c1 z hz).2.2), fun τ => ?_, fun ν Q aux_sym_9284 hz => ?_⟩
  · obtain ⟨ξ, x1, aux_sym_9368, aux_sym_9616⟩ := hI τ
    obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := aux_sym_313 aux_sym_10280 aux_sym_6281 (fun l => (ha l).2.1) li sp (fun l => (hc l).sz.1) x1.1
    have d := ((ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (I' i) : (Fin c.N → ℂ) →L[ℂ] ℂ)).hasFDerivAt.comp 0
      (c2.differentiableAt (ball_mem_nhds _ (inv_pos.2 aux_sym_5737))).hasFDerivAt).fderiv
    refine ⟨w, (congrArg (· w) d).trans ((congrArg (· ∘ I') ((aux_sym_10146 w).trans (congrArg Λ aux_sym_3055))).trans aux_sym_9368), aux_sym_2416.trans
      ((mul_le_mul_of_nonneg_left ((lb ξ x1).trans (mul_le_mul_of_nonneg_left (aux_sym_9616.trans (mul_le_mul_of_nonneg_right en
        (norm_nonneg τ))) aux_sym_9461)) (by positivity)).trans ?_)⟩
    rw [← mul_assoc J, ← mul_assoc _ (J * _)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hk, t1, t2, aux_sym_9222]) (norm_nonneg τ)
  obtain ⟨aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := c1 _ hz
  obtain ⟨α, N, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩ := h_step_10668 _ _ fun l => of_complex_norm_lem_36 (hc l) hT h (ha l).1 (ν l) aux_sym_9284
    ((norm_le_pi_norm (fun l => (ν l : ℂ) / Q) l).trans_lt aux_sym_7014)
  have aux_sym_8600 : (g' * (aux_sym_4062 α * g)).map ofReal = g'.map ofReal * (P (fun l => (ν l : ℂ) / Q) * g.map ofReal) := by
    rw [aux_eq_lem_13605, aux_eq_lem_13605, ← aux_sym_1186, show (aux_sym_4062 α).map ofReal = aux_sym_9701 α from Matrix.ext fun i j => ofReal_ratCast _]
  have p := congrArg (g *ᵥ ·) (h_step_37803 _ (aux_sym_6450 ra' (aux_sym_6450 aux_sym_6544.aux_sym_5026 aux_sym_5026)) (by rwa [aux_sym_8600]))
  beta_reduce at p
  rw [aux_sym_8600, mulVec_mulVec, ← mul_assoc g, e, one_mul, ← mulVec_mulVec D.y₀, hg] at p
  have nz := (aux_sym_8753 _ aux_sym_2634).1
  have aux_sym_4884 : (1 : ℝ) ≤ Q ^ Y := one_le_pow₀ (Nat.one_le_cast.2 aux_sym_9284)
  refine ⟨α, N, n1.trans ((pow_le_pow_right₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le aux_sym_4884 (one_le_pow₀ aux_sym_10280))) aux_sym_6281).trans
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (by linarith only [hk, t1, t2, aux_sym_9222, aux_sym_8421]) (by positivity)) 2) _)), aux_sym_6544, aux_sym_9071 y (by rw [sub_self]; exact zero_mem _), ?_⟩
  rw [hU, ← p]
  exact ⟨_, inv_ne_zero nz, funext (Fin.cases (inv_mul_cancel₀ nz).symm fun i => div_eq_inv_mul _ _)⟩
end aux_sym_6671.aux_sym_2639.aux_sym_4937
namespace aux_sym_6671.aux_sym_2639.aux_sym_4937
open MvPolynomial Metric
set_option maxSynthPendingDepth 3
theorem aux_lem_11042 {m c : ℕ} (aux_sym_8744 : aux_sym_4729.AuxNs4961.aux_sym_2926 (fun h : mvpolyComplexNormDef_7 => h m) c) : aux_sym_4729.AuxNs4961.aux_sym_2926 (fun h : mvpolyComplexNormDef_7 => mvpoly_complex_eq_zero_lem_22 h m) c := by
  refine fun e j Q W Ψ Φ aux_sym_4170 d b r h hQ z => aux_eq_zero_lem_5 h fun τ => ?_
  have aux_sym_5737 : 0 < W := one_pos.trans_le aux_sym_4170
  have aux_sym_9284 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQ
  have aux_sym_4884 : (Q : ℂ) ≠ 0 := by exact_mod_cast aux_sym_9284.ne'
  choose ρ r1 r2 using r
  have ev : ∀ w : Fin m → ℂ, eval ((Q : ℂ) • w) (aux_sym_3151 (Fin.cons 1 (Ψ 0)) (fun l => (Q : ℂ)⁻¹ • Fin.cons 0 (fderiv ℂ Ψ 0 (Pi.single l 1))) Φ) =
      eval (Fin.cons 1 (Ψ 0 + fderiv ℂ Ψ 0 w)) Φ := fun w => by
    rw [eval_sum_eq_of_mvpoly_lem]
    refine congrArg (eval · Φ) (_root_.funext (Fin.cases (by simp [Finset.sum_apply]) fun i => ?_))
    have e1 : ∀ l, ((Q : ℂ) • w) l * (Q : ℂ)⁻¹ = w l := fun l => by
      rw [Pi.smul_apply, smul_eq_mul, mul_right_comm, mul_inv_cancel₀ aux_sym_4884, one_mul]
    have e2 : fderiv ℂ Ψ 0 w = ∑ l, w l • fderiv ℂ Ψ 0 (Pi.single l 1) := by
      rw [(congrArg (fderiv ℂ Ψ 0) (pi_eq_sum_univ' w)).trans (map_sum _ _ _)]
      exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
    simp only [smul_smul, e1]
    simp only [e2, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Fin.cons_succ]
  have nz : ∀ ν : Fin m → Fin (j + 1), ‖fun l => ((ν l : ℕ) : ℂ) / Q‖ ≤ j / Q := fun ν =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => by
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.lt_succ_iff.1 (ν l).2)) aux_sym_9284.le
  have aux_sym_10280 : 1 ≤ Real.exp ((j + 2) ^ c) := Real.one_le_exp (by positivity)
  have aux_sym_3336 : (0 : ℝ) ≤ j := j.cast_nonneg
  have mem : ∀ ν : Fin m → Fin (j + 1), (fun l => ((ν l : ℕ) : ℂ) / Q) ∈ ball (0 : Fin m → ℂ) W⁻¹ := fun ν =>
    mem_ball_zero_iff.2 ((nz ν).trans_lt (by
      rw [div_lt_iff₀ aux_sym_9284, inv_mul_eq_div, lt_div_iff₀ aux_sym_5737]
      refine lt_of_lt_of_le ?_ ((le_mul_of_one_le_right (by positivity) aux_sym_10280).trans hQ)
      have a1 : W ≤ 12 * W ^ 3 := by linarith [le_self_pow₀ aux_sym_4170 three_ne_zero]
      have a2 : (j : ℝ) < (j + 1) ^ 2 := by linarith [sq_nonneg (j : ℝ)]
      rw [mul_comm]
      exact mul_lt_mul' a1 a2 aux_sym_3336 (by positivity)))
  have P0 := aux_sym_8744 j (fun ν => (Q : ℂ) • ((fun l => ((ν l : ℕ) : ℂ) / Q) +
    ρ (Ψ (fun l => ((ν l : ℕ) : ℂ) / Q) - Ψ 0 - fderiv ℂ Ψ 0 fun l => ((ν l : ℕ) : ℂ) / Q))) _ (fun ν i => ?_)
      ((mvpoly_le_lem_135 _ _ Φ).trans h.totalDegree_le) fun ν => (ev _).trans (by
        rw [map_add, r1, add_sub_cancel, add_sub_cancel]; exact z _ (mem ν))
  · have := ev (ρ (τ - Ψ 0))
    rw [P0, map_zero, r1, add_sub_cancel] at this
    exact this.symm
  have s := complex_deriv_le_of_dist_lem_2 (inv_pos.2 aux_sym_5737) d b (mem ν)
  rw [sub_zero, div_inv_eq_mul] at s
  have s2 := ((norm_le_pi_norm _ i).trans (r2 _)).trans (mul_le_mul_of_nonneg_left (s.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (nz ν) aux_sym_5737.le) 2) (by norm_num))) aux_sym_5737.le)
  rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, mul_div_cancel₀ _ aux_sym_4884, add_sub_cancel_left, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left s2 aux_sym_9284.le).trans ?_
  rw [show Q * (W * (4 * 3 * (j / Q * W) ^ 2)) = 12 * W ^ 3 * j ^ 2 / Q by field_simp <;> ring, Real.exp_neg, div_le_iff₀ aux_sym_9284,
    inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aux_sym_3336 (by linarith) 2) (by positivity))
    (Real.exp_pos _).le) hQ
end aux_sym_6671.aux_sym_2639.aux_sym_4937
namespace aux_sym_6671.aux_sym_2639.aux_sym_4937
open Matrix MvPolynomial Metric
local notation "w250094" => (Polynomial.X : Polynomial ℕ)
set_option maxSynthPendingDepth 3
variable {D : AuxStruct54}
theorem aux_le_lem_9344 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_8744 : ∀ e, aux_sym_4729.AuxNs4961.aux_sym_2926 (fun h : mvpolyComplexNormDef_7 => h e) (2 * e + 3)) (k₀ : ℕ) (_ : k₀ ≤ aux_sym_6930) (_ : D.n ≤ aux_sym_6930) :
    ∃ c ≤ aux_sym_4729.A 30 aux_sym_6930, aux_sym_4729.AuxNs4961.aux_sym_2926 (fun h : mvpolyComplexNormDef_7 => mvpoly_complex_eq_zero_lem_3 (D := D) h k₀) c := by
  have h0 := fun m => aux_lem_11042 (aux_sym_8744 m)
  obtain ⟨c, aux_sym_5336, hc⟩ := aux_sym_4729.AuxNs4961.aeval_eval_le_lem (k₀ + D.n * (2 * (aux_sym_3095 * (12 + 3 * aux_sym_3095 + 2 * aux_sym_3095 + aux_sym_3095 ^ (2 * D.n + 3) + 1) + aux_sym_3095)))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at hc
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at aux_sym_5336
  refine ⟨c, aux_sym_5336.trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675), fun κ θ V y e X W Y aux_sym_5471 h_step_7287 aux_sym_4170 h_step_44679 ⟨m, I, Ψ, aux_sym_6281, d, b, r, p⟩ => ⟨I, fun j Φ hΦ z => ?_⟩⟩
  have aux_sym_3336 : (0 : ℝ) ≤ j := j.cast_nonneg
  have aux_sym_1037 : (j : ℝ) + 2 ≤ X + j := by linarith
  replace h_step_7287 : Y ≤ X + j := by linarith
  replace h_step_44679 : W ≤ Real.exp (X + j) := h_step_44679.trans (Real.exp_le_exp.2 (by linarith))
  replace hc := hc (X + j) (by linarith)
  generalize X + j = Z at aux_sym_1037 h_step_7287 h_step_44679 hc z
  have aux_sym_8455 : 0 ≤ Z := by linarith
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have l1 : 12 * W ^ 3 * (j + 1) ^ 2 * Real.exp ((j + 2) ^ (2 * m + 3)) ≤ Real.exp (12 + 3 * Z + 2 * Z + Z ^ (2 * D.n + 3)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    refine mul_le_mul (mul_le_mul (mul_le_mul (ex 12) ((pow_le_pow_left₀ (by linarith) h_step_44679 3).trans_eq (Real.exp_nat_mul Z 3).symm)
      (by positivity) (by positivity)) ((pow_le_pow_left₀ (by positivity) (le_trans (by linarith) (ex Z)) 2).trans_eq
        (Real.exp_nat_mul Z 2).symm) (by positivity) (by positivity)) (Real.exp_le_exp.2 ((pow_le_pow_left₀ (by positivity) aux_sym_1037 _).trans
          (pow_le_pow_right₀ (by linarith) (by omega)))) (by positivity) (by positivity)
  have u0 : 0 ≤ 12 + 3 * Z + 2 * Z + Z ^ (2 * D.n + 3) := by positivity
  generalize 12 + 3 * Z + 2 * Z + Z ^ (2 * D.n + 3) = u at l1 u0 hc
  have aux_sym_1247 : (⌈Real.exp u⌉₊ : ℝ) ≤ Real.exp (u + 1) := by
    have a1 := Nat.ceil_lt_add_one (Real.exp_pos u).le
    have a2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos u).le
    rw [Real.exp_add]
    linarith [Real.one_le_exp u0]
  refine h0 m e j ⌈Real.exp u⌉₊ W Ψ Φ aux_sym_4170 d b r hΦ (l1.trans (Nat.le_ceil _)) fun ν hν => ?_
  obtain ⟨α, N, n1, aux_sym_6544, aux_sym_1186, s, -, aux_sym_9071⟩ := p ν _ (Nat.ceil_pos.2 (Real.exp_pos u)) hν
  rw [aux_sym_9071, aux_eq_lem_10476 hΦ, z α N aux_sym_6544 (le_trans ?_ (Real.exp_le_exp.2 hc)) aux_sym_1186, mul_zero]
  have aux_sym_2187 : (⌈Real.exp u⌉₊ : ℝ) ^ Y * W ≤ Real.exp (Z * (u + 1) + Z) := by
    rw [Real.exp_add]
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) aux_sym_1247 Y).trans ((Real.exp_nat_mul _ Y).symm.trans_le (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right h_step_7287 (by positivity))))) h_step_44679 (by linarith) (by positivity)
  rw [Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (ex _) (n1.trans (pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) aux_sym_2187 2).trans_eq
    (Real.exp_nat_mul _ 2).symm) _)) (by positivity) (by positivity)
end aux_sym_6671.aux_sym_2639.aux_sym_4937
namespace aux_sym_6671.aux_sym_2639.aux_sym_4937
open Matrix MvPolynomial aux_sym_6671.L aux_sym_6671.aux_sym_2902
set_option maxSynthPendingDepth 3
variable {D : AuxStruct54}
theorem aux_lem_26665 {c₁ c₂ : ℕ} (h1 : aux_sym_4729.AuxNs4961.aux_sym_2926 (fun h : auxDef_1770 => h D) c₁) (h2 : aux_sym_4729.AuxNs4961.aux_sym_2926 (fun h : auxDef_3471 => h D) c₂) :
    aux_sym_4729.AuxNs4961.aux_sym_3268 (fun h : auxDef_3471 => aux_sym_3265 (D := D) h) c₁ c₂ := by
  refine fun V y B o sp => aux_decl_33 (fun t => aux_sym_7755 t ∈ V ∧ (∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ)) ∧
    ∃ G q μ, AuxNs4721 D t (((B + 3) ^ c₁ + 2) ^ c₂) G q μ) fun x hx => by_contra fun n => ?_
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  have e : ∀ w, eval w (aux_sym_3151 (0 : Unit → ℚ) (fun i _ => f fun j => if i = j then 1 else 0) (X ())) = f w := fun w => by
    rw [eval_sum_eq_of_mvpoly_lem, eval_X, zero_add, Finset.sum_apply]
    exact (f.pi_apply_eq_sum_univ w).symm
  obtain ⟨t, p, p1, p2, aux_sym_838, aux_sym_2364⟩ := h1 V y B 1 _ o sp ((mvpoly_le_lem_135 _ _ _).trans (totalDegree_X _).le) ⟨x, hx, (e x).trans_ne f1⟩
  have s : ∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ) := fun i => (aux_sym_2364 i).trans_eq (by push_cast; ring)
  exact aux_sym_838 ((e _).trans (f2.le (Submodule.mem_map_of_mem (Submodule.subset_span
    ⟨t, ⟨p2.1, s, (h2 p p1.1 t _ (p2.2 _ p2.1 (aux_sym_6513 _))).1 s⟩, rfl⟩))))
end aux_sym_6671.aux_sym_2639.aux_sym_4937
namespace aux_sym_6671.aux_sym_2639.aux_sym_4937
open Matrix Filter aux_sym_6671.L aux_sym_6671.H
open Module (finrank)
local notation "w250094" => (Polynomial.X : Polynomial ℕ)
set_option maxSynthPendingDepth 3
def aux_sym_3402 {D : AuxStruct54} (C : D.AuxNs171) (k k₁ b : ℕ) : Prop := ∀ y V (B : ℕ) (X : ℝ), ‖y‖ ≤ b * (1 + X) → D.aux_sym_5787 V y → D.AuxNs313 V B → 2 ≤ X → B ≤ X →
  Real.exp (-X) ≤ complexNormFinsetDef_15 D (C.θ 3) (C.𝒯 3) y → ∃ Y : ℕ, Y ≤ X ^ k₁ ∧ aux_sym_4937 (C.θ 3) V y (D.aux_sym_5355 V y) (Real.exp (X ^ k₁) ^ k) Y
theorem le_of_det_lem_16 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_1524 : aux_sym_9078.F.auxDef_11238) (aux_sym_8744 : ∀ e, aux_sym_4729.AuxNs4961.aux_sym_2926 (fun h : mvpolyComplexNormDef_7 => h e) (2 * e + 3)) {S : aux_sym_10109} {D : AuxStruct54} {k k₁ aux_sym_1749 : ℕ} (_ : k ≤ aux_sym_6930)
    (_ : k₁ ≤ aux_sym_6930) (aux_sym_5336 : 1 ≤ k₁) (aux_sym_9054 : D.n ≤ aux_sym_6930) (aux_sym_5284 : (aux_sym_9261 D.L ℤ).det.natAbs ^ 2 ≤ aux_sym_6930) (_ : (S.C D).r 3 ≤ aux_sym_6930) (aux_sym_2765 : aux_sym_4729.aux_sym_3388.normExpDef_2 aux_sym_1749 (S.C D))
    (h1 : aux_sym_3402 (S.C D) k k₁ aux_sym_1749) : ∃ c ≤ aux_sym_4729.A 40 aux_sym_6930, aux_sym_4729.AuxNs4961.aux_sym_2926 (fun h : auxDef_927 S => h D) c := by
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨c₁, _, h2⟩ := aux_le_lem_9344 (D := D) aux_sym_8675 aux_sym_8744 _ aux_sym_5284 aux_sym_9054
  obtain ⟨e, e1, he⟩ := aux_sym_4729.AuxNs4961.aeval_eval_le_lem (((k + 1) * ((S.C D).r 3 * (aux_sym_3095 * aux_sym_3095) + aux_sym_3095) ^ k₁ + aux_sym_3095) ^ c₁)
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at he
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at e1
  refine ⟨e, e1.trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675), fun y F η V B hi ho o d => ?_⟩
  obtain ⟨γ, hγ, r⟩ := aux_sym_2765 y hi.1 _ (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ho.1)) (depth aux_sym_1524 hi ho)
  have g := aux_sym_298.aux_sym_9507.aux_lem_7335 hγ
  obtain ⟨o', ws', md'⟩ := aux_sym_122.aux_sym_79 aux_lem_8125 aux_lem_25332 g o
  have aux_sym_5940 := ho.1
  have d0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have aux_sym_9577 : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨X₀, hX⟩ : ∃ X₀ : ℝ, X₀ = finrank ℚ F + η + B + 2 := ⟨_, rfl⟩
  have aux_sym_5471 : 2 ≤ X₀ := by linarith
  have aux_sym_6612 : 0 ≤ ((S.C D).r 3 : ℝ) * (X₀ * X₀) := by positivity
  have r1 : ((S.C D).r 3 : ℝ) * (finrank ℚ F * η) ≤ (S.C D).r 3 * (X₀ * X₀) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) aux_sym_5940 (by linarith)) (Nat.cast_nonneg _)
  obtain ⟨Y, aux_sym_2778, aux_sym_4826⟩ := h1 _ _ B ((S.C D).r 3 * (X₀ * X₀) + X₀) (r.trans (mul_le_mul_of_nonneg_left (by linarith) aux_sym_1749.cast_nonneg)) o' (aux_sym_122.aux_lem_17073 g d) (by linarith) (by linarith) (by
    rw [Z.aux_sym_4567.eq_of_complex_finset_lem b hi.1 hγ]
    exact (Real.exp_le_exp.2 (by linarith)).trans (depth aux_sym_1524 hi ho))
  rw [md'] at aux_sym_4826
  have aux_sym_8426 : 2 ≤ ((S.C D).r 3 * (X₀ * X₀) + X₀) ^ k₁ := le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have mono : ∀ j : ℕ, ((k + 1) * ((S.C D).r 3 * (X₀ * X₀) + X₀) ^ k₁ + j) ^ c₁ ≤ (finrank ℚ F + η + B + j + 2) ^ e := fun j => by
    have aux_sym_3336 : (0 : ℝ) ≤ j := j.cast_nonneg
    refine le_trans ?_ (he _ (by linarith))
    have a1 : X₀ ≤ finrank ℚ F + η + B + j + 2 := by linarith
    have a2 : (j : ℝ) ≤ finrank ℚ F + η + B + j + 2 := by linarith
    generalize (finrank ℚ F + η + B + j + 2 : ℝ) = X₁ at a1 a2
    have a3 : 0 ≤ X₁ := by linarith
    gcongr
  generalize ((S.C D).r 3 * (X₀ * X₀) + X₀) ^ k₁ = Z at aux_sym_2778 aux_sym_4826 aux_sym_8426 mono
  have h_step_4370 : 0 ≤ k * Z := by positivity
  obtain ⟨I, hI⟩ := h2 _ _ _ _ _ ((k + 1) * Z) _ Y (by linarith) (by linarith) (one_le_pow₀ (Real.one_le_exp (by linarith)))
    ((Real.exp_nat_mul Z k).symm.trans_le (Real.exp_le_exp.2 (by linarith))) aux_sym_4826
  refine ⟨I, fun j Φ hΦ z => hI j Φ hΦ fun α N aux_sym_5026 n m => ?_⟩
  obtain ⟨x, x1, aux_sym_9368⟩ := ws'.ge ⟨aux_sym_5026.hom.2 _ o'.1, m⟩
  replace aux_sym_9368 : aux_sym_47 γ x = aux_sym_4062 α *ᵥ aux_sym_47 γ y := aux_sym_9368
  have aux_sym_8370 := (aux_sym_9324.aux_sym_5088 (aux_sym_298.aux_sym_9507.aux_lem_7335 (inv_mem hγ))).mul (aux_sym_5026.mul (aux_sym_9324.aux_sym_5088 g))
  rw [one_mul, mul_one] at aux_sym_8370
  have ex : W.aux_sym_816 (aux_sym_5088 γ⁻¹ * (α * aux_sym_5088 γ)) y = x := by
    show aux_sym_4062 (aux_sym_5088 γ⁻¹ * (α * aux_sym_5088 γ)) *ᵥ y = x
    rw [aux_eq_lem_15563, aux_eq_lem_15563, ← mulVec_mulVec, ← mulVec_mulVec, aux_sym_122.aux_eq_lem_9447, aux_sym_122.aux_eq_lem_9447, ← aux_sym_9368, ← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324]
  have aux_sym_7014 := z _ _ aux_sym_8370.hom aux_sym_8370.aux_sym_9054 (((Real.log_le_iff_le_exp (Nat.cast_pos.2 aux_sym_8370.aux_sym_9054.1)).2 n).trans (mono j)) (by rwa [ex])
  obtain ⟨s, -, aux_sym_4847⟩ := (b.sep x x1.1 _ (aux_sym_122.aux_sym_7798 g x1.1)).2 ⟨γ, hγ, rfl⟩
  rw [ex] at aux_sym_7014
  rw [← aux_sym_9368, aux_sym_4847]
  exact (aux_eq_lem_10476 hΦ s ((S.C D).θ 3 x ∘ I)).trans (by rw [aux_sym_7014, mul_zero])
end aux_sym_6671.aux_sym_2639.aux_sym_4937
