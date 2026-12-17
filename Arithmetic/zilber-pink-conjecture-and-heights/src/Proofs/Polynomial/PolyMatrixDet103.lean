import Proofs.Polynomial.PolyMatrixComplex3
import Proofs.Matrix.MatrixDetFinrankLe8
import Proofs.Matrix.MatrixTraceLinearMapEq3
import Proofs.Matrix.MatrixDetFinrankEqZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_4937
open Matrix Complex Metric aux_sym_6671.L aux_sym_6671.Z.aux_sym_4567
open aux_sym_6671.aux_sym_10665 (aux_sym_4497)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_10278 (aux_sym_9701)
open aux_sym_9078.F (aux_sym_138)
variable {D : AuxStruct54}

def aux_sym_4937 {κ : Type} (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (V : aux_sym_5898 D.n) (y : aux_sym_3583 D.n ℝ) (e : ℕ) (W : ℝ) (Y : ℕ) : Prop :=
  ∃ (m : ℕ) (I : Fin (e + 1) → κ) (Ψ : (Fin m → ℂ) → Fin e → ℂ), m ≤ D.n ∧ DifferentiableOn ℂ Ψ (ball 0 W⁻¹) ∧
    (∀ z ∈ ball (0 : Fin m → ℂ) W⁻¹, ‖Ψ z‖ ≤ 3) ∧ (∀ τ, ∃ c, fderiv ℂ Ψ 0 c = τ ∧ ‖c‖ ≤ W * ‖τ‖) ∧
    ∀ (ν : Fin m → ℕ) (Q : ℕ), 0 < Q → (fun l => (ν l : ℂ) / Q) ∈ ball (0 : Fin m → ℂ) W⁻¹ → ∃ (α : aux_sym_5046 D.n ℚ) (N : ℕ),
      (N : ℝ) ≤ ((Q ^ Y * W) ^ 2) ^ D.n ∧ aux_sym_9324 D N α ∧ aux_sym_4062 α *ᵥ y - y ∈ aux_sym_4713 V ∧
        aux_sym_9078.aux_sym_5591 (θ (aux_sym_4062 α *ᵥ y) ∘ I) (Fin.cons 1 (Ψ fun l => (ν l : ℂ) / Q))

theorem aux_sym_9324.aux_sym_5026 {N : ℕ} {α : aux_sym_5046 D.n ℚ} (h : aux_sym_9324 D N α) : aux_sym_4497 D (aux_sym_4062 α) := by
  have := h.det.isUnit.map (Rat.castHom ℝ)
  rw [RingHom.map_det] at this
  exact ⟨⟨this, aux_eq_lem_6556 h.hom⟩, h.hom.2⟩
theorem aux_sym_313 {n m : ℕ} {V : aux_sym_5898 n} {a : Fin m → aux_sym_3583 n ℤ} {E : ℝ} (aux_sym_10280 : 1 ≤ E) (aux_sym_6281 : m ≤ n) (b : ∀ l i, |(a l i : ℝ)| ≤ E)
    (li : LinearIndependent ℚ fun l => aux_sym_7755 (a l)) (sp : V ≤ Submodule.span ℚ (Set.range fun l => aux_sym_7755 (a l))) {μ : Fin m → ℕ}
    (aux_sym_3731 : ∀ l, 0 < μ l) {ξ : aux_sym_3583 n ℂ} (h : ξ ∈ aux_sym_13 V) : ∃ w : Fin m → ℂ, (∑ l, (w l * μ l) • fun i => (a l i : ℂ)) = ξ ∧
      ‖w‖ ≤ n * (n.factorial * E ^ n) * ‖ξ‖ := by
  have le : aux_sym_13 V ≤ Submodule.span ℂ (Set.range fun l i => (a l i : ℂ)) := Submodule.span_le.2 (by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (sp hx)
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun l => r l, funext fun i => by simp [aux_sym_135, aux_sym_8218, aux_sym_7755, Finset.sum_apply]⟩)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (le h)
  refine ⟨fun l => c l / μ l, Finset.sum_congr rfl fun l _ => by rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (aux_sym_3731 l).ne')],
    le_trans ((pi_norm_le_iff_of_nonneg (norm_nonneg c)).2 fun l => ?_) ((complex_norm_le_of_lin_indep_lem a aux_sym_10280 b li c).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (Nat.cast_le.2 aux_sym_6281) (mul_le_mul (Nat.cast_le.2 (Nat.factorial_le aux_sym_6281)) (pow_le_pow_right₀ aux_sym_10280 aux_sym_6281) (by positivity)
        (by positivity)) (by positivity) (by positivity)) (norm_nonneg _)))⟩
  rw [norm_div, Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) (Nat.one_le_cast.2 (aux_sym_3731 l))).trans (norm_le_pi_norm c l)

open Polynomial in
theorem aux_decl_567 (c : AuxStruct68 D) : ∃ k : ℕ, ∀ (κ : Type) [Fintype κ] (θ : aux_sym_3583 D.n ℝ → κ → ℂ) V y (E : ℝ) (Y m : ℕ) (a : Fin m → aux_sym_3583 D.n ℤ),
    2 ≤ E → D.aux_sym_5787 V y → 1 + ‖y‖ ≤ E → Y + 1 ≤ E → m ≤ D.n →
    (∀ l, aux_sym_7755 (a l) ∈ V ∧ (∀ i, |(a l i : ℝ)| ≤ E) ∧ ∃ G q μ, AuxNs4721 D (a l) Y G q μ) → LinearIndependent ℚ (fun l => aux_sym_7755 (a l)) →
    V ≤ Submodule.span ℚ (Set.range fun l => aux_sym_7755 (a l)) → (∀ t, aux_sym_4497 D t → t *ᵥ D.y₀ = y → ∃ (i₀ : κ) (I : Fin c.N → κ),
      AnalyticOnNhd ℂ (fun v => aux_sym_138 θ i₀ (t *ᵥ c.pt v) ∘ I) (ball (c.cd D.y₀) E⁻¹) ∧
      (∀ v ∈ ball (c.cd D.y₀) E⁻¹, θ (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖aux_sym_138 θ i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
      E⁻¹ ≤ ‖(fderiv ℂ (fun v => aux_sym_138 θ i₀ (t *ᵥ c.pt v) ∘ I) (c.cd D.y₀)).det‖) → aux_sym_4937 θ V y (D.aux_sym_5355 V y) (E ^ k) Y := by
  obtain ⟨Φ, T, ε, K, ε0, K0, aux_sym_10781, h_step_2794, h_step_33610, h_step_37803⟩ := aux_lem_14176 c
  obtain ⟨S, hS⟩ := aux_sym_10665.P.aux_decl_373 (D := D)
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : Fin D.n × Fin c.N => ‖c.B p.1 p.2‖
  obtain ⟨k, hk⟩ := eval_le_of_poly_lem_4 (4 * X ^ 2 + 2 * (C (D.n : ℝ) * (C |S| * X) * (C (D.n : ℝ) * (C (D.n : ℝ) * (2 * X ^ 2) + 1) ^ D.n * (C |S| * X))) *
    (4 * X ^ 2) * (C ε⁻¹ + C K * X) + C (D.n : ℝ) * (C (D.n.factorial : ℝ) * X ^ D.n) * (C (D.n : ℝ) * (C |S| * X) * (C (c.N : ℝ) * C |B| *
      (X * (C (c.N : ℝ) * (C (c.N.factorial : ℝ) * (6 * X) ^ c.N) * C (D.n : ℝ))))))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk
  refine ⟨k, fun κ _ θ V y E Y m a E2 h aux_sym_2778 aux_sym_6754 aux_sym_6281 ha li sp hu => ?_⟩
  replace hk := hk E E2
  have aux_sym_10280 : 1 ≤ E := one_le_two.trans E2
  have aux_sym_5432 : 0 < E := one_pos.trans_le aux_sym_10280
  have aux_sym_5737 : 0 < E ^ k := pow_pos aux_sym_5432 k
  generalize E ^ k = W at hk aux_sym_5737 ⊢
  obtain ⟨g, g', aux_sym_5026, ra', e, hg⟩ := aux_eq_lem_9659 h.1
  have e' := mul_eq_one_comm.1 e
  have gb : ∀ i j, ‖g.map ofReal i j‖ ≤ |S| * E ∧ ‖g'.map ofReal i j‖ ≤ |S| * E := fun i j => by
    have s := hS g aux_sym_5026.1 i j
    have t := mul_le_mul (le_abs_self S) aux_sym_2778 (by positivity) (abs_nonneg S)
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
  generalize D.n * (|S| * E) * (D.n * (D.n * (2 * E ^ 2) + 1) ^ D.n * (|S| * E)) = R at aux_sym_3413 hk aux_sym_7579
  obtain ⟨i₀, I₀, u1, aux_sym_8753, aux_sym_10939⟩ := hu g aux_sym_5026 hg
  obtain ⟨U, hU⟩ : ∃ U, U = fun v => aux_sym_138 θ i₀ (g *ᵥ c.pt v) ∘ I₀ := ⟨_, rfl⟩
  rw [← hU] at u1 aux_sym_10939
  have ub : ∀ v ∈ ball (c.cd D.y₀) E⁻¹, ‖U v‖ ≤ 3 := fun v aux_sym_6589 => (pi_norm_le_iff_of_nonneg zero_le_three).2 fun i => by
    rw [hU]; exact (norm_le_pi_norm (aux_sym_138 θ i₀ (g *ᵥ c.pt v)) (I₀ i)).trans (aux_sym_8753 v aux_sym_6589).2
  have t1 : 0 ≤ E ^ 2 := by positivity
  have t2 : 0 ≤ 2 * R * (4 * E ^ 2) * ε⁻¹ := by positivity
  have aux_sym_9222 : 0 ≤ K * (2 * R * (4 * E ^ 2)) * E := by positivity
  obtain ⟨J, aux_sym_5952⟩ : ∃ J : ℝ, J = D.n * (|S| * E) * (c.N * |B| * (E * (c.N * (c.N.factorial * (6 * E) ^ c.N)))) := ⟨_, rfl⟩
  have aux_sym_9461 : 0 ≤ J := by rw [aux_sym_5952]; positivity
  have aux_sym_8421 : 0 ≤ D.n * (D.n.factorial * E ^ D.n) * (J * D.n) := by positivity
  replace hk : 4 * E ^ 2 + 2 * R * (4 * E ^ 2) * ε⁻¹ + K * (2 * R * (4 * E ^ 2)) * E + D.n * (D.n.factorial * E ^ D.n) * (J * D.n) ≤ W :=
    le_of_eq_of_le (by rw [aux_sym_5952]; ring) hk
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
    have aux_sym_6691 := norm_card_le_of_matrix_lem_2 (abs_nonneg B) (fun i j => (hB (i, j)).trans (le_abs_self B)) (T (g'.map ofReal *ᵥ ξ))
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
