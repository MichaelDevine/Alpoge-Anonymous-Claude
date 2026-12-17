import Proofs.MvPolynomial.MvpolyMatrixSubgroup27
import Proofs.Matrix.MatrixTraceLinearMapEq3
import Proofs.Matrix.MatrixDetTrace45
import Proofs.Matrix.MatrixSubmoduleLinearMapLe12
import Proofs.Matrix.MatrixSubmoduleLinearMapEq34
import Proofs.Matrix.MatrixSubgroupFinset
import Proofs.Matrix.MatrixDetSubmodule65

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4730.aux_sym_5800
open Matrix Complex aux_sym_6671.AuxStruct54 aux_sym_6671.H Filter Topology Metric
open MvPolynomial (eval)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 AuxNs1675 complexNormDef_29 aux_sym_1389 aux_sym_7136 AuxNs6603 AuxNs32 mvpolyComplexDef_27 aux_sym_7026 AuxNs457 aux_sym_907 auxDef_8998 aux_sym_4569 aux_sym_6607 aux_iff_lem_1861 aux_iff_lem_542)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)
open aux_sym_6671.aux_sym_10665 (aux_sym_4497)
open aux_sym_6671.N (AuxNs120)
open aux_sym_6671.L (aux_sym_7426)
variable {D : AuxStruct54} {y y' y'' : aux_sym_3583 D.n ℝ} {κ κ' : ℝ} {a a' : aux_sym_5046 D.n ℝ}

theorem aux_decl_266 (h : y ∈ D.X) : (D.aux_sym_6532 y).PosDef := (L.aux_sym_10142 h).2
theorem aux_sym_4426 (h : y ∈ D.X) (x : aux_sym_3583 D.n ℝ) : 0 ≤ x ⬝ᵥ D.aux_sym_6532 y *ᵥ x :=
  let ⟨_, s0, hs⟩ := aux_sym_298.aux_sym_3719.norm_le_lem_68 (aux_decl_266 h); (mul_nonneg s0.le (sq_nonneg _)).trans (hs x)
theorem aux_lem_4105 : Eqv D 1 y y := fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩
theorem aux_lem_7241 (h : Eqv D κ y y') : Eqv D κ y' y := fun x => (h x).symm
theorem aux_sym_3812 (m : y ∈ D.X) (m' : y' ∈ D.X) (l : κ ≤ κ') (h : Eqv D κ y y') : Eqv D κ' y y' := fun x =>
  ⟨(h x).1.trans (mul_le_mul_of_nonneg_right l (aux_sym_4426 m x)), (h x).2.trans (mul_le_mul_of_nonneg_right l (aux_sym_4426 m' x))⟩
theorem aux_lem_5444 (k : 0 ≤ κ) (k' : 0 ≤ κ') (h : Eqv D κ y y') (h' : Eqv D κ' y' y'') : Eqv D (κ * κ') y y'' := fun x =>
  ⟨(h' x).1.trans ((mul_le_mul_of_nonneg_left (h x).1 k').trans_eq (by ring)),
    (h x).2.trans ((mul_le_mul_of_nonneg_left (h' x).2 k).trans_eq (by ring))⟩
theorem aux_eq_lem_6306 (h : AuxNs120 D a) (y x : aux_sym_3583 D.n ℝ) : x ⬝ᵥ D.aux_sym_6532 (a *ᵥ y) *ᵥ x = (a⁻¹ *ᵥ x) ⬝ᵥ D.aux_sym_6532 y *ᵥ (a⁻¹ *ᵥ x) := by
  rw [aux_sym_10665.P.aux_eq_lem_12043 h, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]
theorem aux_sym_10225 (h : AuxNs120 D a) (e : Eqv D κ y y') : Eqv D κ (a *ᵥ y) (a *ᵥ y') := fun x => by
  rw [aux_eq_lem_6306 h, aux_eq_lem_6306 h]; exact e _
theorem aux_lem_31510 {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 3) : aux_sym_4497 D (aux_sym_7426 ℝ γ) :=
  have k := (((L.aux_lem_8125 D 3).1 γ).1 h).1
  ⟨⟨isUnit_det_of_right_inverse (L.aux_eq_lem_10532 γ).1, L.aux_eq_lem_13218 k⟩, fun y hy => k.2.subset ⟨y, hy, rfl⟩⟩
theorem aux_sym_9938 (γ : D.aux_sym_5807 3) (h : y ∈ D.X) : aux_sym_47 γ.1 y ∈ D.X := (aux_lem_31510 γ.2).2 y h
theorem aux_lem_27914 (γ : D.aux_sym_5807 3) (e : Eqv D κ y y') : Eqv D κ (aux_sym_47 γ.1 y) (aux_sym_47 γ.1 y') := aux_sym_10225 (aux_lem_31510 γ.2).1 e
theorem aux_sym_10662 {n : ℕ} (γ δ : aux_sym_5527 n) (y : aux_sym_3583 n ℝ) : aux_sym_47 (γ * δ) y = aux_sym_47 γ (aux_sym_47 δ y) :=
  (congrArg (· *ᵥ y) (L.aux_eq_lem_4990 γ δ)).trans (mulVec_mulVec _ _ _).symm
theorem aux_sym_324 {n : ℕ} (y : aux_sym_3583 n ℝ) : aux_sym_47 1 y = y := (congrArg (· *ᵥ y) L.aux_eq_lem_9070).trans (one_mulVec y)
theorem aux_sym_3653 {n : ℕ} (γ : aux_sym_5527 n) (y : aux_sym_3583 n ℝ) : aux_sym_47 γ⁻¹ (aux_sym_47 γ y) = y := by rw [← aux_sym_10662, inv_mul_cancel, aux_sym_324]
theorem aux_sym_79 (h : y ∈ D.X) : ∃ a, aux_sym_4497 D a ∧ a *ᵥ D.y₀ = y :=
  let ⟨Y, _, _, e⟩ := (L.aux_lem_25823 _ D.L D.y₀ D.mem).2.2.2.2.2.1 y h; ⟨_, L.exp_mem_lem_10 D Y, e.symm⟩
theorem aux_eq_lem_111 (h : AuxNs120 D a) (x : aux_sym_3583 D.n ℝ) : a⁻¹ *ᵥ a *ᵥ x = x ∧ a *ᵥ a⁻¹ *ᵥ x = x := by
  rw [mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ h.1, mul_nonsing_inv _ h.1, one_mulVec, and_self]

theorem aux_le_lem_5930 {n : ℕ} {u v : aux_sym_3583 n ℝ} {A B : ℝ} (h : ∀ i, |u i| ≤ A) (h' : ∀ i, |v i| ≤ B) : |u ⬝ᵥ v| ≤ n * (A * B) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (abs_mul _ _).trans_le
    (mul_le_mul (h i) (h' i) (abs_nonneg _) ((abs_nonneg _).trans (h i)))).trans_eq (by simp))

theorem aux_sym_9569 (K : ℝ) (k : ℕ) : ∃ c : ℕ, ∀ B : ℝ, 2 ≤ B → K * B ^ k ≤ B ^ c := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt K (one_lt_two (α := ℝ))
  refine ⟨j + k, fun B h => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (hj.le.trans (pow_le_pow_left₀ zero_le_two h j)) (by positivity)

theorem aux_sym_6188 (D : AuxStruct54) : ∃ K : ℝ, 0 ≤ K ∧ ∀ a, AuxNs120 D a → ∀ y ∈ D.X, ∀ i j, |a i j| ≤ K * ((1 + ‖a *ᵥ y‖) * (1 + ‖y‖)) := by
  obtain ⟨C, h⟩ := aux_sym_10665.P.aux_decl_373 (D := D)
  refine ⟨D.n * C ^ 2, by positivity, fun a ha y m i j => ?_⟩
  obtain ⟨b, hb, rfl⟩ := aux_sym_79 m
  have := aux_le_lem_5930 (fun k => (h (a * b) ⟨det_mul a b ▸ ha.1.mul hb.1.1, L.aux_sym_10576.mul ha.2 hb.1.2⟩ i k).1) fun k => (h b hb.1 k j).2
  rw [← mulVec_mulVec] at this
  exact ((congrArg (fun M : aux_sym_5046 D.n ℝ => |M i j|) (mul_nonsing_inv_cancel_right b a hb.1.1)).symm.trans_le this).trans_eq (by ring)

theorem low (D : AuxStruct54) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ D.X, ∀ x, ‖x‖ ^ 2 ≤ K * (1 + ‖y‖) ^ 2 * (x ⬝ᵥ D.aux_sym_6532 y *ᵥ x) := by
  obtain ⟨C, h⟩ := aux_sym_10665.P.aux_decl_373 (D := D)
  obtain ⟨s, s0, hs⟩ := aux_sym_298.aux_sym_3719.norm_le_lem_68 (aux_decl_266 (D := D) aux_sym_298.aux_sym_9507.aux_mem_lem_1004)
  refine ⟨(D.n * C) ^ 2 / s, by positivity, fun y m x => ?_⟩
  obtain ⟨b, hb, rfl⟩ := aux_sym_79 m
  obtain ⟨w, rfl⟩ : ∃ w, b *ᵥ w = x := ⟨_, (aux_eq_lem_111 hb.1 x).2⟩
  have := pow_le_pow_left₀ (norm_nonneg (b *ᵥ w)) ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i =>
    (aux_le_lem_5930 (fun k => (h b hb.1 i k).1) (norm_le_pi_norm w)).trans (le_abs_self _)) 2
  rw [aux_eq_lem_6306 hb.1, (aux_eq_lem_111 hb.1 w).1]
  refine this.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hs w) (by positivity)))
  rw [sq_abs]
  field_simp

theorem aux_lem_290 (m : y ∈ D.X) (m' : y' ∈ D.X) (h : ad D.L ℝ y *ᵥ y' = 0) : y = y' := by
  have p := L.aux_sym_10142 m
  obtain ⟨b, hb, e⟩ := (L.aux_lem_2630 p).1.subset (L.aux_eq_lem_12938 m ▸ m')
  have e1 := (L.aux_iff_lem_883 hb).1 e.symm
  have t : L.aux_sym_2332 D.L y *ᵥ y' = y' := by
    rw [L.aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h, mulVec_zero, smul_zero, add_zero]
  rw [sub_mulVec, add_mulVec, one_mulVec, one_mulVec] at e1
  have e2 := congrArg (L.aux_sym_2332 D.L y *ᵥ ·) e1
  simp only [mulVec_sub, mulVec_add, (L.aux_lem_19859 p.1).aux_sym_1028, show L.aux_sym_2332 D.L y *ᵥ b = -b from hb.1, t, L.aux_eq_lem_13542, L.aux_eq_lem_14178,
    neg_mulVec] at e2
  exact smul_right_injective _ (two_ne_zero' ℝ) (show (2 : ℝ) • y = (2 : ℝ) • y' by linear_combination (norm := module) -e1 - e2)

theorem aux_sym_2347 : aux_sym_2883 := fun D => by
  obtain ⟨K, K0, hK⟩ := low D
  obtain ⟨K', K1, hK'⟩ := aux_sym_6188 D
  have aux_sym_5270 := aux_sym_4426 (D := D) aux_sym_298.aux_sym_9507.aux_mem_lem_1004 D.y₀
  obtain ⟨c, hc⟩ := aux_sym_9569 (K * 4 * (D.y₀ ⬝ᵥ D.aux_sym_6532 D.y₀ *ᵥ D.y₀)) 3
  obtain ⟨c', hc'⟩ := aux_sym_9569 (K' * 4) (c + 1)
  refine ⟨c + c', fun y m => ⟨aux_decl_266 m, fun y' m' => ⟨aux_lem_290 m m', fun κ e => ⟨fun γ h => aux_lem_27914 ⟨γ, h⟩ e, fun B h1 h2 h3 => ?_⟩⟩⟩⟩
  have aux_sym_8407 : 1 ≤ B := one_le_two.trans h1
  have aux_sym_6691 := one_le_pow₀ aux_sym_8407 (n := c)
  have n1 : ‖y'‖ ≤ B ^ c := by
    obtain ⟨b, hb, rfl⟩ := aux_sym_79 m'
    have := (e (b *ᵥ D.y₀)).2
    rw [aux_eq_lem_6306 hb.1, (aux_eq_lem_111 hb.1 _).1] at this
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc _ ≤ _ := hK y m _
      _ ≤ K * (2 * B) ^ 2 * (B * (D.y₀ ⬝ᵥ D.aux_sym_6532 D.y₀ *ᵥ D.y₀)) := by
        gcongr
        · exact aux_sym_4426 m _
        · linarith
        · exact this.trans (mul_le_mul_of_nonneg_right h2 aux_sym_5270)
      _ ≤ B ^ c := le_trans (le_of_eq (by ring)) (hc B h1)
      _ ≤ _ := le_self_pow₀ aux_sym_6691 two_ne_zero
  have aux_sym_6544 : K' * ((1 + ‖y'‖) * (1 + ‖y‖)) ≤ B ^ (c + c') :=
    calc _ ≤ K' * ((2 * B ^ c) * (2 * B)) := by gcongr <;> linarith
      _ ≤ B ^ c' := le_trans (le_of_eq (by ring)) (hc' B h1)
      _ ≤ _ := pow_le_pow_right₀ aux_sym_8407 (Nat.le_add_left _ _)
  refine ⟨n1.trans (pow_le_pow_right₀ aux_sym_8407 (Nat.le_add_right _ _)), fun γ h e' => ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · exact (hK' _ (aux_lem_31510 h).1 y m i j).trans (e' ▸ aux_sym_6544 :)
  · have := hK' _ (aux_lem_31510 (inv_mem h)).1 y' m' i j
    rw [show aux_sym_7426 ℝ γ⁻¹ *ᵥ y' = y from e' ▸ aux_sym_3653 γ y, mul_comm (1 + ‖y‖)] at this
    exact this.trans aux_sym_6544

theorem aux_sym_6753 (D : AuxStruct54) : Nonempty (aux_sym_298.AuxStruct68 D) := aux_sym_298.MvpolyMatrixNs34.ex L.aux_lem_25823 L.aux_lem_31058 aux_sym_2832.aux_sym_5475.Q.aux_sym_1335 D

theorem aux_decl_367 (c : aux_sym_298.AuxStruct68 D) : ∃ K : ℝ, 0 < K ∧ ∀ v η, K * ‖v - c.cd D.y₀‖ ≤ η → η ≤ 1 / 2 → Eqv D (1 + 2 * η) D.y₀ (c.pt v) := by
  obtain ⟨m, e, -⟩ := c.bij.2 _ aux_sym_298.aux_sym_9507.aux_mem_lem_1004
  obtain ⟨s, s0, hs⟩ := aux_sym_298.aux_sym_3719.norm_le_lem_68 (aux_decl_266 (D := D) aux_sym_298.aux_sym_9507.aux_mem_lem_1004)
  have aux_sym_5420 : aux_sym_298.MvpolyMatrixNs34.AuxNs5896 ℝ (fun v => D.aux_sym_6532 (c.pt v)) (c.cd D.y₀) :=
    .aux_sym_191 (.mul (.const _) (.add (.const _) (.smul (.aux_sym_273 (.ad D.L (c.aux_sym_5420.1 _ m))) 2)))
  obtain ⟨C, C0, h⟩ := (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 (aux_sym_5420 i) : AnalyticAt ℝ
    (fun v i j => D.aux_sym_6532 (c.pt v) i j) _).differentiableAt.isBigO_sub.exists_pos
  obtain ⟨δ, δ0, h⟩ := Metric.eventually_nhds_iff.1 h.bound
  refine ⟨D.n ^ 2 * C / s + 1 / δ, by positivity, fun v η h1 h2 x => ?_⟩
  have n := norm_nonneg (v - c.cd D.y₀)
  have n1 : 0 ≤ D.n ^ 2 * C / s * ‖v - c.cd D.y₀‖ := by positivity
  have aux_sym_6544 : 0 ≤ 1 / δ * ‖v - c.cd D.y₀‖ := by positivity
  rw [add_mul] at h1
  have h3 := h (y := v) (by
    rw [dist_eq_norm, ← div_lt_one δ0, div_eq_inv_mul, ← one_div]; linarith)
  rw [e] at h3
  have h4 : |x ⬝ᵥ (D.aux_sym_6532 (c.pt v) - D.aux_sym_6532 D.y₀) *ᵥ x| ≤ _ := aux_le_lem_5930 (norm_le_pi_norm x) fun i => aux_le_lem_5930
    (fun j => (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans h3)) (norm_le_pi_norm x)
  have h5 := h4.trans (le_trans (le_of_eq (by field_simp)) (mul_le_mul (show D.n ^ 2 * C / s * ‖v - c.cd D.y₀‖ ≤ η by linarith)
    (hs x) (by positivity) (by linarith)))
  rw [sub_mulVec, dotProduct_sub, abs_le] at h5
  have q0 := aux_sym_4426 (D := D) aux_sym_298.aux_sym_9507.aux_mem_lem_1004 x
  have aux_sym_5940 : 0 ≤ η := by linarith
  have := mul_nonneg aux_sym_5940 q0
  exact ⟨by linarith, by nlinarith [mul_nonneg this (sub_nonneg.2 h2), mul_le_mul_of_nonneg_left h5.1 aux_sym_5940]⟩

theorem aux_sym_302 (D : AuxStruct54) : ∃ K : ℝ, 0 < K ∧ ∀ (β : ℂ → aux_sym_3583 D.n ℝ) z (R : ℝ), Set.MapsTo β (ball z R) D.X →
    AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R) → ∀ t ∈ ball z R, K * (‖t - z‖ / R) ≤ 1 / 2 →
      Eqv D (1 + 2 * (K * (‖t - z‖ / R))) (β z) (β t) := by
  obtain ⟨c⟩ := aux_sym_6753 D
  obtain ⟨K, K0, h⟩ := aux_decl_367 c
  obtain ⟨F, -, hF⟩ := aux_sym_298.aux_sym_3719.left c
  obtain ⟨ρ, aux_sym_9724, hρ⟩ := c.op.2.2.1.subset_closedBall_lt 0 (c.cd D.y₀)
  refine ⟨K * ρ, by positivity, fun β z R m aux_sym_5420 t ht l => ?_⟩
  obtain ⟨a, ha, e⟩ := aux_sym_79 (m (mem_ball_self (pos_of_mem_ball ht)))
  have ha' := aux_sym_10665.P.aux_lem_2217 ha
  have e' : a⁻¹ *ᵥ β z = D.y₀ := e ▸ (aux_eq_lem_111 ha.1 _).1
  have d : DifferentiableOn ℂ (fun u => c.cd (a⁻¹ *ᵥ β u)) (ball z R) :=
    ((aux_sym_2902.Ab.aux_sym_3635 c L.aux_lem_25823 L.aux_lem_31058 ha').comp (f := fun u => F (D.co D.y₀ (β u)))
      (fun u hu => ((aux_sym_298.MvpolyMatrixNs34.aux_sym_378 F _).comp (aux_sym_5420 u hu)).differentiableAt.differentiableWithinAt)
      fun u hu => Set.mem_of_eq_of_mem (hF _ (m hu)) (c.bij.2 _ (m hu)).1).congr fun u hu => by
        rw [Function.comp_apply, hF _ (m hu), (c.bij.2 _ (m hu)).2.1]
  have s := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := ρ) d (fun u hu => by
    beta_reduce; rw [e']; exact hρ (c.bij.2 _ (ha'.2 _ (m hu))).1) ht
  rw [e', dist_eq_norm, dist_eq_norm] at s
  have := aux_sym_10225 ha.1 (h _ _ ((mul_le_mul_of_nonneg_left s K0.le).trans_eq (by ring)) l)
  rwa [e, (c.bij.2 _ (ha'.2 _ (m ht))).2.1, (aux_eq_lem_111 ha.1 _).2] at this

theorem aux_lem_5512 : auxDef_8825 := fun D => by
  obtain ⟨K, K0, h⟩ := aux_sym_302 D
  obtain ⟨c, hc⟩ := exists_nat_ge (2 * K)
  refine ⟨c, fun β z R m aux_sym_5420 t ht => ?_⟩
  have l : 0 < R - ‖t - z‖ := sub_pos.2 (mem_ball_iff_norm.1 ht)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * K * ‖t - z‖ / (R - ‖t - z‖))
  have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  obtain ⟨w, rfl⟩ : ∃ w, t = z + n * w := ⟨(t - z) / n, by
    rw [mul_div_cancel₀ _ (by exact_mod_cast n0.ne'), add_sub_cancel]⟩
  have aux_sym_10648 : ∀ k : ℕ, ‖z + k * w - z‖ = k * ‖w‖ := fun k => by rw [add_sub_cancel_left, norm_mul, norm_natCast]
  rw [aux_sym_10648] at l hn ⊢
  have aux_sym_6643 := norm_nonneg w
  have l1 : 2 * K * ‖w‖ ≤ R - n * ‖w‖ := le_of_mul_le_mul_left (by rw [div_lt_iff₀ l] at hn; linarith) n0
  suffices ∀ k : ℕ, k ≤ n → Eqv D ((R / (R - k * ‖w‖)) ^ c) (β z) (β (z + k * w)) from this n le_rfl
  intro k hk
  induction k with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero, zero_mul, zero_mul, sub_zero, add_zero, div_self (pos_of_mem_ball ht).ne', one_pow]
    exact aux_lem_4105
  | succ k ih =>
    have aux_sym_5336 := mul_le_mul_of_nonneg_right (show (k : ℝ) + 1 ≤ n by exact_mod_cast hk) aux_sym_6643
    have aux_sym_5555 : 0 ≤ k * ‖w‖ := by positivity
    obtain ⟨r, hr⟩ : ∃ r, r = R - k * ‖w‖ := ⟨_, rfl⟩
    have r1 : 0 < r - ‖w‖ := by linarith
    have aux_sym_6612 : 0 < r := by linarith
    have aux_sym_7579 : 0 < R := by linarith
    have s : ball (z + k * w) r ⊆ ball z R := ball_subset_ball' (by rw [dist_eq_norm, aux_sym_10648]; linarith)
    have b : z + k * w + w ∈ ball (z + k * w) r := by rw [mem_ball_iff_norm, add_sub_cancel_left]; linarith
    have := h β _ r (m.mono_left s) (aux_sym_5420.mono s) _ b (by
      rw [add_sub_cancel_left, ← mul_div_assoc, div_le_iff₀ aux_sym_6612]; linarith)
    rw [add_sub_cancel_left] at this
    have := aux_lem_5444 (by positivity) (by positivity) (hr ▸ ih (Nat.le_of_succ_le hk)) (aux_sym_3812 (κ' := (r / (r - ‖w‖)) ^ c)
      (m (s (mem_ball_self aux_sym_6612))) (m (s b)) (by
        have p : 0 ≤ ‖w‖ / r := by positivity
        calc _ ≤ 1 + c * (‖w‖ / r) := by nlinarith
          _ ≤ _ := one_add_mul_le_pow (by linarith) c
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (by
            rw [one_add_div aux_sym_6612.ne', div_le_div_iff₀ aux_sym_6612 r1]; nlinarith) c) this)
    rw [← mul_pow, div_mul_div_cancel₀ aux_sym_6612.ne', hr] at this
    rwa [Nat.cast_succ, Nat.cast_succ, add_one_mul, add_one_mul, ← add_assoc, ← sub_sub]

variable {g : AuxStruct92}
theorem aux_lem_30845 {a : aux_sym_10005 g} (ha : a.aux_decl_7) (γ : aux_sym_5458 g) : (a.aux_sym_192 γ).aux_decl_7 :=
  ⟨ha.1, (complex_lem_336 γ).comp ha.2.1 ha.2.2, fun _ h => aux_mem_lem_260 γ (ha.2.2 h)⟩
theorem aux_lem_31926 {k : ℕ} {a b : aux_sym_10005 g} (h : AuxNs1675 AuxStruct17 k a b) (γ : aux_sym_5458 g) : AuxNs1675 AuxStruct17 k (a.aux_sym_192 γ) (b.aux_sym_192 γ) :=
  h.map (aux_sym_10005.aux_sym_192 γ) fun _ _ ⟨h1, h2, h3, h4, h5⟩ => ⟨aux_lem_30845 h1 γ, aux_lem_30845 h2 γ, h3, h4, fun _ ht => congrArg (auxDef_2809 γ) (h5 ht)⟩
theorem of_dist_lem {a b : aux_sym_10005 g} (ha : a.aux_decl_7) (hc : b.c = a.c) (hR : b.R = a.R) (h : Set.EqOn a.β b.β (ball a.c a.R)) :
    AuxStruct17 a b := by
  have := ha.1
  refine ⟨ha, ⟨hR ▸ ha.1, ?_, ?_⟩, ?_, ?_, h.mono Set.inter_subset_left⟩
  · rw [hc, hR]
    exact ha.2.1.congr isOpen_ball h
  · rw [hc, hR]
    exact ha.2.2.congr h
  · rw [hc, hR, sub_self, norm_zero, min_self]
    positivity
  · rw [hc, hR, sub_self, sub_self, abs_zero, norm_zero]

theorem aux_sym_8482 (u : auxDef_8825) (D : AuxStruct54) : ∃ c : ℕ, ∀ (g : AuxStruct92) (R : aux_sym_7730 D g) (a : aux_sym_10005 g), a.aux_decl_7 → ∀ t ∈ closedBall a.c (a.R / 2), ∀ j,
    Eqv D (2 ^ c) (R.pt j (a.β a.c)) (R.pt j (a.β t)) := (u D).imp fun c h g R a ha t ht j => by
  have r := ha.1
  have m : Set.MapsTo (fun t => R.pt j (a.β t)) (ball a.c a.R) D.X := fun t ht => (R.mem j _ (ha.2.2 ht)).1
  have b := closedBall_subset_ball (half_lt_self r) ht
  rw [mem_closedBall_iff_norm] at ht
  exact aux_sym_3812 (m (mem_ball_self r)) (m b) (pow_le_pow_left₀ (div_nonneg r.le (by linarith)) (by
    rw [div_le_iff₀ (by linarith)]; linarith) c) (h _ _ _ m ((R.aux_sym_5420 j).comp ha.2.1 ha.2.2) t b)

theorem aux_sym_78 : auxDef_5087 := fun u _ D => (aux_sym_8482 u D).imp fun c h g R k a ha => by
  refine ⟨?_, fun Γ A m γ hA ⟨L, hL, h_step_32148, hγ⟩ => ?_⟩
  · induction k with
    | zero => exact fun b hb => aux_sym_6607.1 hb ▸ ⟨ha, by rw [zero_add, mul_one]; exact h g R a ha⟩
    | succ k ih =>
      intro b' hb
      obtain ⟨b, hb, h1, h2, h3, -, h5⟩ := aux_iff_lem_1861.1 hb
      have r := h1.1
      have aux_sym_10106 : b'.c ∈ closedBall b.c (b.R / 2) := by
        rw [mem_closedBall_iff_norm, norm_sub_rev]
        linarith [min_le_left b.R b'.R]
      refine ⟨h2, fun t ht j => ?_⟩
      have := (ih b hb).2 _ aux_sym_10106 j
      rw [h5 ⟨closedBall_subset_ball (half_lt_self r) aux_sym_10106, mem_ball_self h2.1⟩] at this
      rw [Nat.mul_succ, pow_add]
      exact aux_lem_5444 (by positivity) (by positivity) this (h g R b' h2 t ht j)
  have key : AuxNs1675 AuxStruct17 (L.length * (k + 1) + 1) a (a.aux_sym_192 L.prod.1) := by
    clear hL hγ
    induction L with
    | nil =>
      rw [List.length_nil, zero_mul, zero_add]
      exact aux_iff_lem_542.2 (of_dist_lem ha rfl rfl fun t _ => (aux_eq_lem_7910 _).symm)
    | cons δ L ih =>
      have h3 := ((hA δ (h_step_32148 δ List.mem_cons_self)).trans (aux_lem_31926 (ih fun x hx => h_step_32148 x (List.mem_cons_of_mem _ hx))
        δ.1)).trans (aux_iff_lem_542.2 (of_dist_lem (b := a.aux_sym_192 (δ.1 * L.prod.1)) (aux_lem_30845 (aux_lem_30845 ha _) _) rfl rfl fun t ht =>
          (aux_eq_lem_4135 _ _ (ha.2.2 ht)).symm))
      rw [List.prod_cons, List.length_cons]
      convert h3 using 1
      ring
  subst hγ
  exact key.aux_sym_287 (by gcongr) (of_dist_lem (aux_lem_30845 ha _) rfl rfl fun _ _ => rfl)

end aux_sym_6671.aux_sym_4730.aux_sym_5800
