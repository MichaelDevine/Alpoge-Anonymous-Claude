import Proofs.Matrix.MatrixSubmoduleLinearMap111
import Proofs.MvPolynomial.MvpolyMatrixComplexLe5
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_7279
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_10005 AuxNs1675 AuxStruct17 AuxStruct302 AuxNs457 Eqv auxDef_6215)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open aux_sym_9078.aux_sym_6091.G

theorem aux_sym_6291 (c₀ p : ℕ) : ∃ m c : ℕ, ∀ Y Z R : ℝ, 2 ≤ Y → Y ≤ Z → Real.exp (-Y) ≤ R → ∃ Q J : ℕ, 0 < Q ∧ J ≤ Q ∧
    (∀ j < J, (j : ℝ) / Q ≤ R / 18) ∧ (Y + Real.log Q) ^ c₀ ≤ Z ^ c ∧ (Y + Real.log Q) ^ c₀ ≤ Real.exp Z ^ (m + 1) ∧
    (Real.exp Z ^ (m + 1)) ^ p * Real.exp Z ≤ J := by
  obtain ⟨k, hk⟩ := aux_sym_6091.aux_le_lem_2048 (c₀ * p) (c₀ * p + p + 7)
  obtain ⟨D, hD⟩ : ∃ D, D = ((k + 1) * c₀ + 1) * p + 1 := ⟨_, rfl⟩
  have h_step_48837 : (D + 6 : ℝ) ≤ 2 ^ k := by
    have : D + 6 ≤ 2 ^ k := le_trans (le_of_eq (by rw [hD]; ring)) hk
    exact_mod_cast this
  obtain ⟨c, hc⟩ := aux_le_lem_373 ((D + 6) ^ c₀) c₀
  refine ⟨(k + 1) * c₀, c, fun Y Z R hY h_step_4428 aux_sym_5404 => ?_⟩
  have hR : 0 < R := (Real.exp_pos _).trans_le aux_sym_5404
  set E := Real.exp Z with h_step_42058
  have h_step_25909 : Z + 1 ≤ E := Real.add_one_le_exp Z
  have aux_sym_4735 : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 h_step_4428
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with aux_sym_5952
  have aux_sym_1323 : 18 * E ≤ q := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have aux_sym_9461 : 0 < J := Nat.ceil_pos.2 (by positivity)
  have h_step_17208 : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 aux_sym_9461
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have aux_sym_1492 : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have aux_sym_2033 : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ aux_sym_4735
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp h_step_17208, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul aux_sym_1492 aux_sym_2033 (Nat.cast_nonneg _) (by positivity)
  have aux_sym_6438 : (Y + Real.log (q * J : ℕ)) ^ c₀ ≤ ((D + 6) * Z) ^ c₀ :=
    pow_le_pow_left₀ (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _
  refine ⟨q * J, J, mul_pos q0 aux_sym_9461, Nat.le_mul_of_pos_left J q0, fun j hj => ?_, aux_sym_6438.trans ?_, aux_sym_6438.trans ?_, ?_⟩
  · have h4 : 1 ≤ R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul aux_sym_5404 hYE (Real.exp_pos _).le hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ h_step_17208, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  · rw [mul_pow]
    exact hc Z (by linarith)
  · refine le_trans ?_ (pow_le_pow_right₀ aux_sym_4735 (Nat.le_succ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) ?_ _
    rw [pow_succ]
    exact mul_le_mul (h_step_48837.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) (by linarith) (by linarith)
      (by positivity)
  · rw [← pow_mul, ← pow_succ, ← hD]
    exact Nat.le_ceil _

theorem of_matrix_lem_315 {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ} (h : AuxNs4273 U N) (hN : N ≤ N') : AuxNs4273 U N' :=
  h.trans (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (by exact_mod_cast hN), c⟩)
theorem AuxNs3239.mono {N N' q v₀ s₀ 𝔥 B L} {𝔮 : Lie (g + r)} (h : AuxNs3239 N q v₀ s₀ 𝔥 B L 𝔮) (hN : N ≤ N') :
    AuxNs3239 N' q v₀ s₀ 𝔥 B L 𝔮 := by
  obtain ⟨a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7, aux_sym_10581, aux_sym_6807, h_step_28555⟩ := h
  exact ⟨a1, a2.trans hN, a3, fun i j => (aux_sym_6438 i j).trans (by exact_mod_cast hN),
    fun i j => (aux_sym_6135 i j).trans (by exact_mod_cast hN), aux_sym_1912, a7, of_matrix_lem_315 aux_sym_10581 hN, of_matrix_lem_315 aux_sym_6807 hN, of_matrix_lem_315 h_step_28555 hN⟩
theorem aux_lem_5384 (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_725 : aux_sym_5475.aux_sym_8014) {G : ℕ} {a : aux_sym_10005 G} (h : a.aux_decl_7) (γ : aux_sym_5458 G) : (a.map (auxDef_2809 γ)).aux_decl_7 :=
  ⟨h.1, ((aux_sym_725 G).2.2 γ).1.comp h.2.1 h.2.2, fun _ ht => ((aux_sym_4350 G).2.2.2 γ _ (h.2.2 ht)).2.1⟩

theorem aux_exists_lem_527 (aux_sym_1112 : auxDef_12460) (aux_sym_4723 : auxDef_8349) (aux_sym_6905 : finrankComplexDef_5) (ms : aux_sym_4898) (g r : ℕ) (c : ℝ) (hc : 0 < c) : ∃ e : ℕ,
    ∀ (𝔩 : Lie (g + r)) T N, auxDef_12497 c T → aux_sym_2832.aux_sym_5787 𝔩 T → aux_sym_2832.aux_sym_7570 𝔩 T → aux_sym_1601 𝔩 N →
      ∃ q v₀ s₀ 𝔥 U L, AuxNs3239 ((N + 2) ^ e) q v₀ s₀ 𝔥 U L 𝔩 := by
  obtain ⟨e, he⟩ := ms g r c hc
  refine ⟨e, fun 𝔩 T N h1 h2 h3 h4 => ?_⟩
  obtain ⟨q, v₀, s₀, h_step_24355, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7, aux_sym_10581, aux_sym_6807, h_step_28555, h_step_54587⟩ := he 𝔩 T N h1 h2 h4
  have hα : aux_decl_405 (aux_sym_175 1 (aux_sym_8277 q v₀) (aux_sym_8277 q s₀)) := (((aux_sym_1112 g r).1 ℚ).1 _).2 ⟨1, one_mem _, _, _, (a3.map _).smul _, rfl⟩
  have hu : IsUnit (aux_sym_175 1 (aux_sym_8277 q v₀) (aux_sym_8277 q s₀)).det := SymplecticGroup.symplectic_det hα.1
  have h_step_34141 : aux_sym_9078.aux_sym_8668 (aux_sym_175 1 (aux_sym_8277 q v₀) (aux_sym_8277 q s₀)) h_step_24355 𝔩 := aux_sym_1912
  have aux_sym_8407 := (((aux_sym_4723 g r _ (aux_sym_4723 g r _ hα).1).2.2.2 𝔩 h_step_24355 fun A => by
    rw [h_step_34141, nonsing_inv_nonsing_inv _ hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
      Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]).2.2 T h1.1).2.1 h3
  obtain ⟨aux_sym_6691, -, aux_sym_5404, -⟩ := (aux_sym_6905 g r T h1.1).2.2.1 h_step_24355 aux_sym_8407.2.1 a7
  exact ⟨q, v₀, s₀, _, _, _, a1, a2, a3, fun i j => by exact_mod_cast aux_sym_6438 i j, fun i j => by exact_mod_cast aux_sym_6135 i j, aux_sym_6691,
    aux_sym_5404 (aux_sym_10581 h3) ▸ h_step_34141, aux_sym_6807, h_step_28555, h_step_54587⟩

theorem aux_sym_7330 (red : auxDef_12687) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_725 : aux_sym_5475.aux_sym_8014) (aux_sym_2090 : aux_sym_6091.distNormDef) (aux_sym_2347 : aux_sym_6091.aux_sym_2883) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_8362 : finrankComplexIInfDef)
    (aux_sym_4723 : auxDef_8349) (aux_sym_6905 : finrankComplexDef_5) (ms : aux_sym_4898) (aux_sym_2479 : auxDef_8500) (aux_sym_4440 : auxDef_9806) (aux_sym_8370 : aux_sym_5883) (aux_sym_8947 : auxDef_8289) (aux_sym_4293 : AuxNs539) : complexDef_283 := by
  classical
  intro g r c₀
  obtain ⟨c, hc, h_step_23599⟩ := red g
  obtain ⟨_, -, hE⟩ := aux_sym_2347 (g + r)
  obtain ⟨aux_sym_519, hB⟩ := aux_sym_4440 g r
  obtain ⟨aux_sym_3783, hR⟩ := aux_sym_8370 g r c hc
  obtain ⟨aux_sym_8077, hM⟩ := aux_exists_lem_527 aux_sym_1112 aux_sym_4723 aux_sym_6905 ms g r c hc
  obtain ⟨e, s1, s2⟩ := aux_sym_8947 g r
  obtain ⟨aux_sym_2158, hC⟩ := aux_sym_4293 (aux_sym_6975 (g + r)) (aux_sym_6975 (g + r))
  obtain ⟨a1, aux_sym_4153⟩ : ∃ a, a = 2 * (aux_sym_519 + 1) * aux_sym_3783 + 2 * aux_sym_8077 := ⟨_, rfl⟩
  obtain ⟨a3, aux_sym_8664⟩ : ∃ a, a = ((a1 + 1 + 2) * (e + 1) + 2) * (e + 1) := ⟨_, rfl⟩
  obtain ⟨m, c1, hp⟩ := aux_sym_6291 c₀ ((a3 + 2) * aux_sym_2158)
  obtain ⟨c2, h2⟩ := aux_le_lem_373 (((m + 1) * a3 : ℕ) : ℝ) 1
  refine ⟨c1 + c2, fun Γ _ ρ π 𝒯 A a lam Y Z δ D hδ hb h_step_4428 => ?_⟩
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := D.base
  have hY := D.two
  have aux_sym_1266 : 1 ≤ Z := by linarith
  obtain ⟨Q, J, q0, aux_sym_1323, ht, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ := hp Y Z a.R hY h_step_4428 aux_sym_5404
  have h_step_25909 := Real.add_one_le_exp Z
  have x1 : Real.exp Z ≤ Real.exp Z ^ (m + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have aux_sym_9368 : (Real.exp Z ^ (m + 1)) ^ a3 ≤ Real.exp (Z ^ (c1 + c2)) := by
    rw [← pow_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ aux_sym_1266 (by omega))
  generalize Real.exp Z ^ (m + 1) = X at aux_sym_4257 aux_sym_9620 x1 aux_sym_9368
  have hX : 2 ≤ X := by linarith
  have hYX : Real.exp Y ≤ X := (Real.exp_le_exp.2 h_step_4428).trans x1
  have st : ∀ (N k l : ℕ), (N : ℝ) ≤ X ^ k → (((N + 2) ^ l : ℕ) : ℝ) ≤ X ^ ((k + 2) * l) := fun N k l h => by
    have h1 : 1 ≤ X ^ k := one_le_pow₀ (by linarith)
    have h2 := aux_le_lem_8938 hX k
    have h3 := aux_le_lem_8938 hX (k + 1)
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) l
  have aux_sym_9722 : ∀ N : ℕ, N ≤ (N + 2) ^ (e + 1) ∧ (N + 2) ^ e ≤ (N + 2) ^ (e + 1) := fun N =>
    ⟨(Nat.le_add_right N 2).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _), Nat.pow_le_pow_right (by omega) (by omega)⟩
  obtain ⟨aux_sym_10678, n1, aux_sym_6544⟩ : ∃ N : ℕ, X ^ a1 ≤ N ∧ (N : ℝ) ≤ X ^ (a1 + 1) :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans
      (le_trans (by linarith [one_le_pow₀ (n := a1) (show (1 : ℝ) ≤ X by linarith)]) (aux_le_lem_8938 hX a1))⟩
  have aux_sym_1186 := st _ _ (e + 1) (st aux_sym_10678 _ (e + 1) aux_sym_6544)
  rw [← aux_sym_8664] at aux_sym_1186
  have aux_sym_9071 := (aux_sym_9722 aux_sym_10678).1
  have aux_sym_9878 := (aux_sym_9722 ((aux_sym_10678 + 2) ^ (e + 1))).1
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / Q - a.c‖ = (j : ℝ) / Q := fun j => by
    rw [aux_sym_6691, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j < J, aux_decl_967 lam (a.β (j / Q)) ∈ 𝒯 ∧
      AuxNs4273 (aux_sym_10014 ⊥ (aux_sym_47 δ.1 (aux_decl_967 lam (a.β (j / Q))))).toSubmodule (((aux_sym_10678 + 2) ^ (e + 1) + 2) ^ (e + 1)) ∧
      ∃ (N : ℕ) (γ : aux_sym_5458 (g + r)), (N : ℝ) ≤ Z ^ (c1 + c2) ∧ aux_sym_1601 (aux_sym_10014 ⊥ (aux_decl_967 lam (a.β (j / Q)))) N ∧ AuxNs3229 γ ∧ aux_sym_5701 aux_sym_10678 γ.1 ∧
        aux_sym_5701 aux_sym_10678 γ⁻¹.1 ∧ ∃ q v₀ s₀ 𝔥 U L, AuxNs3239 aux_sym_10678 q v₀ s₀ 𝔥 U L (aux_sym_10014 ⊥ (aux_sym_47 γ.1 (aux_sym_47 δ.1 (aux_decl_967 lam (a.β (j / Q)))))) := by
    intro j hj
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / Q := by positivity
    have h_step_12408 := aux_sym_8407.1
    obtain ⟨m1, N, h_step_52644, h_step_27639⟩ := D.aux_sym_6827 j Q q0 (hj.le.trans aux_sym_1323) (by linarith)
    have hball : (j : ℂ) / Q ∈ ball a.c a.R := by rw [mem_ball, dist_eq_norm, hnm]; linarith
    have ok := aux_lem_5384 aux_sym_4350 aux_sym_725 aux_sym_8407 δ
    have e1 : Eqv ((a.R + ‖(j : ℂ) / Q - a.c‖) / (a.R - ‖(j : ℂ) / Q - a.c‖)) (sym (auxDef_2809 δ (a.β a.c)))
      (sym (auxDef_2809 δ (a.β (j / Q)))) := aux_sym_2090 _ _ ok _ hball
    have aux_sym_6643 : sym (auxDef_2809 δ (a.β a.c)) ∈ aux_sym_5808 _ := ok.2.2 (mem_ball_self h_step_12408)
    have aux_sym_3055 : auxDef_2809 δ (a.β (j / Q)) ∈ aux_sym_7103 _ := ok.2.2 hball
    rw [hnm] at e1
    have e2 := ((hE _ aux_sym_6643).2.2.2 _ aux_sym_3055).2
    have aux_sym_7858 := (e2 2 one_le_two ((e2 _ (by rw [le_div_iff₀ (by linarith)]; linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]; linarith))).2.2.2.2.1 _ (aux_sym_6691 ▸ hb)
    have hX2 : 2 * X ≤ X ^ 2 := by nlinarith
    obtain ⟨u1, -, aux_sym_8753⟩ := hB lam _ aux_sym_3055
    have aux_sym_10939 := (aux_sym_8753 (X ^ 2) (by linarith) (by linarith [D.sz]) (aux_lem_804 aux_sym_7858 (by linarith))).2
    rw [(hB lam _ (aux_sym_8407.2.2 hball)).2.1 δ hδ] at u1 aux_sym_10939
    obtain ⟨γ, hγ, hr⟩ := (aux_sym_9946 g r).2.2.2.2.2.2 c h_step_23599 _ u1
    have up : (X ^ 2) ^ aux_sym_519 ≤ (X ^ 2) ^ (aux_sym_519 + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
    obtain ⟨g1, g2⟩ := hR _ u1 γ ((X ^ 2) ^ (aux_sym_519 + 1))
      (le_trans (by linarith) (le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)))
      ⟨aux_lem_804 aux_sym_10939.1 up, aux_lem_804 aux_sym_10939.2.1 up, aux_lem_804 aux_sym_10939.2.2 up⟩ hγ hr
    have aux_sym_3485 : ((X ^ 2) ^ (aux_sym_519 + 1)) ^ aux_sym_3783 ≤ aux_sym_10678 := by
      rw [← pow_mul, ← pow_mul, ← mul_assoc]
      exact (pow_le_pow_right₀ (by linarith) (by omega)).trans n1
    have aux_sym_7167 := (aux_sym_2479 g r _ (D.mem m1)).2.2.2 δ hδ
    have h_step_4620 := (aux_sym_2479 g r _ u1).2.2.2 γ hγ
    have aux_sym_7014 := ((aux_sym_4723 g r _ ((aux_sym_1112 g r).2.2.1 γ hγ).1).2.2.2 _ _ h_step_4620).1 γ rfl N
      (((aux_sym_4723 g r _ ((aux_sym_1112 g r).2.2.1 δ hδ).1).2.2.2 _ _ aux_sym_7167).1 δ rfl N h_step_52644)
    have ad := (aux_sym_2479 g r _ hr.1).1
    obtain ⟨q, v₀, s₀, 𝔥, U, L, hG⟩ := hM _ _ N hr (((aux_sym_8362 g r).2.2 _ hr.1).2.2.1 _ ad).1 ad aux_sym_7014
    have hG' := hG.mono (show (N + 2) ^ aux_sym_8077 ≤ aux_sym_10678 by
      have : ((N : ℝ) + 2) ^ aux_sym_8077 ≤ aux_sym_10678 := by
        refine le_trans ?_ ((pow_le_pow_right₀ (by linarith) (show 2 * aux_sym_8077 ≤ a1 by omega)).trans n1)
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      exact_mod_cast this)
    have aux_sym_10046 : (aux_sym_10678 : ℝ) ≤ ((aux_sym_10678 + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 aux_sym_9071
    exact ⟨m1, of_matrix_lem_315 (s2 _ γ _ _ (aux_lem_804 g1 (aux_sym_3485.trans aux_sym_10046)) (aux_lem_804 g2 (aux_sym_3485.trans aux_sym_10046)) h_step_4620
      (of_matrix_lem_315 (s1 _ _ _ _ _ _ _ _ hG') (aux_sym_9722 aux_sym_10678).2)) (aux_sym_9722 _).2, N, γ,
      (h_step_27639.trans aux_sym_1492).trans (pow_le_pow_right₀ aux_sym_1266 (by omega)), h_step_52644, hγ, aux_lem_804 g1 aux_sym_3485, aux_lem_804 g2 aux_sym_3485, _, _, _, _, _, _, hG'⟩
  obtain ⟨𝒰, u1, aux_sym_8753⟩ := (hC (((aux_sym_10678 + 2) ^ (e + 1) + 2) ^ (e + 1))).1
  obtain ⟨W, -, hW⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := Finset.range J)
    (f := fun j : ℕ => (aux_sym_10014 ⊥ (aux_sym_47 δ.1 (aux_decl_967 lam (a.β (j / Q))))).toSubmodule) (t := 𝒰) (b := Real.exp Z)
    (fun j hj => aux_sym_8753 _ (key j (Finset.mem_range.1 hj)).2.1) ⟨⊥, aux_sym_8753 _ bot_le⟩ (by
      rw [Finset.card_range, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 u1).trans (st _ _ aux_sym_2158 aux_sym_1186)) (Real.exp_pos _).le).trans aux_sym_9620)
  obtain ⟨aux_sym_3336, hj0⟩ := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos Z).trans_le hW))
  refine ⟨aux_sym_10014 ⊥ (aux_sym_47 δ.1 (aux_decl_967 lam (a.β (aux_sym_3336 / Q)))), Finset.map ⟨fun j : ℕ => (j : ℂ) / Q, fun i j h => by
    exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 q0.ne')).1 h⟩ _, by rw [Finset.card_map]; exact hW, fun t h => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
  obtain ⟨f1, f2⟩ := Finset.mem_filter.1 hj
  obtain ⟨aux_sym_2616, aux_sym_9157⟩ := Finset.mem_filter.1 hj0
  obtain ⟨aux_sym_5336, -, N, γ, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_7150, q, v₀, s₀, 𝔥, U, L, aux_sym_9378⟩ := key j (Finset.mem_range.1 f1)
  have aux_sym_4544 : (aux_sym_10678 : ℝ) ≤ (((aux_sym_10678 + 2) ^ (e + 1) + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 (aux_sym_9071.trans aux_sym_9878)
  exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact (hnm j).trans_le (ht j (Finset.mem_range.1 f1)), aux_sym_5336,
    LieSubalgebra.toSubmodule_injective (f2.trans aux_sym_9157.symm), N, _, γ, aux_sym_5555, aux_sym_1186.trans aux_sym_9368, aux_sym_3657,
    (key aux_sym_3336 (Finset.mem_range.1 aux_sym_2616)).2.1, aux_sym_9236, aux_lem_804 aux_sym_4183 aux_sym_4544, aux_lem_804 aux_sym_7150 aux_sym_4544, _, _, _, _, _, _, aux_sym_9378.mono (aux_sym_9071.trans aux_sym_9878)⟩

end aux_sym_2832.aux_sym_7288.aux_sym_7279
