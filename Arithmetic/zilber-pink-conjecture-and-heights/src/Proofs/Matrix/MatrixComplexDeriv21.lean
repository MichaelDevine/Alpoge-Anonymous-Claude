import Proofs.Matrix.MatrixComplexEventually6
import Proofs.Convex.ConvexComplexDerivLe2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_3388.AuxNs2084
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix Metric
open aux_sym_298 (AuxStruct68)
variable {D : AuxStruct54} {c : AuxStruct68 D} {f : aux_sym_3583 D.n ℝ → ℂ}
theorem aux_sym_5811 (h : D.aux_sym_8435 f) : DifferentiableOn ℂ (fun v => f (c.pt v)) c.Ω := by
  obtain ⟨φ, p, q⟩ := h
  have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v m => by rw [← (c.bij.2 _ (c.bij.1 v m).1).2.2, (c.bij.1 v m).2]
  exact (p.comp c.B.mulVecLin.toContinuousLinearMap.differentiableOn fun v m => ⟨_, (c.bij.1 v m).1, e v m⟩).congr
    fun v m => (q _ (c.bij.1 v m).1).trans (congrArg φ (e v m))
theorem aux_lem_30008 {R b₁ b₂ b₃ b₄ T b : ℕ} (aux_sym_7579 : 0 < R) (l₁ : 2 * R ≤ b₁) (l₂ : (b₁ * (1 + b₁)) ^ b₁ ≤ b₂) (l₂' : 8 * b₁ ≤ b₂)
    (l₃ : (b₁ * (2 * b₂)) ^ b₁ ≤ b₃) (l₄ : ((b₁ * (1 + b₃)) ^ b₁) ^ (R + 1) ≤ b₄) (p₄ : 0 < b₄) (e : T = (2 * b₄) ^ 2 ^ b₂ ^ 3)
    (l₅ : (b₁ * (4 * b₂ ^ 3 * T)) ^ b₁ ≤ b) (l₆ : 2 * T + b₁ * (R + 2) ≤ b) (aux_sym_8744 : normDef_14 D b₁) (ch : AuxStruct76 D b₁ c) (hn : normDef_16 D R b₁) :
    normDef_17 D R b := fun k hk f s hf x hx h => by
  obtain ⟨C, m, hC⟩ := hf.1.2
  have x1 := aux_lem_19794 (by omega : R ≤ b₁) hx
  obtain ⟨σ, hσ⟩ := Real.exists_isLUB (s := (fun y => ‖f y‖) '' aux_sym_9652 D b₁) ⟨_, x, x1, rfl⟩ ⟨|C| * (1 + b₁) ^ m, by
    rintro _ ⟨y, a, rfl⟩
    exact (hC y a.1).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by linarith [a.2]) m) (by positivity) (abs_nonneg C))⟩
  have g := aux_sym_8744 k f σ hf fun y m => hσ.1 ⟨y, m, rfl⟩
  have h_step_6593 := (norm_nonneg _).trans (hσ.1 ⟨x, x1, rfl⟩)
  obtain ⟨a, a1, a0, hn⟩ := hn
  have aux_sym_8380 : 0 < T := by rw [e]; positivity
  have p₂ : 0 < b₂ := by omega
  have aux_sym_6612 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 aux_sym_7579
  have r1 : (2 * R : ℝ) ≤ b₁ := by exact_mod_cast l₁
  have r2 : (8 * b₁ : ℝ) ≤ b₂ := by exact_mod_cast l₂'
  have aux_sym_8663 : (1 : ℝ) ≤ b₄ := Nat.one_le_cast.2 p₄
  have h_step_16535 : (1 : ℝ) ≤ T := Nat.one_le_cast.2 aux_sym_8380
  have h_step_39726 : (16 : ℝ) ≤ b₂ := by linarith
  have h_step_31829 : (0 : ℝ) < b₂ := by linarith
  have pb : ∀ y ∈ aux_sym_9652 D b₁, aux_sym_68 b₁ y ≤ b₂ := fun y m => aux_lem_31275 m.2 l₂
  have aux_sym_3044 : ∀ y ∈ aux_sym_9652 D b₁, ∀ v ∈ closedBall (c.cd y) (b₂ : ℝ)⁻¹, v ∈ c.Ω ∧ ‖c.pt v - y‖ ≤ b₂ * ‖v - c.cd y‖ := fun y m v n =>
    ((ch.2.2 y m.1).2.1 v (closedBall_subset_closedBall (inv_anti₀ aux_lt_lem_489 (pb y m)) n)).imp_right
      (·.trans (mul_le_mul_of_nonneg_right (pb y m) (norm_nonneg _)))
  have aux_sym_10648 : ∀ v ∈ closedBall (c.cd x) (b₂ ^ 2 : ℝ)⁻¹, ∃ v' ∈ closedBall v ((b₂ ^ 2 : ℝ)⁻¹ * (T : ℝ)⁻¹ / 4), ‖f (c.pt v')‖ ≤ s := fun v n => by
    obtain ⟨o, u⟩ := aux_sym_3044 x x1 v (closedBall_subset_closedBall (inv_anti₀ h_step_31829 (by nlinarith)) n)
    have u' : ‖c.pt v - x‖ ≤ 1 / b₂ := u.trans ((mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 n) h_step_31829.le).trans_eq (by field_simp))
    obtain ⟨aux_sym_9003, aux_sym_6212⟩ := c.bij.1 v o
    obtain ⟨α, q, w⟩ := hn x hx (4 * b₂ ^ 3 * T) (by positivity) _ aux_sym_9003
      (u'.trans (one_div_le_one_div_of_le (Nat.cast_pos.2 a0) (Nat.cast_le.2 (by omega))))
    have z : H.aux_sym_192 D α x ∈ D.X := q.1.2.2.2 x hx.1
    rw [norm_sub_rev] at w
    push_cast at w
    have i : 1 / (b₂ : ℝ) ≤ 1 / (2 * R) := one_div_le_one_div_of_le (by linarith) (by linarith)
    have i' : 1 / (2 * R : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    refine ⟨c.cd (H.aux_sym_192 D α x), mem_closedBall_iff_norm.2 ?_, ?_⟩
    · have := (ch.2.2 _ aux_sym_9003).2.2 _ z
      rw [aux_sym_6212] at this
      exact this.trans ((mul_le_mul (pb _ ⟨aux_sym_9003, by linarith [norm_sub_norm_le (c.pt v) x, hx.2]⟩) w (norm_nonneg _) h_step_31829.le).trans_eq (by field_simp))
    rw [(c.bij.2 _ z).2.1]
    refine h α (aux_lem_12357 q l₅) ((norm_sub_le_norm_sub_add_norm_sub _ (c.pt v) _).trans ((add_le_add ((w.trans
      (one_div_le_one_div_of_le h_step_31829 ?_)).trans i) (u'.trans i)).trans_eq (by field_simp; ring)))
    have : (b₂ : ℝ) ≤ b₂ ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
    nlinarith
  have s0 : 0 ≤ s := (aux_sym_10648 _ (mem_closedBall_self (by positivity))).elim fun _ h => (norm_nonneg _).trans h.2
  have key : σ ≤ 2 * T * s := not_lt.1 fun n => by
    have aux_sym_3452 : ∀ y ∈ aux_sym_9652 D b₁, ball (c.cd y) (2 * (2 * b₂ : ℝ)⁻¹) ⊆ c.Ω := fun y m v n =>
      (aux_sym_3044 y m v (closedBall_subset_closedBall (le_of_eq (by field_simp)) (ball_subset_closedBall n))).1
    have eT : (2 * b₄ : ℝ)⁻¹ ^ 2 ^ b₂ ^ 3 = (T : ℝ)⁻¹ := by rw [inv_pow, e]; push_cast; rfl
    have : σ ≤ σ * b₄ * (2 * b₄ : ℝ)⁻¹ := hσ.2 (by
      rintro _ ⟨y, m, rfl⟩
      rw [← (c.bij.2 y m.1).2.1]
      refine aux_sym_216 (G := fun v => f (c.pt v)) (w := c.cd y) (n := b₂ ^ 3) (r := (b₂ ^ 2 : ℝ)⁻¹) c.op.2.1 (aux_sym_5811 hf.1.1) (fun v o => (g _ (c.bij.1 v (o (mem_ball_self (by positivity)))).1).trans
        (mul_le_mul_of_nonneg_left ?_ h_step_6593)) (aux_sym_3452 x x1) (aux_sym_3452 y m) (by positivity) ((norm_sub_le_of_le (ch.2.2 y m.1).1 (ch.2.2 x hx.1).1).trans ?_)
        (by positivity) ?_ (by positivity) (inv_le_one_of_one_le₀ (by linarith)) fun v o => ?_
      · refine (pow_le_pow_right₀ aux_le_lem_1824 (Nat.succ_le_succ hk)).trans ((pow_le_pow_left₀ aux_lt_lem_489.le (aux_lem_31275 (a := b₃)
          ((ch.2.1 v _ (by linarith) o).trans ?_) le_rfl) _).trans ?_)
        exacts [by exact_mod_cast l₃, by exact_mod_cast l₄]
      · rw [show ((b₂ ^ 3 : ℕ) : ℝ) * (b₂ ^ 2 : ℝ)⁻¹ = b₂ by push_cast; field_simp]
        linarith
      · rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      rw [eT]
      refine (aux_sym_10648 v o).imp fun v' w => ⟨w.1, w.2.trans ?_⟩
      rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
      nlinarith)
    rw [show σ * b₄ * (2 * b₄ : ℝ)⁻¹ = σ / 2 by field_simp] at this
    nlinarith
  intro y m
  refine (g y m).trans ((mul_le_mul_of_nonneg_right key (pow_pos aux_lt_lem_489 _).le).trans ?_)
  rw [mul_comm _ s, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul ?_ (aux_le_lem_637 (Nat.mul_le_mul_left _ (by omega))) (pow_pos aux_lt_lem_489 _).le aux_lt_lem_489.le) (aux_lem_1213 l₆)) s0
  exact_mod_cast aux_le_lem_5865 (y := y) (b := 2 * T) (by omega)
open AuxNs4961 in
theorem aux_sym_4091 {F : ℕ → ℕ} (g : AuxStruct114 F) (aux_sym_8744 : auxDef_2474 F) (ch : auxDef_11976 F) (hn : aux_sym_10033 F) : auxDef_2806 (aux_sym_8270 F) := fun D R b s l => by
  obtain ⟨c, hc⟩ := (ch D R _ s le_rfl).1
  have aux_sym_7579 : 65536 ≤ R := s.1
  have l₁ : 2 * R ≤ F R := (up (aux_sym_255 s.1 (j := 0) (aux_sym_2745 s.1 (by omega)) le_rfl)).trans (g.le R)
  have B : aux_sym_6058 (F R) := aux_sym_7579.trans (by omega)
  have n : ∀ {j}, F R ≤ A j (F R) := aux_sym_151 le_rfl
  have k : ∀ {j a}, a ≤ 8 → a ≤ A j (F R) := fun h => aux_sym_2745 B (by omega)
  have u : A 3 (F R) ^ 3 ≤ A 4 (F R) := aux_sym_9569 B le_rfl (k (by omega))
  have t : (2 * A 10 (F R)) ^ 2 ^ A 3 (F R) ^ 3 ≤ A 12 (F R) := aux_sym_9569 B (aux_sym_255 B (k (by omega)) le_rfl) (up (aux_sym_9569 B (k (by omega)) u))
  exact aux_lem_30008 (b₃ := A 6 (F R)) (by omega) l₁ (aux_sym_9569 B (aux_sym_255 B n (ad B (k (by omega)) n)) n) (aux_sym_255 B (k le_rfl) n) (aux_sym_9569 B (aux_sym_255 B n (aux_sym_255 B (k (by omega)) le_rfl)) n)
    (aux_sym_9569 B (aux_sym_9569 B (aux_sym_255 B n (ad B (k (by omega)) le_rfl)) n) (aux_sym_151 (by omega))) (k (a := 1) (by omega)) rfl
    ((aux_sym_9569 B (aux_sym_255 B n (aux_sym_255 B (aux_sym_255 B (k (by omega)) (up u)) t)) n).trans ((aux_le_lem_6760 g (by omega)).trans l))
    ((ad B (aux_sym_255 B (k (by omega)) t) (aux_sym_255 B n (aux_sym_151 (by omega)))).trans ((aux_le_lem_6760 g (by omega)).trans l)) (aux_sym_8744 D R _ s le_rfl) hc (hn D R _ s le_rfl)
end aux_sym_4729.aux_sym_3388.AuxNs2084
