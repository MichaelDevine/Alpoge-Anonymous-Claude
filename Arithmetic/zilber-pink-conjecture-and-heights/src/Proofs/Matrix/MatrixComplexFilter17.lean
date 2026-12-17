import Proofs.Matrix.MatrixDetSubmoduleEq30
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10665.G
open Matrix Complex Filter Topology Metric
open aux_sym_6671.L
theorem aux_sym_4235 (hc : Lie.aux_sym_8163) (coe : Lie.AuxNs2224) (aut : N.auxDef_11238) (cone : auxDef_10560) : complexDef_537 := by
  intro D b x h hP
  obtain ⟨g, N, d, W, g₁, hd, h_step_34015, h1, h2, h3⟩ := aux_sym_110 hc coe aut cone D b x h hP
  obtain ⟨C, c, hg, hb⟩ := (cone D).2.2.2.2
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hC : 0 ≤ C := (norm_nonneg _).trans (hg _ ho).2.2.2.2
  obtain ⟨w, hw1, hw⟩ := le_of_matrix_lem_154 (W.map (Int.castRingHom ℝ))
  obtain ⟨a, aux_sym_4153, ha⟩ := le_of_matrix_lem_154 g₁
  let β : ℝ → ℝ → ℝ := fun u S => Fintype.card (Fin N → Fin D.n) * w *
    (Fintype.card (Fin D.n) * (Fintype.card (Fin D.n) * a * (C * (1 + u))) * (C * S)) ^ Fintype.card (Fin N)
  let Λ : ℝ → ℝ := fun S => C * S ^ c * (Fintype.card (Fin N → Fin D.n) * β ‖D.y₀‖ S * β ‖D.y₀‖ S * d.factorial)
  let Z : ℝ → ℝ := fun S => (1 + S ^ 2 * (C * S ^ c)) * β (C * (S ^ 2 * Λ S)) S
  have k : ∀ {t : ℝ}, 0 ≤ t → aux_sym_207 (fun S : ℝ => S) fun _ => t := aux_sym_207.const
  have pβ : ∀ f : ℝ → ℝ, aux_sym_207 (fun S => S) f → aux_sym_207 (fun S => S) fun S => β (f S) S := fun f hf =>
    (k (by positivity)).mul ((((k (Nat.cast_nonneg _)).mul ((k (by positivity)).mul ((k hC).mul hf.aux_lem_337))).mul
      ((k hC).mul aux_sym_207.aux_decl_6)).pow _)
  have aux_sym_1208 : aux_sym_207 (fun S : ℝ => S) fun S => C * S ^ c := (k hC).mul (aux_sym_207.aux_decl_6.pow c)
  have h_step_27668 : aux_sym_207 (fun S => S) Λ := aux_sym_1208.mul ((((k (Nat.cast_nonneg _)).mul (pβ _ (k (norm_nonneg _)))).mul
    (pβ _ (k (norm_nonneg _)))).mul (k (Nat.cast_nonneg _)))
  have h_step_48014 : aux_sym_207 (fun S => S) Z := ((aux_sym_207.aux_decl_6.pow 2).mul aux_sym_1208).aux_lem_337.mul (pβ _ ((k hC).mul ((aux_sym_207.aux_decl_6.pow 2).mul h_step_27668)))
  obtain ⟨C₂, c₂, hC₂, aux_sym_5944⟩ := ((k zero_le_three).mul h_step_48014.aux_lem_337).pow (Fintype.card (Fin N → Fin D.n) * Fintype.card (Fin d))
  obtain ⟨_, _, -, h_step_1054⟩ := h_step_48014
  obtain ⟨C₁, c₁, hC₁, hΛ⟩ := h_step_27668
  have main : ∀ y ∈ D.X, ∀ γ, auxDef_4889 D.L D.y₀ γ → ∀ S, 1 + ‖y‖ ≤ S → 1 ≤ ‖D.aux_sym_9256 (g * aux_sym_364 D γ) y‖ ^ 2 * Λ S ∧
      (‖D.aux_sym_9256 (g * aux_sym_364 D γ) y‖ ≤ S → aux_sym_8252 ((W * aux_sym_7793 (Fin N) γ.1).map (Int.castRingHom ℝ)) (Z S)) := fun y hy γ hγ S hS => by
    obtain ⟨σ, p, k, q, R, hσ, aux_sym_5381, rk, aux_sym_816, hk, hq, hR, e1, e2, aux_sym_7858⟩ := h3 y hy γ hγ
    have hS1 : 1 ≤ S := le_trans (le_add_of_nonneg_right (norm_nonneg _)) hS
    have aux_sym_4440 : ∀ m u, aux_sym_4497 D m → ‖m *ᵥ D.y₀‖ ≤ u → aux_sym_8252 (W.map (Int.castRingHom ℝ) * aux_sym_7793 (Fin N) (g₁ * m * q⁻¹)) (β u S) :=
      fun m u aux_sym_5985 hu => hw.mul ((ha.mul (B := m) fun i j => (hb m aux_sym_5985 i j).1.trans (by gcongr)).mul (B := q⁻¹)
        fun i j => (hb q aux_sym_816 i j).2.trans (by rw [hq]; gcongr)).aux_sym_7793
    have l1 := card_le_of_matrix_det_lem_4 hd _ (fun u v e => h_step_34015 (by
      have := congrArg (· ᵥ* aux_sym_7793 (Fin N) (aux_sym_7426 ℂ γ⁻¹)) e
      simp only [Matrix.map_mul, aux_lem_14912, vecMul_vecMul, Matrix.mul_assoc, ← eq_of_matrix_lem_526] at this
      rwa [show γ.1.map (Int.castRingHom ℂ) * aux_sym_7426 ℂ γ⁻¹ = 1 from (aux_eq_lem_10532 γ).1, aux_eq_lem_9635, Matrix.mul_one] at this)) hR
      (aux_sym_4440 k _ rk (by rw [hk])) e2
    obtain ⟨aux_sym_2778, -, -, aux_sym_9215, -⟩ := hg y hy
    obtain ⟨p1, p2, aux_sym_838, -⟩ := hg _ (aux_sym_5381.2 _ ho)
    have hG : 1 ≤ C * S ^ c * aux_decl_156 D y := aux_sym_9215.trans (by gcongr)
    have h_step_41509 : 0 ≤ C * S ^ c := mul_nonneg hC (pow_nonneg (zero_le_one.trans hS1) _)
    have h_step_24673 := (hΛ S hS1).1
    have hj := norm_nonneg (D.aux_sym_9256 (g * aux_sym_364 D γ) y)
    generalize ‖D.aux_sym_9256 (g * aux_sym_364 D γ) y‖ = j at *
    have aux_sym_1247 : 1 ≤ j ^ 2 * aux_decl_156 D (p *ᵥ D.y₀) * Λ S := by
      rw [aux_sym_7858]
      exact (one_le_mul_of_one_le_of_one_le l1 hG).trans_eq (by simp only [Λ]; ring)
    refine ⟨aux_sym_1247.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) p2) h_step_24673), fun h_step_47315 i l => ?_⟩
    have aux_sym_2187 : σ ^ 2 ≤ S ^ 2 * (C * S ^ c) :=
      calc σ ^ 2 ≤ σ ^ 2 * (C * S ^ c * aux_decl_156 D y) := le_mul_of_one_le_right (sq_nonneg _) hG
        _ = j ^ 2 * aux_decl_156 D (p *ᵥ D.y₀) * (C * S ^ c) := by rw [aux_sym_7858]; ring
        _ ≤ S ^ 2 * 1 * (C * S ^ c) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hj h_step_47315 2) p2 p1.le (sq_nonneg _)) h_step_41509
        _ = _ := by rw [mul_one]
    have aux_sym_3490 : ‖p *ᵥ D.y₀‖ ≤ C * (S ^ 2 * Λ S) :=
      calc _ ≤ ‖p *ᵥ D.y₀‖ * (j ^ 2 * aux_decl_156 D (p *ᵥ D.y₀) * Λ S) := le_mul_of_one_le_right (norm_nonneg _) aux_sym_1247
        _ = ‖p *ᵥ D.y₀‖ * aux_decl_156 D (p *ᵥ D.y₀) * (j ^ 2 * Λ S) := by ring
        _ ≤ _ := mul_le_mul aux_sym_838 (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hj h_step_47315 2) h_step_24673) (mul_nonneg (sq_nonneg _) h_step_24673) hC
    rw [e1, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hσ]
    exact mul_le_mul (by nlinarith only [sq_nonneg (σ - 1), hσ, aux_sym_2187]) (aux_sym_4440 p _ aux_sym_5381 aux_sym_3490 i l) (abs_nonneg _)
      (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) h_step_41509))
  have fin : ∀ S, 1 ≤ S → C₁ * S ^ c₁ ≤ C₁ * C₂ * S ^ (c₁ + c₂) ∧ C₂ * S ^ c₂ ≤ C₁ * C₂ * S ^ (c₁ + c₂) ∧
      1 ≤ C₁ * S ^ c₁ := fun S hS => by
    have a1 := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ (n := c₁) hS)
    have a2 := one_le_mul_of_one_le_of_one_le hC₂ (one_le_pow₀ (n := c₂) hS)
    rw [pow_add, mul_mul_mul_comm]
    exact ⟨le_mul_of_one_le_right (by linarith) a2, le_mul_of_one_le_left (by linarith) a1, a1⟩
  refine ⟨g, C₁ * C₂, c₁ + c₂, h1, fun y hy => ⟨fun γ hγ => ?_, fun T hT s hs => ?_⟩⟩
  · have hS : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
    obtain ⟨f1, -, aux_sym_2616⟩ := fin _ hS
    have l1 := (main y hy γ hγ _ le_rfl).1.trans (mul_le_mul_of_nonneg_left (hΛ _ hS).2 (sq_nonneg _))
    refine le_trans ((one_le_sq_iff₀ (by positivity)).1 (l1.trans ?_)) (mul_le_mul_of_nonneg_right f1 (norm_nonneg _))
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ aux_sym_2616 two_ne_zero) (sq_nonneg _)
  · choose! γ hγ using hs
    have hS0 : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hS : 1 ≤ (1 + ‖y‖) * T := one_le_mul_of_one_le_of_one_le hS0 hT
    refine ((aux_lem_451 s (fun φ => W * aux_sym_7793 (Fin N) (γ φ).1) (fun φ hφ φ' hφ' e => ?_) (le_add_of_nonneg_right (h_step_1054 _ hS).1)
      fun φ hφ i l => ?_).trans (aux_sym_5944 _ hS).2).trans (fin _ hS).2.1
    · exact (hγ φ hφ).2.1.trans ((congrArg (fun (F : aux_sym_3583 D.n ℝ → ℂ) (x : D.X) => F x.1) (h2 (γ φ) (γ φ') e)).trans
        (hγ φ' hφ').2.1.symm)
    · exact ((main y hy _ (hγ φ hφ).1 _ (le_mul_of_one_le_right (by linarith) hT)).2
        ((hγ φ hφ).2.2.trans (le_mul_of_one_le_left (by linarith) hS0)) i l).trans (le_add_of_nonneg_left zero_le_one)

end aux_sym_6671.aux_sym_10665.G
