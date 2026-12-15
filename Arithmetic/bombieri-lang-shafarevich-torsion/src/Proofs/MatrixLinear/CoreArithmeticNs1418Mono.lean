import Proofs.PolynomialRings.CoreArithmeticNs1418ArtinGaloisNs394

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418
open MatrixLinearNs2372 MvPolynomial
variable {g M : ℕ}

theorem MatrixLinearNs514.mono {b b' : ℕ} (h : MatrixLinearNs514 g M b) (hb : b ≤ b') : MatrixLinearNs514 g M b' := fun τ k 𝔫 X h1 h2 h3 h4 h5 =>
  let ⟨τ₁, k₁, a, b, c, d⟩ := h τ k 𝔫 X h1 h2 h3 h4 h5
  ⟨τ₁, k₁, a, b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb)), c, fun N₁ e =>
    let ⟨N, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := d N₁ e; ⟨N, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500.trans (Nat.pow_le_pow_right (by omega) hb)⟩⟩
theorem MatrixLinearNs1524.mono {c C C' : ℝ} (h : MatrixLinearNs1524 g c C) (hC : C ≤ C') : MatrixLinearNs1524 g c C' := fun 𝔩 τ N h1 h2 h3 =>
  let ⟨v, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := h 𝔩 τ N h1 h2 h3; ⟨v, fun a b => (linear_recurrence_eq_lem_486 a b).trans (by gcongr), linear_recurrence_eq_lem_500⟩

theorem ConvexMeasureNs48.mono {C C' : ℕ → ℕ → ℕ} {κ κ' : ℕ} (h : ConvexMeasureNs48 g M C κ) (hC : ∀ δ e, C δ e ≤ C' δ e) (h1 : ∀ δ, 1 ≤ C' δ 1)
    (hκ : κ ≤ κ') : ConvexMeasureNs48 g M C' κ' := fun Γ hΓ V hV => ⟨(h Γ hΓ V hV).1, fun δ D e K he hK hc => by
  obtain ⟨a, b, c⟩ := (h Γ hΓ V hV).2 δ D e K he hK hc
  have hD : 1 ≤ D := by
    obtain ⟨r, t, K₀, -, _, k, -⟩ := hK
    exact le_trans Module.finrank_pos k
  have linear_recurrence_eq_lem_486 : (C δ e : ℝ) * (D : ℝ) ^ (1 / (e : ℝ)) ≤ C' δ e * (D : ℝ) ^ (1 / (e : ℝ)) := by gcongr; exact hC δ e
  have linear_recurrence_eq_lem_500 : ((C δ 1 * D : ℝ)) ^ κ ≤ (C' δ 1 * D : ℝ) ^ κ' :=
    (by gcongr; exact hC δ 1 : _ ≤ (C' δ 1 * D : ℝ) ^ κ).trans
      (pow_le_pow_right₀ (by exact_mod_cast Nat.mul_pos (h1 δ) hD) hκ)
  refine ⟨a, b.trans linear_recurrence_eq_lem_486, fun W hW => ?_⟩
  obtain ⟨d, S, s1, γ, 𝔥, s2, witt_subspace_eq_lem_2272⟩ := c W hW
  refine ⟨fun x => ?_, S, s1, γ, 𝔥, s2, fun A hA => Submodule.span_mono ?_ (witt_subspace_eq_lem_2272 A hA)⟩
  · obtain ⟨e', P, p1, p2⟩ := d x
    exact ⟨e', P, p1.trans linear_recurrence_eq_lem_486, p2⟩
  · rintro B ⟨mvpoly_poly_eq_lem_1986, Z, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩
    exact ⟨mvpoly_poly_eq_lem_1986, Z, polynomial_rings_eq_lem_4406, fun i j => (polynomial_rings_eq_lem_3516 i j).trans linear_recurrence_eq_lem_500⟩⟩

theorem abs_le_lem_336 (k x : ℕ) : absDef_436 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, artin_galois_eq_lem_8892, pow_add]
    have h1 : 2 ^ absDef_436 k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ absDef_436 k x = z at h1 ⊢
    omega
theorem abs_le_lem_1778 {R x : ℕ} (h : R ≤ ack 5 x) (k : ℕ) : E k R ≤ ack 5 (x + 2 * k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show x + 2 * (k + 1) = x + 2 * k + 1 + 1 by ring, show 5 = 4 + 1 from rfl, ack_succ_succ, ack_succ_succ, core_arithmetic_eq_lem_20330]
    refine (abs_le_lem_336 _ _).trans (ack_le_ack le_rfl (le_trans ?_ (ack_le_ack (show 2 ≤ 4 by norm_num) ih)))
    rw [ack_two]; omega

theorem matrix_linear_le_lem_2158 (n : ℕ) {x b₁ b₂ δ e : ℕ} (artin_galois_eq_lem_2998 : ContainsSpecialLinear x) (x1 : b₁ ≤ x) (core_arithmetic_le_lem_5742 : b₂ ≤ x) (core_arithmetic_le_lem_5916 : δ ≤ x) (core_arithmetic_le_lem_306 : e ≤ x) :
    (absDef_436 3 b₁ * (absDef_436 (n + 27) (δ + 1 + 16 * b₁ * e + b₂) + 1)) ^ 8 ≤ absDef_436 (n + 40) x := by
  have core_arithmetic_le_lem_1694 : absDef_436 3 b₁ ≤ absDef_436 (n + 31) x := (abs_le_lem_1406 3 x1).trans (core_arithmetic_le_lem_1846 (by omega) x)
  have y2 : absDef_436 (n + 27) (δ + 1 + 16 * b₁ * e + b₂) ≤ absDef_436 (n + 31) x := by
    have : Le 4 x (δ + 1 + 16 * b₁ * e + b₂) :=
      Le.add (Le.add (Le.add (Le.coreArithmeticDef_56 core_arithmetic_le_lem_5916) Le.abelian_heights_le_lem_14) (Le.mul (Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 x1)) (Le.coreArithmeticDef_56 core_arithmetic_le_lem_306))) (Le.coreArithmeticDef_56 core_arithmetic_le_lem_5742)
    rw [show n + 31 = n + 27 + 4 from rfl, ← abs_le_lem_1250 (n + 27) 4]
    exact abs_le_lem_1406 _ (this artin_galois_eq_lem_2998)
  have h_eq_hyp_7280 := artin_galois_eq_lem_2998.absDef_436 (n + 31)
  rw [show n + 40 = 9 + (n + 31) by ring, ← abs_le_lem_1250 9]
  generalize absDef_436 (n + 31) x = y at *
  generalize absDef_436 3 b₁ = z at *
  generalize absDef_436 (n + 27) _ = w at *
  have : Le 9 y ((z * (w + 1)) ^ 8) := Le.pow (Le.mul (Le.coreArithmeticDef_56 core_arithmetic_le_lem_1694) (Le.add (Le.coreArithmeticDef_56 y2) Le.abelian_heights_le_lem_14)) Le.abelian_heights_le_lem_14
  exact this h_eq_hyp_7280

theorem top (hq : ∀ g M, 0 < M → ∀ T, T ∈ IsCoreArithmeticIffPred24 g M ↔ ComplexAnalyticNs108.IsCardExistsPred94 T) : IsMatrixLinearEqPred862 := by
  intro good frame abs_exists_lem_68 core_arithmetic_eq_lem_1910 prod_eq_of_matrix_sum_lem card_le_of_mvpoly_poly_lem_20 norm_le_lem_740 eqn ht artinGaloisDef_132 g M hM hd
  have tac_step_4 := good g M hM hd
  generalize hb : E 20 M = b at tac_step_4
  have abs_lt_lem_418 := tac_step_4.matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨e1, e2⟩ := norm_le_lem_740 g M b tac_step_4
  have lv : ComplexAnalyticNs108.ConvexMeasureSitesNs g M := ⟨dvd_trans ⟨4, rfl⟩ tac_step_4.dvd, ⟨_, tac_step_4.polynomial_rings_prop_lem_952, hq g M hM⟩, tac_step_4.galois_mem_lem_4, _, e1⟩
  have h := ht g M _ lv ⟨tac_step_4.mono (core_arithmetic_le_lem_4468 30 b), e1, (eqn g M b tac_step_4 lv).mono (up le_rfl)⟩
  rw [abs_le_lem_1444] at h
  have c := artinGaloisDef_132 g M _ (abs_lt_lem_418.E _) (core_arithmetic_le_lem_5026 _ tac_step_4.core_arithmetic_le_lem_1050) hM (core_arithmetic_le_lem_5026 _ tac_step_4.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [abs_le_lem_1444] at c
  have lo := tac_step_4.low.trans tac_step_4.le.1
  have t := prod_eq_of_matrix_sum_lem g M _ (core_arithmetic_le_lem_5026 _ lo) (core_arithmetic_eq_lem_1910 g M b tac_step_4)
  rw [abs_le_lem_1444] at t
  have IsMvpolyPolyCoeffEventuallyPred : (0 : ℝ) < N.zmodZmodDef g := by exact_mod_cast N.abelian_heights_lt_lem_88 g
  have f := frame g M _ N.IsMatrixAbsExistsPred18 _ _ _ tac_step_4.polynomial_rings_prop_lem_952 tac_step_4.galois_mem_lem_4 tac_step_4.as (le_trans (by norm_num) (abs_lt_lem_418.E _)) (core_arithmetic_le_lem_5026 _ tac_step_4.le.1) (core_arithmetic_le_lem_5026 _ tac_step_4.le.2)
    (one_div_pos.2 IsMvpolyPolyCoeffEventuallyPred) tac_step_4.red.1 tac_step_4.red.2.1 ((abs_exists_lem_68 g _ b abs_lt_lem_418 tac_step_4.core_arithmetic_le_lem_1050 (one_div_pos.2 IsMvpolyPolyCoeffEventuallyPred)
      (by rw [one_div, inv_inv]; exact_mod_cast tac_step_4.red.2.2)).mono (core_arithmetic_le_lem_6560 le_rfl)) c (card_le_of_mvpoly_poly_lem_20 g M _ hM (core_arithmetic_le_lem_5026 _ lo) t)
  have k : E 74 b ≤ ackermannBound M := by
    rw [← hb, abs_le_lem_1444]
    exact (abs_le_lem_1778 (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  refine f.mono (fun δ e => ?_) (fun δ => Nat.two_pow_pos _)
    (le_trans (matrix_linear_eq_lem_192 abs_lt_lem_418 (Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 le_rfl))) k)
  unfold towerBound
  generalize ackermannBound M = κ at k
  have x1 : E (3 + (40 + 30)) b ≤ δ + e + κ := (up le_rfl).trans (k.trans (Nat.le_add_left _ _))
  have core_arithmetic_le_lem_5742 : E (1 + 2) b ≤ δ + e + κ := (up le_rfl).trans x1
  have core_arithmetic_le_lem_5916 : δ ≤ δ + e + κ := by omega
  have core_arithmetic_le_lem_306 : e ≤ δ + e + κ := by omega
  have artin_galois_eq_lem_2998 : ContainsSpecialLinear (δ + e + κ) := (abs_lt_lem_418.E _).mono x1
  exact matrix_linear_le_lem_2158 _ artin_galois_eq_lem_2998 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306

end CoreArithmeticNs1418
