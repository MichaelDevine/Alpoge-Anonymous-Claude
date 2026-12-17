import Proofs.Matrix.MatrixComplexEventually6
import Proofs.Matrix.MatrixDetLinearMapLe4
import Proofs.Matrix.MatrixDetLinearMap18

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace aux_sym_4729.aux_sym_3388.AuxNs2087
open aux_sym_6671 aux_sym_6671.Z Matrix Filter Topology Metric
open aux_sym_10665 (aux_sym_4497)
open aux_sym_9078.F (aux_sym_138)

theorem aux_sym_373 {a u : ℕ} {E μ b : ℝ} (a1 : 1 ≤ a) (aux_sym_5432 : 0 ≤ E) (aux_sym_3731 : 0 ≤ μ) (h : E ≤ a * Real.exp (-(μ / a))) (l : (u * (a * a) : ℕ) ≤ b) :
    E / b * (u * (1 + μ)) ≤ 1 := by
  have a2 : (1 : ℝ) ≤ a := Nat.one_le_cast.2 a1
  have k : 1 + μ ≤ a * Real.exp (μ / a) := le_trans (by rw [mul_add, mul_div_cancel₀ _ (by positivity)]; linarith)
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  have := mul_le_mul h k (by positivity) (by positivity)
  rw [mul_mul_mul_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  rw [div_mul_eq_mul_div, mul_left_comm]
  push_cast at l
  exact div_le_one_of_le₀ ((mul_le_mul_of_nonneg_left this u.cast_nonneg).trans l) (le_trans (by positivity) l)
theorem aux_lem_4990 (aux_sym_5355 : aux_sym_298.auxDef_229) {D : AuxStruct54} {C : D.AuxNs171} {R a u b : ℕ} (n : D.n ≤ a) (aux_sym_9324 : R ≤ a) (a1 : 1 ≤ a) (aux_sym_1524 : a ≤ u)
    (u1 : a * (a * (1 + a) * (1 + a)) ≤ u) (aux_sym_8753 : (a * (1 + a)) ^ a ≤ u) (l : (a + ((u + 2 * a + 1) * (a + 1) + 4 * u)) * (a * a) ≤ b)
    (jac : detComplexDerivDef_4 R a C) (nu : normDef_40 a C) (up : normExpDef_6 a C) (ch : complexDef_282 D R a) (sz : normDef_7 D a) : detComplexDerivDef_7 R b C := fun c aux_sym_519 x m t r aux_sym_5026 aux_sym_5656 => by
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨-, -, -, -, aux_sym_5811⟩ := aux_sym_5355 D c
  obtain ⟨-, c1, -⟩ := (ch.2 c aux_sym_519).2.2 x m.1
  obtain ⟨x0, x1, -⟩ := c.bij.2 x m.1
  have xa : ‖x‖ ≤ a := m.2.trans (Nat.cast_le.2 aux_sym_9324)
  have y := aux_sym_5026.2 _ m.1
  obtain ⟨γ, g, -, -, -, e⟩ := up _ y
  have g' := aux_sym_298.aux_sym_9507.aux_lem_7335 g
  obtain ⟨s, aux_sym_4713, mv⟩ : ∃ s, aux_sym_4497 D s ∧ ∀ y, s *ᵥ y = aux_sym_47 γ (t *ᵥ y) := ⟨_, aux_sym_4567.aux_sym_6450 (aux_sym_4567.aux_lem_27576 g') aux_sym_5026, fun y => (mulVec_mulVec _ _ _).symm⟩
  have par : ∀ z ∈ D.X, ∀ i, aux_sym_138 (C.θ 3) i (t *ᵥ z) = aux_sym_138 (C.θ 3) i (s *ᵥ z) ∧ (C.θ 3 (s *ᵥ z) i ≠ 0 → C.θ 3 (t *ᵥ z) i ≠ 0) := fun z w i => by
    obtain ⟨q, q0, e⟩ := (B.sep _ (aux_sym_5026.2 _ w) _ (aux_sym_10665.P.aux_sym_9938 g' (aux_sym_5026.2 _ w))).2 ⟨γ, g, rfl⟩
    rw [mv]
    exact ⟨funext fun j => by simp only [aux_sym_138, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ q0],
      fun z o => z (by rw [e, Pi.smul_apply, o, smul_zero])⟩
  have aux_sym_5420 : ∀ t, aux_sym_4497 D t → ∀ i, ∀ v ∈ c.Ω, AnalyticAt ℂ (fun v => C.θ 3 (t *ᵥ c.pt v) i) v := fun t aux_sym_5026 i v aux_sym_6589 =>
    (((aux_sym_5811 _).1 (B.aux_sym_5811 i).1 _ (c.bij.2 _ (aux_sym_5026.2 _ (c.bij.1 v aux_sym_6589).1)).1).comp (f := fun v => c.cd (t *ᵥ c.pt v)) (aux_sym_4567.aux_sym_7148 D c t aux_sym_5026 v aux_sym_6589).1).congr
      ((c.op.1.eventually_mem aux_sym_6589).mono fun v aux_sym_6589 => congrArg (C.θ 3 · i) (c.bij.2 _ (aux_sym_5026.2 _ (c.bij.1 v aux_sym_6589).1)).2.1)
  rw [← mv] at e
  have y' := aux_sym_4713.2 _ m.1
  have ne := B.model.ne _ y'
  obtain ⟨i₀, -, aux_sym_4537⟩ := Finset.univ.exists_max_image (fun i => ‖C.θ 3 (s *ᵥ x) i‖) ((Function.ne_iff.1 ne).imp fun _ _ => Finset.mem_univ _)
  have h_step_22784 := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => aux_sym_4537 i (Finset.mem_univ _)
  have one : ∀ i, ‖aux_sym_138 (C.θ 3) i₀ (t *ᵥ x) i‖ ≤ 1 := fun i => by
    rw [(par x m.1 i₀).1]
    exact (norm_div _ _).trans_le (div_le_one_of_le₀ (aux_sym_4537 i (Finset.mem_univ _)) (norm_nonneg _))
  obtain ⟨I, hI⟩ := jac c aux_sym_519 x m t i₀ aux_sym_5026 one ((par x m.1 i₀).2 (norm_pos_iff.1 ((norm_pos_iff.2 ne).trans_le h_step_22784)))
  have aux_sym_5432 : 0 ≤ aux_sym_7311 C (t *ᵥ x) := aux_sym_9554.aux_le_lem_10455
  have w := aux_sym_373 a1 aux_sym_5432 (norm_nonneg _) e (Nat.cast_le.2 l)
  have l' := (Nat.le_mul_of_pos_right _ (Nat.mul_pos a1 a1)).trans l
  have aux_sym_6643 : 0 ≤ aux_sym_7311 C (t *ᵥ x) / b := by positivity
  have aux_sym_3055 := (le_mul_of_one_le_right aux_sym_6643 (norm_le_lem_324 (a1.trans (Nat.le_add_right _ _)))).trans w
  have p1 : 0 < aux_sym_68 a x := aux_lt_lem_489
  have p2 : 0 < aux_sym_68 ((u + 2 * a + 1) * (a + 1)) (s *ᵥ x) := aux_lt_lem_489
  have r1 : r ≤ ‖C.θ 3 (s *ᵥ x)‖ * (aux_sym_68 a x)⁻¹ / (4 * aux_sym_68 ((u + 2 * a + 1) * (a + 1)) (s *ᵥ x)) := by
    have k := pow_le_one₀ (n := a + ((u + 2 * a + 1) * (a + 1) + 4 * u)) (by positivity) w
    have aux_sym_5336 : 4 * aux_sym_68 a x ≤ aux_sym_68 (4 * u) (s *ᵥ x) := le_trans (by push_cast; linarith [aux_lem_31275 xa aux_sym_8753]) (aux_le_lem_5865 (by omega))
    have aux_sym_5555 := (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left aux_sym_5336 p2.le).trans (aux_lem_1213 le_rfl)) (aux_lt_lem_489 (b := a) (y := s *ᵥ x)).le).trans
      (aux_lem_1213 le_rfl)
    rw [mul_pow] at k
    have aux_sym_3657 := ((mul_le_mul (aux_sym_5656.trans_le (pow_le_pow_of_le_one aux_sym_6643 aux_sym_3055 l')) aux_sym_5555 (mul_pos aux_lt_lem_489 (by positivity)).le (by positivity)).trans k).trans
      (nu _ y').2
    rw [mul_left_comm] at aux_sym_3657
    rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    exact le_of_eq_of_le (by ring) (le_of_mul_le_mul_left aux_sym_3657 aux_lt_lem_489)
  have aux_sym_5336 := fun v (aux_sym_6589 : v ∈ ball (c.cd x) r) => aux_sym_9554.aux_sym_5950 (F := fun v => C.θ 3 (s *ᵥ c.pt v)) (i₀ := i₀) (δ := (aux_sym_68 a x)⁻¹)
    (P := aux_sym_68 ((u + 2 * a + 1) * (a + 1)) (s *ᵥ x)) (v₁ := c.cd x) (differentiableOn_pi.2 fun i v aux_sym_6589 =>
    (aux_sym_5420 s aux_sym_4713 i v (c1 v (ball_subset_closedBall aux_sym_6589)).1).differentiableAt.differentiableWithinAt) (fun v aux_sym_6589 => by
      obtain ⟨v1, v2⟩ := c1 v (ball_subset_closedBall aux_sym_6589)
      have v3 : ‖c.pt v‖ ≤ 1 + a := (norm_le_insert' _ x).trans ((add_comm _ _).trans_le (add_le_add (v2.trans
        ((mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 aux_sym_6589).le p1.le).trans_eq (mul_inv_cancel₀ p1.ne'))) xa))
      refine (nu _ (aux_sym_4713.2 _ (c.bij.1 v v1).1)).1.trans (le_of_norm_lem_14 (a := u) ((pi_norm_le_iff_of_nonneg aux_lt_lem_489.le).2 fun i =>
        (aux_sym_4567.aux_le_lem_10202 ((sz.1 x m.1).2.2 s aux_sym_4713.1) _ i).trans (le_trans ?_ ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 u1) (by positivity)).trans
          (norm_le_lem_228 (y := s *ᵥ x) (a1.trans aux_sym_1524))))) le_rfl)
      refine (mul_le_mul (Nat.cast_le.2 n) (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl xa)
        (by positivity)) a.cast_nonneg) v3 (norm_nonneg _) (by positivity)) (by positivity) a.cast_nonneg).trans_eq ?_
      push_cast; ring) (inv_pos.2 p1) (by rwa [x1]) (by rwa [x1]) ((mem_ball.1 aux_sym_6589).trans_le (by rw [x1]; exact r1))
  have aux_sym_5555 : ∀ v ∈ ball (c.cd x) r, v ∈ c.Ω ∧ C.θ 3 (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖aux_sym_138 (C.θ 3) i₀ (t *ᵥ c.pt v)‖ ≤ 3 := fun v aux_sym_6589 =>
    have o := (c1 v (ball_subset_closedBall (aux_sym_5336 v aux_sym_6589).1)).1
    ⟨o, (par _ (c.bij.1 v o).1 i₀).2 (aux_sym_5336 v aux_sym_6589).2.1, (congrArg norm (par _ (c.bij.1 v o).1 i₀).1).trans_le (aux_sym_5336 v aux_sym_6589).2.2⟩
  have aux_sym_1303 : a ≤ b := (Nat.le_add_right _ _).trans l'
  exact ⟨i₀, I, aux_sym_5656.trans_le (pow_le_one₀ aux_sym_6643 aux_sym_3055), one, fun v aux_sym_6589 => analyticAt_pi_iff.2 fun p =>
    (aux_sym_5420 t aux_sym_5026 _ v (aux_sym_5555 v aux_sym_6589).1).div (aux_sym_5420 t aux_sym_5026 _ v (aux_sym_5555 v aux_sym_6589).1) (aux_sym_5555 v aux_sym_6589).2.1, aux_sym_5555, aux_sym_5656.trans_le ((pow_le_pow_of_le_one aux_sym_6643 aux_sym_3055 aux_sym_1303).trans
      ((pow_le_pow_left₀ aux_sym_6643 (div_le_div_of_nonneg_left aux_sym_5432 (Nat.cast_pos.2 a1) (Nat.cast_le.2 aux_sym_1303)) a).trans hI))⟩
theorem aux_sym_10243 {a : ℕ} (h : 3 ≤ a) : ∃ u, a ≤ u ∧ a * (a * (1 + a) * (1 + a)) ≤ u ∧ (a * (1 + a)) ^ a ≤ u ∧
    (a + ((u + 2 * a + 1) * (a + 1) + 4 * u)) * (a * a) ≤ AuxNs924.aux_sym_9569^[3] a := by
  have l := AuxNs924.aux_le_lem_10351 a
  have l1 := AuxNs924.aux_le_lem_10351 (AuxNs924.aux_sym_9569 a)
  have aux_sym_1247 := AuxNs924.aux_le_lem_4 a
  have aux_sym_2187 := AuxNs924.aux_sym_32 (x := a) (a := a + 2) (b := 4) le_rfl (by omega)
  have aux_sym_3490 := AuxNs924.aux_sym_32 (x := AuxNs924.aux_sym_9569 a) (a := a * (1 + a)) (b := a) (le_trans (Nat.mul_le_mul (by omega) (by omega))
    (aux_sym_1247.trans (Nat.le_add_right _ _))) (l.trans (Nat.le_add_right _ _))
  have aux_sym_10256 : _ ≤ AuxNs924.aux_sym_9569^[3] a := AuxNs924.aux_sym_32 (x := AuxNs924.aux_sym_9569 (AuxNs924.aux_sym_9569 a)) (b := 5) le_rfl (Nat.add_le_add_right (h.trans (l.trans l1)) 2)
  refine ⟨_, l.trans l1, le_trans (le_trans ?_ aux_sym_2187) l1, aux_sym_3490, le_trans ?_ aux_sym_10256⟩
  · rw [show (a + 2) ^ 4 = (a + 2) * ((a + 2) * (a + 2) * (a + 2)) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
  · have := l.trans l1
    generalize AuxNs924.aux_sym_9569 (AuxNs924.aux_sym_9569 a) = u at this
    exact (Nat.mul_le_mul (Nat.add_le_add this (Nat.add_le_add_right (Nat.mul_le_mul (show _ ≤ 3 * u + 1 by omega) (Nat.add_le_add_right this 1)) _))
      (Nat.mul_le_mul this this)).trans (Nat.le.intro (k := u ^ 5 + 7 * u ^ 4 + 31 * u ^ 3 + 79 * u ^ 2 + 80 * u + 32) (by ring))
theorem aux_sym_2255 (aux_sym_5355 : aux_sym_298.auxDef_229) {F : ℕ → ℕ} {S : aux_sym_10109} (g : AuxStruct114 F) (jac : auxDef_6107 F S) (nu : aux_sym_3030 F S) (up : AuxStruct134 F S) (ch : auxDef_11976 F) (sz : auxDef_3535 F) :
    auxDef_9166 (aux_sym_8270 F) S := fun D R b s l => by
  have aux_sym_9324 : R ≤ F R := J.aux_lem_28344 g zero_le_one R
  have B : aux_sym_6058 (F R) := s.1.trans aux_sym_9324
  obtain ⟨u, u0, u1, aux_sym_8753, aux_sym_10939⟩ := aux_sym_10243 (a := F R) (le_trans (by omega) B)
  exact aux_lem_4990 aux_sym_5355 (s.2.1.1.trans aux_sym_9324) aux_sym_9324 (le_trans (by omega) B) u0 u1 aux_sym_8753 (aux_sym_10939.trans ((AuxNs924.aux_le_lem_5047 B).trans
    ((aux_le_lem_3118 (i := 1) (k := 2) g R).trans (aux_le_lem_3286 g l)))) (jac D R _ s le_rfl) (nu D R _ s le_rfl) (up D R _ s le_rfl) (ch D R _ s le_rfl)
      (sz D R _ s le_rfl)
end aux_sym_4729.aux_sym_3388.AuxNs2087
