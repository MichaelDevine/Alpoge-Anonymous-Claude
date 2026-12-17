import Proofs.MvPolynomial.MvpolyMatrixSubmonoid
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)

theorem dist_norm_le_of_complex_lem_2 {F : ℂ → ℂ} {c : ℂ} {R M m : ℝ} (hR : 0 < R) (hF : DifferentiableOn ℂ F (ball c R))
    (hM : ∀ t ∈ closedBall c (R / 2), ‖F t‖ ≤ M) (hm : ∀ t ∈ closedBall c (R / 18), ‖F t‖ ≤ m) :
    ∀ t ∈ closedBall c (R / 6), ‖F t‖ ^ 2 ≤ m * M := by
  intro t ht
  obtain ⟨s, rfl⟩ : ∃ s, t = c + s := ⟨t - c, by ring⟩
  have hM' : ∀ z : ℂ, ‖z‖ ≤ R / 2 → ‖F (c + z)‖ ≤ M := fun z hz => hM _ (by simpa using hz)
  have hm' : ∀ z : ℂ, ‖z‖ ≤ R / 18 → ‖F (c + z)‖ ≤ m := fun z hz => hm _ (by simpa using hz)
  have hs : ‖s‖ ≤ R / 6 := by simpa using ht
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm' 0 (by rw [norm_zero]; positivity))
  have aux_sym_7333 : 0 ≤ M := (norm_nonneg _).trans (hM' 0 (by rw [norm_zero]; positivity))
  by_cases h1 : ‖s‖ ≤ R / 18
  · rw [sq]
    exact mul_le_mul (hm' s h1) (hM' s (by linarith)) (norm_nonneg _) hm0
  rw [not_le] at h1
  have hr : 0 < R / 18 := by positivity
  have hs0 : 0 < ‖s‖ := hr.trans h1
  set ρ := ‖s‖ ^ 2 / (R / 18) with hρ
  have h_step_18911 : ρ ≤ R / 2 := by
    rw [hρ, div_le_iff₀ hr]
    nlinarith
  have hd : ∀ z : ℂ, ‖z‖ ≤ R / 2 → DifferentiableAt ℂ F (c + z) := fun z hz =>
    hF.differentiableAt (isOpen_ball.mem_nhds (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      linarith))
  have hU : IsOpen {z : ℂ | R / 18 < ‖z‖ ∧ ‖z‖ < ρ} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hK : closure {z : ℂ | R / 18 < ‖z‖ ∧ ‖z‖ < ρ} ⊆ {z : ℂ | R / 18 ≤ ‖z‖ ∧ ‖z‖ ≤ ρ} :=
    closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  have hq : ∀ z : ℂ, R / 18 ≤ ‖z‖ → ‖s ^ 2 / z‖ ≤ R / 2 := fun z hz => by
    rw [norm_div, norm_pow]
    exact (div_le_div_of_nonneg_left (by positivity) hr hz).trans h_step_18911
  have := norm_le_of_forall_mem_frontier_norm_le (f := fun z => F (c + z) * F (c + s ^ 2 / z))
    (U := {z : ℂ | R / 18 < ‖z‖ ∧ ‖z‖ < ρ}) (C := m * M) (z := s)
    ((isBounded_ball (x := (0 : ℂ)) (r := ρ)).subset fun z hz => mem_ball_zero_iff.2 hz.2)
    (DifferentiableOn.diffContOnCl fun z hz => by
      obtain ⟨h2, h3⟩ := hK hz
      have h_step_18726 : z ≠ 0 := norm_pos_iff.1 (hr.trans_le h2)
      exact ((DifferentiableAt.comp (f := fun z => c + z) z (hd z (h3.trans h_step_18911)) (by fun_prop)).mul
        (DifferentiableAt.comp (f := fun z => c + s ^ 2 / z) z (hd _ (hq z h2))
          (by fun_prop (disch := assumption)))).differentiableWithinAt)
    (fun z hz => by
      rw [hU.frontier_eq] at hz
      obtain ⟨h2, h3⟩ := hK hz.1
      rw [norm_mul]
      rcases h2.eq_or_lt with h4 | h4
      · exact mul_le_mul (hm' z h4.ge) (hM' _ (hq z h2)) (norm_nonneg _) hm0
      · have h5 : ‖z‖ = ρ := le_antisymm h3 (not_lt.1 fun h => hz.2 ⟨h4, h⟩)
        rw [mul_comm m]
        refine mul_le_mul (hM' z (h3.trans h_step_18911)) (hm' _ (le_of_eq ?_)) (norm_nonneg _) aux_sym_7333
        rw [norm_div, norm_pow, h5, hρ]
        field_simp)
    (subset_closure ⟨h1, by
      rw [hρ, lt_div_iff₀ hr]
      nlinarith⟩)
  rwa [sq s, mul_div_cancel_right₀ _ (norm_pos_iff.1 hs0), norm_mul, ← sq] at this

theorem complex_deriv_eq_zero_of_finset_lem {c : ℂ} {R : ℝ} (hR : 0 < R) (Z : Finset ℂ) : ∀ (F : ℂ → ℂ) (M : ℝ),
    DifferentiableOn ℂ F (ball c R) → (∀ t ∈ closedBall c (R / 2), ‖F t‖ ≤ M) →
    (∀ z ∈ Z, z ∈ closedBall c (R / 18) ∧ F z = 0) → ∀ t ∈ closedBall c (R / 18), ‖F t‖ ≤ M * (1 / 4) ^ Z.card := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact fun F M _ hM _ t ht => by simpa using hM t (closedBall_subset_closedBall (by linarith) ht)
  | insert z Z hz ih =>
    intro F M hF hM aux_sym_5944 t ht
    obtain ⟨h1, h2⟩ := aux_sym_5944 z (Finset.mem_insert_self _ _)
    have hG := (differentiableOn_dslope (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) h1))).2 hF
    have hFG : ∀ y, ‖F y‖ = dist y z * ‖dslope F z y‖ := fun y => by
      have := sub_smul_dslope F z y
      rw [h2, sub_zero] at this
      rw [← this, norm_smul, dist_eq_norm]
    rw [mem_closedBall] at h1
    have h3 := ih (dslope F z) (M / (4 * R / 9)) hG (fun y hy => norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball (x := c) (r := R / 2)) (hG.diffContOnCl_ball (closedBall_subset_ball (by linarith)))
      (fun w hw => by
        have h4 := frontier_ball_subset_sphere hw
        have h5 := hM w (sphere_subset_closedBall h4)
        have aux_sym_10106 := dist_triangle w z c
        rw [mem_sphere] at h4
        rw [le_div_iff₀ (by positivity), mul_comm]
        rw [hFG] at h5
        exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans h5)
      (by rwa [closure_ball _ (by positivity)])) (fun y hy => by
        obtain ⟨h4, h5⟩ := aux_sym_5944 y (Finset.mem_insert_of_mem hy)
        have aux_sym_10106 := hFG y
        rw [h5, norm_zero, eq_comm, mul_eq_zero, dist_eq_zero, norm_eq_zero] at aux_sym_10106
        exact ⟨h4, aux_sym_10106.resolve_left fun h => hz (h ▸ hy)⟩) t ht
    have h4 := dist_triangle_right t z c
    rw [mem_closedBall] at ht
    rw [hFG, Finset.card_insert_of_notMem hz]
    refine (mul_le_mul (show dist t z ≤ R / 9 by linarith) h3 (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_succ]
    field_simp

theorem aux_sym_6077 : aux_sym_8464 := fun F _ _ M hR hF hM => ⟨fun _ hm => dist_norm_le_of_complex_lem_2 hR hF hM hm, fun Z => complex_deriv_eq_zero_of_finset_lem hR Z F M hF hM⟩

theorem aux_lem_538 : auxDef_321 := by
  rintro aux_sym_2090 aux_sym_2347 ch aux_sym_6077 g k n _ _ f M Z ha hf ⟨x, rfl, rfl, hx⟩ hM aux_sym_5944 hn
  obtain ⟨C, -, hE⟩ := aux_sym_2347 g
  have hs : ∀ b : aux_sym_10005 g, b.aux_decl_7 → sym (b.β b.c) ∈ aux_sym_5808 g := fun b hb => hb.2.2 (mem_ball_self hb.1)
  have h1 : ∀ i ≤ k, (x i).aux_decl_7 ∧ ∀ t ∈ closedBall (x i).c ((x i).R / 2),
      Eqv (3 * 2 ^ k) (sym ((x 0).β (x 0).c)) (sym ((x i).β t)) := fun i hi => by
    obtain ⟨h2, h3, -⟩ := (ch g i (x 0) ha).1 (x i) ⟨x, rfl, rfl, fun j hj => hx j (by omega)⟩
    refine ⟨h2, fun t ht => ?_⟩
    have hR := h2.1
    have h4 := closedBall_subset_ball (half_lt_self hR) ht
    rw [mem_closedBall, dist_eq_norm] at ht
    have h_step_256 := norm_nonneg (t - (x i).c)
    have h5 := (((hE _ (hs _ h2)).2.2.2 _ (h2.2.2 h4)).2 _ (by
      rw [le_div_iff₀ (by linarith)]
      linarith) (aux_sym_2090 g _ h2 t h4)).2.1 3 (by
      rw [div_le_iff₀ (by linarith)]
      linarith)
    have aux_sym_10106 := (((hE _ (hs _ ha)).2.2.2 _ (hs _ h2)).2 _ (one_le_pow₀ one_le_two) h3).2.1 (2 ^ k)
      (pow_le_pow_right₀ one_le_two hi)
    rw [mul_comm]
    exact (((hE _ (hs _ ha)).2.2.2 _ (hs _ h2)).2 _ (one_le_pow₀ one_le_two) aux_sym_10106).2.2.1 3 _ (by norm_num) h5
  have h2 := fun i (hi : i ≤ k) => aux_sym_6077 (fun t => f ((x i).β t)) (x i).c (x i).R M (h1 i hi).1.1
    (hf.comp_differentiableOn (h1 i hi).1.2.1.differentiableOn) fun t ht =>
      hM _ ((h1 i hi).1.2.2 (closedBall_subset_ball (half_lt_self (h1 i hi).1.1) ht)) ((h1 i hi).2 t ht)
  have aux_sym_7333 : 0 ≤ M := (norm_nonneg _).trans
    (hM _ (hs _ ha) ((h1 0 k.zero_le).2 _ (mem_closedBall_self (half_pos ha.1).le)))
  have h3 : ∀ i j, i + j = k → ∀ t ∈ closedBall (x i).c ((x i).R / 18), ‖f ((x i).β t)‖ ≤ M * (1 / 4) ^ (n * 2 ^ j) := by
    intro i
    induction i with
    | zero =>
      intro j hj t ht
      obtain rfl : j = k := by omega
      exact ((h2 0 j.zero_le).2 Z aux_sym_5944 t ht).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) aux_sym_7333)
    | succ i ih =>
      intro j hj t ht
      obtain ⟨a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := hx i (by omega)
      have aux_sym_8407 := a1.1
      have aux_sym_6691 := a2.1
      have aux_sym_5404 := a3.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      have aux_sym_9087 := (abs_le.1 aux_sym_6438).1
      have aux_sym_7089 : t ∈ closedBall (x i).c ((x i).R / 6) := by
        have := dist_triangle_right t (x i).c (x (i + 1)).c
        rw [mem_closedBall] at ht ⊢
        rw [dist_eq_norm (x i).c] at this
        linarith
      have aux_sym_4226 := (h2 i (by omega)).1 _ (ih (j + 1) (by omega)) t aux_sym_7089
      rw [← aux_sym_6135 ⟨closedBall_subset_ball (by linarith) aux_sym_7089, closedBall_subset_ball (by linarith) ht⟩]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (aux_sym_4226.trans_eq ?_)
      rw [pow_succ 2 j, ← mul_assoc, pow_mul]
      ring
  intro t ht
  have := (h1 k le_rfl).1.1
  exact ⟨by simpa using h3 k 0 rfl t ht, (h1 k le_rfl).2 t (closedBall_subset_closedBall (by linarith) ht)⟩

end aux_sym_9078.aux_sym_6091
