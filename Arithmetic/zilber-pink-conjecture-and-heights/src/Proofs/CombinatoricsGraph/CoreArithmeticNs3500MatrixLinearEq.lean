import Proofs.PolynomialRings.CoreArithmeticNs3500CoreArithmeticExists
import Proofs.CombinatoricsGraph.PolynomialRingsNs1000NormAbsLt
import Proofs.ComplexAnalytic.ComplexAnalyticNs6MvpolyPolyExists
import Proofs.ComplexAnalytic.ComplexAnalyticNs6AbsEq1334
set_option autoImplicit false
noncomputable section

namespace PureShimura.Z.CoreArithmeticNs3500
open Matrix Complex Filter Topology Metric PureShimura.H
open PureShimura.CombinatoricsGraphNs1064 (IsDiffAbsExistsPred matrixMatrixDef_4 CoreArithmeticNs1730)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30 matrix_linear_eq_lem_128 deriv_eq_lem_138 det_deriv_eq_lem_4)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
variable {κ : Type} [Fintype κ] {N : ℕ}

theorem matrix_linear_eq_of_deriv_inj_lem (a : κ → Fin (N + 1) → ℂ) {i₀ : κ} (h0 : a i₀ 0 ≠ 0) (h : ∀ i, ‖a i 0‖ ≤ ‖a i₀ 0‖) : ∃ I : Fin N → κ,
    ∀ J : Fin (N + 1) → κ, ‖(of fun j => a (J j)).det‖ ≤ (N + 1 : ℕ) * ‖(of fun j => a (vecCons i₀ I j)).det‖ := by
  classical
  haveI : Nonempty (Fin N → κ) := ⟨fun _ => i₀⟩
  obtain ⟨I, hI⟩ := Finite.exists_max fun I : Fin N → κ => ‖(of fun j => a (vecCons i₀ I j)).det‖
  refine ⟨I, fun J => le_of_mul_le_mul_left ?_ (norm_pos_iff.2 h0)⟩
  have e := congrFun (mulVec_cramer (of fun j => a (J j))ᵀ (a i₀)) 0
  rw [det_transpose, Pi.smul_apply, smul_eq_mul, mul_comm] at e
  rw [← norm_mul, ← e, mul_left_comm, ← nsmul_eq_mul]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ => (norm_mul _ _).trans_le
    (mul_le_mul (h (J j)) (le_of_eq_of_le ?_ (hI fun p => J (Equiv.swap 0 j p.succ))) (norm_nonneg _)
      (norm_nonneg _))).trans_eq (by rw [Finset.card_fin]))
  have s : (of fun i => a (vecCons i₀ (fun p => J (Equiv.swap 0 j p.succ)) i)) =
      ((of fun j => a (J j)).updateRow j (a i₀)).submatrix (Equiv.swap 0 j) id := Matrix.ext fun i k => by
    rw [submatrix_apply]
    refine Fin.cases ?_ (fun p => ?_) i
    · rw [Equiv.swap_apply_left, updateRow_self]; rfl
    · rw [updateRow_ne fun z => p.succ_ne_zero ((Equiv.swap 0 j).injective (z.trans (Equiv.swap_apply_left _ _).symm))]
      rfl
  rw [cramer_transpose_apply, s, det_permute, norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap 0 j)) with z | z <;> simp [z]
theorem sum_eq_of_diff_lem {F : LinearRecurrenceNs138 N → κ → ℂ} {v₁ v : LinearRecurrenceNs138 N} {δ P : ℝ} {i₀ : κ} (d : DifferentiableOn ℂ F (ball v₁ δ))
    (b : ∀ v ∈ ball v₁ δ, ‖F v‖ ≤ P) (δ0 : 0 < δ) (e : ‖F v₁‖ ≤ ‖F v₁ i₀‖) (n : F v₁ ≠ 0)
    (core_arithmetic_eq_lem_15176 : dist v v₁ < ‖F v₁‖ * δ / (4 * P)) : v ∈ ball v₁ δ ∧ F v i₀ ≠ 0 ∧ ‖fun i => F v i / F v i₀‖ ≤ 3 := by
  have n0 := norm_pos_iff.2 n
  have mvpoly_poly_eq_lem_1986 := b _ (mem_ball_self δ0)
  have P0 := n0.trans_le mvpoly_poly_eq_lem_1986
  have m : v ∈ ball v₁ δ := core_arithmetic_eq_lem_15176.trans_le (div_le_of_le_mul₀ (by positivity) δ0.le (by nlinarith))
  have z := (dist_le_div_mul_dist_of_mapsTo_ball (R₂ := P + P) d (fun v core_arithmetic_eq_lem_15176 => mem_closedBall_iff_norm.2
    (norm_sub_le_of_le (b v core_arithmetic_eq_lem_15176) mvpoly_poly_eq_lem_1986)) m).trans (mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_15176.le (by positivity))
  rw [show (P + P) / δ * (‖F v₁‖ * δ / (4 * P)) = ‖F v₁‖ / 2 by field_simp; ring] at z
  have z0 := (norm_sub_norm_le _ _).trans ((dist_eq_norm' _ _).symm.trans_le ((dist_le_pi_dist _ _ i₀).trans z))
  have matrix_linear_mem_lem_1776 := (norm_sub_norm_le _ _).trans ((dist_eq_norm _ _).symm.trans_le z)
  have p : 0 < ‖F v i₀‖ := by linarith
  exact ⟨m, norm_pos_iff.1 p, (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => (norm_div _ _).trans_le
    ((div_le_iff₀ p).2 (by linarith [norm_le_pi_norm (F v) i]))⟩

variable {D : PolynomialRingsNs280} (c : ComplexAnalyticNs30 D) (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ)
def row (y : IsPolynomialRingsEqPred490 D.n ℝ) (i : κ) : Fin (c.N + 1) → ℂ :=
  Fin.cons (θ y i) fun p => fderiv ℂ (fun v => θ (c.pt v) i) (c.cd y) (Pi.single p 1)
variable {c θ} (hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω) {y : IsPolynomialRingsEqPred490 D.n ℝ} {i₀ : κ}
include hA
theorem diff_det_deriv_eq_lem_2 (hy : y ∈ D.X) (z : θ y i₀ ≠ 0) (I : Fin c.N → κ) :
    DifferentiableAt ℂ (fun v p => linear_recurrence_le_lem θ i₀ (c.pt v) (I p)) (c.cd y) ∧ (of fun j => row c θ y (vecCons i₀ I j)).det =
      θ y i₀ ^ (c.N + 1) * (fderiv ℂ (fun v p => linear_recurrence_le_lem θ i₀ (c.pt v) (I p)) (c.cd y)).det := by
  obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y hy).1, (c.bij.2 y hy).2.1⟩
  unfold row
  rw [(c.bij.1 v core_arithmetic_eq_lem_15176).2]
  have d : ∀ p, DifferentiableAt ℂ (fun v => linear_recurrence_le_lem θ i₀ (c.pt v) (I p)) v := fun p =>
    ((hA _ v core_arithmetic_eq_lem_15176).div (hA _ v core_arithmetic_eq_lem_15176) z).differentiableAt
  refine ⟨differentiableAt_pi.2 d, (det_deriv_eq_lem_4 (hA i₀ v core_arithmetic_eq_lem_15176) (fun k => hA (I k) v core_arithmetic_eq_lem_15176) z rfl fun _ => rfl).trans
    (congrArg _ ((LinearMap.det_toLin' _).symm.trans (congrArg LinearMap.det (LinearMap.ext fun w => ?_))))⟩
  rw [fderiv_pi d]
  exact funext fun k => (deriv_eq_lem_138 _ v w k).symm

theorem matrix_linear_prop_of_matrix_lem (lo : IsMatrixLinearLePred112) (hr : IsMvpolyPolyDetMemPred) (wr : ComplexAnalyticNs6.IsMatrixDetDerivEqPred) (cn : IsDiffAbsExistsPred) {𝒯 : Finset (Finset κ)} {k : ℕ} (b : D.Base 3 θ 𝒯)
    (polynomial_rings_iff_lem_218 : ∀ i, D.ArtinGaloisNs1316 3 k fun y => θ y i) {v₁ : LinearRecurrenceNs138 c.N} (h₁ : v₁ ∈ c.Ω) (a : D.MatrixLinearNs1498) : ∃ E : ℝ, ∀ t (r : ℝ)
      (ρ : κ → LinearRecurrenceNs138 c.N → κ → ℂ), CoreArithmeticNs1730 D t → t *ᵥ c.pt v₁ ∈ a.set → r ≤ Real.exp (-(E * (1 + ‖t *ᵥ c.pt v₁‖))) →
      (∀ i, ∀ v ∈ c.Ω, ρ i v = linear_recurrence_le_lem θ i (t *ᵥ c.pt v)) → ∃ (i₀ : κ) (I : Fin c.N → κ), (∀ i, ‖ρ i₀ v₁ i‖ ≤ 1) ∧
        AnalyticOnNhd ℂ (fun v => ρ i₀ v ∘ I) (ball v₁ r) ∧ (∀ v ∈ ball v₁ r, ‖ρ i₀ v‖ ≤ 3) ∧
          r ≤ ‖(fderiv ℂ (fun v => ρ i₀ v ∘ I) v₁).det‖ := by
  classical
  have x₁ := (c.bij.1 v₁ h₁).1
  obtain ⟨C₁, l₁⟩ := lo D 3 κ _ _ a three_pos polynomial_rings_iff_lem_218 fun y hy => Function.ne_iff.1 (b.model.ne y hy)
  obtain ⟨C₂, l₂⟩ := lo D 3 (Fin (c.N + 1) → κ) _ (fun J y => (of fun j => row c θ y (J j)).det) a three_pos
    (fun J => wr D c 3 k (fun j y => θ y (J j)) fun j => polynomial_rings_iff_lem_218 _) fun y hy => by
      obtain ⟨i, z⟩ := Function.ne_iff.1 (b.model.ne y hy)
      obtain ⟨I, hI⟩ := ComplexAnalyticNs6.artin_galois_eq_lem_7100 b hA (c₀ := i) (c.bij.2 y hy).1 (by rwa [(c.bij.2 y hy).2.1])
      exact ⟨_, (diff_det_deriv_eq_lem_2 hA hy z I).2.trans_ne (mul_ne_zero (pow_ne_zero _ z) (LinearMap.isUnit_det _
        ((LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 hI))).ne_zero)⟩
  obtain ⟨B, e, WittSubspaceNs1172, hB⟩ := diff_eq_of_matrix_lem_34 b.artin_galois_prop_lem_1672
  obtain ⟨δ, δ0, s, K, -, IsTensorLiouvilleLePred, submoduleMatrixSubmoduleDef⟩ := CombinatoricsGraphNs1064.P.sum_ne_zero_of_abs_lem c h₁
  obtain ⟨R, hR⟩ := IsTensorLiouvilleLePred.isBounded.exists_norm_le
  obtain ⟨S, hS⟩ := CombinatoricsGraphNs1064.P.core_arithmetic_le_lem_104 (D := CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 x₁)
  obtain ⟨C, n, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨G, MatrixLinearNs1222, hG⟩ : ∃ G : ℝ, 0 < G ∧ ∀ t, CoreArithmeticNs1730 D t → ∀ v ∈ ball v₁ δ,
      ‖θ (t *ᵥ c.pt v)‖ ≤ G * (1 + ‖t *ᵥ c.pt v₁‖) ^ e := ⟨B * (1 + D.n * (|S| * |R|)) ^ e, by positivity, fun t mvpoly_poly_tot_deg_exists_lem_18 v core_arithmetic_eq_lem_15176 => by
    rw [mul_assoc, ← mul_pow, add_mul, one_mul]
    refine (hB _ (mvpoly_poly_tot_deg_exists_lem_18.2 _ (c.bij.1 v (s core_arithmetic_eq_lem_15176)).1)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add (CombinatoricsGraphNs1064.P.matrix_linear_le_lem_14 _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (PolynomialRingsNs1000.matrix_card_abs_le_lem_10
        (K := |S| * (1 + ‖t *ᵥ c.pt v₁‖)) (fun i j => (hS t mvpoly_poly_tot_deg_exists_lem_18.1 i j).1.trans (mul_le_mul_of_nonneg_right
          (le_abs_self S) (by positivity))) _ i).trans ?_)) e) (by positivity))
    rw [mul_assoc (D.n : ℝ), mul_right_comm |S| |R|]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hR _ (submoduleMatrixSubmoduleDef core_arithmetic_eq_lem_15176)).trans (le_abs_self R)) (by positivity))
      (by positivity)⟩
  refine ⟨max (C₁ + e + Fintype.card κ * (4 * G) / δ) (C₂ + (e * (c.N + 1) + n : ℕ) +
    Fintype.card (Fin (c.N + 1) → κ) * (c.N + 1 : ℕ) * B ^ (c.N + 1) * (1 + |C|)), fun t r ρ mvpoly_poly_tot_deg_exists_lem_18 m le hρ => ?_⟩
  have matrix_linear_eq_lem_6810 : ∀ i, ∀ v ∈ c.Ω, AnalyticAt ℂ (fun v => θ (t *ᵥ c.pt v) i) v := fun i v core_arithmetic_eq_lem_15176 =>
    ((hA i _ (c.bij.2 _ (mvpoly_poly_tot_deg_exists_lem_18.2 _ (c.bij.1 v core_arithmetic_eq_lem_15176).1)).1).comp (f := fun v => c.cd (t *ᵥ c.pt v)) (hr D c t mvpoly_poly_tot_deg_exists_lem_18 v core_arithmetic_eq_lem_15176).1).congr
      ((c.op.1.eventually_mem core_arithmetic_eq_lem_15176).mono fun v core_arithmetic_eq_lem_15176 => congrArg (θ · i) (c.bij.2 _ (mvpoly_poly_tot_deg_exists_lem_18.2 _ (c.bij.1 v core_arithmetic_eq_lem_15176).1)).2.1)
  have x := polynomial_rings_mem_lem_506 m
  have ne := b.model.ne _ x
  obtain ⟨i₀, -, IsMatrixLinearLePred76⟩ := Finset.univ.exists_max_image (fun i => ‖θ (t *ᵥ c.pt v₁) i‖)
    ((Function.ne_iff.1 ne).imp fun _ _ => Finset.mem_univ _)
  have h_step_hyp_25772 := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => IsMatrixLinearLePred76 i (Finset.mem_univ _)
  have z := norm_pos_iff.1 ((norm_pos_iff.2 ne).trans_le h_step_hyp_25772)
  obtain ⟨I, hI⟩ := matrix_linear_eq_of_deriv_inj_lem (row c θ (t *ᵥ c.pt v₁)) (i₀ := i₀) z fun i => IsMatrixLinearLePred76 i (Finset.mem_univ _)
  have mono : ∀ {E E' s : ℝ}, r ≤ Real.exp (-(E * (1 + ‖t *ᵥ c.pt v₁‖))) → E' ≤ E →
      Real.exp (-(E' * (1 + ‖t *ᵥ c.pt v₁‖))) ≤ s → r ≤ s := fun a l b =>
    a.trans ((Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right l (by positivity)))).trans b)
  have r1 : r ≤ ‖θ (t *ᵥ c.pt v₁)‖ * δ / (4 * (G * (1 + ‖t *ᵥ c.pt v₁‖) ^ e)) := mono le (le_max_left _ _)
    (core_arithmetic_le_lem_2380 ((l₁ _ m).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => norm_le_pi_norm (θ (t *ᵥ c.pt v₁)) i).trans_eq (by
      rw [nsmul_eq_mul, Finset.card_univ]; field_simp))) (by positivity) (by positivity) (norm_nonneg _))
  have linear_recurrence_eq_lem_486 := fun v (core_arithmetic_eq_lem_15176 : v ∈ ball v₁ r) => sum_eq_of_diff_lem (F := fun v => θ (t *ᵥ c.pt v)) (differentiableOn_pi.2 fun i v core_arithmetic_eq_lem_15176 =>
    (matrix_linear_eq_lem_6810 i v (s core_arithmetic_eq_lem_15176)).differentiableAt.differentiableWithinAt) (hG t mvpoly_poly_tot_deg_exists_lem_18) δ0 h_step_hyp_25772 ne ((mem_ball.1 core_arithmetic_eq_lem_15176).trans_le r1)
  refine ⟨i₀, I, fun i => ?_, fun v core_arithmetic_eq_lem_15176 => ?_, fun v core_arithmetic_eq_lem_15176 => (congrArg norm (hρ _ v (s (linear_recurrence_eq_lem_486 v core_arithmetic_eq_lem_15176).1))).trans_le (linear_recurrence_eq_lem_486 v core_arithmetic_eq_lem_15176).2.2,
    mono le (le_max_right _ _) (core_arithmetic_le_lem_2380 ((l₂ _ m).trans ((Finset.sum_le_card_nsmul _ _ _ fun J _ => hI J).trans ?_))
      (norm_nonneg _) (by positivity) (norm_nonneg _))⟩
  · rw [hρ _ _ h₁]
    exact (norm_div _ _).trans_le (div_le_one_of_le₀ (IsMatrixLinearLePred76 i (Finset.mem_univ _)) (norm_nonneg _))
  · have w := s (linear_recurrence_eq_lem_486 v core_arithmetic_eq_lem_15176).1
    exact (analyticAt_pi_iff.2 fun p => (matrix_linear_eq_lem_6810 (I p) v w).fun_div (matrix_linear_eq_lem_6810 i₀ v w) (linear_recurrence_eq_lem_486 v core_arithmetic_eq_lem_15176).2.1).congr
      ((c.op.1.eventually_mem w).mono fun v w => (congrArg (· ∘ I) (hρ i₀ v w)).symm)
  obtain ⟨d, e1⟩ := diff_det_deriv_eq_lem_2 hA x z I
  have e2 : (fderiv ℂ (fun v => ρ i₀ v ∘ I) v₁).det * D.detDef_26 (t.map ofReal) (c.pt v₁) =
      (fderiv ℂ (fun v p => linear_recurrence_le_lem θ i₀ (c.pt v) (I p)) (c.cd (t *ᵥ c.pt v₁))).det := by
    rw [((HasFDerivAt.comp (f := fun v => c.cd (t *ᵥ c.pt v)) v₁ d.hasFDerivAt
      (hr D c t mvpoly_poly_tot_deg_exists_lem_18 v₁ h₁).1.differentiableAt.hasFDerivAt).congr_of_eventuallyEq (f₁ := fun v => ρ i₀ v ∘ I)
        ((c.op.1.eventually_mem h₁).mono fun v w => congrArg (· ∘ I) ((hρ i₀ v w).trans
          (congrArg _ (c.bij.2 _ (mvpoly_poly_tot_deg_exists_lem_18.2 _ (c.bij.1 v w).1)).2.1.symm)))).fderiv]
    exact (congrArg (· * _) (LinearMap.det_comp _ _)).trans ((mul_assoc _ _ _).trans
      ((congrArg _ (hr D c t mvpoly_poly_tot_deg_exists_lem_18 v₁ h₁).2).trans (mul_one _)))
  have matrix_linear_eq_lem_9940 := ((cn D).1 _ (PolynomialRingsNs1000.det_eq_lem_268 mvpoly_poly_tot_deg_exists_lem_18.1) _ x₁ _ (PolynomialRingsNs1000.combinatorics_graph_eq_lem_684 mvpoly_poly_tot_deg_exists_lem_18 x₁)).2.2
  rw [show (t.map ofReal).map star = t.map ofReal from Matrix.ext fun _ _ => conj_ofReal _,
    nonsing_inv_mul_cancel_right _ _ (PolynomialRingsNs1000.det_eq_lem_268 mvpoly_poly_tot_deg_exists_lem_18.1).1] at matrix_linear_eq_lem_9940
  replace matrix_linear_eq_lem_9940 := matrix_linear_eq_lem_9940.trans_le (g _ x₁).2.1
  rw [e1, ← e2, nsmul_eq_mul, Finset.card_univ, norm_mul, norm_mul, norm_pow]
  have ideal_zmod_eventually_lem := norm_nonneg (D.detDef_26 (t.map ofReal) (c.pt v₁))
  have g1 := (g _ x).2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
    (by positivity)) (g _ x).1.le)
  have t1 := pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ i₀).trans (hB _ x)) (c.N + 1)
  have abelianHeightsDef_260 := CombinatoricsGraphNs1064.P.matrix_linear_le_lem_14 (t *ᵥ c.pt v₁)
  generalize ‖D.detDef_26 (t.map ofReal) (c.pt v₁)‖ = j at matrix_linear_eq_lem_9940 ideal_zmod_eventually_lem ⊢
  generalize 1 + ‖t *ᵥ c.pt v₁‖ = w at g1 t1 abelianHeightsDef_260 ⊢
  have mvpolyPolyDef_950 : j ≤ (1 + |C|) * w ^ n := by
    have := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_9940 (by positivity : 0 ≤ |C| * w ^ n)
    have := mul_le_mul_of_nonneg_right g1 (sq_nonneg j)
    have := one_le_pow₀ (n := n) abelianHeightsDef_260
    linarith [sq_nonneg (j - 1)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul t1 (mul_le_mul_of_nonneg_left mvpolyPolyDef_950
    (norm_nonneg _)) (by positivity) (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  ring

omit hA in
theorem combinatorics_graph_eq_lem_1058 (lo : IsMatrixLinearLePred112) (matrix_det_prod_eq_lem_42 : IsExpNormExistsPred26) (hr : IsMvpolyPolyDetMemPred) (wr : ComplexAnalyticNs6.IsMatrixDetDerivEqPred) (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (cn : IsDiffAbsExistsPred) : complexAnalyticDef_108 := by
  intro D κ _ θ 𝒯 k b polynomial_rings_iff_lem_218 c v₁ h₁
  obtain ⟨-, -, -, -, artin_galois_prop_lem_1672⟩ := finrankDef_12 D c
  choose E hE using matrix_linear_prop_of_matrix_lem (fun i => (artin_galois_prop_lem_1672 _).1 (b.artin_galois_prop_lem_1672 i).1) lo hr wr cn b polynomial_rings_iff_lem_218 h₁
  choose C C0 hC using matrix_det_prod_eq_lem_42 D κ θ 𝒯 b
  obtain ⟨𝒞, artin_galois_mem_lem_526, polynomial_rings_iff_lem_290, -⟩ := b.low
  obtain ⟨A, hA⟩ := (artin_galois_mem_lem_526.image fun a => max (E a) (C a)).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt (max A 0)
  have n0 : (0 : ℝ) < n := (le_max_right _ _).trans_lt hn
  refine ⟨Real.exp (-n) / n ^ (n * n), n * n, by positivity, fun t r mvpoly_poly_tot_deg_exists_lem_18 coreArithmeticDef_1504 => ?_⟩
  have x := mvpoly_poly_tot_deg_exists_lem_18.2 _ (c.bij.1 v₁ h₁).1
  obtain ⟨γ, g, a, ha, m⟩ := polynomial_rings_iff_lem_290 _ x
  obtain ⟨l1, sqrtNormIntegralDef⟩ := max_le_iff.1 ((hA ⟨a, ha, rfl⟩).trans ((le_max_left _ _).trans hn.le))
  have mv : ∀ y, (γ.1.map (Int.cast : ℤ → ℝ) * t) *ᵥ y = arithmeticAction γ (t *ᵥ y) := fun y => (mulVec_mulVec _ _ _).symm
  have le : r ≤ Real.exp (-(n * (1 + ‖arithmeticAction γ (t *ᵥ c.pt v₁)‖))) := by
    rw [coreArithmeticDef_1504, ← PolynomialRingsNs1000.combinatorics_graph_eq_lem_78 b x g, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ card_le_lem_1208 ((hC a _ m).2.trans (mul_le_mul sqrtNormIntegralDef (Real.exp_le_exp.2
      (neg_le_neg (div_le_div_of_nonneg_left (norm_nonneg _) (C0 a) sqrtNormIntegralDef))) (Real.exp_pos _).le n0.le)) _)
        (Real.exp_pos _).le).trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add, mul_comm]
    congr 2
    push_cast
    field_simp
    ring
  obtain ⟨i₀, I, q⟩ := hE a _ r (fun i v => linear_recurrence_le_lem θ i (t *ᵥ c.pt v)) (PolynomialRingsNs1000.det_eq_lem_216 ((cn D).2.2.1 γ (polynomial_rings_eq_lem_90 g)) mvpoly_poly_tot_deg_exists_lem_18)
    (by rwa [mv]) (by
      rw [mv]
      exact le.trans (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right l1 (by positivity))))) fun i v core_arithmetic_eq_lem_15176 => by
    have y := mvpoly_poly_tot_deg_exists_lem_18.2 _ (c.bij.1 v core_arithmetic_eq_lem_15176).1
    obtain ⟨s, s0, e⟩ := (b.sep _ y _ (CombinatoricsGraphNs1064.P.polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 g) y)).2 ⟨γ, g, rfl⟩
    rw [mv]
    exact funext fun j => by simp only [linear_recurrence_le_lem, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ s0]
  exact ⟨i₀, I, le.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))), q⟩

end PureShimura.Z.CoreArithmeticNs3500
