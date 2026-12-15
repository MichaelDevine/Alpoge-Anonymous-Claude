import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428ComplexAnalyticEqPart8
import Proofs.ComplexAnalytic.MatrixLinearNs1428Congr
import Proofs.ComplexAnalytic.MatrixLinearNs1428Field
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem card_norm_le_lem_34 {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒰 : Finset κ} {c₀ : κ} (hc : c₀ ∈ 𝒰) {T : A}
    (hT : T ∈ absProdDef X θ 𝒰) : ‖θ T‖ ≤ (2 + ‖cardProdDef θ c₀ 𝒰 T‖) * ‖θ T c₀‖ ∧
      ∀ k ∈ 𝒰, ‖θ T‖ ≤ (2 + ‖cardProdDef θ c₀ 𝒰 T‖) ^ (𝒰.card + 1) * ‖θ T k‖ := by
  classical
  set R := 2 + ‖cardProdDef θ c₀ 𝒰 T‖ with hR
  have h_step_hyp_14068 : 0 < R := by positivity
  have h0 : 0 < ‖θ T c₀‖ := norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 hT.2 c₀ hc)
  have hle : ∀ j, ‖cardProdDef θ c₀ 𝒰 T j‖ ≤ R := fun j => (norm_le_pi_norm _ j).trans (by linarith)
  have h1 : ∀ k, ‖θ T k‖ ≤ R * ‖θ T c₀‖ := fun k => by
    have := hle (some k)
    rwa [show cardProdDef θ c₀ 𝒰 T (some k) = θ T k / θ T c₀ from rfl, norm_div, div_le_iff₀ h0] at this
  have h2 : ‖θ T‖ ≤ R * ‖θ T c₀‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 h1
  refine ⟨h2, fun k hk => h2.trans ?_⟩
  have h3 := hle none
  rw [show cardProdDef θ c₀ 𝒰 T none = θ T c₀ ^ 𝒰.card / ∏ k ∈ 𝒰, θ T k from rfl, norm_div,
    div_le_iff₀ (norm_pos_iff.2 hT.2), norm_pow, norm_prod, ← Finset.mul_prod_erase _ _ hk] at h3
  have h4 : ∏ j ∈ 𝒰.erase k, ‖θ T j‖ ≤ (R * ‖θ T c₀‖) ^ (𝒰.erase k).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h1 j
  rw [← Finset.card_erase_add_one hk] at h3 ⊢
  set n := (𝒰.erase k).card
  have h5 : ‖θ T c₀‖ ^ n * ‖θ T c₀‖ ≤ ‖θ T c₀‖ ^ n * (R ^ (n + 1) * ‖θ T k‖) := by
    calc _ = ‖θ T c₀‖ ^ (n + 1) := (pow_succ _ _).symm
      _ ≤ R * (‖θ T k‖ * (R * ‖θ T c₀‖) ^ n) := h3.trans (by gcongr)
      _ = _ := by rw [mul_pow]; ring
  rw [pow_succ' R (n + 1), mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h5 (pow_pos h0 n)) h_step_hyp_14068.le

theorem complex_analytic_prop_of_norm_lem {G : ℕ} {m : Type} [Fintype m] {U : MatrixLinearNs1134 G m} {φ : complexAnalyticDef_90 G → ℂ} (C : ℝ) (n : ℕ) (hC : 0 ≤ C)
    (h : ∀ v ∈ U.Ω, ‖φ v‖ ≤ C * (2 + ‖U.x v‖) ^ n) : ArtinGaloisNs2378 U φ := by
  rintro β ⟨-, hm, C', hC'⟩
  refine ⟨C * (2 + |C'|) ^ n + n * |C'|, fun u _ hu => ?_⟩
  have hu' : u ∈ MatrixLinearNs4 := lt_of_lt_of_le one_pos hu
  have ha := abs_nonneg C'
  have he : 1 ≤ Real.exp (|C'| * u.im) := Real.one_le_exp (by positivity)
  have h1 : 2 + ‖U.x (β u)‖ ≤ (2 + |C'|) * Real.exp (|C'| * u.im) := by
    have : C' * Real.exp (C' * u.im) ≤ |C'| * Real.exp (|C'| * u.im) :=
      mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)))
        (Real.exp_pos _).le ha
    nlinarith [hC' u hu']
  calc ‖φ (β u)‖ ≤ C * ((2 + |C'|) * Real.exp (|C'| * u.im)) ^ n := (h _ (hm hu')).trans (by gcongr)
    _ = C * (2 + |C'|) ^ n * Real.exp (n * |C'| * u.im) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, mul_assoc]
    _ ≤ _ := by
        gcongr
        · exact le_add_of_nonneg_right (by positivity)
        · exact le_add_of_nonneg_left (by positivity)

theorem abs_eq_zero_lem_254 : IsMatrixLinearEqPred1250 := by
  intro coreArithmeticDef_2492 n0 diff_det_deriv_eq_lem linear_recurrence_iff_lem_14 IsMatrixLinearLePred76 matrix_linear_le_lem_562 complex_analytic_eq_of_analytic_deriv_lem complex_analytic_eq_lem_430 complex_analytic_exists_of_deriv_inj_lem g r M c 𝒯 hG f e N C hd hinv hgr
  refine ⟨{Φ ∈ F.polynomial_rings_iff_lem_218 (co M) | ∀ T ∈ absDef_574 g r, f T = 0 → Φ T = 0}, fun _ h => h.1, Set.ext fun MatrixLinearNs2180 =>
    ⟨fun h => ⟨h.1, fun Φ hΦ => hΦ.2 _ h.1 h.2⟩, fun h => ⟨h.1, by_contra fun hf => ?_⟩⟩⟩
  obtain ⟨val_fld_2864, core_arithmetic_eq_lem_7230⟩ := h
  obtain ⟨𝒰, h_eq_hyp_6070, h𝒰⟩ := complex_analytic_iff_lem_4 ((coreArithmeticDef_2492 g r M c 𝒯 hG).off MatrixLinearNs2180 val_fld_2864)
  obtain ⟨c₀, hc₀⟩ := h_eq_hyp_6070.2 none
  obtain ⟨U, ⟨-, h_step_hyp_61992, hx⟩, hU, IsConvexMeasureExistsPred82⟩ := (matrix_linear_le_lem_562 g r M c 𝒯 hG).2 𝒰 h_eq_hyp_6070 _ hc₀
  have hO : ∀ v, v ∈ U.Ω ↔ sym v ∈ absProdDef (absDef_574 g r) (co M) 𝒰 := fun v => by rw [h_step_hyp_61992]; rfl
  have hxp : ∀ v, U.x v = cardProdDef (co M) (none, c₀) 𝒰 (sym v) := fun v => by rw [hx]
  have h_mem_hyp_552 : MatrixLinearNs2180 ∈ absProdDef (absDef_574 g r) (co M) 𝒰 := ⟨val_fld_2864, Finset.prod_ne_zero_iff.2 fun k hk => (h𝒰 k).1 hk⟩
  have h_step_hyp_41694 : ∀ T ∈ absProdDef (absDef_574 g r) (co M) 𝒰, mvpolyPolySuppDef_10 T ∈ U.Ω := fun T h => by rwa [hO, matrix_eq_lem_2478 h.1.1]
  have coeff_ne_zero_of_val_lem : ∀ v ∈ U.Ω, co M (sym v) (none, c₀) ≠ 0 := fun v core_arithmetic_eq_lem_15176 => Finset.prod_ne_zero_iff.1 ((hO v).1 core_arithmetic_eq_lem_15176).2 _ hc₀
  obtain ⟨P, hP⟩ := IsConvexMeasureExistsPred82 ⟨_, h_step_hyp_41694 _ h_mem_hyp_552⟩
  obtain ⟨k, hk⟩ := (matrix_linear_le_lem_562 g r M c 𝒯 hG).1 (none, c₀) (mvpolyPolySuppDef_10 MatrixLinearNs2180) (hU.mem _ (h_step_hyp_41694 _ h_mem_hyp_552)) (coeff_ne_zero_of_val_lem _ (h_step_hyp_41694 _ h_mem_hyp_552))
  have hk' : Function.Injective (fderiv ℂ (fun y p => U.x y (some (k p))) (mvpolyPolySuppDef_10 MatrixLinearNs2180)) := by rw [hx]; exact hk
  obtain ⟨complex_analytic_eq_lem_858, -, 𝓗, hH, -, -, matrix_linear_eq_lem_10524, -⟩ := IsMatrixLinearLePred76 g r
  let φ : complexAnalyticDef_90 (g + r) → ℂ := fun v => f (sym v) / co M (sym v) (none, c₀) ^ e
  have h_step_hyp_52698 : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v' = U.x v → φ v' = φ v := fun v core_arithmetic_eq_lem_15176 v' hv' h => by
    have h1 := coeff_ne_zero_of_val_lem v core_arithmetic_eq_lem_15176
    have h2 := coeff_ne_zero_of_val_lem v' hv'
    have := hinv _ (hU.mem v core_arithmetic_eq_lem_15176) _ (hU.mem v' hv') (co M (sym v') (none, c₀) / co M (sym v) (none, c₀))
      (funext fun j => by
        have h3 : co M (sym v') j / _ = co M (sym v) j / _ := congrFun ((hxp v').symm.trans (h.trans (hxp v))) (some j)
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← h3, div_mul_cancel₀ _ h2])
    simp only [φ, this, div_pow]
    field_simp
  have h_ne_zero_hyp_1272 := diff_det_deriv_eq_lem _ (fun v => f (sym v)) _ complex_analytic_eq_lem_858 (DifferentiableOn.comp (f := fun v i j => sym v i j) hd
    (fun v _ => (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      (cont_lt_lem_4 analyticAt_id i j).differentiableAt).differentiableWithinAt) fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176)
  have hφ : AnalyticOnNhd ℂ φ U.Ω := fun v core_arithmetic_eq_lem_15176 => (h_ne_zero_hyp_1272 v (hU.mem v core_arithmetic_eq_lem_15176)).div
    ((((hH _).1 (matrix_linear_eq_lem_10524 M _)).1 v (hU.mem v core_arithmetic_eq_lem_15176)).pow e) (pow_ne_zero _ (coeff_ne_zero_of_val_lem v core_arithmetic_eq_lem_15176))
  have h_eq_hyp_1204 : ArtinGaloisNs2378 U φ := complex_analytic_prop_of_norm_lem |C| ((𝒰.card + 1) * 4 ^ g * N + e) (abs_nonneg _) fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨h1, h2⟩ := card_norm_le_lem_34 hc₀ ((hO v).1 core_arithmetic_eq_lem_15176)
    rw [← hxp] at h1 h2
    obtain ⟨T, hT, hT'⟩ := h_eq_hyp_6070.1
    set R := 2 + ‖U.x v‖ with hR
    have h_le_hyp_668 : 2 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
    have h3 := hgr _ (hU.mem v core_arithmetic_eq_lem_15176) T hT (R ^ ((𝒰.card + 1) * 4 ^ g))
      (h_le_hyp_668.trans (le_self_pow₀ (by linarith) (by positivity))) (by
        rw [pow_mul, ← hG.base.card T hT, norm_prod, ← Finset.prod_const, ← Finset.prod_const,
          ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => h2 _ (hT' j hj)) (fun o => by
        obtain ⟨j, hj⟩ := h_eq_hyp_6070.2 o
        exact (h2 _ hj).trans (mul_le_mul (pow_le_pow_right₀ (by linarith) (Nat.le_mul_of_pos_right _ (by positivity)))
          (norm_le_pi_norm (fun c => co M (sym v) (o, c)) j) (norm_nonneg _) (by positivity)))
    simp only [φ]
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (coeff_ne_zero_of_val_lem v core_arithmetic_eq_lem_15176)) e), pow_add, pow_mul R _ N,
      ← mul_assoc, mul_assoc _ (R ^ e), ← mul_pow]
    exact h3.trans (by gcongr; exact le_abs_self _)
  obtain ⟨halg, h_step_hyp_4280⟩ := complex_analytic_eq_of_analytic_deriv_lem _ _ U P (fun p => some (k p)) hP hU.conn
  have h_eq_hyp_890 : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (complexAnalyticDef_36 γ v) = φ v := fun γ hγ v core_arithmetic_eq_lem_15176 =>
    h_step_hyp_52698 v core_arithmetic_eq_lem_15176 _ (U.schemes_curves_eq_lem_248 γ hγ v core_arithmetic_eq_lem_15176).1 (U.schemes_curves_eq_lem_248 γ hγ v core_arithmetic_eq_lem_15176).2
  obtain ⟨U', -, h_step_hyp_31450, hx'⟩ := complex_analytic_eq_lem_430 _ _ Unit U (fun _ => 1) (fun v _ => φ v) analyticOnNhd_const
    (fun v core_arithmetic_eq_lem_15176 => analyticAt_pi_iff.2 fun _ => hφ v core_arithmetic_eq_lem_15176.1) fun γ hγ v core_arithmetic_eq_lem_15176 _ => ⟨rfl, funext fun _ => h_eq_hyp_890 γ hγ v core_arithmetic_eq_lem_15176⟩
  have h_step_hyp_26850 : U'.Ω = U.Ω := by rw [h_step_hyp_31450]; simp
  obtain ⟨P', -, hP'⟩ := complex_analytic_exists_of_deriv_inj_lem _ _ U' (fun p => .inl (some (k p))) (h_step_hyp_26850 ▸ hU.conn)
    ⟨mvpolyPolySuppDef_10 MatrixLinearNs2180, h_step_hyp_26850 ▸ h_step_hyp_41694 _ h_mem_hyp_552, by rw [hx']; exact hk'⟩ (by
      rw [h_step_hyp_26850, hx']
      rintro (j | _ | j)
      · exact halg j
      · exact ((n0 _ _ U.Ω _).2.1 1).congr fun _ _ => by simp
      · exact h_step_hyp_4280 _ (h_step_hyp_41694 _ h_mem_hyp_552) hk' φ hφ h_eq_hyp_890 h_eq_hyp_1204)
  rw [h_step_hyp_26850, hx'] at hP'
  let ζ : Option Unit → ℂ := fun o => o.elim 1⁻¹ fun _ => 0
  have hz : Sum.elim (U.x (mvpolyPolySuppDef_10 MatrixLinearNs2180)) ζ ∉ MvPolynomial.zeroLocus ℂ P' := by
    rw [hP']
    rintro ⟨v, core_arithmetic_eq_lem_15176, h⟩
    have h1 : φ v = 0 := congrFun h (.inr (some ()))
    rw [h_step_hyp_52698 _ (h_step_hyp_41694 _ h_mem_hyp_552) v core_arithmetic_eq_lem_15176 (funext fun j => congrFun h (.inl j))] at h1
    simp only [φ, matrix_eq_lem_2478 val_fld_2864.1] at h1
    exact div_ne_zero hf (pow_ne_zero _ ((h𝒰 _).1 hc₀)) h1
  obtain ⟨Q, hQ, h_ne_zero_hyp_604⟩ : ∃ Q ∈ P', MvPolynomial.aeval (Sum.elim (U.x (mvpolyPolySuppDef_10 MatrixLinearNs2180)) ζ) Q ≠ 0 := by
    by_contra h
    exact hz fun Q hQ => by_contra fun h1 => h ⟨Q, hQ, h1⟩
  have hq : ∀ y, MvPolynomial.eval y (MvPolynomial.aeval (Sum.elim MvPolynomial.X fun o => MvPolynomial.C (ζ o)) Q) =
      MvPolynomial.aeval (Sum.elim y ζ) Q := fun y => by
    rw [← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext j
    rcases j with j | j <;> simp
  obtain ⟨Φ, hΦ, h_step_hyp_7622⟩ := (linear_recurrence_iff_lem_14 _ _ (absDef_574 g r) (co M) 𝒰 _ hc₀).1
    (MvPolynomial.aeval (Sum.elim MvPolynomial.X fun o => MvPolynomial.C (ζ o)) Q)
  refine (h_step_hyp_7622 MatrixLinearNs2180 val_fld_2864).2 ⟨h_mem_hyp_552, by rwa [hq, ← matrix_eq_lem_2478 val_fld_2864.1, ← hxp]⟩ (core_arithmetic_eq_lem_7230 Φ ⟨hΦ, fun T hT h0 => by_contra fun h1 => ?_⟩)
  obtain ⟨h2, h3⟩ := (h_step_hyp_7622 T hT).1 h1
  rw [hq, ← matrix_eq_lem_2478 hT.1, ← hxp] at h3
  refine h3 ((hP' ▸ ⟨mvpolyPolySuppDef_10 T, h_step_hyp_41694 T h2, ?_⟩ : _ ∈ MvPolynomial.zeroLocus ℂ P') Q hQ)
  simp only [φ, matrix_eq_lem_2478 hT.1, h0, zero_div]
  rfl

theorem matrix_linear_eq_lem_7618 {g r : ℕ} (M : ℕ) (T : ArtinGaloisNs1088 (g + r)) (c : MatrixLinearNs1568 g M) : co M T (none, c) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) c := by
  unfold co matrix_linear_ne_zero_lem_22 matrix_linear_eq_zero_of_mvpoly_poly_lem_124 mvpolyPolyDef_720
  refine tsum_congr fun n => ?_
  simp [dotProduct, mulVec, Fin.sum_univ_add, tau_2]

theorem complex_analytic_eq_lem_362 : IsComplexAnalyticEqPred194 := by
  intro good _ coreArithmeticDef_2492 val_fld_3542 IsMatrixLinearLePred76 matrix_linear_le_lem_562 h_step_hyp_2760 h_step_hyp_3256 matrix_linear_mem_lem_2754 h_step_hyp_37036 complex_analytic_eq_lem_332 complex_analytic_exists_of_deriv_inj_lem g
  classical
  obtain ⟨M₀, prop_fld_1538, h_step_hyp_24042⟩ := good g
  refine ⟨M₀, prop_fld_1538, fun M hM hd r c₀ => ⟨M * M, Nat.mul_pos hM hM, dvd_mul_right _ _, ?_⟩⟩
  obtain ⟨c, 𝒯, hG⟩ := h_step_hyp_24042 M hM hd
  obtain ⟨c', h_step_hyp_59978, hG'⟩ := h_step_hyp_24042 (M * M) (Nat.mul_pos hM hM) (hd.mul_right M)
  have h_ne_hyp_404 : 2 ∣ M := (show 2 ∣ 4 by norm_num).trans hG.polynomial_rings_prop_lem_952.2.1
  let up : tensorLiouvilleDef_74 g r M → tensorLiouvilleDef_74 g r (M * M) := fun k => (k.1, fun i => ⟨k.2 i * M, Nat.mul_lt_mul_of_pos_right (k.2 i).2 hM⟩)
  have mvpoly_poly_ideal_exists_lem_42 : ∀ T k, co (M * M) T (up k) = co M T k := fun T k => by
    have : ∀ n : ℕ, ((n * M : ℕ) : ℚ) / ((M * M : ℕ) : ℚ) = (n : ℚ) / M := fun n => by
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 hM.ne')]
    simp only [co, up, this]
  obtain ⟨-, -, 𝓗, hH, -, -, matrix_linear_eq_lem_10524, hpure⟩ := IsMatrixLinearLePred76 g r
  let Ok : Finset (tensorLiouvilleDef_74 g r (M * M)) × (complexAnalyticDef_106 (g + r) → tensorLiouvilleDef_74 g r M) × MatrixLinearNs1568 g M × (Fin g → MatrixLinearNs1568 g M) × (Fin r → MatrixLinearNs1568 g M) →
      complexAnalyticDef_90 (g + r) → Prop := fun i v => (ContainsSpecialLinear h_step_hyp_59978 i.1 ∧ up c₀ ∈ i.1 ∧ up (none, i.2.2.1) ∈ i.1) ∧
    sym v ∈ absProdDef (absDef_574 g r) (co (M * M)) i.1 ∧ (ArtinGaloisNs1126 M i.2.2.1 i.2.2.2.1 i.2.2.2.2 v).det ≠ 0 ∧
      Function.Injective (fderiv ℂ (fun y p => F.linear_recurrence_le_lem (co M) c₀ (sym y) (i.2.1 p)) v)
  have key : ∀ i : {i // ∃ v, Ok i v}, ∃ X : ComplexAnalyticNs30 g r M (M * M) c₀, ∀ v, Ok i.1 v → v ∈ X.U.Ω := by
    rintro ⟨⟨𝒰, f, θ, y, k⟩, v1, ⟨h_eq_hyp_6070, hc₀, hθ⟩, hv1⟩
    obtain ⟨U, h_le_hyp_13870, hU, IsConvexMeasureExistsPred82⟩ := (matrix_linear_le_lem_562 g r _ c' h_step_hyp_59978 hG').2 𝒰 h_eq_hyp_6070 _ hc₀
    obtain ⟨𝓜, absDef_164, hinv, h_eq_hyp_1204, hM'⟩ := h_step_hyp_2760 g r _ c' h_step_hyp_59978 hG' 𝒰 h_eq_hyp_6070 _ hc₀ U h_le_hyp_13870 hU
    obtain ⟨hΓ, h_step_hyp_61992, hx⟩ := h_le_hyp_13870
    have hO : ∀ v, v ∈ U.Ω ↔ sym v ∈ absProdDef (absDef_574 g r) (co (M * M)) 𝒰 := fun v => by rw [h_step_hyp_61992]; rfl
    have hxr : ∀ v j, U.x v (some (up j)) = F.linear_recurrence_le_lem (co M) c₀ (sym v) j := fun v j => by
      rw [hx]
      simp only [cardProdDef, Option.elim, F.linear_recurrence_le_lem, mvpoly_poly_ideal_exists_lem_42]
    have coeff_ne_zero_of_val_lem : ∀ v ∈ U.Ω, ∀ j, up j ∈ 𝒰 → co M (sym v) j ≠ 0 := fun v core_arithmetic_eq_lem_15176 j hj =>
      mvpoly_poly_ideal_exists_lem_42 _ _ ▸ Finset.prod_ne_zero_iff.1 ((hO v).1 core_arithmetic_eq_lem_15176).2 _ hj
    have h_ne_zero_hyp_2022 : ∀ v ∈ U.Ω, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (sym v)) θ ≠ 0 := fun v core_arithmetic_eq_lem_15176 => matrix_linear_eq_lem_7618 M _ θ ▸ coeff_ne_zero_of_val_lem v core_arithmetic_eq_lem_15176 _ hθ
    obtain ⟨P, hP⟩ := IsConvexMeasureExistsPred82 ⟨v1, (hO _).2 hv1.1⟩
    have h_step_hyp_568 := hM' P (fun p => up (f p)) hP ⟨v1, (hO _).2 hv1.1, by simpa only [hxr] using hv1.2.2⟩
    have h_step_hyp_23456 := hinv _ hθ
    simp only [mvpoly_poly_ideal_exists_lem_42] at h_step_hyp_23456
    obtain ⟨h_step_hyp_28838, -, n, hn, hw⟩ := matrix_linear_mem_lem_2754 g r M _ c' h_step_hyp_59978 hG' hM h_ne_hyp_404 (by rw [sq]) θ y k
    obtain ⟨δ, hδ, h_step_hyp_21936, prop_fld_1244, hC⟩ := h_step_hyp_37036 _ _ U _ 𝓜 h_step_hyp_568 (ArtinGaloisNs1126 M θ y k) (fun v => (co M (sym v) (none, θ))⁻¹ ^ (2 * n)) n hn
      (fun a b => by
        refine Fin.addCases (fun b => ?_) (fun i => ?_) b
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) a
          · have h1 := absDef_164 _ ((hH _).1 (hpure _ ((val_fld_3542 g fun i => ((y b i : ℕ) : ℚ) / M).2 j)))
            have h2 : ∀ v : complexAnalyticDef_90 (g + r), sym (mvpolyPolySuppDef_10 (tau_2 (sym v))) = tau_2 (sym v) := fun v =>
              matrix_eq_lem_2478 (by rw [tau_2, transpose_submatrix, matrix_linear_eq_lem_8988])
            simp only [h2, Rat.cast_div, Rat.cast_natCast] at h1
            simp only [ArtinGaloisNs1126, of_apply, Fin.addCases_left, ← matrix_linear_eq_lem_7618, div_eq_mul_inv (sumDef_598 _ _ _)]
            exact 𝓜.mul_mem h1 h_step_hyp_23456
          · simp only [ArtinGaloisNs1126, of_apply, Fin.addCases_left, Fin.addCases_right]
            exact matrix_mem_lem_250 _
        · simp only [ArtinGaloisNs1126, of_apply, Fin.addCases_right]
          exact h_step_hyp_568.deriv_sum_eq_of_coeff_lem _ (𝓜.mul_mem (absDef_164 _ ((hH _).1 (matrix_linear_eq_lem_10524 M _))) h_step_hyp_23456) _)
      (𝓜.pow_mem h_step_hyp_23456 _) (fun γ hγ => by
        obtain ⟨ε, hε, hl⟩ := h_step_hyp_28838 γ (hΓ ▸ hγ)
        refine ⟨ε, hε, fun v core_arithmetic_eq_lem_15176 => ⟨hl v (hU.mem v core_arithmetic_eq_lem_15176) (h_ne_zero_hyp_2022 v core_arithmetic_eq_lem_15176), ?_⟩⟩
        have h5 := hw γ (hΓ ▸ hγ) v (hU.mem v core_arithmetic_eq_lem_15176)
        have core_arithmetic_eq_lem_23628 := U.schemes_curves_eq_lem_3268 γ hγ v core_arithmetic_eq_lem_15176
        have h7 := h_ne_zero_hyp_2022 v core_arithmetic_eq_lem_15176
        simp only [matrix_linear_eq_lem_7618]
        rw [inv_pow, inv_pow, h5]
        field_simp)
    have h_step_hyp_7150 : ∀ v, Ok (𝒰, f, θ, y, k) v → v ∈ U.Ω ∧ δ v ≠ 0 := fun v h =>
      ⟨(hO _).2 h.2.1, prop_fld_1244 v ((hO _).2 h.2.1) h.2.2.1 (pow_ne_zero _ (inv_ne_zero (coeff_ne_zero_of_val_lem v ((hO _).2 h.2.1) _ hθ)))
        (by simpa only [hxr] using h.2.2.2)⟩
    obtain ⟨h1, h2⟩ := h_step_hyp_7150 v1 ⟨⟨h_eq_hyp_6070, hc₀, hθ⟩, hv1⟩
    obtain ⟨C, hCf, h_step_hyp_21702, h_log_le_hyp_870, h_step_hyp_55322, h_step_hyp_44032⟩ := hC v1 h1 h2
    obtain ⟨n', U', C', ι, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972, h_eq_hyp_5750, witt_subspace_eq_lem_2668⟩ := complex_analytic_eq_lem_332 _ _ U v1 C δ (h_step_hyp_568.matrix_linear_eq_lem_6810 δ hδ) h_log_le_hyp_870
      (hCf ▸ (h_step_hyp_568.alg δ hδ h_step_hyp_21936).mono C.sub) fun γ hγ v core_arithmetic_eq_lem_15176 => ⟨h_step_hyp_21936 γ hγ v (C.sub core_arithmetic_eq_lem_15176), (h_step_hyp_44032 γ hγ).1 v core_arithmetic_eq_lem_15176⟩
    have hsub : U'.Ω ⊆ U.Ω := e2 ▸ C.sub
    have hnorm : ∀ v, ‖U.x v‖ ≤ ‖U'.x v‖ := fun v =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => h_eq_hyp_5750 v j ▸ norm_le_pi_norm _ _
    have hcon : IsPreconnected U'.Ω := by rw [e2, h_log_le_hyp_870]; exact (h_eq_hyp_1204 δ hδ).2
    have core_arithmetic_eq_lem_7230 : C'.W = U'.Ω := matrix_linear_eq_lem_9940.trans e2.symm
    obtain ⟨P', hP'⟩ := complex_analytic_exists_of_deriv_inj_lem _ _ U' C'.f hcon ⟨v1, C'.sub C'.mem, C'.artin_galois_eq_lem_7100 v1 C'.mem⟩ (core_arithmetic_eq_lem_7230 ▸ C'.abs_eq_lem_1334)
    refine ⟨⟨n', U', v1, C', P', fun j => ι (some (up j)), ⟨e1 ▸ hU.prop_fld_1120, fun v core_arithmetic_eq_lem_15176 => hU.mem v (hsub core_arithmetic_eq_lem_15176), ?_,
      fun v core_arithmetic_eq_lem_15176 v' hv' h => e1 ▸ hU.sep v (hsub core_arithmetic_eq_lem_15176) v' (hsub hv') (funext fun j => by rw [← h_eq_hyp_5750, ← h_eq_hyp_5750, h]), hcon⟩,
      ⟨⟨core_arithmetic_eq_lem_7230, matrix_linear_eq_lem_662.trans h_step_hyp_21702⟩, fun γ hγ => ?_, fun i j β hβ => ?_, fun a i j => (witt_subspace_eq_lem_2668 a i j).imp fun _ h v _ => h v⟩, hP',
      e1.trans hΓ, fun v core_arithmetic_eq_lem_15176 => ⟨coeff_ne_zero_of_val_lem v (hsub core_arithmetic_eq_lem_15176) _ hc₀, fun j => (h_eq_hyp_5750 v _).trans (hxr v j)⟩,
      fun p => ⟨f p, by rw [core_arithmetic_eq_lem_18972, hCf]; rfl⟩⟩, fun v h => ?_⟩
    · obtain ⟨K, hK⟩ := hU.submodule_mem_lem_284
      refine ⟨|K|, fun v core_arithmetic_eq_lem_15176 i j => (hK v (hsub core_arithmetic_eq_lem_15176) i j).trans ?_⟩
      have := norm_nonneg (U.x v)
      exact mul_le_mul (le_abs_self _) (Real.log_le_log (by positivity) (by linarith [hnorm v]))
        (Real.log_nonneg (by linarith)) (abs_nonneg _)
    · rw [matrix_linear_eq_lem_8308]
      exact (h_step_hyp_44032 γ (e1 ▸ hγ)).2.imp fun ε h => ⟨h.1, fun v core_arithmetic_eq_lem_15176 => h.2 v (hsub core_arithmetic_eq_lem_15176)⟩
    · rw [matrix_linear_eq_lem_8308]
      exact (h_eq_hyp_1204 _ (h_step_hyp_55322 i j)).1 β ⟨hβ.1, fun u hu => hsub (hβ.2.1 hu),
        hβ.2.2.imp fun K hK u hu => (hnorm _).trans (hK u hu)⟩
    · show v ∈ U'.Ω
      rw [e2, h_log_le_hyp_870]
      exact h_step_hyp_7150 v h
  choose X hX using key
  refine ⟨Set.range X, Set.finite_range X, fun v core_arithmetic_eq_lem_15176 h0 => ?_⟩
  obtain ⟨𝒰, h_eq_hyp_6070, h𝒰⟩ := complex_analytic_iff_lem_4 ((coreArithmeticDef_2492 g r _ c' h_step_hyp_59978 hG').off _ core_arithmetic_eq_lem_15176)
  obtain ⟨f, hf⟩ := (matrix_linear_le_lem_562 g r M c 𝒯 hG).1 c₀ v core_arithmetic_eq_lem_15176 h0
  choose k hk using ((coreArithmeticDef_2492 g r M c 𝒯 hG).off _ core_arithmetic_eq_lem_15176).2
  have h2 : sym (mvpolyPolySuppDef_10 (tau_2 (sym v))) = tau_2 (sym v) := matrix_eq_lem_2478 core_arithmetic_eq_lem_15176.2.1
  obtain ⟨y, hy⟩ := (h_step_hyp_3256 g M hM h_ne_hyp_404).1 (mvpolyPolySuppDef_10 (tau_2 (sym v))) (by show sym _ ∈ absDef_314 g; rw [h2]; exact core_arithmetic_eq_lem_15176.2)
  rw [h2] at hy
  have h_step_hyp_7150 : Ok (𝒰, f, k none, y, fun i => k (some ⟨(i, i), le_rfl⟩)) v :=
    ⟨⟨h_eq_hyp_6070, (h𝒰 _).2 (by rwa [mvpoly_poly_ideal_exists_lem_42]), (h𝒰 _).2 (by rw [mvpoly_poly_ideal_exists_lem_42]; exact hk none)⟩,
      ⟨core_arithmetic_eq_lem_15176, Finset.prod_ne_zero_iff.2 fun j hj => (h𝒰 j).1 hj⟩,
      (matrix_linear_mem_lem_2754 g r M _ c' h_step_hyp_59978 hG' hM h_ne_hyp_404 (by rw [sq]) _ y _).2.1 v core_arithmetic_eq_lem_15176 (matrix_linear_eq_lem_7618 M _ _ ▸ hk none) (fun i => hk _) hy, hf⟩
  exact ⟨_, ⟨⟨_, v, h_step_hyp_7150⟩, rfl⟩, hX _ v h_step_hyp_7150⟩

end OptimalSubvarieties.MatrixLinearNs1428
