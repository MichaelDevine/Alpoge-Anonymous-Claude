import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsEqPart7
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
variable {g : ℕ}

theorem analytic_abs_eq_lem {d : Type} [Fintype d] (r : ℝ) (y : d → ℂ) (D : Set ℂ) : AnalyticOnNhd ℂ (convex_measure_eq_lem_4730 r y) D := by
  refine analyticOnNhd_pi_iff.2 ?_
  rintro (_ | i)
  · exact analyticOnNhd_const.mul (analyticOnNhd_const.mul analyticOnNhd_id).cexp
  · exact analyticOnNhd_const

theorem abs_mem_lem_12 {d : Type} (r : ℝ) (y : d → ℂ) (u : ℂ) (m : ℕ) : convex_measure_eq_lem_4730 r y (u + m) = convex_measure_eq_lem_4730 r y u := by
  funext i
  rcases i with _ | i
  · change (r : ℂ) * ex (u + m) = r * ex u
    unfold ex
    rw [mul_add, Complex.exp_add, mul_comm _ (m : ℂ), Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  · rfl

theorem matrix_det_prod_eq_lem_48 (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) {e : Type} (γ δ : IsMultiplicativeSpectrumPoint g) (q : TensorLiouvilleUltraNs g e) (hq : q.1 ∈ ArtinGaloisNs2080 g) :
    IsAbsEqPred26 (γ * δ) q = IsAbsEqPred26 γ (IsAbsEqPred26 δ q) := Prod.ext (((core_arithmetic_eq_lem_9840 g).2.2.2 δ _ hq).2.2.2 γ) rfl

theorem complex_analytic_mem_lem_64 (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) {e : Type} (γ : IsMultiplicativeSpectrumPoint g) (q : TensorLiouvilleUltraNs g e) (hq : q.1 ∈ ArtinGaloisNs2080 g) : IsAbsEqPred26 γ⁻¹ (IsAbsEqPred26 γ q) = q := by
  rw [← matrix_det_prod_eq_lem_48 core_arithmetic_eq_lem_9840 _ _ _ hq, inv_mul_cancel]
  exact Prod.ext ((core_arithmetic_eq_lem_9840 g).2.2.1 _ hq) rfl

theorem complex_analytic_mem_lem_108 (u : ℂ) (hu : u ∈ MatrixLinearNs4) (m : ℕ) : u + m ∈ MatrixLinearNs4 := by simpa [MatrixLinearNs4] using hu
theorem analytic_mem_lem_2 : I ∈ MatrixLinearNs4 := by simp [MatrixLinearNs4]

theorem analytic_eq_lem_42 {e : Type} [Fintype e] {β : ℂ → TensorLiouvilleUltraNs g e} {D : Set ℂ} (h : AnalyticOnNhd ℂ β D) :
    AnalyticOnNhd ℂ (fun u => (β u).1) D := fun u hu => analyticAt_fst.comp (h u hu)

theorem matrix_linear_le_of_matrix_lem_2 : IsComplexAnalyticEqPred74 := by
  classical
  intro core_arithmetic_eq_lem_9840 prop_fld_68 analytic_eq_lem_38 uniq g d e _ _ h S Γ X r y hS hH hO coeff_ne_zero_of_val_lem
  have hact : ∀ β, MatrixLinearNs118 S r y β → ∀ γ ∈ Γ, MatrixLinearNs118 S r y fun u => IsAbsEqPred26 γ (β u) := fun β hβ γ hγ =>
    ⟨(((prop_fld_68 g).2.2 γ).1.comp (analytic_eq_lem_42 hβ.1) fun u hu => hH _ (hβ.2 u hu)).prod
      fun u hu => analyticAt_snd.comp (hβ.1 u hu), fun u hu => hS.schemes_curves_eq_lem_248 γ hγ _ (hβ.2 u hu)⟩
  have heq : ∀ β β', MatrixLinearNs118 S r y β → MatrixLinearNs118 S r y β' → ∀ u ∈ MatrixLinearNs4, β u = β' u → Set.EqOn β β' MatrixLinearNs4 :=
    fun β β' h1 h2 => uniq g _ e h S Γ hS ℂ MatrixLinearNs4 (convex_measure_eq_lem_4730 r y) β β' (convex_halfSpace_im_gt 0).isPreconnected
      (analytic_abs_eq_lem r y MatrixLinearNs4).continuousOn h1.1.continuousOn h2.1.continuousOn fun u hu => ⟨h1.2 u hu, h2.2 u hu⟩
  refine ⟨fun u hu q hq => ?_, fun β hβ => ⟨fun β' hβ' γ hγ e0 => heq _ _ hβ' (hact β hβ γ hγ) I analytic_mem_lem_2 e0, ?_⟩⟩
  · obtain ⟨β, h1, h2, h3⟩ := analytic_eq_lem_38 g _ e h S Γ hS _ (analytic_abs_eq_lem r y MatrixLinearNs4) coeff_ne_zero_of_val_lem u hu q hq
    exact ⟨β, ⟨h1, h3⟩, h2⟩
  obtain ⟨T, hT, -, core_arithmetic_eq_lem_7230⟩ := hO (convex_measure_eq_lem_4730 r y I)
  have h1 : ∀ j : ℕ, ∃ γ ∈ Γ, IsAbsEqPred26 γ (β (I + j)) ∈ T := fun j =>
    core_arithmetic_eq_lem_7230 _ (by rw [← abs_mem_lem_12 r y I j]; exact hβ.2 _ (complex_analytic_mem_lem_108 _ analytic_mem_lem_2 j))
  choose γ hγ hm using h1
  have key : ∀ j m : ℕ, IsAbsEqPred26 (γ j) (β (I + j)) = IsAbsEqPred26 (γ (j + m)) (β (I + (j + m : ℕ))) →
      ∀ u ∈ MatrixLinearNs4, β (u + m) = IsAbsEqPred26 ((γ (j + m))⁻¹ * γ j) (β u) := by
    intro j m e0
    refine heq (fun u => β (u + m)) _ ⟨hβ.1.comp (analyticOnNhd_id.add analyticOnNhd_const) fun u hu => complex_analytic_mem_lem_108 u hu m,
      fun u hu => by rw [← abs_mem_lem_12 r y u m]; exact hβ.2 _ (complex_analytic_mem_lem_108 u hu m)⟩
      (hact β hβ _ (Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _))) (I + j) (complex_analytic_mem_lem_108 _ analytic_mem_lem_2 j) ?_
    rw [matrix_det_prod_eq_lem_48 core_arithmetic_eq_lem_9840 _ _ _ (hH _ (hβ.2 _ (complex_analytic_mem_lem_108 _ analytic_mem_lem_2 j))), e0, complex_analytic_mem_lem_64 core_arithmetic_eq_lem_9840 _ _ (hH _ (hβ.2 _ (complex_analytic_mem_lem_108 _ analytic_mem_lem_2 _))),
      Nat.cast_add, add_assoc]
  have fin : ∀ j k : ℕ, j < k → k < T.card + 1 → IsAbsEqPred26 (γ j) (β (I + j)) = IsAbsEqPred26 (γ k) (β (I + k)) →
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ MatrixLinearNs4, β (u + m) = IsAbsEqPred26 T (β u) := by
    intro j k hjk hk e0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
    exact ⟨m, _, Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _), by omega,
      le_trans (Nat.cast_le.2 (by omega)) hT, key j m e0⟩
  obtain ⟨j, hj, k, hk, hjk, e0⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (T.card + 1)) (t := T) (by simp) (f := fun j : ℕ => IsAbsEqPred26 (γ j) (β (I + j))) fun j _ => hm j
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · exact fin j k h1 (Finset.mem_range.1 hk) e0
  · exact fin k j h1 (Finset.mem_range.1 hj) e0.symm

theorem sum_ne_zero_of_abs_lem : IsComplexAnalyticEqPred26 := by
  intro _ prop_fld_68 matrix_linear_eq_lem_2406 _ g d e _ _ h S Γ b hS hH hb
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hS.loc b hb
  refine ⟨r / 2, by positivity, fun w hw q hq => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e0⟩ := h2 _ hq (ball_subset_ball (by linarith) hw)
  obtain ⟨han, core_arithmetic_prop_lem_2620⟩ := h1 σ hσ
  have hl : ∀ t ∈ ball (0 : ℂ) 2, b + t • (w - b) ∈ ball b r := by
    intro t ht
    have a1 : ‖t‖ < 2 := by simpa using ht
    have a2 : ‖w - b‖ < r / 2 := by simpa [dist_eq_norm] using hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg (w - b)]
  have hf : AnalyticOnNhd ℂ (fun t : ℂ => σ (b + t • (w - b))) (ball 0 2) :=
    han.comp (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)) hl
  have h_step_hyp_7150 : MatrixLinearNs2678.IsAnalyticLtPred ⟨0, 2, fun t => complexAnalyticDef_36 γ (σ (b + t • (w - b))).1⟩ :=
    ⟨two_pos, ((prop_fld_68 g).2.2 γ).1.comp (analytic_eq_lem_42 hf) fun t ht => hH _ (core_arithmetic_prop_lem_2620 _ (hl t ht)),
      fun t ht => hH _ (hS.schemes_curves_eq_lem_248 γ hγ _ (core_arithmetic_prop_lem_2620 _ (hl t ht)))⟩
  have := matrix_linear_eq_lem_2406 g _ h_step_hyp_7150 1 (by simp)
  simp only [sub_zero, norm_one, zero_smul, add_zero, one_smul, add_sub_cancel] at this
  refine ⟨IsAbsEqPred26 γ (σ b), hS.schemes_curves_eq_lem_248 γ hγ _ (core_arithmetic_prop_lem_2620 b (mem_ball_self hr)), ?_⟩
  have e1 : q = IsAbsEqPred26 γ (σ w) := e0
  rw [e1]
  norm_num at this
  exact this

end MatrixLinearNs2372.ComplexAnalyticNs108
