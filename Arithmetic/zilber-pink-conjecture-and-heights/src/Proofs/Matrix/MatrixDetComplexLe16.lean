import Mathlib
import Proofs.Matrix.MatrixTraceComplex7
import Proofs.Convex.ConvexMvpolyMatrix7
import Proofs.Matrix.MatrixDetSubalgebra
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475.aux_sym_3340
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
variable {G g r : ℕ}

theorem le_of_matrix_lem_155 {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) {c t : ℝ} (h : ∀ i j, |Y⁻¹ i j| ≤ c) (ht : g * c < t)
    (h0 : 0 < t) (m : Fin g → ℝ) : m ⬝ᵥ m ≤ t * (m ⬝ᵥ Y *ᵥ m) := by
  have hs : Yᵀ = Y := hY.1
  have a1 := aux_sym_94 (S := -Y⁻¹) (IsSymm.neg hY.inv.1) (fun i j => by rw [Matrix.neg_apply, abs_neg]; exact h i j) ht
  have a2 := ((hY.inv.posSemidef.conjTranspose_mul_mul_same (t • Y - 1)).add a1.posSemidef).dotProduct_mulVec_nonneg m
  rw [conjTranspose_eq_transpose_of_trivial, show (t • Y - 1)ᵀ * Y⁻¹ * (t • Y - 1) + (-Y⁻¹ + t • 1) = t • (t • Y - 1) by
    simp only [transpose_sub, transpose_smul, transpose_one, hs, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, mul_nonsing_inv _ hY.det_pos.ne'.isUnit,
      nonsing_inv_mul _ hY.det_pos.ne'.isUnit]
    module, star_trivial, smul_mulVec, dotProduct_smul, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
    one_mulVec] at a2
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right a2 h0 |> fun h => h)

theorem aux_lem_25290 : auxDef_1841 := by
  rintro aux_sym_9946 aux_sym_3657 g r m _ U H β ⟨hβ, h_step_54887, C₂, h2⟩
  obtain ⟨C₁, h1⟩ := H.aux_sym_6938
  have hm := fun u hu => H.mem _ (h_step_54887 (x := u) hu)
  obtain ⟨C, aux_sym_9176, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ AuxNs14, ∀ i j, |(aux_sym_9323 (sym (β u)) i j).im| ≤ C * (1 + u.im) := by
    have aux_sym_7933 : 0 ≤ Real.log (2 + |C₂|) := Real.log_nonneg (by linarith [abs_nonneg C₂])
    refine ⟨|C₁| * (Real.log (2 + |C₂|) + |C₂|), by positivity, fun u hu i j => (h1 _ (h_step_54887 hu) i j).trans ?_⟩
    have h0 : 0 < u.im := hu
    rw [mul_assoc]
    refine mul_le_mul (le_abs_self _) ?_ (Real.log_nonneg (by linarith [norm_nonneg (U.x (β u))])) (abs_nonneg _)
    have a1 : 1 ≤ Real.exp (|C₂| * u.im) := Real.one_le_exp (by positivity)
    have a2 := (h2 u hu).trans (mul_le_mul (le_abs_self _) (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (le_abs_self C₂) h0.le)) (Real.exp_pos _).le (abs_nonneg _))
    have a3 := Real.log_le_log (x := 2 + ‖U.x (β u)‖) (y := (2 + |C₂|) * Real.exp (|C₂| * u.im)) (by positivity) (by linarith)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at a3
    nlinarith [mul_nonneg aux_sym_7933 h0.le, abs_nonneg C₂]
  obtain ⟨N, w, a1, a2⟩ := shift aux_sym_9946 hβ hm hC
  obtain ⟨C', hC'⟩ := aux_sym_3657 _ _ a1 fun u hu => (a2 u hu).1
  have hs : ∀ u ∈ AuxNs14, aux_sym_1184 (aux_sym_358 (sym (β u))) ∈ aux_sym_7103 g := fun u hu =>
    show sym _ ∈ aux_sym_5808 g from (aux_eq_lem_13595 (aux_lem_3243 _)).symm ▸ (hm u hu).2
  obtain ⟨C'', hC''⟩ := aux_sym_3657 g (fun u => aux_sym_1184 (aux_sym_358 (sym (β u)))) (fun u hu => (complex_analytic_lem_19 _).comp (hβ u hu)) hs
  obtain ⟨K, aux_sym_5336, aux_sym_5555, aux_sym_9236, aux_sym_4183, aux_sym_7150⟩ : ∃ K : ℝ, 1 ≤ K ∧ 2 * C ≤ K ∧ |C'| * 5 + |N| * 3 * ‖w‖ ≤ K ∧ |C''| * 5 ≤ K ∧
      g * (|C''| * 5) < K := by
    have aux_sym_8407 : 0 ≤ |C'| * 5 + |N| * 3 * ‖w‖ := by positivity
    have aux_sym_6691 : 0 ≤ |C''| * 5 := by positivity
    have aux_sym_5404 : 0 ≤ g * (|C''| * 5) := by positivity
    refine ⟨1 + 2 * C + (|C'| * 5 + |N| * 3 * ‖w‖) + |C''| * 5 + g * (|C''| * 5), ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨K, aux_sym_5336, fun u hx hy => ?_⟩
  have h0 : 0 < u.im := by linarith
  have hu : u ∈ AuxNs14 := h0
  have aux_sym_8407 : u.im ≤ Real.exp (K * u.im) := by nlinarith [Real.add_one_le_exp (K * u.im)]
  have aux_sym_3389 := Real.exp_pos (K * u.im)
  have aux_sym_6691 : aux_sym_10288 u ≤ 5 * Real.exp (K * u.im) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left aux_sym_8407 (by norm_num))
    rw [aux_sym_10288, div_le_iff₀ h0, Complex.sq_norm, normSq_apply]
    simp only [add_re, I_re, add_zero, add_im, I_im]
    nlinarith [abs_le.1 hx]
  have aux_sym_5404 : ‖u + I‖ ≤ 3 * Real.exp (K * u.im) := by
    have := norm_add_le u I
    have := norm_le_abs_re_add_abs_im u
    rw [norm_I, abs_of_pos h0] at *
    linarith
  have aux_sym_9087 : ∀ c : ℝ, c * aux_sym_10288 u ≤ |c| * 5 * Real.exp (K * u.im) := fun c => by
    rw [mul_assoc]; exact mul_le_mul (le_abs_self c) aux_sym_6691 (aux_le_lem_2907 hu) (abs_nonneg c)
  refine ⟨⟨fun p => ((hC'' u hu).1 p).trans ((aux_sym_9087 _).trans (mul_le_mul_of_nonneg_right aux_sym_4183 aux_sym_3389.le)),
    le_of_matrix_lem_155 (hs u hu).2 (fun i j => ((hC'' u hu).2 (.inr i) (.inl j)).trans (aux_sym_9087 _)) ?_ (by positivity)⟩,
    fun p => le_trans ?_ (mul_le_mul_of_nonneg_right aux_sym_9236 aux_sym_3389.le), fun i j => ?_⟩
  · rw [← mul_assoc]; exact mul_lt_mul_of_pos_right aux_sym_7150 aux_sym_3389
  · have c1 := ((hC' u hu).1 p).trans (aux_sym_9087 _)
    have c2 := norm_sub_le ((β u + (N * (u + I)) • w) p) (N * (u + I) * w p)
    have aux_sym_10146 := mul_le_mul (mul_le_mul_of_nonneg_left aux_sym_5404 (abs_nonneg N)) (norm_le_pi_norm w p) (norm_nonneg _) (by positivity)
    rw [show (β u + (N * (u + I)) • w) p - N * (u + I) * w p = β u p from add_sub_cancel_right _ _, norm_mul, norm_mul,
      norm_real, Real.norm_eq_abs] at c2
    linarith
  · refine (Real.exp_le_exp.2 ((hC u hu i j).trans (?_ : _ ≤ K * u.im))).trans (le_mul_of_one_le_left aux_sym_3389.le aux_sym_5336)
    nlinarith [mul_nonneg aux_sym_9176 (sub_nonneg.2 hy), mul_nonneg (sub_nonneg.2 aux_sym_5555) h0.le]

theorem aux_sym_198 (τ : aux_sym_3628 g) : (fromRows τ (1 : aux_sym_3628 g))ᴴ * (Matrix.J (Fin g) ℂ * fromRows τ (1 : aux_sym_3628 g)) = τ - τᴴ := by
  rw [Matrix.J, fromBlocks_mul_fromRows, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  simp [sub_eq_neg_add]
theorem aux_lem_16850 (γ : aux_sym_5458 g) {τ τ' D : aux_sym_3628 g} (hτ' : τ'.IsSymm)
    (h : aux_sym_2041 ℂ γ * fromRows τ (1 : aux_sym_3628 g) = fromRows τ' (1 : aux_sym_3628 g) * D) (j : Fin g) : (τ j j).im =
      (fun i => (D i j).re) ⬝ᵥ τ'.map im *ᵥ (fun i => (D i j).re) + (fun i => (D i j).im) ⬝ᵥ τ'.map im *ᵥ fun i => (D i j).im := by
  have e1 : (aux_sym_2041 ℂ γ)ᴴ * Matrix.J (Fin g) ℂ * aux_sym_2041 ℂ γ = Matrix.J (Fin g) ℂ := by
    have aux_sym_5952 : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℂ) = Matrix.J (Fin g) ℂ := by
      ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
    have := congrArg (·.map (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.1 γ.2)
    simp only [Matrix.map_mul, aux_sym_5952] at this
    rw [show (aux_sym_2041 ℂ γ)ᴴ = γ.1ᵀ.map (Int.castRingHom ℂ) by ext i j; simp [aux_sym_2041]]
    exact this
  have e2 : τ - τᴴ = Dᴴ * ((τ' - τ'ᴴ) * D) := by
    rw [← aux_sym_198, ← aux_sym_198, ← e1, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ (aux_sym_2041 ℂ γ)ᴴ, ← conjTranspose_mul, h, e1,
      conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have aux_sym_7858 := congrArg (fun A : aux_sym_3628 g => (A j j).im) e2
  simp only [Matrix.mul_apply, Finset.mul_sum, im_sum, Matrix.sub_apply, conjTranspose_apply, sub_im, star_def, conj_im,
    sub_neg_eq_add] at aux_sym_7858
  refine mul_left_cancel₀ two_ne_zero ?_
  rw [two_mul (τ j j).im, aux_sym_7858]
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib, map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hτ'.apply i k]
  simp only [mul_im, mul_re, sub_re, sub_im, conj_re, conj_im]
  ring

theorem aux_lem_22217 : auxDef_13496 := by
  intro a2 aux_sym_4350 aux_sym_4079 g M 𝒯 hL
  obtain ⟨-, -, -, aux_sym_8036, -, -, h_step_25479, -⟩ := a2 g M 𝒯 hL
  obtain ⟨-, -, c', c, η, hc, hcc, -, h_step_23599, -, hB⟩ := hL
  obtain ⟨C, δ, hδ, h_step_31253⟩ := hB.decay
  refine ⟨1 + g.factorial * c⁻¹ ^ g / δ ^ 2, g, fun v aux_sym_6589 X hX hs => ?_⟩
  obtain ⟨γ, hγ⟩ := h_step_23599 _ aux_sym_6589
  replace hγ := aux_lem_7892 hc hcc hγ
  obtain ⟨-, e1, e2, -⟩ := (aux_sym_4079 g v).2 γ ((aux_sym_4350 g).2.2.2 γ v aux_sym_6589).1
  rw [e1] at e2
  have aux_sym_8407 : ∀ (m : Fin g → ℝ) (i), c ^ 2 * m i ^ 2 ≤ m ⬝ᵥ (aux_sym_47 γ.1 (sym v)).map im *ᵥ m := fun m i => by
    refine le_trans ?_ (hγ.2.2.2.1 m)
    rw [sq c, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (hγ.2.1 i) (sq_nonneg _)).trans (Finset.single_le_sum
      (f := fun i => (aux_sym_47 γ.1 (sym v) i i).im * m i ^ 2) (fun k _ => mul_nonneg (hc.le.trans (hγ.2.1 k)) (sq_nonneg _))
      (Finset.mem_univ i))) hc.le
  have aux_sym_6691 : ∀ i j, ‖den γ.1 (sym v) i j‖ ≤ c⁻¹ * X := fun i j => by
    have a1 := (add_le_add (aux_sym_8407 _ i) (aux_sym_8407 _ i)).trans_eq (aux_lem_16850 γ hγ.1.1 e2 j).symm
    have a2 := (im_le_norm _).trans (hs.1 (aux_sym_9982 j j))
    rw [← aux_eq_lem_7784 v j j] at a2
    rw [le_inv_mul_iff₀ hc]
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    rw [mul_pow, Complex.sq_norm, normSq_apply]
    nlinarith
  have aux_sym_5404 : ‖(den γ.1 (sym v)).det‖ ≤ g.factorial * (c⁻¹ * X) ^ g := by
    have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) aux_sym_6691
    rwa [Fintype.card_fin, nsmul_eq_mul] at this
  obtain ⟨⟨i, hi⟩, -⟩ := h_step_31253 _ hγ
  have aux_sym_9087 := pow_le_pow_left₀ hδ.le (hi.trans (norm_le_pi_norm _ i)) 2
  rw [h_step_25479 γ _ aux_sym_6589] at aux_sym_9087
  have aux_sym_7089 := norm_pos_iff.2 (aux_sym_8036 _ aux_sym_6589)
  have aux_sym_4226 : ‖aux_sym_9136 M (sym v)‖⁻¹ ^ 2 ≤ g.factorial * c⁻¹ ^ g / δ ^ 2 * X ^ g := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), inv_pow, inv_mul_le_iff₀' (by positivity), mul_assoc _ _ (X ^ g),
      ← mul_pow]
    exact aux_sym_9087.trans (mul_le_mul_of_nonneg_right aux_sym_5404 (by positivity))
  have aux_sym_3940 := one_le_pow₀ hX (n := g)
  nlinarith [sq_nonneg (‖aux_sym_9136 M (sym v)‖⁻¹ - 1), inv_pos.2 aux_sym_7089]

end aux_sym_2832.aux_sym_5475.aux_sym_3340
