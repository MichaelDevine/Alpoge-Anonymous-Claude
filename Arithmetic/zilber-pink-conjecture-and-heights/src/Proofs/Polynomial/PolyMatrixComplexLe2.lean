import Proofs.Matrix.MatrixComplexEventually6
import Proofs.Calculus.ComplexDerivDistMem
import Proofs.Polynomial.PolyMatrixRingHomEqZero
import Proofs.Matrix.MatrixDetLinearMapLe6
import Proofs.Matrix.MatrixComplexFilter16

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_3388.aux_sym_7910
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix Complex Metric K Function
open aux_sym_10665.Y (of_complex_lem_42 aux_lem_12298)
open aux_sym_9078 (ex)
variable {D : AuxStruct54} {R b c j k m : ℕ} {F : ℕ → ℕ} {t : Fin m → ℝ}

instance h_step_9862 {g : AuxStruct114 F} {B : aux_sym_6058 R} : aux_sym_2733 (aux_sym_6872 g B) (F^[j] R) j := ⟨le_rfl⟩
theorem aux_sym_6 (g : AuxStruct114 F) (s : aux_sym_2788 D R) {t : ℕ} (k : ℕ) {j : ℕ} [h : aux_sym_2733 (aux_sym_6872 g s.1) t j] (l : j ≤ k := by decide) : t ≤ F^[k] R :=
  aux_sym_5 (aux_sym_6872 g s.1) t k l
section
variable {E : Type} [SeminormedAddGroup E] {y : E}
theorem norm_exp_le_lem_33 : aux_sym_68 b y ≤ Real.exp (b * b * (1 + ‖y‖)) := by
  rw [mul_assoc, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (b * (1 + ‖y‖))]) b
theorem norm_exp_le_lem_5 (h : 1 ≤ b) : aux_sym_68 b y ≤ ((2 * b * b) ^ b : ℕ) * Real.exp ((1 + ‖y‖) / 2) := by
  have : (0 : ℝ) < b := Nat.cast_pos.2 h
  rw [show (1 + ‖y‖) / 2 = b * ((1 + ‖y‖) / (2 * b)) by field_simp, Real.exp_nat_mul, Nat.cast_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (by positivity))) b
  push_cast
  field_simp
end
theorem aux_lem_22591 {p q : ℕ} (h : 0 < q) (a : p ≤ R) (a' : q ≤ R) : aux_sym_1701 R ((p : ℚ) / q) := by
  refine ⟨Polynomial.C (q : ℤ) * Polynomial.X + Polynomial.C (-p : ℤ), fun e => ?_, Polynomial.natDegree_linear_le.trans (by omega), fun i => ?_, ?_⟩
  · have := congrArg (Polynomial.coeff · 1) e
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
    simp at this
    omega
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, abs_le]
    split_ifs <;> omega
  · have : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
    simp [mul_div_cancel₀, this]

def aux_sym_6386 (z : Fin m → ℂ) (j : Fin m) : ℂ := ex (z j / 6)
theorem norm_exp_eq_of_complex_lem_5 (z : Fin m → ℂ) (j : Fin m) : ‖aux_sym_6386 z j‖ = Real.exp (-(Real.pi / 3 * (z j).im)) := by
  rw [aux_sym_6386, ex, norm_exp]
  simp
  ring
theorem complex_dist_mem_lem_10 {z : Fin m → ℂ} (h : ∀ j, 0 ≤ (z j).im) : aux_sym_6386 z ∈ closedBall (0 : Fin m → ℂ) (1 + 1 / b) :=
  mem_closedBall_zero_iff.2 (((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (norm_exp_eq_of_complex_lem_5 z j).trans_le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (by have := h j; positivity)))).trans (le_add_of_nonneg_right (by positivity)))
theorem norm_le_lem_281 (t : Fin m → ℝ) : ‖fun j => I * t j‖ ≤ ‖t‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun j => by simpa using norm_le_pi_norm t j
theorem norm_exp_le_lem_6 {A W : ℝ} (t0 : ∀ j, 0 ≤ t j) (h0 : A ≤ W) (h : ∀ j, A ≤ W * Real.exp (-t j)) : A ≤ W * Real.exp (-‖t‖) := by
  cases isEmpty_or_nonempty (Fin m)
  · simpa [Subsingleton.elim t 0] using h0
  · obtain ⟨j, u⟩ := Finite.exists_max t
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (t0 j)).2 fun i => (Real.norm_of_nonneg (t0 i)).trans_le (u i))
      ((le_abs_self _).trans (norm_le_pi_norm t j)) ▸ h j
theorem aux_sym_4731 {a : D.AuxNs3719} (n : aux_sym_10149 R b a) {x} (hx : x ∈ a.K) {z : Fin a.m → ℂ} (h : ∀ j, 0 ≤ (z j).im) :
    ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) x‖ ≤ aux_sym_68 b z ∧ 1 ≤ aux_sym_68 b z * ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) x‖ :=
  let ⟨_, _, _, u⟩ := n.tr x hx z fun j => (neg_nonpos.2 (by positivity)).trans (h j); u
theorem aux_sym_2354 {A u v : ℝ} (h : 1 ≤ u * v) (a : 0 ≤ A) : A ≤ A * v ^ k * u ^ k :=
  (le_mul_of_one_le_right a (one_le_pow₀ h (n := k))).trans_eq (by ring)

theorem aux_sym_6377 (aux_sym_1524 : N.auxDef_11238) (cn : aux_sym_10665.auxDef_10560) (aux_sym_6249 : aux_sym_10665.aux_sym_4547) {a : D.AuxNs3719} (n : aux_sym_10149 R b a) (aux_sym_8407 : 1 ≤ b) (l : (b * (1 + 4)) ^ b ≤ c) {x} (hx : x ∈ a.K)
    {f} (h : D.AuxStruct153 3 k f) {s : ℝ} (u : ∀ y ∈ aux_sym_9652 D c, ‖f y‖ ≤ s) : ∃ Θ : (Fin a.m → ℂ) → ℂ, DifferentiableOn ℂ Θ (closedBall 0 (1 + 1 / b)) ∧
      (∀ q ∈ closedBall 0 (1 + 1 / b : ℝ), ‖Θ q‖ ≤ s * c ^ k ∧ (aux_sym_10665.aux_sym_9538 D k f → (∃ j, q j = 0) → Θ q = 0)) ∧
      ∀ z y, (∀ j, 0 ≤ (z j).im) → D.aux_sym_1065 (a.aux_sym_4347 z) x y → ‖f y‖ = ‖Θ (aux_sym_6386 z)‖ * ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) x‖ ^ k := by
  have tr := n.tr x hx
  have h_step_17050 : (1 / b : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.2 aux_sym_8407) b.cast_nonneg
  have aux_sym_5940 : (0 : ℝ) ≤ 1 / b := by positivity
  generalize (1 / b : ℝ) = η at *
  obtain ⟨x', t', -⟩ := tr (fun _ => -(I * η)) fun j => by simp
  have X := a.aux_sym_1588.2 hx
  obtain ⟨η', e0, O, -, o, -, H⟩ := aux_sym_6249 D 3 a {x'} three_pos isCompact_singleton (Set.singleton_subset_iff.2 t'.1)
  obtain ⟨Θ, a1, a2, a3⟩ := H k f h
  replace o : D.co D.y₀ x' ∈ O := o ⟨x', rfl, rfl⟩
  obtain ⟨aux_sym_3336, aux_sym_1371, -⟩ := (cn D).1 _ (of_complex_lem_42 aux_sym_1524 a _) x X x' t'
  obtain ⟨ρ, e⟩ : ∃ ρ, ρ = Real.exp (Real.pi / 3 * η) := ⟨_, rfl⟩
  have r : 1 + η ≤ ρ := by nlinarith [Real.add_one_le_exp (Real.pi / 3 * η), Real.pi_gt_three]
  have aux_sym_6612 : 0 < ρ := by linarith
  have mp : ∀ q ∈ closedBall (0 : Fin a.m → ℂ) ρ, ((ρ : ℂ)⁻¹ • q, D.co D.y₀ x') ∈ ball (0 : Fin a.m → ℂ) (Real.exp (Real.pi * η' / (3 : ℕ))) ×ˢ O :=
    fun q m => ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt (by
      rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg aux_sym_6612.le]
      exact inv_mul_le_one_of_le₀ (mem_closedBall_zero_iff.1 m) aux_sym_6612.le) (Real.one_lt_exp_iff.2 (by positivity))), o⟩
  obtain ⟨T, eT⟩ : ∃ T : (Fin a.m → ℂ) → ℂ, T = fun q => Θ ((ρ : ℂ)⁻¹ • q, D.co D.y₀ x') / D.aux_sym_9256 (D.e2 (a.aux_sym_4347 fun _ => -(I * η))) x ^ k := ⟨_, rfl⟩
  have d : DifferentiableOn ℂ T (closedBall 0 ρ) := eT ▸ AuxNs399.complex_deriv_of_norm_lem_7 (a1.differentiableOn.comp (by fun_prop) mp) _
  have key : ∀ z y, (∀ j, -η ≤ (z j).im) → D.aux_sym_1065 (a.aux_sym_4347 z) x y → ‖f y‖ = ‖T (aux_sym_6386 z)‖ * ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) x‖ ^ k := fun z y hz t => by
    obtain ⟨z, rfl⟩ : ∃ z', z = z' + fun _ => -(I * η) := ⟨_, (sub_add_cancel _ _).symm⟩
    have e1 := (aux_sym_1524 D).2.1 a z fun _ => -(I * η)
    have e2 : (ρ : ℂ)⁻¹ • aux_sym_6386 (z + fun _ => -(I * η)) = fun j => ex (z j / (2 * (3 : ℕ))) := funext fun j => by
      rw [Pi.smul_apply, smul_eq_mul, e, ofReal_exp, ← exp_neg, aux_sym_6386, ex, ex, ← exp_add, Pi.add_apply]
      congr 1
      push_cast
      linear_combination (-(Real.pi / 3) * η) * I_sq
    rw [← a2 x' t'.1 o z y (fun j => by have := hz j; simp at this; linarith)
      ((aux_lem_12298 aux_sym_1524 X (of_complex_lem_42 aux_sym_1524 a _) t' (of_complex_lem_42 aux_sym_1524 a z)).2 (e1 ▸ t)), ← norm_pow, ← norm_mul, e1, aux_sym_1371, eT]
    simp only [e2]
    congr 1
    rw [mul_pow]
    field_simp
  have aux_sym_2926 := AuxNs399.aux_sym_7991 aux_sym_6612 d (S := s * c ^ k) fun w hw => by
    obtain ⟨z, aux_sym_3994⟩ : ∃ z : Fin a.m → ℂ, z = fun j => (3 / Real.pi * arg (w j) : ℝ) - I * η := ⟨_, rfl⟩
    have im : ∀ j, -η ≤ (z j).im := fun j => by rw [aux_sym_3994]; simp only [sub_im, ofReal_im, I_mul_im, ofReal_re, zero_sub, le_refl]
    have nz : ‖z‖ ≤ (4 : ℕ) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
      rw [aux_sym_3994]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_of_nonneg aux_sym_5940, norm_mul, Real.norm_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left (abs_arg_le_pi (w j)) (by positivity : 0 ≤ 3 / Real.pi)
      rw [div_mul_cancel₀ _ Real.pi_ne_zero] at this
      rw [Real.norm_eq_abs, Nat.cast_ofNat]
      linarith
    have aux_sym_8790 : aux_sym_6386 z = w := funext fun j => by
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [← norm_mul_exp_arg_mul_I (w j), hw, e, ofReal_exp, ← exp_add, aux_sym_6386, ex, aux_sym_3994]
      congr 1
      push_cast
      have i : (Real.pi : ℂ) * (Real.pi : ℂ)⁻¹ = 1 := mul_inv_cancel₀ this
      linear_combination (-(Real.pi / 3) * η) * I_sq + (arg (w j) * I) * i
    obtain ⟨y, t, aux_sym_2778, -, h_step_28263⟩ := tr z im
    have p := aux_lem_31275 nz l
    refine (aux_sym_2354 (k := k) (h_step_28263.trans (mul_le_mul_of_nonneg_right p (norm_nonneg _))) (norm_nonneg _)).trans ?_
    rw [← aux_sym_8790, ← key z y im t]
    exact mul_le_mul_of_nonneg_right (u y ⟨t.1, aux_sym_2778.trans p⟩) (by positivity)
  have aux_sym_6682 := closedBall_subset_closedBall (x := (0 : Fin a.m → ℂ)) r
  exact ⟨T, d.mono aux_sym_6682, fun q m => ⟨aux_sym_2926 q (aux_sym_6682 m), fun v ⟨j, w⟩ => by rw [eT]; simp only [a3 v _ (mp q (aux_sym_6682 m)) ⟨j, by simp [w]⟩, zero_div]⟩,
    fun z y v => key z y fun j => (neg_nonpos.2 aux_sym_5940).trans (v j)⟩

end aux_sym_4729.aux_sym_3388.aux_sym_7910
