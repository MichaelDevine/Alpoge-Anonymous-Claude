import Proofs.MvPolynomial.MvpolyMatrixRingHom15

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6580

open Complex Matrix AuxNs2092.K AuxNs4304 MvPolynomial

theorem eval_eq_zero_of_mvpoly_matrix_lem_2 (g N k : ℕ) (hN : 0 < N) (hN2 : 2 ∣ N) (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (aux_sym_10374 g N) ℂ) (hτ : AuxNs1421 τ) (hG : G.IsHomogeneous k)
    (h_step_17180 : ∀ p q, eval (matrixComplexDef_77 N τ (aux_sym_728 τ (N * k.factorial) p q)) G = 0) (z : Fin g → ℂ) :
    eval (matrixComplexDef_77 N τ z) G = 0 := by
  have h : aux_sym_4990 τ := hτ
  by_contra hz
  set G' : MvPolynomial (aux_sym_10374 g N) ℂ :=
    bind₁ (fun c => C (ex (complexDef_651 N c ⬝ᵥ complexDef_46 N c)) * X c) G with h_step_23421
  have hG' : G'.IsHomogeneous k := by
    simpa using hG.aeval (fun c => C (ex (complexDef_651 N c ⬝ᵥ complexDef_46 N c)) * X c)
      (fun c => (isHomogeneous_X ℂ c).C_mul _)
  have ev : ∀ a : V (Fin g), eval (aux_sym_296 N τ a) G' =
      ex (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 τ a) ^ k * eval (matrixComplexDef_77 N τ (aux_sym_5201 τ a)) G := by
    intro a
    rw [← eval_eq_lem_43 hG, h_step_23421]
    change eval₂Hom (RingHom.id ℂ) (aux_sym_296 N τ a) (bind₁ _ G) = _
    rw [eval₂Hom_bind₁]
    change eval (fun c => eval (aux_sym_296 N τ a)
      (C (ex (complexDef_651 N c ⬝ᵥ complexDef_46 N c)) * X c)) G = _
    refine congrArg (fun x => eval x G) ?_
    funext c
    simp only [eval_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, matrixComplexDef_77, aux_lem_22775 h,
      ← mul_assoc, ← eq_of_complex_lem_376]
    congr 2
    ring
  obtain ⟨a0, rfl⟩ := eq_of_complex_lem_956 h z
  set H : MvPolynomial (Fin 1 × aux_sym_6119 (Fin g) N) ℂ := rename (fun c : aux_sym_10374 g N => ((0 : Fin 1), c)) G'
    with h_step_41540
  have hw : H.IsWeightedHomogeneous (fun v : Fin 1 × aux_sym_6119 (Fin g) N => (Pi.single v.1 1 : Fin 1 → ℕ)) fun _ => k := by
    intro d hd
    have hH : H.IsHomogeneous k := hG'.rename_isHomogeneous
    have := hH hd
    funext j
    simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at this
    rw [← this, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Pi.smul_apply, Subsingleton.elim v.1 j, Pi.single_eq_same, smul_eq_mul, mul_one]
  obtain ⟨l, hl⟩ := aux_lem_4284 g N (N * k.factorial) k 1 τ {H} h (even_iff_two_dvd.2 hN2)
    (Nat.mul_pos hN (Nat.factorial_pos k)).ne' dvd_rfl
    (by rw [Finset.sum_singleton]; exact (totalDegree_rename_le _ _).trans hG'.totalDegree_le)
    (by
      intro H' h_step_47210
      rw [Finset.mem_singleton] at h_step_47210
      subst h_step_47210
      refine ⟨⟨fun _ => k, hw⟩, fun _ => a0, ?_⟩
      rw [h_step_41540, eval_rename]
      change eval (aux_sym_296 N τ a0) G' ≠ 0
      rw [ev]
      exact mul_ne_zero (pow_ne_zero _ (ne_zero_of_complex_lem_37 _)) hz)
  have h_step_17229 := hl H (Finset.mem_singleton_self _)
  rw [h_step_41540, eval_rename] at h_step_17229
  change eval (aux_sym_296 N τ (aux_decl_185 (N * k.factorial) (l 0))) G' ≠ 0 at h_step_17229
  rw [ev, eq_of_matrix_complex_lem_297, h_step_17180, mul_zero] at h_step_17229
  exact h_step_17229 rfl

end aux_sym_5167.aux_sym_6953.AuxNs6580

