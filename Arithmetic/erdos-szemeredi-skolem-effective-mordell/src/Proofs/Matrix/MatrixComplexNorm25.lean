module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule29

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Function

variable {g : ℕ}

private def matrixDef_313 (D : ℕ) (aux_sym_3574 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ)) :
    (Fin g × Fin g) ⊕ Fin g → ℤ :=
  Sum.elim (fun p => ((D : ℚ) * aux_sym_3574.1 p.1 p.2).num) fun j => ((D : ℚ) * aux_sym_3574.2 j).num

private def matrixComplexDef_34 (D : ℕ) (t : (Fin g × Fin g) ⊕ Fin g → ℝ) :
    Matrix (Fin g) (Fin g) ℂ :=
  Matrix.of fun j k =>
    (((D : ℝ) * (t (Sum.inl (j, k)) + t (Sum.inl (k, j))) : ℝ) : ℂ) + if j = k then Complex.I else 0

private def complexDef_626 (D : ℕ) (t : (Fin g × Fin g) ⊕ Fin g → ℝ) : Fin g → ℂ :=
  fun j => (((D : ℝ) * t (Sum.inr j) : ℝ) : ℂ)

private lemma aux_lem_4910 (D : ℕ) (t : (Fin g × Fin g) ⊕ Fin g → ℝ) :
    AuxNs1421 (matrixComplexDef_34 D t) := by
  refine ⟨Matrix.IsSymm.ext fun j k => ?_, ?_⟩
  · by_cases h : j = k
    · subst h; rfl
    · simp [matrixComplexDef_34, h, Ne.symm h, add_comm]
  · have aux_sym_6739 : (matrixComplexDef_34 D t).map Complex.im = 1 := by
      ext j k
      by_cases h : j = k <;> simp [matrixComplexDef_34, Matrix.one_apply, h]
    rw [aux_sym_6739]
    exact Matrix.PosDef.one

private lemma complex_exp_of_matrix_lem_26 {D : ℕ} {aux_sym_3574 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ)}
    (hA : aux_sym_3574.1.IsSymm) (hAD : ∀ j k, ((D : ℚ) * aux_sym_3574.1 j k).den = 1)
    (h_step_50115 : ∀ j, ((D : ℚ) * aux_sym_3574.2 j).den = 1) (t : (Fin g × Fin g) ⊕ Fin g → ℝ) :
    matrixComplexExpDef_10 aux_sym_3574.1 aux_sym_3574.2 (matrixComplexDef_34 D t) (complexDef_626 D t) =
      Complex.exp (-(Real.pi * ∑ j, (aux_sym_3574.1 j j : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((∑ i, (matrixDef_313 D aux_sym_3574 i : ℝ) * t i : ℝ) : ℂ)) := by
  have hA' : ∀ j k, (((D : ℚ) * aux_sym_3574.1 j k).num : ℂ) = (D : ℂ) * (aux_sym_3574.1 j k : ℂ) := fun j k => by
    have h := congrArg (fun q : ℚ => (q : ℂ)) (Rat.coe_int_num_of_den_eq_one (hAD j k))
    push_cast at h
    exact h
  have hv' : ∀ j, (((D : ℚ) * aux_sym_3574.2 j).num : ℂ) = (D : ℂ) * (aux_sym_3574.2 j : ℂ) := fun j => by
    have h := congrArg (fun q : ℚ => (q : ℂ)) (Rat.coe_int_num_of_den_eq_one (h_step_50115 j))
    push_cast at h
    exact h
  have hsymm : ∑ j, ∑ k, (aux_sym_3574.1 j k : ℂ) * (t (Sum.inl (k, j)) : ℂ) =
      ∑ j, ∑ k, (aux_sym_3574.1 j k : ℂ) * (t (Sum.inl (j, k)) : ℂ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hA.apply]
  have hτ : ∑ j, ∑ k, (aux_sym_3574.1 j k : ℂ) * matrixComplexDef_34 D t j k =
      2 * (D : ℂ) * ∑ j, ∑ k, (aux_sym_3574.1 j k : ℂ) * (t (Sum.inl (j, k)) : ℂ) +
        Complex.I * ∑ j, (aux_sym_3574.1 j j : ℂ) := by
    simp only [matrixComplexDef_34, Matrix.of_apply, mul_add, Finset.sum_add_distrib, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    push_cast
    simp only [mul_add, Finset.sum_add_distrib]
    have e1 : ∑ j, ∑ k, (aux_sym_3574.1 j k : ℂ) * ((D : ℂ) * (t (Sum.inl (j, k)) : ℂ)) =
        (D : ℂ) * ∑ j, ∑ k, (aux_sym_3574.1 j k : ℂ) * (t (Sum.inl (j, k)) : ℂ) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ j, ∑ k, (aux_sym_3574.1 j k : ℂ) * ((D : ℂ) * (t (Sum.inl (k, j)) : ℂ)) =
        (D : ℂ) * ∑ j, ∑ k, (aux_sym_3574.1 j k : ℂ) * (t (Sum.inl (j, k)) : ℂ) := by
      rw [← hsymm]; simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have aux_sym_7858 : ∑ j, (aux_sym_3574.1 j j : ℂ) * Complex.I = Complex.I * ∑ j, (aux_sym_3574.1 j j : ℂ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e1, e2, aux_sym_7858]
    ring
  rw [matrixComplexExpDef_10, ← Complex.exp_add, hτ]
  congr 1
  push_cast
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, matrixDef_313, Sum.elim_inl,
    Sum.elim_inr, hA', hv', complexDef_626]
  push_cast
  have f1 : ∑ x, ∑ y, (D : ℂ) * (aux_sym_3574.1 x y : ℂ) * (t (Sum.inl (x, y)) : ℂ) =
      (D : ℂ) * ∑ x, ∑ y, (aux_sym_3574.1 x y : ℂ) * (t (Sum.inl (x, y)) : ℂ) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have f2 : ∑ x, (aux_sym_3574.2 x : ℂ) * ((D : ℂ) * (t (Sum.inr x) : ℂ)) =
      ∑ x, (D : ℂ) * (aux_sym_3574.2 x : ℂ) * (t (Sum.inr x) : ℂ) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [f1, f2]
  linear_combination ((Real.pi : ℂ) * ∑ j, (aux_sym_3574.1 j j : ℂ)) * Complex.I_mul_I

theorem aux_lem_5023 : auxDef_8022 := by
  intro h_step_44887 g D c hD hsupp hsum
  classical
  let S := Function.support c
  let F : S → ((Fin g × Fin g) ⊕ Fin g → ℤ) := fun x => matrixDef_313 D x.1
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hF : Injective F := by
    rintro ⟨⟨A, v⟩, hx⟩ ⟨⟨A', v'⟩, hy⟩ h
    obtain ⟨-, hA, aux_sym_6589⟩ := hsupp _ hx
    obtain ⟨-, hA', hv'⟩ := hsupp _ hy
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · ext j k
      have h1 := congrArg (fun n : ℤ => (n : ℚ)) (congrFun h (Sum.inl (j, k)))
      simp only [F, matrixDef_313, Sum.elim_inl] at h1
      rw [Rat.coe_int_num_of_den_eq_one (hA j k), Rat.coe_int_num_of_den_eq_one (hA' j k)] at h1
      exact mul_left_cancel₀ hD' h1
    · funext j
      have h1 := congrArg (fun n : ℤ => (n : ℚ)) (congrFun h (Sum.inr j))
      simp only [F, matrixDef_313, Sum.elim_inr] at h1
      rw [Rat.coe_int_num_of_den_eq_one (aux_sym_6589 j), Rat.coe_int_num_of_den_eq_one (hv' j)] at h1
      exact mul_left_cancel₀ hD' h1
  let w : S → ℂ := fun x => c x * Complex.exp (-(Real.pi * ∑ j, (x.1.1 j j : ℂ)))
  let c' : ((Fin g × Fin g) ⊕ Fin g → ℤ) → ℂ := extend F w 0
  have key : ∀ t : (Fin g × Fin g) ⊕ Fin g → ℝ,
      (fun n => c' n * Complex.exp (2 * Real.pi * Complex.I *
        ((∑ i, (n i : ℝ) * t i : ℝ) : ℂ))) =
      extend F (fun x : S => c x * matrixComplexExpDef_10 x.1.1 x.1.2 (matrixComplexDef_34 D t)
        (complexDef_626 D t)) 0 := by
    intro t
    funext n
    by_cases hn : ∃ x, F x = n
    · obtain ⟨x, rfl⟩ := hn
      obtain ⟨hs, hA, aux_sym_6589⟩ := hsupp _ x.2
      simp only [c', hF.extend_apply, w]
      rw [complex_exp_of_matrix_lem_26 hs hA aux_sym_6589]
      ring
    · simp [c', extend_apply' _ _ _ hn]
  have hsum' : ∀ t : (Fin g × Fin g) ⊕ Fin g → ℝ,
      HasSum (fun n => c' n * Complex.exp (2 * Real.pi * Complex.I *
        ((∑ i, (n i : ℝ) * t i : ℝ) : ℂ))) 0 := by
    intro t
    rw [key t, hasSum_extend_zero hF]
    refine (hasSum_subtype_iff_of_support_subset (s := S) fun x hx => ?_).2
      (hsum _ _ (aux_lem_4910 D t)).2
    exact left_ne_zero_of_mul hx
  have hnorm : Summable fun n => ‖c' n‖ := by
    have h0 := (hsum _ (complexDef_626 D 0) (aux_lem_4910 D 0)).1
    have hc0 : c' = extend F (fun x : S => c x * matrixComplexExpDef_10 x.1.1 x.1.2
        (matrixComplexDef_34 D 0) (complexDef_626 D 0)) 0 := by
      rw [← key 0]
      funext n
      simp
    have hn : (fun n => ‖c' n‖) = extend F (fun x : S => ‖c x * matrixComplexExpDef_10 x.1.1 x.1.2
        (matrixComplexDef_34 D 0) (complexDef_626 D 0)‖) 0 := by
      funext n
      rw [hc0, apply_extend norm]
      congr 1
      funext m
      simp
    rw [hn, summable_extend_zero hF]
    exact h0.subtype S
  have hc' := h_step_44887 _ c' hnorm hsum'
  funext aux_sym_3574
  by_contra h
  have h1 := congrFun hc' (F ⟨aux_sym_3574, h⟩)
  simp only [c', hF.extend_apply, w, Pi.zero_apply, mul_eq_zero, Complex.exp_ne_zero,
    or_false] at h1
  exact h h1

end aux_sym_5167.aux_sym_6953
