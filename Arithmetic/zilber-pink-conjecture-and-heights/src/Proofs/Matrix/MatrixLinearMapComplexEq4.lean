import Mathlib
import Proofs.MvPolynomial.MvpolyPolyMatrix21

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

variable {g : ℕ}

private lemma aux_eq_lem_4690 (i j : Fin g) : ∃ p : aux_sym_6959 g, ∀ y : complexDef_360 g, sym y i j = y p := by
  by_cases h : i ≤ j
  · exact ⟨⟨(i, j), h⟩, fun y => by simp [sym, h]⟩
  · exact ⟨⟨(j, i), le_of_not_ge h⟩, fun y => by simp [sym, h]⟩

private def aux_sym_7329 (y : complexDef_360 g) : Matrix (aux_sym_8611 g) (Fin g) ℝ :=
  fromRows ((sym y).map re) (1 : Matrix (Fin g) (Fin g) ℝ)

private def aux_sym_4078 (y : complexDef_360 g) : Matrix (aux_sym_8611 g) (Fin g) ℝ :=
  fromRows ((sym y).map im) (0 : Matrix (Fin g) (Fin g) ℝ)

private lemma deriv_eq_lem_10 (p : aux_sym_6959 g) (v u : complexDef_360 g) :
    fderiv ℝ (fun y : complexDef_360 g => (y p).re) v u = (u p).re := by
  have h : (fun y : complexDef_360 g => (y p).re) = ⇑(reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h, ContinuousLinearMap.fderiv]; simp

private lemma deriv_eq_lem_22 (p : aux_sym_6959 g) (v u : complexDef_360 g) :
    fderiv ℝ (fun y : complexDef_360 g => (y p).im) v u = (u p).im := by
  have h : (fun y : complexDef_360 g => (y p).im) = ⇑(imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h, ContinuousLinearMap.fderiv]; simp

private lemma aux_lem_9381 (p : aux_sym_6959 g) (s : Set (complexDef_360 g)) :
    AnalyticOnNhd ℝ (fun y : complexDef_360 g => (y p).re) s := by
  have h : (fun y : complexDef_360 g => (y p).re) = ⇑(reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h]; exact ContinuousLinearMap.analyticOnNhd _ s

private lemma aux_lem_12058 (p : aux_sym_6959 g) (s : Set (complexDef_360 g)) :
    AnalyticOnNhd ℝ (fun y : complexDef_360 g => (y p).im) s := by
  have h : (fun y : complexDef_360 g => (y p).im) = ⇑(imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h]; exact ContinuousLinearMap.analyticOnNhd _ s

private lemma aux_lem_23117 (s : Set (complexDef_360 g)) : matrixDef_329 ℝ (aux_sym_7329 (g := g)) s := by
  intro i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := aux_eq_lem_4690 i j
    simpa [aux_sym_7329, hp] using aux_lem_9381 p s
  · simpa [aux_sym_7329] using analyticOnNhd_const

private lemma aux_lem_23580 (s : Set (complexDef_360 g)) : matrixDef_329 ℝ (aux_sym_4078 (g := g)) s := by
  intro i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := aux_eq_lem_4690 i j
    simpa [aux_sym_4078, hp] using aux_lem_12058 p s
  · simpa [aux_sym_4078] using analyticOnNhd_const

private lemma matrix_eq_lem_105 (v u : complexDef_360 g) :
    aux_sym_1133 ℝ aux_sym_7329 v u = fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := aux_eq_lem_4690 i j
    simp [aux_sym_1133, aux_sym_7329, hp, deriv_eq_lem_10]
  · simp [aux_sym_1133, aux_sym_7329]

private lemma matrix_eq_lem_66 (v u : complexDef_360 g) :
    aux_sym_1133 ℝ aux_sym_4078 v u = fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := aux_eq_lem_4690 i j
    simp [aux_sym_1133, aux_sym_4078, hp, deriv_eq_lem_22]
  · simp [aux_sym_1133, aux_sym_4078]

private lemma eq_of_nhds_lem_7 {m n : Type} {F G : complexDef_360 g → Matrix m n ℝ} {v : complexDef_360 g} (h : F =ᶠ[𝓝 v] G)
    (u : complexDef_360 g) : aux_sym_1133 ℝ F v u = aux_sym_1133 ℝ G v u := by
  ext i j
  simp only [aux_sym_1133, of_apply]
  rw [Filter.EventuallyEq.fderiv_eq (h.mono fun y hy => congrFun (congrFun hy i) j)]

private lemma eq_of_matrix_lem_91 {m n : Type} (F : complexDef_360 g → Matrix m n ℝ) (v u : complexDef_360 g) :
    aux_sym_1133 ℝ (fun y => -F y) v u = -aux_sym_1133 ℝ F v u := by
  ext i j
  simp only [aux_sym_1133, of_apply, Matrix.neg_apply]
  rw [fderiv_fun_neg]
  rfl

private lemma eq_zero_of_matrix_lem_41 {m n : Type} (c : Matrix m n ℝ) (v u : complexDef_360 g) :
    aux_sym_1133 ℝ (fun _ : complexDef_360 g => c) v u = 0 := by
  ext i j
  simp [aux_sym_1133]

private lemma aux_eq_lem_3081 (y : complexDef_360 g) : (fromRows (sym y) (1 : aux_sym_3628 g)).map re = aux_sym_7329 y := by
  ext i j
  rcases i with i | i <;> simp [aux_sym_7329, one_apply, apply_ite]

private lemma aux_eq_lem_4896 (y : complexDef_360 g) : (fromRows (sym y) (1 : aux_sym_3628 g)).map im = aux_sym_4078 y := by
  ext i j
  rcases i with i | i <;> simp [aux_sym_4078, one_apply, apply_ite]

private lemma eq_of_matrix_complex_lem_192 {m n : Type} [Fintype m] (J : Matrix (aux_sym_8611 g) m ℝ) (M : Matrix m n ℂ) :
    (J.map ofReal * M).map re = J * M.map re := by
  ext i j
  simp [mul_apply, re_sum]

private lemma eq_of_matrix_complex_lem_47 {m n : Type} [Fintype m] (J : Matrix (aux_sym_8611 g) m ℝ) (M : Matrix m n ℂ) :
    (J.map ofReal * M).map im = J * M.map im := by
  ext i j
  simp [mul_apply, im_sum]

private lemma aux_eq_lem_3095 (y : complexDef_360 g) (J : AuxNs196 g ℝ) (h : auxDef_6068 (sym y) J) :
    J * aux_sym_7329 y = -aux_sym_4078 y ∧ J * aux_sym_4078 y = aux_sym_7329 y := by
  have aux_sym_8919 := congrArg (fun M => M.map re) h
  have aux_sym_6739 := congrArg (fun M => M.map im) h
  simp only [eq_of_matrix_complex_lem_192, eq_of_matrix_complex_lem_47, aux_eq_lem_3081, aux_eq_lem_4896] at aux_sym_8919 aux_sym_6739
  constructor
  · rw [aux_sym_8919]; ext i j; simp [← aux_eq_lem_4896]
  · rw [aux_sym_6739]; ext i j; simp [← aux_eq_lem_3081]

private lemma matrix_lem_78 (w : complexDef_360 g) :
    fromRows ((sym (I • w)).map re) (0 : Matrix (Fin g) (Fin g) ℝ) =
      -fromRows ((sym w).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := aux_eq_lem_4690 i j
    simp [hp]
  · simp

private lemma matrix_lem_122 (w : complexDef_360 g) :
    fromRows ((sym (I • w)).map im) (0 : Matrix (Fin g) (Fin g) ℝ) =
      fromRows ((sym w).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := aux_eq_lem_4690 i j
    simp [hp]
  · simp

theorem aux_lem_12515 : auxDef_2198 := by
  intro aux_sym_8118 hJ1 aux_sym_9446 g v aux_sym_6589 w
  obtain ⟨hopen, h_step_2643, -⟩ := aux_sym_9446 g
  have hnhds : aux_sym_7103 g ∈ 𝓝 v := hopen.mem_nhds aux_sym_6589
  have aux_sym_8200 := (aux_sym_8118 ℝ (complexDef_360 g) (aux_sym_7103 g)).1
  have h_step_29943 : ∀ u, aux_sym_1133 ℝ (fun y => aux_sym_10930 y * aux_sym_7329 y) v u =
      aux_sym_1133 ℝ aux_sym_10930 v u * aux_sym_7329 v + aux_sym_10930 v * aux_sym_1133 ℝ aux_sym_7329 v u := fun u =>
    (aux_sym_8200 (aux_sym_8611 g) (aux_sym_8611 g) (Fin g) aux_sym_10930 aux_sym_7329 h_step_2643 (aux_lem_23117 _)).2 v aux_sym_6589 u
  have h_step_20942 : ∀ u, aux_sym_1133 ℝ (fun y => aux_sym_10930 y * aux_sym_4078 y) v u =
      aux_sym_1133 ℝ aux_sym_10930 v u * aux_sym_4078 v + aux_sym_10930 v * aux_sym_1133 ℝ aux_sym_4078 v u := fun u =>
    (aux_sym_8200 (aux_sym_8611 g) (aux_sym_8611 g) (Fin g) aux_sym_10930 aux_sym_4078 h_step_2643 (aux_lem_23580 _)).2 v aux_sym_6589 u
  have h_step_2011 : aux_sym_1133 ℝ (fun y => aux_sym_10930 y * aux_sym_10930 y) v w = aux_sym_1133 ℝ aux_sym_10930 v w * aux_sym_10930 v + aux_sym_10930 v * aux_sym_1133 ℝ aux_sym_10930 v w :=
    (aux_sym_8200 (aux_sym_8611 g) (aux_sym_8611 g) (aux_sym_8611 g) aux_sym_10930 aux_sym_10930 h_step_2643 h_step_2643).2 v aux_sym_6589 w
  have h_step_36918 : (fun y => aux_sym_10930 y * aux_sym_7329 y) =ᶠ[𝓝 v] fun y => -aux_sym_4078 y :=
    Filter.mem_of_superset hnhds fun y hy => (aux_eq_lem_3095 y (aux_sym_10930 y) (hJ1 g (sym y) hy).1).1
  have h_step_48834 : (fun y => aux_sym_10930 y * aux_sym_4078 y) =ᶠ[𝓝 v] aux_sym_7329 :=
    Filter.mem_of_superset hnhds fun y hy => (aux_eq_lem_3095 y (aux_sym_10930 y) (hJ1 g (sym y) hy).1).2
  have h_step_9602 : (fun y => aux_sym_10930 y * aux_sym_10930 y) =ᶠ[𝓝 v] fun _ => (-1 : AuxNs196 g ℝ) :=
    Filter.mem_of_superset hnhds fun y hy => (hJ1 g (sym y) hy).2.1.1
  have aux_sym_4622 : ∀ u, -fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) = aux_sym_1133 ℝ aux_sym_10930 v u * aux_sym_7329 v +
      aux_sym_10930 v * fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
    intro u
    have h := h_step_29943 u
    rw [eq_of_nhds_lem_7 h_step_36918, eq_of_matrix_lem_91, matrix_eq_lem_66, matrix_eq_lem_105] at h
    exact h
  have h_step_19601 : ∀ u, fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) = aux_sym_1133 ℝ aux_sym_10930 v u * aux_sym_4078 v +
      aux_sym_10930 v * fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
    intro u
    have h := h_step_20942 u
    rw [eq_of_nhds_lem_7 h_step_48834, matrix_eq_lem_66, matrix_eq_lem_105] at h
    exact h
  have h_step_16957 : aux_sym_10930 v * aux_sym_10930 v = -1 := (hJ1 g (sym v) aux_sym_6589).2.1.1
  have h1 := aux_sym_4622 w
  have h2 := h_step_19601 w
  have h3 := aux_sym_4622 (I • w)
  have h4 := h_step_19601 (I • w)
  rw [matrix_lem_78, matrix_lem_122] at h3 h4
  set J := aux_sym_10930 v
  set D := aux_sym_1133 ℝ aux_sym_10930 v w
  set E := aux_sym_1133 ℝ aux_sym_10930 v (I • w)
  set A := fromRows ((sym w).map re) (0 : Matrix (Fin g) (Fin g) ℝ)
  set B := fromRows ((sym w).map im) (0 : Matrix (Fin g) (Fin g) ℝ)
  have kX : (E + J * D) * aux_sym_7329 v = 0 := by
    calc (E + J * D) * aux_sym_7329 v = E * aux_sym_7329 v + J * (D * aux_sym_7329 v) := by
          rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = (-A - J * -B) + J * (-B - J * A) := by
          rw [eq_sub_of_add_eq h3.symm, eq_sub_of_add_eq h1.symm]
      _ = 0 := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc J J A, h_step_16957]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.one_mul]
          abel
  have kY : (E + J * D) * aux_sym_4078 v = 0 := by
    calc (E + J * D) * aux_sym_4078 v = E * aux_sym_4078 v + J * (D * aux_sym_4078 v) := by
          rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = (-B - J * A) + J * (A - J * B) := by
          rw [eq_sub_of_add_eq h4.symm, eq_sub_of_add_eq h2.symm]
      _ = 0 := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc J J B, h_step_16957]
          simp only [Matrix.neg_mul, Matrix.one_mul]
          abel
  have hz : (E + J * D).map ofReal * fromRows (sym v) (1 : aux_sym_3628 g) = 0 := by
    ext i j
    apply Complex.ext
    · have h := congrFun (congrFun (eq_of_matrix_complex_lem_192 (E + J * D) (fromRows (sym v) (1 : aux_sym_3628 g))) i) j
      rw [aux_eq_lem_3081, kX] at h
      simpa using h
    · have h := congrFun (congrFun (eq_of_matrix_complex_lem_47 (E + J * D) (fromRows (sym v) (1 : aux_sym_3628 g))) i) j
      rw [aux_eq_lem_4896, kY] at h
      simpa using h
  refine ⟨eq_neg_of_add_eq_zero_left ((hJ1 g (sym v) aux_sym_6589).2.2 _ hz), ?_⟩
  have hD : D * J + J * D = 0 := by
    rw [← h_step_2011, eq_of_nhds_lem_7 h_step_9602, eq_zero_of_matrix_lem_41]
  simpa [pp, LinearMap.mem_ker] using hD

end aux_sym_9078.aux_sym_5475
