module

public import Proofs.CoreArithmetic.CoreArithmeticNs1896CoreArithmeticSumPart2

@[expose] public section

open Finset

namespace PlacedTensorLiouville.CoreArithmeticNs1896.ConvexMeasureNs30
open CoreArithmeticNs144

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  (D : ConvexMeasureNs30 P Z Ω) {X : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

def CoreArithmeticNs1164 (U : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (X : P → Type) (_ : ∀ p, Fintype (X p)) (B : (∀ p, X p) → ℚ) (Y' : P ⊕ Z → Type)
    (_ : ∀ v, Fintype (Y' v)) (T : (∀ v, Y' v) → ℚ),
    Integral B ∧ B ≠ 0 ∧ CoreArithmeticNs2010 D.O (tensorKronecker (push Sum.inl B) U) T ∧ D.CoreArithmeticNs928 T (r * D.φ B)

variable {D} {U U' : (∀ v, Y v) → ℚ} {r r' : ℝ}

omit [∀ v, Fintype (Y v)] in
theorem CoreArithmeticNs1164.mono (h : D.CoreArithmeticNs1164 U r) (hr : r ≤ r') : D.CoreArithmeticNs1164 U r' := by
  obtain ⟨X, _, B, Y', _, T, hB, h0, hT, hP⟩ := h
  exact ⟨X, inferInstance, B, Y', inferInstance, T, hB, h0, hT, hP.mono (by nlinarith [D.exp_ne_zero_lem_12 B])⟩

omit [∀ v, Fintype (Y v)] in
theorem CoreArithmeticNs1164.tensor_liouville_le_lem_6 (h : D.CoreArithmeticNs1164 U r) : 0 ≤ r := by
  obtain ⟨X, _, B, Y', _, T, -, -, -, hP⟩ := h
  exact (mul_nonneg_iff_of_pos_right (D.exp_ne_zero_lem_12 B)).1 hP.tensor_liouville_le_lem_6

variable [Nonempty P]

theorem CoreArithmeticNs1164.tensor_liouville_le_lem_2 {W : (∀ v, Y' v) → ℚ} (h : D.CoreArithmeticNs1164 U r) (hW : TensorRestricts W U) : D.CoreArithmeticNs1164 W r := by
  obtain ⟨X, _, B, Y', _, T, hB, h0, hT, hP⟩ := h
  exact ⟨X, inferInstance, B, Y', inferInstance, T, hB, h0,
    CoreArithmeticNs2010.core_arithmetic_eq_lem_11912 hP.witt_subspace_eq_lem_48 ((TensorRestricts.core_arithmetic_eq_lem_114 _).tensorKronecker hW) hT, hP⟩

theorem core_arithmetic_prop_lem_56 {V : Type} {A : V → Type} [Fintype V] [DecidableEq V]
    [Nonempty V] [∀ v, Fintype (A v)] (T : (∀ v, A v) → ℚ) :
    ∃ T' : (∀ v, A v) → ℚ, Integral T' ∧ TensorRestricts T T' ∧ TensorRestricts T' T := by
  obtain ⟨q, hq, hT⟩ := core_arithmetic_lt_lem_66 T
  refine ⟨_, hT, ?_, TensorRestricts.smul _ T⟩
  simpa [hq.ne'] using TensorRestricts.smul (q : ℚ)⁻¹ ((q : ℚ) • T)

theorem CoreArithmeticNs1164.self (U : (∀ v, Y v) → ℚ) : D.CoreArithmeticNs1164 U (D.u U) := by
  obtain ⟨U', hU', h, h'⟩ := core_arithmetic_prop_lem_56 U
  have hB : Integral (1 : (P → Unit) → ℚ) := fun _ => ⟨1, by simp⟩
  have hI := (hB.push Sum.inl).tensorKronecker hU'
  refine ⟨fun _ => Unit, inferInstance, 1, _, _, _, hB, one_ne_zero,
    CoreArithmeticNs2010.core_arithmetic_eq_lem_18900 hI ((TensorRestricts.core_arithmetic_eq_lem_114 _).tensorKronecker h),
    (CoreArithmeticNs928.self hI).mono (le_of_eq ?_)⟩
  rw [D.exp_abs_eq_zero_lem_4, D.core_arithmetic_eq_lem_22872 one_ne_zero, (D.exp_abs_le_lem_38 h').antisymm (D.exp_abs_le_lem_38 h), mul_comm]

theorem CoreArithmeticNs1164.add (h : D.CoreArithmeticNs1164 U r) (h' : D.CoreArithmeticNs1164 U' r') : D.CoreArithmeticNs1164 (U + U') (r + r') := by
  rcases eq_or_ne U 0 with rfl | hU
  · simpa using h'.mono (le_add_of_nonneg_left h.tensor_liouville_le_lem_6)
  rcases eq_or_ne U' 0 with rfl | hU'
  · simpa using h.mono (le_add_of_nonneg_right h'.tensor_liouville_le_lem_6)
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  obtain ⟨X', _, B', Y₂, _, T', hB', h_deriv_hyp_28, hT', hP'⟩ := h'
  have val_fld_2864 : T ≠ 0 := fun e => core_arithmetic_ne_zero_lem_108 (core_arithmetic_ne_zero_lem_100 h0 _) hU (tensor_liouville_eq_zero_lem_78 (e ▸ hT))
  have h_log_le_hyp_390 : T' ≠ 0 := fun e => core_arithmetic_ne_zero_lem_108 (core_arithmetic_ne_zero_lem_100 h_deriv_hyp_28 _) hU' (tensor_liouville_eq_zero_lem_78 (e ▸ hT'))
  obtain ⟨V, hV, h_step_hyp_10226⟩ := (hP.tensorKronecker (hB'.push Sum.inl)).core_arithmetic_prop_lem_1092 (hP'.tensorKronecker (hB.push Sum.inl))
    (core_arithmetic_ne_zero_lem_108 val_fld_2864 (core_arithmetic_ne_zero_lem_100 h_deriv_hyp_28 _)) (core_arithmetic_ne_zero_lem_108 h_log_le_hyp_390 (core_arithmetic_ne_zero_lem_100 h0 _))
    (S := tensorKronecker (push Sum.inl (tensorKronecker B B')) U) (S' := tensorKronecker (push Sum.inl (tensorKronecker B B')) U')
    (CoreArithmeticNs2010.core_arithmetic_eq_lem_11912 (hP.witt_subspace_eq_lem_48.tensorKronecker (hB'.push _)) (TensorRestricts.sub'
      (fun _ z => ((fun p => (z.1 p).1, z.2), fun p => (z.1 p).2)) fun _ => mul_right_comm _ _ _)
      (hT.tensorKronecker _ (hB'.push Sum.inl)))
    (CoreArithmeticNs2010.core_arithmetic_eq_lem_11912 (hP'.witt_subspace_eq_lem_48.tensorKronecker (hB.push _)) (TensorRestricts.sub'
      (fun _ z => ((fun p => (z.1 p).2, z.2), fun p => (z.1 p).1)) fun _ => mul_rotate _ _ _)
      (hT'.tensorKronecker _ (hB.push Sum.inl)))
  refine ⟨fun p => X p × X' p, inferInstance, tensorKronecker B B', _, inferInstance, V, hB.tensorKronecker hB',
    core_arithmetic_ne_zero_lem_108 h0 h_deriv_hyp_28, ?_, h_step_hyp_10226.mono (le_of_eq ?_)⟩
  · convert hV using 1; ext; simp [tensorKronecker, mul_add]
  · rw [D.core_arithmetic_eq_lem_22872 h0, D.core_arithmetic_eq_lem_22872 h_deriv_hyp_28, D.core_arithmetic_eq_lem_19504 h0 h_deriv_hyp_28]; ring

theorem CoreArithmeticNs1164.core_arithmetic_eq_lem_9070 (h : D.CoreArithmeticNs1164 U r) (W : (∀ v, Y' v) → ℚ) :
    D.CoreArithmeticNs1164 (tensorKronecker W U) (D.u W * r) := by
  obtain ⟨W', hW', hWW', h_eq_hyp_5908⟩ := core_arithmetic_prop_lem_56 W
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  refine ⟨X, inferInstance, B, _, inferInstance, _, hB, h0,
    CoreArithmeticNs2010.core_arithmetic_eq_lem_11912 (hP.witt_subspace_eq_lem_48.tensorKronecker hW') ((TensorRestricts.sub'
    (fun _ z => ((z.1, z.2.2), z.2.1)) fun _ => by unfold tensorKronecker; ring).trans
    ((TensorRestricts.core_arithmetic_eq_lem_114 _).tensorKronecker hWW')) (hT.tensorKronecker _ hW'), (hP.tensorKronecker hW').mono (le_of_eq ?_)⟩
  rw [(D.exp_abs_le_lem_38 h_eq_hyp_5908).antisymm (D.exp_abs_le_lem_38 hWW')]; ring

theorem CoreArithmeticNs1164.core_arithmetic_prop_lem_3604 {T : (∀ p, X p) → ℚ} (h0 : T ≠ 0)
    (h : D.CoreArithmeticNs1164 (tensorKronecker (push Sum.inl T) U) r) : D.CoreArithmeticNs1164 U ((D.φ T)⁻¹ * r) := by
  obtain ⟨T', hT', hTT', h_step_hyp_59430⟩ := core_arithmetic_prop_lem_56 T
  obtain ⟨X₁, _, B, Y₁, _, S, hB, hB0, hS, hP⟩ := h
  have h_deriv_hyp_28 : T' ≠ 0 := hTT'.matrix_linear_ne_zero_lem_18 h0
  have hφ : D.φ T' = D.φ T := by
    rw [← D.core_arithmetic_eq_lem_22872 h_deriv_hyp_28, ← D.core_arithmetic_eq_lem_22872 h0,
      (D.exp_abs_le_lem_38 (h_step_hyp_59430.push _)).antisymm (D.exp_abs_le_lem_38 (hTT'.push _))]
  refine ⟨fun p => X₁ p × X p, inferInstance, tensorKronecker B T', _, inferInstance, S, hB.tensorKronecker hT',
    core_arithmetic_ne_zero_lem_108 hB0 h_deriv_hyp_28, CoreArithmeticNs2010.core_arithmetic_eq_lem_11912 hP.witt_subspace_eq_lem_48
    ((TensorRestricts.sub' (fun _ z => (fun p => (z.1 p).1, (fun p => (z.1 p).2, z.2)))
    fun _ => mul_assoc _ _ _).trans ((TensorRestricts.core_arithmetic_eq_lem_114 _).tensorKronecker ((h_step_hyp_59430.push _).tensorKronecker (TensorRestricts.core_arithmetic_eq_lem_114 _)))) hS,
    hP.mono (le_of_eq ?_)⟩
  rw [D.core_arithmetic_eq_lem_19504 hB0 h_deriv_hyp_28, hφ]; field_simp [(D.exp_ne_zero_lem_12 T).ne']

theorem CoreArithmeticNs1164.core_arithmetic_prop_lem_3906 {S : (∀ v, Y' v) → ℚ} {T : (∀ v, Y'' v) → ℚ} (hST : CoreArithmeticNs2010 D.O S T)
    (h : D.CoreArithmeticNs1164 (tensorKronecker T U) r) : D.CoreArithmeticNs1164 (tensorKronecker S U) r := by
  obtain ⟨U₁, hU₁, h_step_hyp_28188, h_step_hyp_44378⟩ := core_arithmetic_prop_lem_56 U
  obtain ⟨X, _, B, Y₁, _, R, hB, h0, hR, hP⟩ := h
  have h2 := CoreArithmeticNs2010.core_arithmetic_eq_lem_11912 hP.witt_subspace_eq_lem_48 (((TensorRestricts.core_arithmetic_eq_lem_114 T).tensorKronecker ((TensorRestricts.core_arithmetic_eq_lem_114 _).tensorKronecker h_step_hyp_44378)).trans
    (TensorRestricts.sub' (fun _ z => (z.2.1, (z.1, z.2.2))) fun _ => mul_left_comm _ _ _)) hR
  refine ⟨X, inferInstance, B, _, inferInstance, R, hB, h0, CoreArithmeticNs2010.core_arithmetic_eq_lem_11912 hP.witt_subspace_eq_lem_48 ((TensorRestricts.sub'
    (fun _ z => (z.2.1, (z.1, z.2.2))) fun _ => mul_left_comm _ _ _).trans
    ((TensorRestricts.core_arithmetic_eq_lem_114 S).tensorKronecker ((TensorRestricts.core_arithmetic_eq_lem_114 _).tensorKronecker h_step_hyp_28188)))
    ((hST.tensorKronecker _ ((hB.push Sum.inl).tensorKronecker hU₁)).trans hP.witt_subspace_eq_lem_48 h2), hP⟩

theorem CoreArithmeticNs1164.matrix_linear_le_lem_14 (h : D.CoreArithmeticNs1164 (fun _ : P ⊕ Z → Unit => 1) r) : 1 ≤ r := by
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  refine (le_mul_iff_one_le_left (D.exp_ne_zero_lem_12 B)).1 (hP.le h0 (CoreArithmeticNs2010.core_arithmetic_eq_lem_11912 hP.witt_subspace_eq_lem_48
    (TensorRestricts.sub' (fun _ x => (x, ())) fun _ => (mul_one _).symm) hT))

variable (D)

noncomputable def ν (U : TensorSpectrum.PlacedSiteTensor ℚ (P ⊕ Z)) : ℝ := sInf {r | D.CoreArithmeticNs1164 U.f r}

variable {D} {A A' : TensorSpectrum.PlacedSiteTensor ℚ (P ⊕ Z)}

omit [Nonempty P] in
theorem core_arithmetic_le_lem_3252 (h : D.CoreArithmeticNs1164 A.f r) : D.ν A ≤ r :=
  csInf_le ⟨0, fun _ hr => CoreArithmeticNs1164.tensor_liouville_le_lem_6 hr⟩ h

theorem core_arithmetic_le_lem_4738 (h : ∀ r', D.CoreArithmeticNs1164 A.f r' → r ≤ r') : r ≤ D.ν A :=
  le_csInf ⟨_, CoreArithmeticNs1164.self A.f⟩ h

theorem core_arithmetic_le_lem_1992 {c : ℝ} (hc : 0 < c) (h : ∀ r, D.CoreArithmeticNs1164 A.f r → D.CoreArithmeticNs1164 A'.f (c * r)) :
    D.ν A' ≤ c * D.ν A :=
  (div_le_iff₀' hc).1 (core_arithmetic_le_lem_4738 fun r hr => (div_le_iff₀' hc).2 (core_arithmetic_le_lem_3252 (h r hr)))

theorem core_arithmetic_prop_lem_200 : TensorSpectrum.IsSubadditiveTensorNorm D.ν where
  mono S T H := core_arithmetic_le_lem_4738 fun r hr => core_arithmetic_le_lem_3252 (hr.tensor_liouville_le_lem_2 H)
  add X _ F G := sub_le_iff_le_add.1 (core_arithmetic_le_lem_4738 fun r hr =>
    sub_le_comm.1 (core_arithmetic_le_lem_4738 fun r' hr' => sub_le_iff_le_add'.2 (core_arithmetic_le_lem_3252 (hr.add hr'))))
  zero X _ := le_antisymm (core_arithmetic_le_lem_3252 ((CoreArithmeticNs1164.self 0).mono D.convex_measure_eq_lem_6856.le)) (core_arithmetic_le_lem_4738 fun _ hr => hr.tensor_liouville_le_lem_6)

theorem core_arithmetic_ne_zero_lem_52 : D.ν 1 = 1 := by
  have hu : D.u (fun _ : P ⊕ Z → Unit => (1 : ℚ)) = 1 := by
    rw [D.exp_le_lem_568 (by exact one_ne_zero), tensor_liouville_eq_zero_lem_68]; simp
  exact le_antisymm (core_arithmetic_le_lem_3252 (hu ▸ CoreArithmeticNs1164.self _)) (core_arithmetic_le_lem_4738 fun _ hr => hr.matrix_linear_le_lem_14)

end PlacedTensorLiouville.CoreArithmeticNs1896.ConvexMeasureNs30
