module

public import Proofs.CoreArithmetic.CoreArithmeticNs1896CoreArithmeticSum

@[expose] public section

open Finset

namespace PlacedTensorLiouville.CoreArithmeticNs1896.ConvexMeasureNs30
open CoreArithmeticNs144

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] (D : ConvexMeasureNs30 P Z Ω)
  {X : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)] [∀ v, Fintype (Y v)] [∀ v, Fintype (Y' v)]
  [∀ v, Fintype (Y'' v)]

def CoreArithmeticNs1164 (U : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (X : P → Type) (_ : ∀ p, Fintype (X p)) (B : (∀ p, X p) → ℚ) (Y' : P ⊕ Z → Type) (_ : ∀ v, Fintype (Y' v))
    (T : (∀ v, Y' v) → ℚ), Integral B ∧ B ≠ 0 ∧ CoreArithmeticNs2010 D.O (tensorKronecker (push Sum.inl B) U) T ∧ D.CoreArithmeticNs928 T (r * D.φ B)

variable {D} {U U' : (∀ v, Y v) → ℚ} {r r' : ℝ}

omit [∀ v, Fintype (Y v)] in
theorem CoreArithmeticNs1164.mono (h : D.CoreArithmeticNs1164 U r) (hr : r ≤ r') : D.CoreArithmeticNs1164 U r' :=
  let ⟨X, _, B, Y', _, T, hB, h0, hle, hT⟩ := h
  ⟨X, _, B, Y', _, T, hB, h0, hle, hT.mono (mul_le_mul_of_nonneg_right hr (D.exp_ne_zero_lem_12 B).le)⟩

omit [∀ v, Fintype (Y v)] in
theorem CoreArithmeticNs1164.tensor_liouville_le_lem_6 (h : D.CoreArithmeticNs1164 U r) : 0 ≤ r :=
  let ⟨_, _, B, _, _, _, _, _, _, hT⟩ := h
  nonneg_of_mul_nonneg_left hT.tensor_liouville_le_lem_6 (D.exp_ne_zero_lem_12 B)

variable [Nonempty P]

theorem CoreArithmeticNs1164.tensor_liouville_le_lem_2 {W : (∀ v, Y' v) → ℚ} (h : D.CoreArithmeticNs1164 U r) (hW : TensorRestricts W U) : D.CoreArithmeticNs1164 W r :=
  let ⟨X, _, B, Y', _, T, hB, h0, hle, hT⟩ := h
  ⟨X, _, B, Y', _, T, hB, h0, hle.core_arithmetic_eq_lem_11912 hT.witt_subspace_eq_lem_48 ((TensorRestricts.core_arithmetic_eq_lem_114 _).tensorKronecker hW), hT⟩

theorem core_arithmetic_prop_lem_56 {V : Type} {A : V → Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (A v)] (T : (∀ v, A v) → ℚ) : ∃ T' : (∀ v, A v) → ℚ, Integral T' ∧ TensorRestricts T T' ∧ TensorRestricts T' T := by
  obtain ⟨q, hq, hT⟩ := core_arithmetic_lt_lem_66 T
  have := TensorRestricts.smul (q : ℚ)⁻¹ ((q : ℚ) • T)
  rw [inv_smul_smul₀ (by exact_mod_cast hq.ne')] at this
  exact ⟨_, hT, this, TensorRestricts.smul _ T⟩

theorem CoreArithmeticNs1164.self (U : (∀ v, Y v) → ℚ) : D.CoreArithmeticNs1164 U (D.u U) := by
  obtain ⟨T, hT, h₁, h₂⟩ := core_arithmetic_prop_lem_56 U
  refine ⟨fun _ => Unit, inferInstance, core_arithmetic_prop_lem_1934 univ, Y, inferInstance, T, core_arithmetic_exists_lem_546 _, core_arithmetic_ne_zero_lem_664 _,
    CoreArithmeticNs2010.core_arithmetic_eq_lem_18900 hT (TensorRestricts.trans ?_ h₁), (CoreArithmeticNs928.self hT).mono ?_⟩
  · exact TensorRestricts.sub' (fun _ => Prod.snd) fun x => by simp [tensorKronecker, push, core_arithmetic_prop_lem_1934]
  · rw [φ, D.F.tensor_liouville_prop_lem_2]
    simpa using D.exp_abs_le_lem_38 h₂

theorem CoreArithmeticNs1164.add (h : D.CoreArithmeticNs1164 U r) (h' : D.CoreArithmeticNs1164 U' r') : D.CoreArithmeticNs1164 (U + U') (r + r') := by
  rcases eq_or_ne U 0 with rfl | hU
  · simpa using h'.mono (le_add_of_nonneg_left h.tensor_liouville_le_lem_6)
  rcases eq_or_ne U' 0 with rfl | hU'
  · simpa using h.mono (le_add_of_nonneg_right h'.tensor_liouville_le_lem_6)
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  obtain ⟨X', _, B', Y₂, _, T', hB', h_deriv_hyp_28, hle', hT'⟩ := h'
  have coeff_ne_zero_of_val_lem : T ≠ 0 := fun e => core_arithmetic_ne_zero_lem_108 (core_arithmetic_ne_zero_lem_100 h0 _) hU (tensor_liouville_eq_zero_lem_78 (e ▸ hle))
  have hne' : T' ≠ 0 := fun e => core_arithmetic_ne_zero_lem_108 (core_arithmetic_ne_zero_lem_100 h_deriv_hyp_28 _) hU' (tensor_liouville_eq_zero_lem_78 (e ▸ hle'))
  have p₁ := hT.tensorKronecker (hB'.push Sum.inl)
  have p₂ := hT'.tensorKronecker (hB.push Sum.inl)
  have l₁ : CoreArithmeticNs2010 D.O (tensorKronecker (push Sum.inl (tensorKronecker B B')) U) (tensorKronecker T (push Sum.inl B')) :=
    (hle.tensorKronecker _ (hB'.push _)).core_arithmetic_eq_lem_11912 p₁.witt_subspace_eq_lem_48 <| TensorRestricts.sub'
      (fun _ a => ((fun p => (a.1 p).1, a.2), fun p => (a.1 p).2)) fun x => mul_right_comm ..
  have l₂ : CoreArithmeticNs2010 D.O (tensorKronecker (push Sum.inl (tensorKronecker B B')) U') (tensorKronecker T' (push Sum.inl B)) :=
    (hle'.tensorKronecker _ (hB.push _)).core_arithmetic_eq_lem_11912 p₂.witt_subspace_eq_lem_48 <| TensorRestricts.sub'
      (fun _ a => ((fun p => (a.1 p).2, a.2), fun p => (a.1 p).1)) fun x => by simp only [tensorKronecker, push]; ring
  obtain ⟨R, hR, core_arithmetic_exists_lem_564⟩ := p₁.core_arithmetic_prop_lem_1092 p₂ (core_arithmetic_ne_zero_lem_108 coeff_ne_zero_of_val_lem (core_arithmetic_ne_zero_lem_100 h_deriv_hyp_28 _)) (core_arithmetic_ne_zero_lem_108 hne' (core_arithmetic_ne_zero_lem_100 h0 _)) l₁ l₂
  refine ⟨_, inferInstance, tensorKronecker B B', _, inferInstance, R, hB.tensorKronecker hB', core_arithmetic_ne_zero_lem_108 h0 h_deriv_hyp_28, ?_, core_arithmetic_exists_lem_564.mono (le_of_eq ?_)⟩
  · rwa [show tensorKronecker (push Sum.inl (tensorKronecker B B')) (U + U') = _ + _ from funext fun _ => mul_add ..]
  · rw [D.core_arithmetic_eq_lem_22872 h0, D.core_arithmetic_eq_lem_22872 h_deriv_hyp_28, D.core_arithmetic_eq_lem_19504 h0 h_deriv_hyp_28]
    ring

theorem CoreArithmeticNs1164.core_arithmetic_eq_lem_9070 (h : D.CoreArithmeticNs1164 U r) (W : (∀ v, Y' v) → ℚ) : D.CoreArithmeticNs1164 (tensorKronecker W U) (D.u W * r) := by
  obtain ⟨W', hW, h₁, h₂⟩ := core_arithmetic_prop_lem_56 W
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  have p := hT.tensorKronecker hW
  refine CoreArithmeticNs1164.tensor_liouville_le_lem_2 (U := tensorKronecker W' U)
    ⟨X, inferInstance, B, _, _, _, hB, h0, (hle.tensorKronecker _ hW).core_arithmetic_eq_lem_11912 p.witt_subspace_eq_lem_48 ?_, p.mono ?_⟩ (h₁.tensorKronecker (TensorRestricts.core_arithmetic_eq_lem_114 U))
  · exact TensorRestricts.sub' (fun _ a => ((a.1, a.2.2), a.2.1)) fun x => by simp only [tensorKronecker]; ring
  · calc r * D.φ B * D.u W' ≤ r * D.φ B * D.u W := mul_le_mul_of_nonneg_left (D.exp_abs_le_lem_38 h₂) hT.tensor_liouville_le_lem_6
      _ = _ := by ring

theorem CoreArithmeticNs1164.core_arithmetic_prop_lem_3604 {T : (∀ p, X p) → ℚ} (h0 : T ≠ 0) (h : D.CoreArithmeticNs1164 (tensorKronecker (push Sum.inl T) U) r) :
    D.CoreArithmeticNs1164 U ((D.φ T)⁻¹ * r) := by
  obtain ⟨T', hT', h₁, h₂⟩ := core_arithmetic_prop_lem_56 T
  obtain ⟨X', _, B, Y₁, _, R, hB, hB0, hle, hR⟩ := h.tensor_liouville_le_lem_2 ((h₂.push Sum.inl).tensorKronecker (TensorRestricts.core_arithmetic_eq_lem_114 U))
  have hφ : D.φ T' = D.φ T := by rw [φ, φ, le_antisymm (D.F.tensor_liouville_le_lem_2 h₂ id) (D.F.tensor_liouville_le_lem_2 h₁ id)]
  refine ⟨_, inferInstance, tensorKronecker B T', Y₁, _, R, hB.tensorKronecker hT', core_arithmetic_ne_zero_lem_108 hB0 (h₁.matrix_linear_ne_zero_lem_18 h0),
    hle.core_arithmetic_eq_lem_11912 hR.witt_subspace_eq_lem_48 ?_, hR.mono (le_of_eq ?_)⟩
  · exact TensorRestricts.sub' (fun _ a => (fun p => (a.1 p).1, fun p => (a.1 p).2, a.2)) fun x => mul_assoc ..
  · rw [D.core_arithmetic_eq_lem_19504 hB0 (h₁.matrix_linear_ne_zero_lem_18 h0), hφ]
    field_simp [(D.exp_ne_zero_lem_12 T).ne']

theorem CoreArithmeticNs1164.core_arithmetic_prop_lem_3906 {S : (∀ v, Y' v) → ℚ} {T : (∀ v, Y'' v) → ℚ} (hST : CoreArithmeticNs2010 D.O S T) (h : D.CoreArithmeticNs1164 (tensorKronecker T U) r) :
    D.CoreArithmeticNs1164 (tensorKronecker S U) r := by
  obtain ⟨U', hU', h₁, h₂⟩ := core_arithmetic_prop_lem_56 U
  obtain ⟨X, _, B, Y₁, _, R, hB, h0, hle, hR⟩ := h.tensor_liouville_le_lem_2 ((TensorRestricts.core_arithmetic_eq_lem_114 T).tensorKronecker h₂)
  refine CoreArithmeticNs1164.tensor_liouville_le_lem_2 (U := tensorKronecker S U') ⟨X, inferInstance, B, Y₁, _, R, hB, h0, ?_, hR⟩ ((TensorRestricts.core_arithmetic_eq_lem_114 S).tensorKronecker h₁)
  have step := (hST.tensorKronecker _ ((hB.push Sum.inl).tensorKronecker hU')).trans hR.witt_subspace_eq_lem_48 (hle.core_arithmetic_eq_lem_11912 hR.witt_subspace_eq_lem_48
    (TensorRestricts.sub' (fun _ a => (a.2.1, a.1, a.2.2)) fun x => mul_left_comm ..))
  exact step.core_arithmetic_eq_lem_11912 hR.witt_subspace_eq_lem_48 (TensorRestricts.sub' (fun _ a => (a.2.1, a.1, a.2.2)) fun x => mul_left_comm ..)

theorem CoreArithmeticNs1164.matrix_linear_le_lem_14 (h : D.CoreArithmeticNs1164 (fun _ : P ⊕ Z → Unit => 1) r) : 1 ≤ r := by
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  have := hT.le h0 (hle.core_arithmetic_eq_lem_11912 hT.witt_subspace_eq_lem_48 (TensorRestricts.sub' (fun _ a => (a, ())) fun x => (mul_one _).symm))
  exact (le_mul_iff_one_le_left (D.exp_ne_zero_lem_12 B)).1 this

variable (D)

noncomputable def ν (U : TensorSpectrum.PlacedSiteTensor ℚ (P ⊕ Z)) : ℝ := sInf {r | D.CoreArithmeticNs1164 U.f r}

variable {D} {A A' : TensorSpectrum.PlacedSiteTensor ℚ (P ⊕ Z)}

omit [Nonempty P] in
theorem core_arithmetic_le_lem_3252 (h : D.CoreArithmeticNs1164 A.f r) : D.ν A ≤ r := csInf_le ⟨0, fun _ h => CoreArithmeticNs1164.tensor_liouville_le_lem_6 h⟩ h

theorem core_arithmetic_le_lem_4738 (h : ∀ r', D.CoreArithmeticNs1164 A.f r' → r ≤ r') : r ≤ D.ν A := le_csInf ⟨_, CoreArithmeticNs1164.self A.f⟩ h

theorem core_arithmetic_le_lem_1992 {c : ℝ} (hc : 0 < c) (h : ∀ r, D.CoreArithmeticNs1164 A.f r → D.CoreArithmeticNs1164 A'.f (c * r)) : D.ν A' ≤ c * D.ν A := by
  rw [← div_le_iff₀' hc]
  exact core_arithmetic_le_lem_4738 fun r hr => (div_le_iff₀' hc).2 (core_arithmetic_le_lem_3252 (h r hr))

theorem core_arithmetic_prop_lem_200 : TensorSpectrum.IsSubadditiveTensorNorm D.ν where
  mono S T h := core_arithmetic_le_lem_4738 fun _ hr => core_arithmetic_le_lem_3252 (hr.tensor_liouville_le_lem_2 h)
  add X _ S T := by
    rw [← sub_le_iff_le_add]
    refine core_arithmetic_le_lem_4738 fun r hr => ?_
    rw [sub_le_comm]
    exact core_arithmetic_le_lem_4738 fun r' hr' => sub_le_iff_le_add'.2 (core_arithmetic_le_lem_3252 (hr.add hr'))
  zero X _ := le_antisymm ((core_arithmetic_le_lem_3252 (CoreArithmeticNs1164.self _)).trans_eq D.convex_measure_eq_lem_6856) (core_arithmetic_le_lem_4738 fun _ h => h.tensor_liouville_le_lem_6)

theorem core_arithmetic_ne_zero_lem_52 : D.ν 1 = 1 := by
  refine le_antisymm ((core_arithmetic_le_lem_3252 (CoreArithmeticNs1164.self _)).trans_eq ?_) (core_arithmetic_le_lem_4738 fun _ h => h.matrix_linear_le_lem_14)
  have h1 : (fun _ : P ⊕ Z → Unit => (1 : ℚ)) ≠ 0 := fun e => one_ne_zero (congrFun e fun _ => ())
  exact (D.exp_le_lem_568 h1).trans (by rw [tensor_liouville_eq_zero_lem_68, zero_div, Real.exp_zero])

end PlacedTensorLiouville.CoreArithmeticNs1896.ConvexMeasureNs30
