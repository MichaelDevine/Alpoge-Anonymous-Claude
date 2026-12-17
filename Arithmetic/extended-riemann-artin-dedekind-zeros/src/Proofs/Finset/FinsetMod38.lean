module

public import Proofs.Finset.ExpFinsetSumEq3

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs3216.AuxStruct10
open AuxNs289

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  (D : AuxStruct10 P Z Ω) {X : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

def AuxNs2080 (U : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (X : P → Type) (_ : ∀ p, Fintype (X p)) (B : (∀ p, X p) → ℚ) (Y' : P ⊕ Z → Type)
    (_ : ∀ v, Fintype (Y' v)) (T : (∀ v, Y' v) → ℚ),
    Integral B ∧ B ≠ 0 ∧ AuxNs3436 D.O (aux_sym_6806 (push Sum.inl B) U) T ∧ D.AuxNs1701 T (r * D.φ B)

variable {D} {U U' : (∀ v, Y v) → ℚ} {r r' : ℝ}

omit [∀ v, Fintype (Y v)] in
theorem AuxNs2080.mono (h : D.AuxNs2080 U r) (hr : r ≤ r') : D.AuxNs2080 U r' := by
  obtain ⟨X, _, B, Y', _, T, hB, h0, hT, hP⟩ := h
  exact ⟨X, inferInstance, B, Y', inferInstance, T, hB, h0, hT, hP.mono (by nlinarith [D.aux_lt_lem_933 B])⟩

omit [∀ v, Fintype (Y v)] in
theorem AuxNs2080.aux_sym_189 (h : D.AuxNs2080 U r) : 0 ≤ r := by
  obtain ⟨X, _, B, Y', _, T, -, -, -, hP⟩ := h
  exact (mul_nonneg_iff_of_pos_right (D.aux_lt_lem_933 B)).1 hP.aux_sym_189

variable [Nonempty P]

theorem AuxNs2080.aux_sym_81 {W : (∀ v, Y' v) → ℚ} (h : D.AuxNs2080 U r) (hW : AuxNs451 W U) : D.AuxNs2080 W r := by
  obtain ⟨X, _, B, Y', _, T, hB, h0, hT, hP⟩ := h
  exact ⟨X, inferInstance, B, Y', inferInstance, T, hB, h0,
    AuxNs3436.aux_lem_15440 hP.aux_decl_440 ((AuxNs451.aux_sym_169 _).aux_sym_6806 hW) hT, hP⟩

theorem aux_exists_lem_5 {V : Type} {A : V → Type} [Fintype V] [DecidableEq V]
    [Nonempty V] [∀ v, Fintype (A v)] (T : (∀ v, A v) → ℚ) :
    ∃ T' : (∀ v, A v) → ℚ, Integral T' ∧ AuxNs451 T T' ∧ AuxNs451 T' T := by
  obtain ⟨q, hq, hT⟩ := aux_lem_3193 T
  refine ⟨_, hT, ?_, AuxNs451.smul _ T⟩
  simpa [hq.ne'] using AuxNs451.smul (q : ℚ)⁻¹ ((q : ℚ) • T)

theorem AuxNs2080.self (U : (∀ v, Y v) → ℚ) : D.AuxNs2080 U (D.u U) := by
  obtain ⟨U', hU', h, h'⟩ := aux_exists_lem_5 U
  have hB : Integral (1 : (P → Unit) → ℚ) := fun _ => ⟨1, by simp⟩
  have hI := (hB.push Sum.inl).aux_sym_6806 hU'
  refine ⟨fun _ => Unit, inferInstance, 1, _, _, _, hB, one_ne_zero,
    AuxNs3436.aux_lem_24561 hI ((AuxNs451.aux_sym_169 _).aux_sym_6806 h),
    (AuxNs1701.self hI).mono (le_of_eq ?_)⟩
  rw [D.aux_eq_lem_12242, D.aux_eq_lem_14741 one_ne_zero, (D.aux_le_lem_8865 h').antisymm (D.aux_le_lem_8865 h), mul_comm]

theorem AuxNs2080.add (h : D.AuxNs2080 U r) (h' : D.AuxNs2080 U' r') : D.AuxNs2080 (U + U') (r + r') := by
  rcases eq_or_ne U 0 with rfl | hU
  · simpa using h'.mono (le_add_of_nonneg_left h.aux_sym_189)
  rcases eq_or_ne U' 0 with rfl | hU'
  · simpa using h.mono (le_add_of_nonneg_right h'.aux_sym_189)
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  obtain ⟨X', _, B', Y₂, _, T', hB', h_step_51736, hT', hP'⟩ := h'
  have aux_sym_4786 : T ≠ 0 := fun e => aux_ne_zero_lem_132 (aux_ne_zero_lem_129 h0 _) hU (aux_eq_zero_lem_1986 (e ▸ hT))
  have h_step_19614 : T' ≠ 0 := fun e => aux_ne_zero_lem_132 (aux_ne_zero_lem_129 h_step_51736 _) hU' (aux_eq_zero_lem_1986 (e ▸ hT'))
  obtain ⟨V, hV, h_step_9001⟩ := (hP.aux_sym_6806 (hB'.push Sum.inl)).aux_lem_9145 (hP'.aux_sym_6806 (hB.push Sum.inl))
    (aux_ne_zero_lem_132 aux_sym_4786 (aux_ne_zero_lem_129 h_step_51736 _)) (aux_ne_zero_lem_132 h_step_19614 (aux_ne_zero_lem_129 h0 _))
    (S := aux_sym_6806 (push Sum.inl (aux_sym_6806 B B')) U) (S' := aux_sym_6806 (push Sum.inl (aux_sym_6806 B B')) U')
    (AuxNs3436.aux_lem_15440 (hP.aux_decl_440.aux_sym_6806 (hB'.push _)) (AuxNs451.sub'
      (fun _ z => ((fun p => (z.1 p).1, z.2), fun p => (z.1 p).2)) fun _ => mul_right_comm _ _ _)
      (hT.aux_sym_6806 _ (hB'.push Sum.inl)))
    (AuxNs3436.aux_lem_15440 (hP'.aux_decl_440.aux_sym_6806 (hB.push _)) (AuxNs451.sub'
      (fun _ z => ((fun p => (z.1 p).2, z.2), fun p => (z.1 p).1)) fun _ => mul_rotate _ _ _)
      (hT'.aux_sym_6806 _ (hB.push Sum.inl)))
  refine ⟨fun p => X p × X' p, inferInstance, aux_sym_6806 B B', _, inferInstance, V, hB.aux_sym_6806 hB',
    aux_ne_zero_lem_132 h0 h_step_51736, ?_, h_step_9001.mono (le_of_eq ?_)⟩
  · convert hV using 1; ext; simp [aux_sym_6806, mul_add]
  · rw [D.aux_eq_lem_14741 h0, D.aux_eq_lem_14741 h_step_51736, D.aux_eq_lem_12597 h0 h_step_51736]; ring

theorem AuxNs2080.aux_lem_11735 (h : D.AuxNs2080 U r) (W : (∀ v, Y' v) → ℚ) :
    D.AuxNs2080 (aux_sym_6806 W U) (D.u W * r) := by
  obtain ⟨W', hW', hWW', h_step_34033⟩ := aux_exists_lem_5 W
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  refine ⟨X, inferInstance, B, _, inferInstance, _, hB, h0,
    AuxNs3436.aux_lem_15440 (hP.aux_decl_440.aux_sym_6806 hW') ((AuxNs451.sub'
    (fun _ z => ((z.1, z.2.2), z.2.1)) fun _ => by unfold aux_sym_6806; ring).trans
    ((AuxNs451.aux_sym_169 _).aux_sym_6806 hWW')) (hT.aux_sym_6806 _ hW'), (hP.aux_sym_6806 hW').mono (le_of_eq ?_)⟩
  rw [(D.aux_le_lem_8865 h_step_34033).antisymm (D.aux_le_lem_8865 hWW')]; ring

theorem AuxNs2080.aux_lem_30579 {T : (∀ p, X p) → ℚ} (h0 : T ≠ 0)
    (h : D.AuxNs2080 (aux_sym_6806 (push Sum.inl T) U) r) : D.AuxNs2080 U ((D.φ T)⁻¹ * r) := by
  obtain ⟨T', hT', hTT', h_step_52583⟩ := aux_exists_lem_5 T
  obtain ⟨X₁, _, B, Y₁, _, S, hB, hB0, hS, hP⟩ := h
  have h_step_51736 : T' ≠ 0 := hTT'.aux_sym_356 h0
  have hφ : D.φ T' = D.φ T := by
    rw [← D.aux_eq_lem_14741 h_step_51736, ← D.aux_eq_lem_14741 h0,
      (D.aux_le_lem_8865 (h_step_52583.push _)).antisymm (D.aux_le_lem_8865 (hTT'.push _))]
  refine ⟨fun p => X₁ p × X p, inferInstance, aux_sym_6806 B T', _, inferInstance, S, hB.aux_sym_6806 hT',
    aux_ne_zero_lem_132 hB0 h_step_51736, AuxNs3436.aux_lem_15440 hP.aux_decl_440
    ((AuxNs451.sub' (fun _ z => (fun p => (z.1 p).1, (fun p => (z.1 p).2, z.2)))
    fun _ => mul_assoc _ _ _).trans ((AuxNs451.aux_sym_169 _).aux_sym_6806 ((h_step_52583.push _).aux_sym_6806 (AuxNs451.aux_sym_169 _)))) hS,
    hP.mono (le_of_eq ?_)⟩
  rw [D.aux_eq_lem_12597 hB0 h_step_51736, hφ]; field_simp [(D.aux_lt_lem_933 T).ne']

theorem AuxNs2080.aux_lem_32932 {S : (∀ v, Y' v) → ℚ} {T : (∀ v, Y'' v) → ℚ} (hST : AuxNs3436 D.O S T)
    (h : D.AuxNs2080 (aux_sym_6806 T U) r) : D.AuxNs2080 (aux_sym_6806 S U) r := by
  obtain ⟨U₁, hU₁, h_step_24920, h_step_39203⟩ := aux_exists_lem_5 U
  obtain ⟨X, _, B, Y₁, _, R, hB, h0, hR, hP⟩ := h
  have h2 := AuxNs3436.aux_lem_15440 hP.aux_decl_440 (((AuxNs451.aux_sym_169 T).aux_sym_6806 ((AuxNs451.aux_sym_169 _).aux_sym_6806 h_step_39203)).trans
    (AuxNs451.sub' (fun _ z => (z.2.1, (z.1, z.2.2))) fun _ => mul_left_comm _ _ _)) hR
  refine ⟨X, inferInstance, B, _, inferInstance, R, hB, h0, AuxNs3436.aux_lem_15440 hP.aux_decl_440 ((AuxNs451.sub'
    (fun _ z => (z.2.1, (z.1, z.2.2))) fun _ => mul_left_comm _ _ _).trans
    ((AuxNs451.aux_sym_169 S).aux_sym_6806 ((AuxNs451.aux_sym_169 _).aux_sym_6806 h_step_24920)))
    ((hST.aux_sym_6806 _ ((hB.push Sum.inl).aux_sym_6806 hU₁)).trans hP.aux_decl_440 h2), hP⟩

theorem AuxNs2080.aux_sym_95 (h : D.AuxNs2080 (fun _ : P ⊕ Z → Unit => 1) r) : 1 ≤ r := by
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  refine (le_mul_iff_one_le_left (D.aux_lt_lem_933 B)).1 (hP.le h0 (AuxNs3436.aux_lem_15440 hP.aux_decl_440
    (AuxNs451.sub' (fun _ x => (x, ())) fun _ => (mul_one _).symm) hT))

variable (D)

noncomputable def ν (U : aux_sym_6343.aux_decl_822 ℚ (P ⊕ Z)) : ℝ := sInf {r | D.AuxNs2080 U.f r}

variable {D} {A A' : aux_sym_6343.aux_decl_822 ℚ (P ⊕ Z)}

omit [Nonempty P] in
theorem aux_le_lem_5012 (h : D.AuxNs2080 A.f r) : D.ν A ≤ r :=
  csInf_le ⟨0, fun _ hr => AuxNs2080.aux_sym_189 hr⟩ h

theorem aux_le_lem_7335 (h : ∀ r', D.AuxNs2080 A.f r' → r ≤ r') : r ≤ D.ν A :=
  le_csInf ⟨_, AuxNs2080.self A.f⟩ h

theorem aux_le_lem_2977 {c : ℝ} (hc : 0 < c) (h : ∀ r, D.AuxNs2080 A.f r → D.AuxNs2080 A'.f (c * r)) :
    D.ν A' ≤ c * D.ν A :=
  (div_le_iff₀' hc).1 (aux_le_lem_7335 fun r hr => (div_le_iff₀' hc).2 (aux_le_lem_5012 (h r hr)))

theorem aux_sym_699 : aux_sym_6343.AuxStruct2 D.ν where
  mono S T H := aux_le_lem_7335 fun r hr => aux_le_lem_5012 (hr.aux_sym_81 H)
  add X _ F G := sub_le_iff_le_add.1 (aux_le_lem_7335 fun r hr =>
    sub_le_comm.1 (aux_le_lem_7335 fun r' hr' => sub_le_iff_le_add'.2 (aux_le_lem_5012 (hr.add hr'))))
  zero X _ := le_antisymm (aux_le_lem_5012 ((AuxNs2080.self 0).mono D.aux_lem_29722.le)) (aux_le_lem_7335 fun _ hr => hr.aux_sym_189)

theorem aux_eq_lem_750 : D.ν 1 = 1 := by
  have hu : D.u (fun _ : P ⊕ Z → Unit => (1 : ℚ)) = 1 := by
    rw [D.exp_eq_lem_96 (by exact one_ne_zero), aux_eq_zero_lem_1801]; simp
  exact le_antisymm (aux_le_lem_5012 (hu ▸ AuxNs2080.self _)) (aux_le_lem_7335 fun _ hr => hr.aux_sym_95)

end aux_sym_4249.AuxNs3216.AuxStruct10
