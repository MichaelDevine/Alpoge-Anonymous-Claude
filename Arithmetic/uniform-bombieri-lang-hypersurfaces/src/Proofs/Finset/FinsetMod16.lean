module

public import Proofs.Finset.ExpFinsetSumEq2

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs3216.AuxStruct10
open AuxNs289

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] (D : AuxStruct10 P Z Ω)
  {X : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)] [∀ v, Fintype (Y v)] [∀ v, Fintype (Y' v)]
  [∀ v, Fintype (Y'' v)]

def AuxNs2080 (U : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (X : P → Type) (_ : ∀ p, Fintype (X p)) (B : (∀ p, X p) → ℚ) (Y' : P ⊕ Z → Type) (_ : ∀ v, Fintype (Y' v))
    (T : (∀ v, Y' v) → ℚ), Integral B ∧ B ≠ 0 ∧ AuxNs3436 D.O (aux_sym_6806 (push Sum.inl B) U) T ∧ D.AuxNs1701 T (r * D.φ B)

variable {D} {U U' : (∀ v, Y v) → ℚ} {r r' : ℝ}

omit [∀ v, Fintype (Y v)] in
theorem AuxNs2080.mono (h : D.AuxNs2080 U r) (hr : r ≤ r') : D.AuxNs2080 U r' :=
  let ⟨X, _, B, Y', _, T, hB, h0, hle, hT⟩ := h
  ⟨X, _, B, Y', _, T, hB, h0, hle, hT.mono (mul_le_mul_of_nonneg_right hr (D.aux_lt_lem_933 B).le)⟩

omit [∀ v, Fintype (Y v)] in
theorem AuxNs2080.aux_sym_189 (h : D.AuxNs2080 U r) : 0 ≤ r :=
  let ⟨_, _, B, _, _, _, _, _, _, hT⟩ := h
  nonneg_of_mul_nonneg_left hT.aux_sym_189 (D.aux_lt_lem_933 B)

variable [Nonempty P]

theorem AuxNs2080.aux_sym_81 {W : (∀ v, Y' v) → ℚ} (h : D.AuxNs2080 U r) (hW : AuxNs451 W U) : D.AuxNs2080 W r :=
  let ⟨X, _, B, Y', _, T, hB, h0, hle, hT⟩ := h
  ⟨X, _, B, Y', _, T, hB, h0, hle.aux_lem_15440 hT.aux_decl_440 ((AuxNs451.aux_sym_169 _).aux_sym_6806 hW), hT⟩

theorem aux_exists_lem_5 {V : Type} {A : V → Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (A v)] (T : (∀ v, A v) → ℚ) : ∃ T' : (∀ v, A v) → ℚ, Integral T' ∧ AuxNs451 T T' ∧ AuxNs451 T' T := by
  obtain ⟨q, hq, hT⟩ := aux_lem_3193 T
  have := AuxNs451.smul (q : ℚ)⁻¹ ((q : ℚ) • T)
  rw [inv_smul_smul₀ (by exact_mod_cast hq.ne')] at this
  exact ⟨_, hT, this, AuxNs451.smul _ T⟩

theorem AuxNs2080.self (U : (∀ v, Y v) → ℚ) : D.AuxNs2080 U (D.u U) := by
  obtain ⟨T, hT, h₁, h₂⟩ := aux_exists_lem_5 U
  refine ⟨fun _ => Unit, inferInstance, finset_aux univ, Y, inferInstance, T, of_finset_lem_158 _, ne_zero_of_finset_lem_31 _,
    AuxNs3436.aux_lem_24561 hT (AuxNs451.trans ?_ h₁), (AuxNs1701.self hT).mono ?_⟩
  · exact AuxNs451.sub' (fun _ => Prod.snd) fun x => by simp [aux_sym_6806, push, finset_aux]
  · rw [φ, D.F.aux_sym_303]
    simpa using D.aux_le_lem_8865 h₂

theorem AuxNs2080.add (h : D.AuxNs2080 U r) (h' : D.AuxNs2080 U' r') : D.AuxNs2080 (U + U') (r + r') := by
  rcases eq_or_ne U 0 with rfl | hU
  · simpa using h'.mono (le_add_of_nonneg_left h.aux_sym_189)
  rcases eq_or_ne U' 0 with rfl | hU'
  · simpa using h.mono (le_add_of_nonneg_right h'.aux_sym_189)
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  obtain ⟨X', _, B', Y₂, _, T', hB', h_step_51736, hle', hT'⟩ := h'
  have aux_sym_8036 : T ≠ 0 := fun e => aux_ne_zero_lem_132 (aux_ne_zero_lem_129 h0 _) hU (aux_eq_zero_lem_1986 (e ▸ hle))
  have hne' : T' ≠ 0 := fun e => aux_ne_zero_lem_132 (aux_ne_zero_lem_129 h_step_51736 _) hU' (aux_eq_zero_lem_1986 (e ▸ hle'))
  have p₁ := hT.aux_sym_6806 (hB'.push Sum.inl)
  have p₂ := hT'.aux_sym_6806 (hB.push Sum.inl)
  have l₁ : AuxNs3436 D.O (aux_sym_6806 (push Sum.inl (aux_sym_6806 B B')) U) (aux_sym_6806 T (push Sum.inl B')) :=
    (hle.aux_sym_6806 _ (hB'.push _)).aux_lem_15440 p₁.aux_decl_440 <| AuxNs451.sub'
      (fun _ a => ((fun p => (a.1 p).1, a.2), fun p => (a.1 p).2)) fun x => mul_right_comm ..
  have l₂ : AuxNs3436 D.O (aux_sym_6806 (push Sum.inl (aux_sym_6806 B B')) U') (aux_sym_6806 T' (push Sum.inl B)) :=
    (hle'.aux_sym_6806 _ (hB.push _)).aux_lem_15440 p₂.aux_decl_440 <| AuxNs451.sub'
      (fun _ a => ((fun p => (a.1 p).2, a.2), fun p => (a.1 p).1)) fun x => by simp only [aux_sym_6806, push]; ring
  obtain ⟨R, hR, aux_sym_4631⟩ := p₁.aux_lem_9145 p₂ (aux_ne_zero_lem_132 aux_sym_8036 (aux_ne_zero_lem_129 h_step_51736 _)) (aux_ne_zero_lem_132 hne' (aux_ne_zero_lem_129 h0 _)) l₁ l₂
  refine ⟨_, inferInstance, aux_sym_6806 B B', _, inferInstance, R, hB.aux_sym_6806 hB', aux_ne_zero_lem_132 h0 h_step_51736, ?_, aux_sym_4631.mono (le_of_eq ?_)⟩
  · rwa [show aux_sym_6806 (push Sum.inl (aux_sym_6806 B B')) (U + U') = _ + _ from funext fun _ => mul_add ..]
  · rw [D.aux_eq_lem_14741 h0, D.aux_eq_lem_14741 h_step_51736, D.aux_eq_lem_12597 h0 h_step_51736]
    ring

theorem AuxNs2080.aux_lem_11735 (h : D.AuxNs2080 U r) (W : (∀ v, Y' v) → ℚ) : D.AuxNs2080 (aux_sym_6806 W U) (D.u W * r) := by
  obtain ⟨W', hW, h₁, h₂⟩ := aux_exists_lem_5 W
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  have p := hT.aux_sym_6806 hW
  refine AuxNs2080.aux_sym_81 (U := aux_sym_6806 W' U)
    ⟨X, inferInstance, B, _, _, _, hB, h0, (hle.aux_sym_6806 _ hW).aux_lem_15440 p.aux_decl_440 ?_, p.mono ?_⟩ (h₁.aux_sym_6806 (AuxNs451.aux_sym_169 U))
  · exact AuxNs451.sub' (fun _ a => ((a.1, a.2.2), a.2.1)) fun x => by simp only [aux_sym_6806]; ring
  · calc r * D.φ B * D.u W' ≤ r * D.φ B * D.u W := mul_le_mul_of_nonneg_left (D.aux_le_lem_8865 h₂) hT.aux_sym_189
      _ = _ := by ring

theorem AuxNs2080.aux_lem_30579 {T : (∀ p, X p) → ℚ} (h0 : T ≠ 0) (h : D.AuxNs2080 (aux_sym_6806 (push Sum.inl T) U) r) :
    D.AuxNs2080 U ((D.φ T)⁻¹ * r) := by
  obtain ⟨T', hT', h₁, h₂⟩ := aux_exists_lem_5 T
  obtain ⟨X', _, B, Y₁, _, R, hB, hB0, hle, hR⟩ := h.aux_sym_81 ((h₂.push Sum.inl).aux_sym_6806 (AuxNs451.aux_sym_169 U))
  have hφ : D.φ T' = D.φ T := by rw [φ, φ, le_antisymm (D.F.aux_sym_81 h₂ id) (D.F.aux_sym_81 h₁ id)]
  refine ⟨_, inferInstance, aux_sym_6806 B T', Y₁, _, R, hB.aux_sym_6806 hT', aux_ne_zero_lem_132 hB0 (h₁.aux_sym_356 h0),
    hle.aux_lem_15440 hR.aux_decl_440 ?_, hR.mono (le_of_eq ?_)⟩
  · exact AuxNs451.sub' (fun _ a => (fun p => (a.1 p).1, fun p => (a.1 p).2, a.2)) fun x => mul_assoc ..
  · rw [D.aux_eq_lem_12597 hB0 (h₁.aux_sym_356 h0), hφ]
    field_simp [(D.aux_lt_lem_933 T).ne']

theorem AuxNs2080.aux_lem_32932 {S : (∀ v, Y' v) → ℚ} {T : (∀ v, Y'' v) → ℚ} (hST : AuxNs3436 D.O S T) (h : D.AuxNs2080 (aux_sym_6806 T U) r) :
    D.AuxNs2080 (aux_sym_6806 S U) r := by
  obtain ⟨U', hU', h₁, h₂⟩ := aux_exists_lem_5 U
  obtain ⟨X, _, B, Y₁, _, R, hB, h0, hle, hR⟩ := h.aux_sym_81 ((AuxNs451.aux_sym_169 T).aux_sym_6806 h₂)
  refine AuxNs2080.aux_sym_81 (U := aux_sym_6806 S U') ⟨X, inferInstance, B, Y₁, _, R, hB, h0, ?_, hR⟩ ((AuxNs451.aux_sym_169 S).aux_sym_6806 h₁)
  have step := (hST.aux_sym_6806 _ ((hB.push Sum.inl).aux_sym_6806 hU')).trans hR.aux_decl_440 (hle.aux_lem_15440 hR.aux_decl_440
    (AuxNs451.sub' (fun _ a => (a.2.1, a.1, a.2.2)) fun x => mul_left_comm ..))
  exact step.aux_lem_15440 hR.aux_decl_440 (AuxNs451.sub' (fun _ a => (a.2.1, a.1, a.2.2)) fun x => mul_left_comm ..)

theorem AuxNs2080.aux_sym_95 (h : D.AuxNs2080 (fun _ : P ⊕ Z → Unit => 1) r) : 1 ≤ r := by
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  have := hT.le h0 (hle.aux_lem_15440 hT.aux_decl_440 (AuxNs451.sub' (fun _ a => (a, ())) fun x => (mul_one _).symm))
  exact (le_mul_iff_one_le_left (D.aux_lt_lem_933 B)).1 this

variable (D)

noncomputable def ν (U : aux_sym_6343.aux_decl_822 ℚ (P ⊕ Z)) : ℝ := sInf {r | D.AuxNs2080 U.f r}

variable {D} {A A' : aux_sym_6343.aux_decl_822 ℚ (P ⊕ Z)}

omit [Nonempty P] in
theorem aux_le_lem_5012 (h : D.AuxNs2080 A.f r) : D.ν A ≤ r := csInf_le ⟨0, fun _ h => AuxNs2080.aux_sym_189 h⟩ h

theorem aux_le_lem_7335 (h : ∀ r', D.AuxNs2080 A.f r' → r ≤ r') : r ≤ D.ν A := le_csInf ⟨_, AuxNs2080.self A.f⟩ h

theorem aux_le_lem_2977 {c : ℝ} (hc : 0 < c) (h : ∀ r, D.AuxNs2080 A.f r → D.AuxNs2080 A'.f (c * r)) : D.ν A' ≤ c * D.ν A := by
  rw [← div_le_iff₀' hc]
  exact aux_le_lem_7335 fun r hr => (div_le_iff₀' hc).2 (aux_le_lem_5012 (h r hr))

theorem aux_sym_699 : aux_sym_6343.AuxStruct2 D.ν where
  mono S T h := aux_le_lem_7335 fun _ hr => aux_le_lem_5012 (hr.aux_sym_81 h)
  add X _ S T := by
    rw [← sub_le_iff_le_add]
    refine aux_le_lem_7335 fun r hr => ?_
    rw [sub_le_comm]
    exact aux_le_lem_7335 fun r' hr' => sub_le_iff_le_add'.2 (aux_le_lem_5012 (hr.add hr'))
  zero X _ := le_antisymm ((aux_le_lem_5012 (AuxNs2080.self _)).trans_eq D.aux_lem_29722) (aux_le_lem_7335 fun _ h => h.aux_sym_189)

theorem aux_eq_lem_750 : D.ν 1 = 1 := by
  refine le_antisymm ((aux_le_lem_5012 (AuxNs2080.self _)).trans_eq ?_) (aux_le_lem_7335 fun _ h => h.aux_sym_95)
  have h1 : (fun _ : P ⊕ Z → Unit => (1 : ℚ)) ≠ 0 := fun e => one_ne_zero (congrFun e fun _ => ())
  exact (D.exp_eq_lem_96 h1).trans (by rw [aux_eq_zero_lem_1801, zero_div, Real.exp_zero])

end aux_sym_4249.AuxNs3216.AuxStruct10
