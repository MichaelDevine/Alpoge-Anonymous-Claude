module

public import Proofs.Matrix.MatrixFinset3

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5798

variable {ρ κ ρ' κ' : Type} {I : Finset auxDef_9505} {E : Finset ℝ} {J : auxDef_6965 auxDef_9505} {W : ℝ}

def AuxNs1162 [Fintype ρ] [Fintype κ] (J : auxDef_6965 auxDef_9505) (W : ℝ) (s : aux_sym_10109 auxDef_9505 ρ κ) (r : ℝ) : Prop :=
  ∀ sh w, sumDef_25 J s sh → MatrixSumStruct2 s.v sh w → r + matrixLogSumDef s.v w ≤ W * J s

section sum
variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} {sh : κ ⊕ κ' → ℝ}
  {w : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℝ}

theorem aux_lem_30792 (h : MatrixSumStruct2 (s.aux_sym_39 s').v sh w) : MatrixSumStruct2 s.v (fun i => sh (.inl i)) w.toBlocks₁₁ where
  nonneg j i := h.nonneg _ _
  supp j i aux_sym_6589 := h.supp (.inl j) (.inl i) aux_sym_6589
  row j := by
    have := h.row (.inl j)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun i _ => h.supp (.inl j) (.inr i) rfl, add_zero] at this
  col i := by
    have := h.col (.inl i)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun j _ => h.supp (.inr j) (.inl i) rfl, add_zero] at this

theorem aux_lem_16002 (h : MatrixSumStruct2 (s.aux_sym_39 s').v sh w) : MatrixSumStruct2 s'.v (fun i => sh (.inr i)) w.toBlocks₂₂ where
  nonneg j i := h.nonneg _ _
  supp j i aux_sym_6589 := h.supp (.inr j) (.inr i) aux_sym_6589
  row j := by
    have := h.row (.inr j)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun i _ => h.supp (.inr j) (.inl i) rfl, zero_add] at this
  col i := by
    have := h.col (.inr i)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun j _ => h.supp (.inl j) (.inr i) rfl, zero_add] at this

theorem aux_eq_lem_5240 (h : MatrixSumStruct2 (s.aux_sym_39 s').v sh w) :
    matrixLogSumDef (s.aux_sym_39 s').v w = matrixLogSumDef s.v w.toBlocks₁₁ + matrixLogSumDef s'.v w.toBlocks₂₂ := by
  have h₁ : ∀ j i, w (.inl j) (.inr i) = 0 := fun j i => h.supp _ _ rfl
  have h₂ : ∀ j i, w (.inr j) (.inl i) = 0 := fun j i => h.supp _ _ rfl
  simp only [matrixLogSumDef, Fintype.sum_sum_type, h₁, h₂, zero_mul, Real.negMulLog_zero, add_zero, sum_const_zero,
    zero_add]
  rfl

variable [DecidableEq ρ] [DecidableEq ρ'] (aux_sym_1264 : auxDef_8683 I E J) (hs : s.AuxNs91 (aux_sym_141 I E))
  (hs' : s'.AuxNs91 (aux_sym_141 I E))
include aux_sym_1264 hs hs'

theorem aux_lem_20152 (h : sumDef_25 J (s.aux_sym_39 s') sh) : sumDef_25 J s fun i => sh (.inl i) := fun β => by
  have h₁ := h (Sum.elim β s'.β)
  have h₂ : J ((s.aux_sym_39 s').aux_sym_2890 (Sum.elim β s'.β)) = J (s.aux_sym_2890 β) + J s' := aux_sym_1264 (s.aux_sym_2890 β) s' hs hs'
  have h₃ : J (s.aux_sym_39 s') = J s + J s' := aux_sym_1264 s s' hs hs'
  simp only [h₂, h₃, Fintype.sum_sum_type] at h₁
  simp only [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, sum_const_zero] at h₁
  linarith

theorem aux_lem_33479 (h : sumDef_25 J (s.aux_sym_39 s') sh) : sumDef_25 J s' fun i => sh (.inr i) := fun β => by
  have h₁ := h (Sum.elim s.β β)
  have h₂ : J ((s.aux_sym_39 s').aux_sym_2890 (Sum.elim s.β β)) = J s + J (s'.aux_sym_2890 β) := aux_sym_1264 s (s'.aux_sym_2890 β) hs hs'
  have h₃ : J (s.aux_sym_39 s') = J s + J s' := aux_sym_1264 s s' hs hs'
  simp only [h₂, h₃, Fintype.sum_sum_type] at h₁
  simp only [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, sum_const_zero] at h₁
  linarith

theorem AuxNs1162.aux_sym_39 {r r' : ℝ} (h : AuxNs1162 J W s r) (h' : AuxNs1162 J W s' r') : AuxNs1162 J W (s.aux_sym_39 s') (r + r') := by
  intro sh w h_step_45126 hw
  have h₁ := h _ _ (aux_lem_20152 aux_sym_1264 hs hs' h_step_45126) (aux_lem_30792 hw)
  have h₂ := h' _ _ (aux_lem_33479 aux_sym_1264 hs hs' h_step_45126) (aux_lem_16002 hw)
  rw [aux_eq_lem_5240 hw, aux_sym_1264 s s' hs hs']
  linarith

end sum

theorem matrix_eq_zero_lem_23 [Fintype ρ] [DecidableEq ρ] {sh : ρ → ℝ} {w : Matrix ρ ρ ℝ}
    (h : MatrixSumStruct2 (1 : Matrix ρ ρ ℤ) sh w) : matrixLogSumDef (1 : Matrix ρ ρ ℤ) w = 0 := by
  have off : ∀ j i, i ≠ j → w j i = 0 := fun j i aux_sym_8036 => h.supp j i (Matrix.one_apply_ne aux_sym_8036.symm)
  refine sum_eq_zero fun j _ => sum_eq_zero fun i _ => ?_
  by_cases hij : i = j
  · subst hij
    have := h.row i
    rw [sum_eq_single i (fun i' _ aux_sym_8036 => off i i' aux_sym_8036) (by simp)] at this
    simp [this]
  · simp [off j i hij]

theorem sum_lem_218 [Fintype ρ] [DecidableEq ρ] (hdiag : sumDef_174 I E J) {x : ρ → aux_sym_1917 auxDef_9505}
    (hx : ∀ j, aux_sym_141 I E (x j)) (β : ρ → ℝ) : AuxNs1162 J W (aux_sym_10109.aux_decl_431 x β) (W * ∑ j, β j) := fun sh w _ hw => by
  have : matrixLogSumDef (aux_sym_10109.aux_decl_431 x β).v w = 0 := matrix_eq_zero_lem_23 hw
  rw [this, hdiag x β hx, add_zero]

theorem log_sum_iff_of_finset_lem {P : Finset ℕ} {Δ : ℕ → auxDef_6965 auxDef_9505} : logFinsetSumDef_16 I E J P Δ ↔
    ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 auxDef_9505 ρ κ), s.AuxNs91 (aux_sym_141 I E) →
      ∀ r, AuxNs1162 J (∑ ℓ ∈ P, Real.log ℓ) s r → r ≤ ∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s := by
  constructor
  · intro h ρ κ _ _ _ s hs r hr
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨sh, w, h_step_45126, hw, hle⟩ := h s hs ε hε
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hle
    linarith [hr sh w h_step_45126 hw]
  · intro h ρ κ _ _ _ s hs ε hε
    by_contra aux_sym_8036
    have := h s hs (∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s + ε) fun sh w h_step_45126 hw => by
      have hlt := not_le.1 fun hle => aux_sym_8036 ⟨sh, w, h_step_45126, hw, hle⟩
      simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hlt
      linarith
    linarith

def auxDef_11975 (aux_sym_1264 : auxDef_8683 I E J) (hdiag : sumDef_174 I E J) (W : ℝ) : AddSubmonoid (AuxNs2220 I E × ℝ) where
  carrier := {x | ∃ a : AuxStruct293 I E, x.1 = aux_sym_205 a.valid ∧ AuxNs1162 J W a.s x.2}
  zero_mem' := ⟨⟨aux_lem_13136⟩, rfl, by
    simpa [aux_sym_209] using sum_lem_218 (W := W) hdiag (x := Empty.elim) (fun j => j.elim) Empty.elim⟩
  add_mem' := by
    rintro x y ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    exact ⟨⟨aux_lem_26103 a.valid b.valid⟩, by rw [Prod.fst_add, ha, hb, aux_eq_lem_623], h.aux_sym_39 aux_sym_1264 a.valid b.valid h'⟩

end aux_sym_4249.AuxNs65.AuxNs5798
