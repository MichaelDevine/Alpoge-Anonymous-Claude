module

public import Proofs.Matrix.MatrixFinset10

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5798

variable {ρ κ ρ' κ' : Type} {I : Finset auxDef_9505} {E : Finset ℝ} {J : auxDef_6965 auxDef_9505} {W : ℝ}

def AuxNs1162 [Fintype ρ] [Fintype κ] (J : auxDef_6965 auxDef_9505) (W : ℝ) (s : aux_sym_10109 auxDef_9505 ρ κ) (r : ℝ) : Prop :=
  ∀ sh w, sumDef_25 J s sh → MatrixSumStruct2 s.v sh w → r + matrixLogSumDef s.v w ≤ W * J s

section sum
variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'}
  {sh : κ ⊕ κ' → ℝ}
  {w : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℝ}

private theorem aux_eq_lem_12930 (h : MatrixSumStruct2 (s.aux_sym_39 s').v sh w) :
    MatrixSumStruct2 s.v (fun i => sh (.inl i)) w.toBlocks₁₁ ∧
      MatrixSumStruct2 s'.v (fun i => sh (.inr i)) w.toBlocks₂₂ ∧
      matrixLogSumDef (s.aux_sym_39 s').v w = matrixLogSumDef s.v w.toBlocks₁₁ + matrixLogSumDef s'.v w.toBlocks₂₂ := by
  have h₁ : ∀ j i, w (.inl j) (.inr i) = 0 := fun _ _ => h.supp _ _ rfl
  have h₂ : ∀ j i, w (.inr j) (.inl i) = 0 := fun _ _ => h.supp _ _ rfl
  refine ⟨⟨fun _ _ => h.nonneg _ _, fun j i => h.supp (.inl j) (.inl i), fun j => ?_, fun i => ?_⟩,
    ⟨fun _ _ => h.nonneg _ _, fun j i => h.supp (.inr j) (.inr i), fun j => ?_, fun i => ?_⟩, ?_⟩
  · simpa [Fintype.sum_sum_type, h₁, Matrix.toBlocks₁₁] using h.row (.inl j)
  · simpa [Fintype.sum_sum_type, h₂, Matrix.toBlocks₁₁] using h.col (.inl i)
  · simpa [Fintype.sum_sum_type, h₂, Matrix.toBlocks₂₂] using h.row (.inr j)
  · simpa [Fintype.sum_sum_type, h₁, Matrix.toBlocks₂₂] using h.col (.inr i)
  · simp [matrixLogSumDef, Fintype.sum_sum_type, h₁, h₂, aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, Matrix.toBlocks₁₁,
      Matrix.toBlocks₂₂, Real.negMulLog_zero]

variable [DecidableEq ρ] [DecidableEq ρ'] (aux_sym_1264 : auxDef_8683 I E J) (hs : s.AuxNs91 (aux_sym_141 I E))
  (hs' : s'.AuxNs91 (aux_sym_141 I E))
include aux_sym_1264 hs hs'

theorem aux_lem_20152 (h : sumDef_25 J (s.aux_sym_39 s') sh) : sumDef_25 J s fun i => sh (.inl i) := by
  intro β
  have := h (Sum.elim β s'.β)
  rw [aux_sym_1264 s s' hs hs', show (s.aux_sym_39 s').aux_sym_2890 (Sum.elim β s'.β) = (s.aux_sym_2890 β).aux_sym_39 s' from rfl,
    aux_sym_1264 (s.aux_sym_2890 β) s' hs hs'] at this
  simp [Fintype.sum_sum_type, aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55] at this
  beta_reduce
  linarith

theorem aux_lem_33479 (h : sumDef_25 J (s.aux_sym_39 s') sh) : sumDef_25 J s' fun i => sh (.inr i) := by
  intro β
  have := h (Sum.elim s.β β)
  rw [aux_sym_1264 s s' hs hs', show (s.aux_sym_39 s').aux_sym_2890 (Sum.elim s.β β) = s.aux_sym_39 (s'.aux_sym_2890 β) from rfl,
    aux_sym_1264 s (s'.aux_sym_2890 β) hs hs'] at this
  simp [Fintype.sum_sum_type, aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55] at this
  beta_reduce
  linarith

theorem AuxNs1162.aux_sym_39 {r r' : ℝ} (h : AuxNs1162 J W s r) (h' : AuxNs1162 J W s' r') :
    AuxNs1162 J W (s.aux_sym_39 s') (r + r') := by
  intro sh w h_step_45126 hw
  obtain ⟨h₁, h₂, hc⟩ := aux_eq_lem_12930 hw
  have := h _ _ (aux_lem_20152 aux_sym_1264 hs hs' h_step_45126) h₁
  have := h' _ _ (aux_lem_33479 aux_sym_1264 hs hs' h_step_45126) h₂
  rw [hc, aux_sym_1264 s s' hs hs', mul_add]
  linarith

end sum

theorem matrix_eq_zero_lem_23 [Fintype ρ] [DecidableEq ρ] {sh : ρ → ℝ} {w : Matrix ρ ρ ℝ}
    (h : MatrixSumStruct2 (1 : Matrix ρ ρ ℤ) sh w) : matrixLogSumDef (1 : Matrix ρ ρ ℤ) w = 0 := by
  have hoff : ∀ j i, j ≠ i → w j i = 0 := fun j i hji => h.supp j i (Matrix.one_apply_ne hji)
  have hdiag : ∀ j, w j j = 1 := fun j =>
    (sum_eq_single j (fun i _ hi => hoff j i (Ne.symm hi)) (absurd (mem_univ j))).symm.trans
      (h.row j)
  refine sum_eq_zero fun j _ => sum_eq_zero fun i _ => ?_
  rcases eq_or_ne j i with rfl | hji
  · simp [hdiag, Real.negMulLog_one]
  · simp [hoff j i hji, Real.negMulLog_zero]

theorem sum_lem_218 [Fintype ρ] [DecidableEq ρ] (hdiag : sumDef_174 I E J) {x : ρ → aux_sym_1917 auxDef_9505}
    (hx : ∀ j, aux_sym_141 I E (x j)) (β : ρ → ℝ) : AuxNs1162 J W (aux_sym_10109.aux_decl_431 x β) (W * ∑ j, β j) := by
  intro sh w _ hw
  have h0 : matrixLogSumDef (aux_sym_10109.aux_decl_431 x β).v w = 0 := matrix_eq_zero_lem_23 hw
  simp [h0, hdiag x β hx]

theorem log_sum_iff_of_finset_lem {P : Finset ℕ} {Δ : ℕ → auxDef_6965 auxDef_9505} : logFinsetSumDef_16 I E J P Δ ↔
    ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 auxDef_9505 ρ κ),
      s.AuxNs91 (aux_sym_141 I E) →
      ∀ r, AuxNs1162 J (∑ ℓ ∈ P, Real.log ℓ) s r → r ≤ ∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s := by
  have key : ∀ {ρ κ : Type} (s : aux_sym_10109 auxDef_9505 ρ κ), ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) =
      (∑ ℓ ∈ P, Real.log ℓ) * J s - ∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s := fun _ => by
    simp only [mul_sub, sum_sub_distrib, sum_mul]
  constructor
  · intro h ρ κ _ _ _ s hs r hr
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨sh, w, h_step_45126, hw, hc⟩ := h s hs ε hε
    have := hr sh w h_step_45126 hw
    rw [key] at hc
    linarith
  · intro h ρ κ _ _ _ s hs ε hε
    by_contra aux_sym_8036
    push_neg at aux_sym_8036
    have := h s hs (∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s + ε) fun sh w h_step_45126 hw => by
      have := aux_sym_8036 sh w h_step_45126 hw
      rw [key] at this
      linarith
    linarith

def auxDef_11975 (aux_sym_1264 : auxDef_8683 I E J) (hdiag : sumDef_174 I E J) (W : ℝ) :
    AddSubmonoid (AuxNs2220 I E × ℝ) where
  carrier := {x | ∃ a : AuxStruct293 I E, x.1 = aux_sym_205 a.valid ∧ AuxNs1162 J W a.s x.2}
  zero_mem' := ⟨⟨aux_lem_13136⟩, rfl, by
    simpa [aux_sym_209] using sum_lem_218 (W := W) hdiag (x := Empty.elim) (fun j => j.elim) Empty.elim⟩
  add_mem' := by
    rintro x y ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    exact ⟨⟨aux_lem_26103 a.valid b.valid⟩, by rw [Prod.fst_add, ha, hb, aux_eq_lem_623],
      h.aux_sym_39 aux_sym_1264 a.valid b.valid h'⟩

end aux_sym_4249.AuxNs65.AuxNs5798
