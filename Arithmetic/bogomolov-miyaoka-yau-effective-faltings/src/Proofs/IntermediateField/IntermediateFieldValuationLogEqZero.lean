import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix44

noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs6088
open AuxNs6291
open scoped NNReal Classical IntermediateField

section Ord
variable (aux_sym_5538 : AuxNs2638) {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (P : aux_sym_9762 k F)
include aux_sym_5538

theorem aux_lem_603 : P.aux_sym_61 1 = 0 := by
  have := aux_sym_5538.fld_124 k F P 1 one_ne_zero
  rwa [map_one] at this

theorem aux_lem_136 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : P.aux_sym_61 (a * b) = P.aux_sym_61 a + P.aux_sym_61 b :=
  aux_sym_5538.aux_sym_7194 k F P a b ha hb

theorem aux_lem_108 {a : F} (ha : a ≠ 0) (n : ℕ) : P.aux_sym_61 (a ^ n) = n * P.aux_sym_61 a := by
  induction n with
  | zero => rw [pow_zero, aux_lem_603 aux_sym_5538 P]; simp
  | succ n ih =>
    rw [pow_succ, aux_lem_136 aux_sym_5538 P (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem aux_eq_lem_15486 {a : F} (ha : a ≠ 0) : P.aux_sym_61 a⁻¹ = -P.aux_sym_61 a := by
  have := aux_lem_136 aux_sym_5538 P ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, aux_lem_603 aux_sym_5538 P] at this
  linarith

theorem aux_eq_lem_10546 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : P.aux_sym_61 (a / b) = P.aux_sym_61 a - P.aux_sym_61 b := by
  rw [div_eq_mul_inv, aux_lem_136 aux_sym_5538 P ha (inv_ne_zero hb), aux_eq_lem_15486 aux_sym_5538 P hb]
  ring

end Ord

section Div
variable {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ}

def nz (a : Fin r → F) : Finset (Fin r) :=
  @Finset.filter _ (fun i => a i ≠ 0) (fun _ => Classical.propDecidable _) Finset.univ

theorem aux_iff_lem_1204 {a : Fin r → F} {i : Fin r} : i ∈ nz a ↔ a i ≠ 0 := by
  simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and]

def auxDef_4044 (a : Fin r → F) (h : ∃ i, a i ≠ 0) (P : aux_sym_9762 k F) : ℤ :=
  (nz a).sup' (let ⟨i, hi⟩ := h; ⟨i, aux_iff_lem_1204.2 hi⟩) fun i => -P.aux_sym_61 (a i)

theorem aux_le_lem_8122 (a : Fin r → F) (h) (P : aux_sym_9762 k F) {i : Fin r} (hi : a i ≠ 0) :
    -P.aux_sym_61 (a i) ≤ auxDef_4044 a h P :=
  Finset.le_sup' (fun i => -P.aux_sym_61 (a i)) (aux_iff_lem_1204.2 hi)

theorem aux_le_lem_835 (a : Fin r → F) (h) (P : aux_sym_9762 k F) {m : ℤ} (hm : ∀ i, a i ≠ 0 → -P.aux_sym_61 (a i) ≤ m) :
    auxDef_4044 a h P ≤ m :=
  Finset.sup'_le _ _ fun i hi => hm i (aux_iff_lem_1204.1 hi)

theorem aux_lem_8279 (aux_sym_5538 : AuxNs2638) [AuxNs699 k F] (a : Fin r → F) (h) :
    (Function.support (auxDef_4044 (k := k) a h)).Finite := by
  have hfin : ∀ i : Fin r, {P : aux_sym_9762 k F | a i ≠ 0 ∧ P.aux_sym_61 (a i) ≠ 0}.Finite := fun i => by
    by_cases hi : a i = 0
    · exact Set.finite_empty.subset fun P hP => absurd hi hP.1
    · exact (aux_sym_5538.fld_2726 k F (a i) hi).subset fun P hP => hP.2
  refine (Set.finite_iUnion hfin).subset fun P hP => ?_
  rw [Set.mem_iUnion]
  by_contra hno
  have hz : ∀ i, a i ≠ 0 → P.aux_sym_61 (a i) = 0 := fun i hi => by
    by_contra h'
    exact hno ⟨i, show a i ≠ 0 ∧ P.aux_sym_61 (a i) ≠ 0 from ⟨hi, h'⟩⟩
  apply hP
  obtain ⟨i0, h_step_3861⟩ := id h
  apply le_antisymm
  · exact aux_le_lem_835 a h P fun i hi => by rw [hz i hi]; simp
  · have := aux_le_lem_8122 a h P h_step_3861
    rw [hz i0 h_step_3861] at this
    simpa using this

theorem sum_eq_lem_934 {α : Type} (D : α →₀ ℤ) {S : Finset α} (h : D.support ⊆ S) :
    (D.sum fun _ n => n) = ∑ P ∈ S, D P :=
  Finsupp.sum_of_support_subset D h _ fun _ _ => rfl

theorem sum_eq_lem_105 {α : Type} (D : α →₀ ℤ) :
    ∃ ψ : α →₀ ℝ, (∀ P, ψ P = (D P : ℝ)) ∧ ψ.sum (fun _ x => x) = ((D.sum fun _ n => n : ℤ) : ℝ) :=
  ⟨Finsupp.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero D, fun P => Finsupp.mapRange_apply ..,
    by rw [Finsupp.sum_mapRange_index (fun _ => rfl)]; simp only [Finsupp.sum, Int.cast_sum]⟩

end Div

theorem aux_lt_lem_1339 {Ω : Type} [Field Ω] (b : Valuation Ω ℝ≥0) {a : Ω} (h : a ≠ 0) : 0 < (b a : ℝ) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 h))

section Height
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def auxDef_1565 : AuxNs345 L t := ⟨⊥, inferInstance⟩

theorem log_i_sup_eq_lem (aux_sym_9774 : GaloisFinrankAlgHomStruct L t) (N : AuxNs345 L t) (π : aux_sym_3292 L t → aux_sym_9762 L N.1)
    (h_step_26621 : ∀ b (a : N.1), aux_sym_6360 (b.1 a) = (π b).aux_sym_61 a * b.aux_sym_303 N) {r : ℕ} (a : Fin r → N.1)
    (h : ∃ i, a i ≠ 0) (b : aux_sym_3292 L t) :
    Real.log (⨆ i, (b.1 (a i : Ω) : ℝ)) = (auxDef_4044 a h (π b) : ℝ) * b.aux_sym_303 N := by
  obtain ⟨hu, -, -⟩ := aux_sym_9774.aux_sym_4795 N b
  obtain ⟨aux_sym_3336, h_step_48126⟩ := id h
  haveI : Nonempty (Fin r) := ⟨aux_sym_3336⟩
  obtain ⟨i, hi⟩ : ∃ i, (b.1 (a i : Ω) : ℝ) = ⨆ i, (b.1 (a i : Ω) : ℝ) := exists_eq_ciSup_of_finite
  have aux_sym_8036 : ∀ j, a j ≠ 0 → (a j : Ω) ≠ 0 := fun j hj h0 => hj (Subtype.ext h0)
  have hpos : ∀ j, a j ≠ 0 → 0 < (b.1 (a j : Ω) : ℝ) := fun j hj => aux_lt_lem_1339 b.1 (aux_sym_8036 j hj)
  have hmax : ∀ j, (b.1 (a j : Ω) : ℝ) ≤ b.1 (a i : Ω) := fun j => by
    rw [hi]
    exact le_ciSup (f := fun j => (b.1 (a j : Ω) : ℝ)) (Set.finite_range _).bddAbove j
  have hai : a i ≠ 0 := by
    intro h0
    have := (hpos aux_sym_3336 h_step_48126).trans_le (hmax aux_sym_3336)
    rw [h0] at this
    simp at this
  have aux_sym_5417 : ∀ j, a j ≠ 0 → Real.log (b.1 (a j : Ω) : ℝ) = -((π b).aux_sym_61 (a j) : ℝ) * b.aux_sym_303 N :=
    fun j _ => by
      have := h_step_26621 b (a j)
      unfold aux_sym_6360 at this
      linarith
  rw [← hi, aux_sym_5417 i hai]
  have hD : auxDef_4044 a h (π b) = -(π b).aux_sym_61 (a i) := by
    apply le_antisymm
    · apply aux_le_lem_835
      intro j hj
      have h1 := Real.log_le_log (hpos j hj) (hmax j)
      rw [aux_sym_5417 j hj, aux_sym_5417 i hai] at h1
      have h2 : -((π b).aux_sym_61 (a j) : ℝ) ≤ -((π b).aux_sym_61 (a i) : ℝ) := le_of_mul_le_mul_right h1 hu
      exact_mod_cast h2
    · exact aux_le_lem_8122 a h (π b) hai
  rw [hD]
  push_cast
  ring

end Height

end AuxNs6088
end aux_sym_5167.aux_sym_7037
