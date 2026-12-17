module

public import Proofs.Measure.MeasurableMeasureFinset2

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
variable {Γ Δ Θ : Type}

namespace aux_sym_1069
theorem aux_sym_4601 {Z : aux_sym_1797 → Γ} {I : Finset aux_sym_247} (h : DependsOn Z (I : Set aux_sym_247)) (P : Γ → Prop) :
    aux_sym_297 (fun ω => P (Z ω)) = aux_sym_10343.aux_sym_297 fun x : finsetDef_426 I => P (Z (aux_sym_383 I x)) :=
  eq_of_finset_lem_196 (aux_lem_12682 h (aux_lem_24822 Z P))

theorem eq_of_finset_lem_220 {Z : aux_sym_1797 → Γ} {I : Finset aux_sym_247} (h : DependsOn Z (I : Set aux_sym_247)) :
    H Z = aux_sym_10343.H fun x : finsetDef_426 I => Z (aux_sym_383 I x) := by
  classical
  rw [H, aux_sym_10343.H, finsum_eq_sum_of_support_subset (s := Finset.univ.image fun x : finsetDef_426 I => Z (aux_sym_383 I x))]
  · exact Finset.sum_congr (by congr) fun c _ => congrArg _ (aux_sym_4601 h (· = c))
  · intro c hc
    by_contra hc'
    refine hc ((congrArg _ (aux_eq_zero_lem_86 fun ω e => hc' ?_)).trans Real.negMulLog_zero)
    exact Finset.mem_image.2 ⟨aux_sym_9859 I ω, Finset.mem_univ _, (eq_of_finset_lem_437 h ω).trans e⟩

theorem aux_lem_10205 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {S : Set aux_sym_247} (h : DependsOn Z S) (h' : DependsOn Z' S) :
    DependsOn (aux_sym_352 Z Z') S := fun _ _ e => Prod.ext (h e) (h' e)
end aux_sym_1069

theorem eq_of_finset_lem_281 {Z : aux_sym_1797 → Γ} {I : Finset aux_sym_247} (h : DependsOn Z (I : Set aux_sym_247)) : H Z = aux_sym_6188 I (Setoid.ker Z) := by
  rw [aux_sym_1069.eq_of_finset_lem_220 h, of_finset_lem_19]
  exact aux_sym_10343.aux_eq_lem_11571 fun _ _ => Quotient.eq
theorem aux_le_lem_8290 (Z : aux_sym_1797 → Γ) : 0 ≤ H Z :=
  finsum_nonneg fun _ => Real.negMulLog_nonneg (aux_sym_1069.aux_sym_9130 _) (aux_sym_1069.aux_sym_607 _)
theorem AuxNs2909.H [Fintype Γ] {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) : H E = Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h.1
  rw [aux_sym_1069.eq_of_finset_lem_220 hI]
  exact aux_sym_10343.log_card_eq_lem_8 fun c => (aux_sym_1069.aux_sym_4601 hI (· = c)).symm.trans (h.2 c)
theorem aux_le_lem_9674 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : auxDef_10189 Z' Z) : H Z' ≤ H Z := by
  obtain ⟨I, hI⟩ := h
  rw [aux_sym_1069.eq_of_finset_lem_220 hI, aux_sym_1069.eq_of_finset_lem_220 (aux_sym_1069.aux_lem_12682 hI h')]
  exact aux_sym_10343.aux_le_lem_4505 fun _ _ => h' _ _
theorem aux_le_lem_268 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : Loc Z') : H (aux_sym_352 Z Z') ≤ H Z + H Z' := by
  obtain ⟨I, hI, hI'⟩ := aux_sym_1069.finset_exists_lem_9 h h'
  rw [aux_sym_1069.eq_of_finset_lem_220 hI, aux_sym_1069.eq_of_finset_lem_220 hI', aux_sym_1069.eq_of_finset_lem_220 (aux_sym_1069.aux_lem_10205 hI hI')]
  exact aux_sym_10343.aux_le_lem_268 _ _
theorem Indep.H {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') : H (aux_sym_352 Z Z') = H Z + H Z' := by
  obtain ⟨I, hI, hI'⟩ := aux_sym_1069.finset_exists_lem_9 h.1 h.2.1
  rw [aux_sym_1069.eq_of_finset_lem_220 hI, aux_sym_1069.eq_of_finset_lem_220 hI', aux_sym_1069.eq_of_finset_lem_220 (aux_sym_1069.aux_lem_10205 hI hI')]
  refine aux_sym_10343.aux_eq_lem_12080 fun a b => ?_
  rw [← aux_sym_1069.aux_sym_4601 hI (· = a), ← aux_sym_1069.aux_sym_4601 hI' (· = b), ← h.2.2]
  exact (aux_sym_1069.aux_sym_4601 (aux_sym_1069.aux_lem_10205 hI hI') fun x => x.1 = a ∧ x.2 = b).symm
theorem log_le_lem_851 {Z Z' : aux_sym_1797 → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ} (hN : (Set.range Z).ncard ≤ N) :
    H (aux_sym_352 Z Z') - H Z' ≤ Real.binEntropy (aux_sym_297 fun ω => Z ω ≠ Z' ω) + (aux_sym_297 fun ω => Z ω ≠ Z' ω) * Real.log N := by
  obtain ⟨I, hI, hI'⟩ := aux_sym_1069.finset_exists_lem_9 h h'
  have aux_sym_2300 := aux_sym_10343.log_card_le_of_finset_lem_7 (fun x : aux_sym_1069.finsetDef_426 I => Z (aux_sym_383 I x)) (fun x => Z' (aux_sym_383 I x)) id h.aux_lem_204.toFinset
    fun x => by simp
  have log : Real.log h.aux_lem_204.toFinset.card ≤ Real.log N :=
    Real.log_le_log (Nat.cast_pos.2 (Finset.card_pos.2 ⟨Z 0, by simp⟩))
      (Nat.cast_le.2 (Set.ncard_eq_toFinset_card _ h.aux_lem_204 ▸ hN))
  rw [aux_sym_1069.eq_of_finset_lem_220 hI', aux_sym_1069.eq_of_finset_lem_220 (aux_sym_1069.aux_lem_10205 hI hI'),
    aux_sym_1069.aux_sym_4601 (aux_sym_1069.aux_lem_10205 hI hI') fun x => x.1 ≠ x.2]
  exact aux_sym_2300.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left log (aux_sym_10343.aux_sym_9130 _)))
theorem log_card_le_lem_33 [Fintype Γ] {Z : aux_sym_1797 → Γ} (h : Loc Z) (c₀ : Γ) : H Z ≤ Real.binEntropy (aux_sym_297 fun ω => Z ω ≠ c₀) +
    (aux_sym_297 fun ω => Z ω ≠ c₀) * Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  have aux_sym_2300 := aux_sym_10343.aux_sym_2300 (fun x : aux_sym_1069.finsetDef_426 I => Z (aux_sym_383 I x)) (fun _ => ()) fun _ => c₀
  have unit : aux_sym_10343.H (fun _ : aux_sym_1069.finsetDef_426 I => ()) ≤ 0 := by simpa using aux_sym_10343.log_card_le_lem_38 fun _ : aux_sym_1069.finsetDef_426 I => ()
  have mono : aux_sym_10343.H (fun x : aux_sym_1069.finsetDef_426 I => Z (aux_sym_383 I x)) ≤ aux_sym_10343.H fun x : aux_sym_1069.finsetDef_426 I => (Z (aux_sym_383 I x), ()) :=
    aux_sym_10343.aux_le_lem_4505 fun _ _ => congrArg Prod.fst
  rw [aux_sym_1069.eq_of_finset_lem_220 hI, aux_sym_1069.aux_sym_4601 hI (· ≠ c₀)]
  rw [aux_sym_10343.auxDef_8574] at aux_sym_2300
  linarith

end aux_sym_4249.aux_sym_1256
