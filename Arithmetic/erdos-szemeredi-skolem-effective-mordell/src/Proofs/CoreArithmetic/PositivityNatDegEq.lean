import Proofs.CoreArithmetic.PositivityCoreArithmetic2624
import Proofs.CoreArithmetic.PositivityMatrixLinear1300
import Proofs.CoreArithmetic.PositivityNatDegSum
import Proofs.LinearRecurrence.PositivityIntegersLinearRecurrenceEq
import Proofs.WittSubspace.Subspace2NormLeAbs

noncomputable section

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

theorem nat_deg_eq_zero_lem_18 {s : ℕ} (β c : Fin s → ℂ) (b : ℂ) :
    (matrixLinearDef_1300 β (fun j => C (c j)) b).natDegree = 0 := by
  classical
  have h : matrixLinearDef_1300 β (fun j => C (c j)) b = C (∑ j, if β j = b then c j else 0) := by
    unfold matrixLinearDef_1300
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : β j = b <;> simp [hj]
  rw [h, Polynomial.natDegree_C]

theorem core_arithmetic_eq_lem_22878 {u : ℕ → ℤ} {L r s s' : ℕ}
    {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {β' : Fin s' → ℂ} {Q' : Fin s' → ℂ[X]}
    (h : IsClassForm u L r β Q) (h' : ∀ m, (u (L * m + r) : ℂ) = expPolySum β' Q' m)
    (h_deriv_hyp_28 : ∀ j, β' j ≠ 0) (i : Fin s) : matrixLinearDef_1300 β' Q' (β i) = Q i := by
  classical
  let S : Finset ℂ := Finset.univ.image β ∪ Finset.univ.image β'
  have hmem : ∀ j, β j ∈ S := fun j =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem β (Finset.mem_univ j))
  have h_mem_hyp_2002 : ∀ j, β' j ∈ S := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem β' (Finset.mem_univ j))
  have h0 : (0 : ℂ) ∉ S := by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists]
    exact ⟨h.2.1, h_deriv_hyp_28⟩
  have hz := witt_subspace_eq_zero_of_sum_lem nat_deg_sum_eq_lem_4 S h0
    (fun b => matrixLinearDef_1300 β Q b - matrixLinearDef_1300 β' Q' b)
    (fun m => by
      simp_rw [Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib, sum_mem_lem_1570 β Q S hmem,
        sum_mem_lem_1570 β' Q' S h_mem_hyp_2002, ← h.2.2.2 m, ← h' m, sub_self])
    (β i) (hmem i)
  rw [← core_arithmetic_eq_of_inj_lem_106 Q h.1 i]
  exact (sub_eq_zero.mp hz).symm

theorem nat_deg_eq_zero_lem_24 {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : IsSimpleRecurrence k H a u) {L r s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (h : IsClassForm u L r β Q) (i : Fin s) : (Q i).natDegree = 0 := by
  obtain ⟨K, _, _, σ, _, z, γ, _, _, _, hz, _, _, _, _, sumDef_264⟩ := witt_subspace_eq_lem_102 k H a u hu
  have zmodDef_48 : ∀ m, (u (L * m + r) : ℂ) =
      expPolySum (fun j => σ (z j) ^ L) (fun j => C (σ (γ j) * σ (z j) ^ r)) m := by
    intro m
    have e : σ (u (L * m + r) : K) = σ (∑ j, γ j * z j ^ (L * m + r)) :=
      congrArg σ (sumDef_264 (L * m + r))
    rw [_root_.map_intCast, _root_.map_sum] at e
    unfold expPolySum
    refine e.trans (Finset.sum_congr rfl fun j _ => ?_)
    show σ (γ j * z j ^ (L * m + r)) =
      (C (σ (γ j) * σ (z j) ^ r)).eval (m : ℂ) * (σ (z j) ^ L) ^ m
    rw [Polynomial.eval_C, _root_.map_mul, _root_.map_pow]
    ring
  have coeff_ne_zero_of_val_lem : ∀ j, σ (z j) ^ L ≠ 0 := fun j => pow_ne_zero L ((_root_.map_ne_zero σ).mpr (hz j))
  rw [← core_arithmetic_eq_lem_22878 h zmodDef_48 coeff_ne_zero_of_val_lem i]
  exact nat_deg_eq_zero_lem_18 _ (fun j => σ (γ j) * σ (z j) ^ r) _

theorem core_arithmetic_eq_zero_lem_978 :
    ∀ a init : List ℤ, IsSimpleList a init → IsRecList a init ∧
      ClassesSatisfy (fun _ β Q => dominantDegree β Q = 0) a.length (listRecurrence a init) := by
  intro a init h
  have hrec : IsRecList a init := ⟨h.1, h.2.2⟩
  obtain ⟨matrixLinearDef_1242, h0, ha, hi⟩ := abs_eq_lem_688 a init hrec
  have hs : IsSimpleRecurrence a.length (linearRecurrenceDef_10 a init) (fun i => a.get i)
      (listRecurrence a init) := ⟨matrixLinearDef_1242, h.2.1, h0, ha, hi⟩
  refine ⟨hrec, ?_⟩
  intro r _ s β Q sumDef_264 _
  show ((dominantIndices β).sup fun i => (Q i).natDegree) = 0
  exact Nat.le_zero.mp (Finset.sup_le fun i _ =>
    (nat_deg_eq_zero_lem_24 hs sumDef_264 i).le)

theorem core_arithmetic_iff_of_computable_lem_2 :
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m) := by
  obtain ⟨f, hf, h_exists_hyp_268⟩ := core_arithmetic_eq_lem_8020.1
  exact ⟨f, hf, fun a init h =>
    h_exists_hyp_268 a init (core_arithmetic_eq_zero_lem_978 a init h).1 (core_arithmetic_eq_zero_lem_978 a init h).2⟩

theorem core_arithmetic_iff_of_computable_lem :
    ∃ g : List ℤ × List ℤ → Bool, Computable g ∧ ∀ a init : List ℤ, IsSimpleList a init →
      (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ listRecurrence a init m) := by
  obtain ⟨g, hg, h_exists_hyp_268⟩ := core_arithmetic_eq_lem_8020.2
  exact ⟨g, hg, fun a init h =>
    h_exists_hyp_268 a init (core_arithmetic_eq_zero_lem_978 a init h).1 (core_arithmetic_eq_zero_lem_978 a init h).2⟩

end Arithmetic2.Roth.Positivity
