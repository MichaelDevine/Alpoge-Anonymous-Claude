import Proofs.General.AuxLemmas983
import Proofs.Polynomial.PolyComplexFinset2
import Proofs.Polynomial.PolyComplexSum
import Proofs.Computability.ComputableFinsetListEq2
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe45

noncomputable section

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial

theorem poly_eq_zero_of_complex_lem {s : ℕ} (β c : Fin s → ℂ) (b : ℂ) :
    (auxDef_11331 β (fun j => C (c j)) b).natDegree = 0 := by
  classical
  have h : auxDef_11331 β (fun j => C (c j)) b = C (∑ j, if β j = b then c j else 0) := by
    unfold auxDef_11331
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : β j = b <;> simp [hj]
  rw [h, Polynomial.natDegree_C]

theorem eq_of_poly_complex_lem_17 {u : ℕ → ℤ} {L r s s' : ℕ}
    {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {β' : Fin s' → ℂ} {Q' : Fin s' → ℂ[X]}
    (h : IsClassFormInternal u L r β Q) (h' : ∀ m, (u (L * m + r) : ℂ) = expPolySum_2 β' Q' m)
    (h_step_51736 : ∀ j, β' j ≠ 0) (i : Fin s) : auxDef_11331 β' Q' (β i) = Q i := by
  classical
  let S : Finset ℂ := Finset.univ.image β ∪ Finset.univ.image β'
  have hmem : ∀ j, β j ∈ S := fun j =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem β (Finset.mem_univ j))
  have h_step_25680 : ∀ j, β' j ∈ S := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem β' (Finset.mem_univ j))
  have h0 : (0 : ℂ) ∉ S := by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists]
    exact ⟨h.2.1, h_step_51736⟩
  have hz := aux_eq_zero_lem_11 aux_lem_21004 S h0
    (fun b => auxDef_11331 β Q b - auxDef_11331 β' Q' b)
    (fun m => by
      simp_rw [Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib, complex_eval_eq_of_poly_lem_3 β Q S hmem,
        complex_eval_eq_of_poly_lem_3 β' Q' S h_step_25680, ← h.2.2.2 m, ← h' m, sub_self])
    (β i) (hmem i)
  rw [← eq_of_poly_complex_lem_21 Q h.1 i]
  exact (sub_eq_zero.mp hz).symm

theorem poly_eq_zero_of_complex_lem_2 {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : IsSimpleRecurrenceInternal k H a u) {L r s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (h : IsClassFormInternal u L r β Q) (i : Fin s) : (Q i).natDegree = 0 := by
  obtain ⟨K, _, _, σ, _, z, γ, _, _, _, hz, _, _, _, _, aux_sym_4336⟩ := aux_lem_1176 k H a u hu
  have aux_sym_1515 : ∀ m, (u (L * m + r) : ℂ) =
      expPolySum_2 (fun j => σ (z j) ^ L) (fun j => C (σ (γ j) * σ (z j) ^ r)) m := by
    intro m
    have e : σ (u (L * m + r) : K) = σ (∑ j, γ j * z j ^ (L * m + r)) :=
      congrArg σ (aux_sym_4336 (L * m + r))
    rw [_root_.map_intCast, _root_.map_sum] at e
    unfold expPolySum_2
    refine e.trans (Finset.sum_congr rfl fun j _ => ?_)
    show σ (γ j * z j ^ (L * m + r)) =
      (C (σ (γ j) * σ (z j) ^ r)).eval (m : ℂ) * (σ (z j) ^ L) ^ m
    rw [Polynomial.eval_C, _root_.map_mul, _root_.map_pow]
    ring
  have aux_sym_8036 : ∀ j, σ (z j) ^ L ≠ 0 := fun j => pow_ne_zero L ((_root_.map_ne_zero σ).mpr (hz j))
  rw [← eq_of_poly_complex_lem_17 h aux_sym_1515 aux_sym_8036 i]
  exact poly_eq_zero_of_complex_lem _ (fun j => σ (γ j) * σ (z j) ^ r) _

theorem list_eq_zero_lem_3 :
    ∀ a init : List ℤ, IsSimpleListInternal a init → IsRecListInternal a init ∧
      ClassesSatisfyInternal (fun _ β Q => dominantDegree_2 β Q = 0) a.length (aux_sym_9754 a init) := by
  intro a init h
  have hrec : IsRecListInternal a init := ⟨h.1, h.2.2⟩
  obtain ⟨aux_sym_8385, h0, ha, hi⟩ := aux_lem_14452 a init hrec
  have hs : IsSimpleRecurrenceInternal a.length (listDef_12 a init) (fun i => a.get i)
      (aux_sym_9754 a init) := ⟨aux_sym_8385, h.2.1, h0, ha, hi⟩
  refine ⟨hrec, ?_⟩
  intro r _ s β Q aux_sym_4336 _
  show ((dominantIndices_2 β).sup fun i => (Q i).natDegree) = 0
  exact Nat.le_zero.mp (Finset.sup_le fun i _ =>
    (poly_eq_zero_of_complex_lem_2 hs aux_sym_4336 i).le)

theorem positivitySimpleInternal :
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleListInternal a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ aux_sym_9754 a init m) := by
  obtain ⟨f, hf, h_step_31253⟩ := positivitySimpleDominant.1
  exact ⟨f, hf, fun a init h =>
    h_step_31253 a init (list_eq_zero_lem_3 a init h).1 (list_eq_zero_lem_3 a init h).2⟩

theorem ultimatePositivitySimpleInternal :
    ∃ g : List ℤ × List ℤ → Bool, Computable g ∧ ∀ a init : List ℤ, IsSimpleListInternal a init →
      (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ aux_sym_9754 a init m) := by
  obtain ⟨g, hg, h_step_31253⟩ := positivitySimpleDominant.2
  exact ⟨g, hg, fun a init h =>
    h_step_31253 a init (list_eq_zero_lem_3 a init h).1 (list_eq_zero_lem_3 a init h).2⟩

end aux_sym_5167.AuxNs191.AuxNs80
