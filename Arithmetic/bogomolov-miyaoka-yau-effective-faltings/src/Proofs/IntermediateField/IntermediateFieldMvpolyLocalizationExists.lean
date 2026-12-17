import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5
import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
import Proofs.IntermediateField.IntermediateFieldIff
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs11

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone

open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938

namespace AuxNs6658

theorem aux_exists_lem_419 {n : ℕ} (X : aux_sym_6047 n) (x : X.K) : ∃ g, aux_sym_9536 g X.τ x := by
  by_contra hno
  push Not at hno
  have hnot : ¬ AlgebraicIndependent ℤ (fun o : Option (Fin n) => o.elim x X.τ) := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    have hq : AlgebraicIndependent ℚ (fun o : Option (Fin n) => o.elim x X.τ) :=
      h.extendScalars ℚ
    exact (X.basis.1.option_iff_transcendental x).1 hq (X.basis.isAlgebraic.isAlgebraic x)
  apply hnot
  rw [algebraicIndependent_iff_injective_aeval]
  refine (injective_iff_map_eq_zero _).2 fun H hH => ?_
  by_contra h_step_8519
  exact hno (H.totalDegree + ∑ a ∈ H.support, (H.coeff a).natAbs)
    ⟨H, h_step_8519, ⟨Nat.le_add_right _ _, (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le⟩, hH⟩

theorem aux_sym_10705 {g g' : ℕ} {K : Type} [CommRing K] {n : ℕ} {y : Fin n → K} {x : K}
    (h : aux_sym_9536 g y x) (hg : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ((aux_lem_31905 _ Empty g g' H 0).1 hg hb), he⟩

theorem aux_exists_lem_314 {n : ℕ} (X : aux_sym_6047 n) : ∃ s, AuxNs4866 s X.τ := by
  classical
  obtain ⟨S, hS⟩ := X.fg
  choose g hg using aux_exists_lem_419 X
  refine ⟨n + S.card + ∑ x ∈ S, g x, X.basis.1, by omega, S.card, by omega,
    fun i => (S.equivFin.symm i : X.K), fun i => ?_, ?_⟩
  · refine aux_sym_10705 (hg (S.equivFin.symm i : X.K)) ?_
    have := Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (S.equivFin.symm i).2
    omega
  · have hr : Set.range (fun i => (S.equivFin.symm i : X.K)) = ↑S := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact (S.equivFin.symm i).2
      · intro hx
        exact ⟨S.equivFin ⟨x, hx⟩, by simp⟩
    simp only [gen, hr, hS]

theorem aux_lem_28934 {n : ℕ} (X : aux_sym_6047 n) (s : ℕ) (x : X.K)
    (hx : x = 0 ∨ x = 1 ∨ ∃ l, X.τ l = x) : aux_sym_9536 (2 * s + 2) X.τ x := by
  let V : Option (Fin n) → MvPolynomial (Option (Fin n)) ℤ := MvPolynomial.X
  have hB := aux_lem_31905 (Option (Fin n)) Empty
  have hV : ∀ o, aux_sym_388 1 (V o) := (hB 1 1 0 0).2.2.1
  have aux_sym_10764 : ∀ P, aux_sym_388 2 P → aux_sym_388 (2 * s + 2) P := fun P =>
    (hB 2 (2 * s + 2) P 0).1 (by omega)
  rcases hx with rfl | rfl | ⟨l, rfl⟩
  · exact ⟨V none, MvPolynomial.X_ne_zero _, aux_sym_10764 _ ((hB 1 2 (V none) 0).1 (by omega) (hV _)),
      by simp [V]⟩
  · have hC : aux_sym_388 1 (C 1 : MvPolynomial (Option (Fin n)) ℤ) :=
      (hB 1 1 0 0).2.2.2.1 1 (by norm_num)
    have h2 : aux_sym_388 2 (V none + -C 1) :=
      (hB 1 1 (V none) (-C 1)).2.2.2.2.2.1 (hV _) ((hB 1 1 (C 1) 0).2.2.2.2.1 hC)
    refine ⟨V none + -C 1, fun h0 => ?_, aux_sym_10764 _ h2, by simp [V]⟩
    have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h0
    simp [V] at this
  · have h2 : aux_sym_388 2 (V none + -V (some l)) :=
      (hB 1 1 (V none) (-V (some l))).2.2.2.2.2.1 (hV _) ((hB 1 1 (V (some l)) 0).2.2.2.2.1 (hV _))
    refine ⟨V none + -V (some l), fun h0 => ?_, aux_sym_10764 _ h2, by simp [V]⟩
    have := congrArg (MvPolynomial.eval fun o : Option (Fin n) => o.elim (1 : ℤ) fun _ => 0) h0
    simp [V] at this

theorem aux_lem_7412 {n : ℕ} (X : aux_sym_6047 n) (s : ℕ) (hs : AuxNs4866 s X.τ) :
    ∃ (d : ℕ) (y : Fin (d + 2) → X.K) (T : Fin n → Fin (d + 2)), Function.Injective y ∧ y 0 = 0 ∧
      y 1 = 1 ∧ gen y = ⊤ ∧ y ∘ T = X.τ ∧ X.AuxStruct302 (2 * s + 2) y := by
  classical
  obtain ⟨_, hn, k, hk, w, hw, hgen⟩ := hs
  set A : Finset X.K :=
    (Finset.univ.image X.τ ∪ Finset.univ.image w).filter (fun x => x ≠ 0 ∧ x ≠ 1) with hA
  have aux_sym_3145 : ∀ l, X.τ l ≠ 0 ∧ X.τ l ≠ 1 := fun l => by
    have ht := X.basis.1.transcendental l
    exact ⟨fun h => ht (h ▸ isAlgebraic_zero), fun h => ht (h ▸ isAlgebraic_one)⟩
  have h_step_18860 : ∀ l, X.τ l ∈ A := fun l => by
    simp only [hA, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨Or.inl ⟨l, rfl⟩, aux_sym_3145 l⟩
  have h_step_19507 : ∀ x ∈ A, x ≠ 0 ∧ x ≠ 1 := fun x hx => (Finset.mem_filter.1 hx).2
  let e : Fin A.card ≃ A := A.equivFin.symm
  let f : Fin A.card → X.K := fun j => (e j : X.K)
  let y : Fin (A.card + 2) → X.K :=
    Fin.cons (α := fun _ => X.K) 0 (Fin.cons (α := fun _ => X.K) 1 f)
  have h_step_16049 : ∀ j, y j.succ.succ = f j := fun j => by simp [y]
  refine ⟨A.card, y, fun l => (e.symm ⟨X.τ l, h_step_18860 l⟩).succ.succ, ?_, by simp [y], ?_, ?_, ?_,
    ?_⟩
  · refine Fin.cons_injective_iff.2 ⟨?_, Fin.cons_injective_iff.2 ⟨?_, ?_⟩⟩
    · rintro ⟨i, hi⟩
      cases i using Fin.cases with
      | zero => simp at hi
      | succ j => exact (h_step_19507 _ (e j).2).1 (by simpa [f] using hi)
    · rintro ⟨j, hj⟩
      exact (h_step_19507 _ (e j).2).2 hj
    · exact Subtype.val_injective.comp e.injective
  · show Fin.cons (α := fun _ => X.K) 0 (Fin.cons (α := fun _ => X.K) 1 f) (Fin.succ 0) = 1
    simp
  · rw [eq_top_iff, ← hgen]
    refine IntermediateField.adjoin.mono _ _ _ ?_
    rintro _ ⟨l, rfl⟩
    by_cases h0 : w l = 0
    · exact ⟨0, by simp [y, h0]⟩
    by_cases h1 : w l = 1
    · exact ⟨Fin.succ 0, by simp [y, h1]⟩
    have h_step_3140 : w l ∈ A := by
      simp only [hA, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact ⟨Or.inr ⟨l, rfl⟩, h0, h1⟩
    exact ⟨(e.symm ⟨w l, h_step_3140⟩).succ.succ, by rw [h_step_16049]; simp [f]⟩
  · funext l
    simp only [Function.comp_apply, h_step_16049, f, Equiv.apply_symm_apply]
  · refine ⟨?_, fun i => ?_⟩
    · have h1 := Finset.card_filter_le (Finset.univ.image X.τ ∪ Finset.univ.image w)
        (fun x => x ≠ 0 ∧ x ≠ 1)
      have h2 := Finset.card_union_le (Finset.univ.image X.τ) (Finset.univ.image w)
      have h3 := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := X.τ)
      have h4 := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := w)
      simp only [Finset.card_univ, Fintype.card_fin] at h3 h4
      rw [← hA] at h1
      omega
    · cases i using Fin.cases with
      | zero => exact aux_lem_28934 X s _ (Or.inl (by simp [y]))
      | succ i =>
        cases i using Fin.cases with
        | zero => exact aux_lem_28934 X s _ (Or.inr (Or.inl (by simp [y])))
        | succ j =>
          rw [h_step_16049]
          have hm := (Finset.mem_filter.1 (e j).2).1
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hm
          rcases hm with ⟨l, hl⟩ | ⟨l, hl⟩
          · exact aux_lem_28934 X s _ (Or.inr (Or.inr ⟨l, hl⟩))
          · show aux_sym_9536 _ _ (e j : X.K)
            rw [← hl]
            exact aux_sym_10705 (hw l) (by omega)

end AuxNs6658

theorem AuxNs6658 : AuxNs4714 := fun _ X =>
  ⟨AuxNs6658.aux_exists_lem_314 X, fun s hs => AuxNs6658.aux_lem_7412 X s hs⟩

end aux_sym_5167.aux_sym_7962.Cone
