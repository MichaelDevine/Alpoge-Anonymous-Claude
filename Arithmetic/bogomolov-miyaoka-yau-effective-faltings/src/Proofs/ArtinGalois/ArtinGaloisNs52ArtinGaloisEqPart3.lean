import Proofs.MatrixLinear.ArtinGaloisNs52PolynomialRingsLe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52

open CoreArithmeticNs3662 IntermediateField Module Set
open scoped NNReal Classical

namespace ArtinGaloisNs1684

variable {G : Type} [AddCommGroup G] {C IsPolynomialRingsExistsPred180 : Set G} {r : ℕ} {I : (Fin (r + 1) → G) → ℝ} (h : Inter C IsPolynomialRingsExistsPred180 I)
include h

theorem artin_galois_eq_lem_8838 (A : Fin (r + 1) → G) (j : Fin (r + 1)) (B : G) :
    I (Function.update A j B) = I (Fin.cons B (Fin.tail (A ∘ Equiv.swap 0 j))) := by
  rw [← h.symm (Equiv.swap 0 j), Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_right,
    ← Fin.update_cons_zero ((A ∘ Equiv.swap 0 j) 0), Fin.cons_self_tail]

theorem hom (A : Fin (r + 1) → G) (hA : ∀ j, A j ∈ C) (j : Fin (r + 1)) {B : G} (hB : B ∈ C) {a : ℕ} (ha : 0 < a) :
    I (Function.update A j (a • B)) = a * I (Function.update A j B) := by
  simp only [artin_galois_eq_lem_8838 h]
  induction a, ha using Nat.le_induction with
  | base => simp
  | succ a ha ih =>
    rw [succ_nsmul, h.add (Fin.tail (A ∘ Equiv.swap 0 j)) (fun _ => hA _) _ (h.toComplexAnalyticNs.core_arithmetic_mem_lem_36 hB ha) _ hB, ih]
    push_cast
    ring

omit h [AddCommGroup G] in
theorem convex_measure_mem_lem_12 {ι : Type} (s : Finset ι) {A A' : ι → G} (hA : ∀ j, A j ∈ C) (hA' : ∀ j, A' j ∈ C) (j : ι)
    [∀ j, Decidable (j ∈ s)] : s.piecewise A' A j ∈ C := s.piecewise_cases A' A (fun x : G => x ∈ C) (hA' j) (hA j)

omit h [AddCommGroup G] in
theorem core_arithmetic_prop_of_tendsto_lem_2 {ι : Type} [DecidableEq ι] {s : Finset ι} (A A' : ι → G) {j : ι} (hj : j ∉ s) :
    Function.update (s.piecewise A' A) j (A j) = s.piecewise A' A :=
  Function.update_eq_self_iff.2 (s.piecewise_eq_of_notMem _ _ hj).symm

end ArtinGaloisNs1684

open ArtinGaloisNs1684 in
theorem artin_galois_le_lem_1870 : IsMatrixLinearEqPred280 := by
  intro G _ C IsPolynomialRingsExistsPred180 r I h
  refine ⟨fun A hA j B hB B' hB' => ?_, fun A A' hA hA' he => ?_, fun A hA a ha => ?_⟩
  · simp only [artin_galois_eq_lem_8838 h]
    exact h.add _ (fun _ => hA _) _ hB _ hB'
  · have : ∀ s : Finset (Fin (r + 1)), I A ≤ I (s.piecewise A' A) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.piecewise_insert, artin_galois_eq_lem_8838 h]
        rw [← core_arithmetic_prop_of_tendsto_lem_2 A A' hj, artin_galois_eq_lem_8838 h] at ih
        exact ih.trans (h.mono _ (fun _ => convex_measure_mem_lem_12 s hA hA' _) _ (hA j) _ (hA' j) (he j))
    simpa using this Finset.univ
  · have : ∀ s : Finset (Fin (r + 1)), I (s.piecewise (fun j => a j • A j) A) = (∏ j ∈ s, (a j : ℝ)) * I A := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.piecewise_insert, hom h _ (fun _ => convex_measure_mem_lem_12 s hA (fun i => h.toComplexAnalyticNs.core_arithmetic_mem_lem_36 (hA i) (ha i)) _) j (hA j)
          (ha j), core_arithmetic_prop_of_tendsto_lem_2 A _ hj, ih, Finset.prod_insert hj, mul_assoc]
    simpa using this Finset.univ

end Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52
