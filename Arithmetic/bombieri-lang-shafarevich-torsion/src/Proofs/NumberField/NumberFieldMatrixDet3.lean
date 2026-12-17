import Proofs.General.AuxLemmas52
import Proofs.NumberField.NumberFieldPadicIdeal
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly35

namespace AuxNs4304

open SchemeGaloisNs AuxNs2565 NumberField Height Matrix Module AuxNs2092.K

def numberFieldMatrixDetDef_9 : Prop := ∀ g, ∃ (n : ℕ) (K : AuxStruct297) (_ : NumberField K) (X : AuxNs4256 K) (S : Finset (AuxNs5604 K))
  (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _) (u : _ →+ aux_sym_3628 X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ),
  dim X = g ∧ (∀ w ∉ S, AuxNs6688 X w) ∧ (∀ (w : AuxNs5604 K) (E : AuxNs79 w), n < E.p → AuxNs6688 X w) ∧ RingHomComplexDerivStruct (U := U) t u ∧ aux_sym_4990 Ω ∧
    N.det ≠ 0 ∧ ∀ v, u (N *ᵥ v) = 0 ↔ ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)

theorem aux_lem_9895 : numberFieldMatrixDetDef_9 := fun g => by
  obtain ⟨K, _, X, σ, U, t, u, Ω, N, a, b⟩ := aux_lem_25979 g
  obtain ⟨⟨n, hn⟩, S, hS⟩ := aux_sym_1929 K X
  exact ⟨n, K, inferInstance, X, S, σ, U, t, u, Ω, N, a, hS, hn, b⟩

def computableDef_85 : Prop := ∃ (M : ℕ → ℕ) (D A : ℕ × ℕ × ℕ → ℕ), Computable M ∧ Computable D ∧ Computable A ∧
  ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ ∀ d k, k ≠ 0 → numberFieldMatrixDetDef_17 g (M g) d k (D (g, d, k)) (A (g, d, k))

theorem aux_lem_33216 (h : computableDef_110) : computableDef_85 := by
  obtain ⟨e, C, he, hC, aux_sym_3533⟩ := h
  obtain ⟨M, C, hM, hC, h⟩ := (aux_lem_19243 e C aux_sym_3533).2 he hC
  obtain ⟨D, hD, p⟩ := aux_lem_14706
  have add := Primrec.nat_add.to_comp
  have n : Computable fun x : ℕ × ℕ × ℕ => D (x.1 + M x.1 + x.2.1 + x.2.2) :=
    hD.comp (add.comp (add.comp (add.comp .fst (hM.comp .fst)) (Computable.fst.comp .snd)) (Computable.snd.comp .snd))
  let s (g k : ℕ) : ℕ := k.rec 0 fun i r => r + C g i
  have le (g k) : ∀ i < k, C g i ≤ s g k := by
    induction k with
    | zero => exact nofun
    | succ k r =>
      exact fun i l => (Nat.lt_succ_iff_lt_or_eq.1 l).elim (fun l => (r i l).trans le_self_add) fun q => q ▸ le_add_self
  refine ⟨M, _, fun x => D (x.1 + M x.1 + x.2.1 + x.2.2) * s x.1 (D (x.1 + M x.1 + x.2.1 + x.2.2) + 1), hM, n,
    Primrec.nat_mul.to_comp.comp n (Computable.nat_rec (Computable.succ.comp n) (.const 0)
      (add.comp (Computable.snd.comp .snd) (hC.comp (Computable.fst.comp .fst)
        (Computable.fst.comp .snd))).to₂), fun g => ?_⟩
  obtain ⟨a, b, c⟩ := h g
  exact ⟨a, b, fun d k z => p g _ d k _ _ a b z c fun i l => le g _ i (Nat.lt_succ_of_le l)⟩

end AuxNs4304
