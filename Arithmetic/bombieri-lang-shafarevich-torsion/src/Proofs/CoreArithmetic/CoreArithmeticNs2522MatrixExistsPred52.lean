import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticIffPart3
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixExistsPred152

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 WittSubspaceNs424 NumberField Height Matrix Module CoreArithmeticNs1168.K

def IsMatrixExistsPred52 : Prop := ∀ g, ∃ (n : ℕ) (K : AlgClosureLoc10) (_ : NumberField K) (X : SchemesCurvesNs602 K) (S : Finset (ArtinGaloisNs2550 K))
  (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _) (u : _ →+ ArtinGaloisNs1088 X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ),
  dim X = g ∧ (∀ w ∉ S, ArtinGaloisNs3078 X w) ∧ (∀ (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w), n < E.p → ArtinGaloisNs3078 X w) ∧ SchemesCurvesStruct78 (U := U) t u ∧ MatrixLinearNs1282 Ω ∧
    N.det ≠ 0 ∧ ∀ v, u (N *ᵥ v) = 0 ↔ ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)

theorem core_arithmetic_eq_lem_7688 : IsMatrixExistsPred52 := fun g => by
  obtain ⟨K, _, X, σ, U, t, u, Ω, N, a, b⟩ := matrix_linear_eq_lem_10984 g
  obtain ⟨⟨n, hn⟩, S, hS⟩ := core_arithmetic_eq_lem_4054 K X
  exact ⟨n, K, inferInstance, X, S, σ, U, t, u, Ω, N, a, hS, hn, b⟩

def IsComputableExistsPred100 : Prop := ∃ (M : ℕ → ℕ) (D A : ℕ × ℕ × ℕ → ℕ), Computable M ∧ Computable D ∧ Computable A ∧
  ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ ∀ d k, k ≠ 0 → IsFinrankMatrixLePred2 g (M g) d k (D (g, d, k)) (A (g, d, k))

theorem core_arithmetic_eq_lem_25598 (h : IsComputableExistsPred134) : IsComputableExistsPred100 := by
  obtain ⟨e, C, he, hC, matrix_linear_dvd_of_ideal_prime_lem⟩ := h
  obtain ⟨M, C, hM, hC, h⟩ := (core_arithmetic_eq_lem_14858 e C matrix_linear_dvd_of_ideal_prime_lem).2 he hC
  obtain ⟨D, hD, p⟩ := abelian_heights_eq_lem_1450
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

end CoreArithmeticNs2522
