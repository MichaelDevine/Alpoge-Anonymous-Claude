import Proofs.IntermediateField.IntermediateFieldMvpolySubmodule5
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq26
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyNeZero15
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open MvPolynomial IntermediateField Filter AuxNs
noncomputable section
variable {k Ψ Ω L ι : Type} [Field k] [Field Ψ] [Field Ω] [Field L] [Fintype ι]

theorem aux_sym_31 [IsAlgClosed k] [Algebra k Ω] (E : IntermediateField k Ω) [PerfectField E] (y : ι → Ω) (n : ℕ)
    (hn : aux_sym_79 k ((E : Set Ω) ∪ Set.range y) = (n + 1 : ℕ)) : ∃ s : Finset Ω, (∀ a ∈ s, a ∈ E ∧ a ≠ 0) ∧
    ∀ (y' : ι → Ω) (O : ValuationSubring Ω) (D), aux_sym_407 E y' = aux_sym_407 E y → auxDef_1495 O y' D →
      Algebra.trdeg k (MvPolynomial ι k ⧸ D) = n → (∀ a ∈ s, O.valuation a = 1) →
      (∃ a ∈ E, a ≠ 0 ∧ O.valuation a ≠ 1) → ∀ a ∈ E ⊔ adjoin k (Set.range y'),
        ∃ (r : ℕ) (b : Ω), b ∈ E ∧ O.valuation a ^ ringExpChar k ^ r = O.valuation b :=
  aux_sym_8990.aux_sym_31 E y n hn

variable [IsAlgClosed k] [CharZero k]

theorem aux_lem_6710 [Algebra k Ω] (φ : Ω →ₐ[k] Ω) (a : ι → Ω) (ha : a ≠ 0) (g : Ω) (hg : g ≠ 0) (d : ℕ) (hd : 2 ≤ d)
    [FiniteDimensional (adjoin k (aux_sym_138 a)) Ω]
    (h : ∀ O : ValuationSubring Ω, Over k O → aux_sym_9734 O (φ ∘ a) = aux_sym_9734 O a ^ d * O.valuation g) :
    ∃ (T : aux_sym_10109 k) (q : T.ι → Ω) (r : ℕ), T.d = d ∧ 0 < r ∧ adjoin k (aux_sym_138 q) = ⊤ ∧
      (∀ (m : ℕ) (P : T.R), P.IsHomogeneous m → (P ∈ T.I ↔ aeval q P = 0)) ∧ φ ∘ q = g ^ r • T.aux_sym_387 q ∧
      ∀ s : Ω, s ∈ Submodule.span k (Set.range q) ↔
        ∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ aux_sym_9734 O a ^ r :=
  submodule_aeval_iff_of_alg_hom_lem φ a ha g hg d hd h

namespace aux_sym_10109
variable (S : aux_sym_10109 k) [Algebra k Ω]
theorem aux_sym_939 : S.AuxNs5212 := fun p hp h => absurd (Nat.cast_eq_zero.1 h) hp.ne_zero

theorem ne_zero_of_alg_hom_finset_lem {y : S.ι → Ω} (hy : S.AuxStruct27 y) (φ : S.aux_sym_4696 y →ₐ[k] Ω)
    (hφ : ∀ i, φ ⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩ = S.aux_sym_387 y i) (s : Finset Ω) (hs : ↑s ⊆ (adjoin k (aux_sym_138 y) : Set Ω))
    (hst : ∀ a : S.aux_sym_4696 y, (a : Ω) ∈ s → IsAlgebraic (adjoin k (s : Set Ω)) (φ a)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ q ≠ 0 ∧ Q.D ≤ aux_sym_407 k (Sum.elim y q) ∧ aux_sym_79 k (s : Set Ω) + 1 = Q.T.n ∧
      aux_sym_79 k (aux_sym_138 q) + 1 = Q.T.n ∧ ∀ a ∈ aux_sym_138 q, IsAlgebraic (adjoin k (s : Set Ω)) a :=
  AuxNs2392.ne_zero_of_alg_hom_finset_lem S hy φ hφ s hs hst

theorem ne_zero_of_intermediate_field_submodule_lem [IsAlgClosed Ω] (w : ℕ → S.ι → Ω) (hw : ∀ u, S.aux_sym_7508 (w u) ∧ w u ≠ 0 ∧ S.aux_sym_387 (w (u + 1)) = w u)
    (h_step_30039 : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → AuxNs3220 {u | aeval (w u) P = 0})
    (s : Set ℕ) (hs : ¬ AuxNs3220 s) (E : ℕ → IntermediateField k Ω) (m β : ℕ)
    (aux_sym_6778 : ∀ u ∈ s, aux_sym_79 (E u) (aux_sym_138 (w u)) = m)
    (aux_sym_446 : ∀ u ∈ s, ∀ a ∈ E u ⊔ adjoin k (aux_sym_138 (w u)), IsAlgebraic (E u) a → a ∈ E u)
    (hb : ∀ u ∈ s, ∀ e, Module.rank (E u) (Submodule.span (E u)
      {a | ∃ P : S.R, P.IsHomogeneous e ∧ a = aeval (w u) P}) ≤ ((β * e + m).choose m : ℕ))
    (hle : ∀ b, AuxNs3220 {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}) :
    ∃ (Q : Quot S) (s' : Set ℕ), Q.m = m ∧ s' ⊆ s ∧ ¬ AuxNs3220 s' ∧ ∀ u ∈ s', ∃ q : Q.T.ι → Ω, q ≠ 0 ∧
      Q.D ≤ aux_sym_407 k (Sum.elim (w u) q) ∧ (∀ a ∈ aux_sym_138 q, IsAlgebraic (E u) a) ∧ (S.AuxStruct27 (w u) → aux_sym_138 q ⊆ E u) :=
  AuxNs2392.ne_zero_of_intermediate_field_submodule_lem S w hw h_step_30039 s hs E m β aux_sym_6778 aux_sym_446 hb hle
end aux_sym_10109

namespace Quot
variable {S : aux_sym_10109 k} (Q : Quot S)
theorem aux_decl_159 {x : S.ι → k} (hx : S.AuxNs235 x) : ∃ (A : Finset (ℕ × (Q.T.ι → k))) (n₀ : ℕ), (∀ p ∈ A, Q.T.AuxNs235 p.2) ∧
    ∀ n ≥ n₀, ∀ q : Q.T.ι → k, q ≠ 0 → Q.D ≤ aux_sym_407 k (Sum.elim (S.aux_sym_387^[n] x) q) →
      ∃ p ∈ A, ∃ (j : ℕ) (c : k), n = p.1 + Q.b * j ∧ q = c • Q.T.aux_sym_387^[j] p.2 :=
  AuxNs300.aux_decl_159 Q hx

theorem aux_sym_31 : ∃ C : Set (Ideal S.R), C.Finite ∧ ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : Q.T.ι → Ω)
    (O : ValuationSubring Ω) (D), aux_sym_407 k (Sum.elim y q) = Q.D → S.AuxNs190 D → D ∉ C → auxDef_1495 O y D →
    (∃ a ∈ adjoin k (aux_sym_138 q), a ≠ 0 ∧ O.valuation a ≠ 1) →
      auxDef_13906 O (S.aux_sym_4696 y) (adjoin k (aux_sym_138 q)) ∧ auxDef_13906 O (adjoin k (aux_sym_138 q)) (S.aux_sym_4696 y) :=
  aux_sym_8990.ideal_ne_zero_lem_12 Q

end Quot

end
end aux_sym_10583
