import Proofs.PolynomialRings.PolynomialRingsNs762PolynomialRingsSubset
import Proofs.ArtinGalois.ArtinGaloisRelNsRelArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs2586MvpolyPolyExists
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial IntermediateField Filter PolynomialRingsNs
noncomputable section
variable {k Ψ Ω L ι : Type} [Field k] [Field Ψ] [Field Ω] [Field L] [Fintype ι]

theorem mvpoly_poly_val_exists_lem [IsAlgClosed k] [Algebra k Ω] (E : IntermediateField k Ω) [PerfectField E] (y : ι → Ω) (n : ℕ)
    (hn : mvpoly_poly_eq_lem_4 k ((E : Set Ω) ∪ Set.range y) = (n + 1 : ℕ)) : ∃ s : Finset Ω, (∀ a ∈ s, a ∈ E ∧ a ≠ 0) ∧
    ∀ (y' : ι → Ω) (O : ValuationSubring Ω) (D), polyIdealPrimeDef E y' = polyIdealPrimeDef E y → IsMvpolyPolyPropPred34 O y' D →
      Algebra.trdeg k (MvPolynomial ι k ⧸ D) = n → (∀ a ∈ s, O.valuation a = 1) →
      (∃ a ∈ E, a ≠ 0 ∧ O.valuation a ≠ 1) → ∀ a ∈ E ⊔ adjoin k (Set.range y'),
        ∃ (r : ℕ) (b : Ω), b ∈ E ∧ O.valuation a ^ ringExpChar k ^ r = O.valuation b :=
  ArtinGaloisNs2586.mvpoly_poly_val_exists_lem E y n hn

variable [IsAlgClosed k] [CharZero k]

theorem core_arithmetic_eq_lem_5154 [Algebra k Ω] (φ : Ω →ₐ[k] Ω) (a : ι → Ω) (ha : a ≠ 0) (g : Ω) (hg : g ≠ 0) (d : ℕ) (hd : 2 ≤ d)
    [FiniteDimensional (adjoin k (linear_recurrence_le_lem a)) Ω]
    (h : ∀ O : ValuationSubring Ω, Over k O → valDef_34 O (φ ∘ a) = valDef_34 O a ^ d * O.valuation g) :
    ∃ (T : WittSubspaceNs1120 k) (q : T.ι → Ω) (r : ℕ), T.d = d ∧ 0 < r ∧ adjoin k (linear_recurrence_le_lem q) = ⊤ ∧
      (∀ (m : ℕ) (P : T.R), P.IsHomogeneous m → (P ∈ T.I ↔ aeval q P = 0)) ∧ φ ∘ q = g ^ r • T.matrix_linear_exists_lem_20 q ∧
      ∀ s : Ω, s ∈ Submodule.span k (Set.range q) ↔
        ∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ valDef_34 O a ^ r :=
  submodule_mem_of_val_lem φ a ha g hg d hd h

namespace WittSubspaceNs1120
variable (S : WittSubspaceNs1120 k) [Algebra k Ω]
theorem core_arithmetic_prop_of_prime_lem_8 : S.ArtinGaloisNs2378 := fun p hp h => absurd (Nat.cast_eq_zero.1 h) hp.ne_zero

theorem polynomial_rings_exists_lem_114 {y : S.ι → Ω} (hy : S.GeneralPosition y) (φ : S.polynomialRingsDef_528 y →ₐ[k] Ω)
    (hφ : ∀ i, φ ⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩ = S.matrix_linear_exists_lem_20 y i) (s : Finset Ω) (hs : ↑s ⊆ (adjoin k (linear_recurrence_le_lem y) : Set Ω))
    (hst : ∀ a : S.polynomialRingsDef_528 y, (a : Ω) ∈ s → IsAlgebraic (adjoin k (s : Set Ω)) (φ a)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ q ≠ 0 ∧ Q.D ≤ polyIdealPrimeDef k (Sum.elim y q) ∧ mvpoly_poly_eq_lem_4 k (s : Set Ω) + 1 = Q.T.n ∧
      mvpoly_poly_eq_lem_4 k (linear_recurrence_le_lem q) + 1 = Q.T.n ∧ ∀ a ∈ linear_recurrence_le_lem q, IsAlgebraic (adjoin k (s : Set Ω)) a :=
  PolynomialRingsNs762.polynomial_rings_exists_lem_114 S hy φ hφ s hs hst

theorem polynomial_rings_prop_of_abs_lem_26 [IsAlgClosed Ω] (w : ℕ → S.ι → Ω) (hw : ∀ u, S.ArtinGaloisNs2186 (w u) ∧ w u ≠ 0 ∧ S.matrix_linear_exists_lem_20 (w (u + 1)) = w u)
    (h_step_hyp_34084 : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → ArtinGaloisNs1422 {u | aeval (w u) P = 0})
    (s : Set ℕ) (hs : ¬ ArtinGaloisNs1422 s) (E : ℕ → IntermediateField k Ω) (m β : ℕ)
    (matrix_linear_mem_lem_1702 : ∀ u ∈ s, mvpoly_poly_eq_lem_4 (E u) (linear_recurrence_le_lem (w u)) = m)
    (polynomial_rings_eq_lem_148 : ∀ u ∈ s, ∀ a ∈ E u ⊔ adjoin k (linear_recurrence_le_lem (w u)), IsAlgebraic (E u) a → a ∈ E u)
    (hb : ∀ u ∈ s, ∀ e, Module.rank (E u) (Submodule.span (E u)
      {a | ∃ P : S.R, P.IsHomogeneous e ∧ a = aeval (w u) P}) ≤ ((β * e + m).choose m : ℕ))
    (hle : ∀ b, ArtinGaloisNs1422 {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}) :
    ∃ (Q : Quot S) (s' : Set ℕ), Q.m = m ∧ s' ⊆ s ∧ ¬ ArtinGaloisNs1422 s' ∧ ∀ u ∈ s', ∃ q : Q.T.ι → Ω, q ≠ 0 ∧
      Q.D ≤ polyIdealPrimeDef k (Sum.elim (w u) q) ∧ (∀ a ∈ linear_recurrence_le_lem q, IsAlgebraic (E u) a) ∧ (S.GeneralPosition (w u) → linear_recurrence_le_lem q ⊆ E u) :=
  PolynomialRingsNs762.polynomial_rings_prop_of_abs_lem_26 S w hw h_step_hyp_34084 s hs E m β matrix_linear_mem_lem_1702 polynomial_rings_eq_lem_148 hb hle
end WittSubspaceNs1120

namespace Quot
variable {S : WittSubspaceNs1120 k} (Q : Quot S)
theorem matrix_linear_eq_lem_78 {x : S.ι → k} (hx : S.ConvexMeasureNs58 x) : ∃ (A : Finset (ℕ × (Q.T.ι → k))) (n₀ : ℕ), (∀ p ∈ A, Q.T.ConvexMeasureNs58 p.2) ∧
    ∀ n ≥ n₀, ∀ q : Q.T.ι → k, q ≠ 0 → Q.D ≤ polyIdealPrimeDef k (Sum.elim (S.matrix_linear_exists_lem_20^[n] x) q) →
      ∃ p ∈ A, ∃ (j : ℕ) (c : k), n = p.1 + Q.b * j ∧ q = c • Q.T.matrix_linear_exists_lem_20^[j] p.2 :=
  ArtinGaloisRelNs.matrix_linear_eq_lem_78 Q hx

theorem mvpoly_poly_val_exists_lem : ∃ C : Set (Ideal S.R), C.Finite ∧ ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : Q.T.ι → Ω)
    (O : ValuationSubring Ω) (D), polyIdealPrimeDef k (Sum.elim y q) = Q.D → S.ArtinGaloisNs28 D → D ∉ C → IsMvpolyPolyPropPred34 O y D →
    (∃ a ∈ adjoin k (linear_recurrence_le_lem q), a ≠ 0 ∧ O.valuation a ≠ 1) →
      IsValExistsPred116 O (S.polynomialRingsDef_528 y) (adjoin k (linear_recurrence_le_lem q)) ∧ IsValExistsPred116 O (adjoin k (linear_recurrence_le_lem q)) (S.polynomialRingsDef_528 y) :=
  ArtinGaloisNs2586.ideal_val_exists_lem Q

end Quot

end
end ArtinGaloisNs3042
