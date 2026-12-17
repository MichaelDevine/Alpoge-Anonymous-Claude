import Proofs.Derivation.DerivationMvpolyPoly12
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealIff6
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly40
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.K
open MvPolynomial Module
open AuxNs (aux_sym_7787)
open aux_sym_10583 (aux_sym_407 Over aux_sym_9734)

section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {N : ℕ}
def aux_sym_41 {R : Type} [One R] (a : Fin N → R) : Fin (N + 1) → R := Fin.cons 1 a
def den (f : AuxNs.aux_sym_328 k N) (a : Fin N → Ω) : Ω := f.aux_sym_387 (aux_sym_41 a) 0
def aux_sym_47 (f : AuxNs.aux_sym_328 k N) (a : Fin N → Ω) : Fin N → Ω := fun l => f.aux_sym_387 (aux_sym_41 a) l.succ / den f a
variable (k) in
def aux_sym_332 (z : ι → Ω) : ℕ∞ := (AlgebraicIndependent.matroid k Ω).eRk (Set.range z)
variable (k) in
def aux_sym_9507 (z : ι → Ω) (a : Ω) : Prop := IsAlgebraic (Algebra.adjoin k (Set.range z)) a
def aux_sym_7508 (S : Set (MvPolynomial ι k)) (z : ι → Ω) : Prop := ∀ q ∈ S, aeval z q = 0
def AuxNs6552 (S : Set (MvPolynomial ι k)) (T : ℕ) : Prop := ∀ q ∈ S, q.totalDegree ≤ T
def Top (S : Set (MvPolynomial ι k)) (z : ι → Ω) : Prop := aux_sym_7508 S z ∧ ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] [IsAlgClosed Ω']
  (z' : ι → Ω'), aux_sym_7508 S z' → aux_sym_407 k z' ≤ aux_sym_407 k z → aux_sym_332 k z' ≤ aux_sym_332 k z
variable (k) in
def aux_sym_4240 [Fintype ι] (z : ι → Ω) (D : ℕ) (a : Ω) : Prop :=
  ∀ O : ValuationSubring Ω, Over k O → O.valuation a ≤ max 1 (aux_sym_9734 O z) ^ D
variable (k) in
def aux_sym_8115 (ξ η : Fin N → Ω) (p q : ℕ) : Submodule k Ω := Submodule.span k
  {a | ∃ A B : MvPolynomial (Fin N) k, A.totalDegree ≤ p ∧ B.totalDegree ≤ q ∧ a = aeval ξ A * aeval η B}
end
abbrev aux_sym_918 (N : ℕ) := MvPolynomial (Fin N) aux_sym_7787
abbrev aux_sym_3199 (N : ℕ) := MvPolynomial (Fin N ⊕ Fin N) aux_sym_7787
abbrev AuxNs292 {Ω ι : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (ξ : ι → Ω) : Prop := AlgebraicIndependent aux_sym_7787 ξ
def aux_sym_9773 {ι : Type} (E : IntermediateField ℚ aux_sym_7787) (A : MvPolynomial ι aux_sym_7787) : Prop := ∀ m, A.coeff m ∈ E

def aux_sym_8878 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι aux_sym_7787)), 2 ≤ T → AuxNs6552 S T →
  ∃ Ps : Finset (Ideal (MvPolynomial ι aux_sym_7787)), Ps.card ≤ T ^ c ∧
    (∀ (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (z : ι → Ω), Top S z → aux_sym_407 aux_sym_7787 z ∈ Ps) ∧ ∀ a : ι → aux_sym_7787, aux_sym_7508 S a →
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra aux_sym_7787 Ω) (_ : IsAlgClosed Ω) (z : ι → Ω), Top S z ∧ aux_sym_407 aux_sym_7787 z ≤ aux_sym_407 aux_sym_7787 a
def AuxNs222 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι aux_sym_7787)) (Ω : Type) [Field Ω]
  [Algebra aux_sym_7787 Ω] (z : ι → Ω) (q : κ → MvPolynomial ι aux_sym_7787), 2 ≤ T → AuxNs6552 S T → Top S z → (∀ i, (q i).totalDegree ≤ T) →
  ¬ AuxNs292 (fun i => aeval z (q i)) → ∃ χ : MvPolynomial κ aux_sym_7787, χ ≠ 0 ∧ χ.totalDegree ≤ T ^ c ∧ aeval (fun i => aeval z (q i)) χ = 0
def aux_sym_10825 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι aux_sym_7787)) (Ω : Type) [Field Ω]
  [Algebra aux_sym_7787 Ω] (z : ι → Ω), 2 ≤ T → AuxNs6552 S T → Top S z → ∃ r : MvPolynomial ι aux_sym_7787, r.totalDegree ≤ T ^ c ∧ aeval z r ≠ 0 ∧
    ∀ a : ι → aux_sym_7787, aux_sym_7508 S a → eval a r ≠ 0 → aux_sym_407 aux_sym_7787 z ≤ aux_sym_407 aux_sym_7787 a
def AuxNs2474 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι aux_sym_7787)) (Ω : Type) [Field Ω]
  [Algebra aux_sym_7787 Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι aux_sym_7787), 2 ≤ T → AuxNs6552 S T → Top S z →
  (∀ i, aux_sym_9507 aux_sym_7787 (z ∘ e) (z i)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ r : MvPolynomial κ aux_sym_7787, r.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) r ≠ 0 ∧ (∀ i, aux_sym_4240 aux_sym_7787 (z ∘ e) (T ^ c) (aeval (z ∘ e) r * z i)) ∧
      aux_sym_4240 aux_sym_7787 (z ∘ e) (T ^ c) (aeval (z ∘ e) r / aeval z q)
def AuxNs539 : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (aux_sym_3199 N)) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (ξ : Fin N → Ω), 2 ≤ T →
  AuxNs6552 S T → AuxNs292 ξ → {η | Top S (Sum.elim ξ η) ∧ ∀ l, aux_sym_9507 aux_sym_7787 ξ (η l)}.encard ≤ (T ^ c : ℕ)
def auxDef_3800 : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (aux_sym_3199 N)), 2 ≤ T → AuxNs6552 S T → ∃ q q' : aux_sym_918 N, q ≠ 0 ∧ q' ≠ 0 ∧
  q.totalDegree ≤ T ^ c ∧ q'.totalDegree ≤ T ^ c ∧ ∀ a b : Fin N → aux_sym_7787, aux_sym_7508 S (Sum.elim a b) → eval a q ≠ 0 → eval b q' ≠ 0 →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra aux_sym_7787 Ω) (_ : IsAlgClosed Ω) (ξ η : Fin N → Ω), AuxNs292 ξ ∧ AuxNs292 η ∧
      aux_sym_7508 S (Sum.elim ξ η) ∧ aux_sym_407 aux_sym_7787 (Sum.elim ξ η) ≤ aux_sym_407 aux_sym_7787 (Sum.elim a b)
def AuxNs3028 : Prop := ∀ N (Φ : AuxNs.aux_sym_328 aux_sym_7787 N) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] [IsAlgClosed Ω] (η : Fin N → Ω),
  den Φ η ≠ 0 → ∀ l, aux_sym_9507 aux_sym_7787 (aux_sym_47 Φ η) (η l)
def auxDef_13858 : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (aux_sym_3199 N)) (Φ : AuxNs.aux_sym_328 aux_sym_7787 N) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω]
  [IsAlgClosed Ω] (ξ η : Fin N → Ω) (E : IntermediateField aux_sym_7787 Ω), 2 ≤ T → AuxNs6552 S T → den Φ η ≠ 0 →
  Top S (Sum.elim ξ (aux_sym_47 Φ η)) → (∀ l, ξ l ∈ E) → (∀ x ∈ E, aux_sym_9507 aux_sym_7787 ξ x) →
  (∀ l, η l ∈ E ⊔ IntermediateField.adjoin aux_sym_7787 (Set.range (aux_sym_47 Φ η))) → (∃ l, ¬ aux_sym_9507 aux_sym_7787 ξ (aux_sym_47 Φ η l)) → Φ.d ≤ T ^ c
def auxDef_10392 : Prop := ∀ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] (a : Ω), IsAlgebraic F a →
  (∀ g : Ω ≃ₐ[F] Ω, g a = a) → a ∈ (algebraMap F Ω).range
def auxDef_2625 : Prop := ∀ N (E : IntermediateField ℚ aux_sym_7787) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] [IsAlgClosed Ω] (η : Fin N → Ω)
  (s : Ω) (A B : aux_sym_918 N) (T : ℕ), AuxNs292 η → B ≠ 0 → A.totalDegree ≤ T → B.totalDegree ≤ T → aeval η B * s = aeval η A →
  (∀ g : Ω ≃+* Ω, (∀ c ∈ E, g (algebraMap aux_sym_7787 Ω c) = algebraMap aux_sym_7787 Ω c) → (∀ l, g (η l) = η l) → g s = s) →
    ∃ A' B' : aux_sym_918 N, aux_sym_9773 E A' ∧ aux_sym_9773 E B' ∧ B' ≠ 0 ∧ A'.totalDegree ≤ T ∧ B'.totalDegree ≤ T ∧ aeval η B' * s = aeval η A'
def auxDef_4593 : Prop := ∀ N (Ω Ω' : Type) [Field Ω] [Algebra aux_sym_7787 Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra aux_sym_7787 Ω'] (ξ : Fin N → Ω)
  (aux_sym_444 η' : Fin N → Ω'), AuxNs292 ξ → AuxNs292 aux_sym_444 → (∀ l, aux_sym_9507 aux_sym_7787 aux_sym_444 (η' l)) →
    ∃ η : Fin N → Ω, aux_sym_407 aux_sym_7787 (Sum.elim ξ η) = aux_sym_407 aux_sym_7787 (Sum.elim aux_sym_444 η')
def finrankDef_77 : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (aux_sym_3199 N)) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (ξ η : Fin N → Ω), 2 ≤ T →
  AuxNs6552 S T → Top S (Sum.elim ξ η) → AuxNs292 ξ → (∀ l, aux_sym_9507 aux_sym_7787 ξ (η l)) → ∃ a : ℕ, 0 < a ∧ a ≤ T ^ c ∧ ∀ p q,
    a * (p + N).choose N ≤ finrank aux_sym_7787 (aux_sym_8115 aux_sym_7787 ξ η p a) ∧
      finrank aux_sym_7787 (aux_sym_8115 aux_sym_7787 ξ η p q) ≤ a * (p + (q + 1) * T ^ c + N).choose N
def auxDef_9892 : Prop := ∀ N, ∃ c : ℕ, ∀ (K : Type) [Field K] [CharZero K] (s : ℕ) (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
  2 ≤ s → (∀ i, (F i).IsHomogeneous s) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) →
  ∀ (m : ℕ) (G : MvPolynomial (Fin (N + 1)) K), s ^ c ≤ m → G.IsHomogeneous (m + s) →
    ∃ A : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K, (∀ i, (A i).IsHomogeneous m) ∧ G = ∑ i, A i * F i

end aux_sym_10004.K
