import Proofs.MatrixLinear.PolynomialRingsNsMatrixLinearNs2040
import Proofs.ArtinGalois.PolynomialRingsNs1896Iff244
import Proofs.CombinatoricsGraph.DSeparableFinrankPrime
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.K
open MvPolynomial Module
open PolynomialRingsNs (ArtinGaloisStruct462)
open ArtinGaloisNs3042 (polyIdealPrimeDef Over valDef_34)

section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {N : ℕ}
def artinGaloisDef_8 {R : Type} [One R] (a : Fin N → R) : Fin (N + 1) → R := Fin.cons 1 a
def den (f : PolynomialRingsNs.ArtinGaloisNs82 k N) (a : Fin N → Ω) : Ω := f.matrix_linear_exists_lem_20 (artinGaloisDef_8 a) 0
def arithmeticAction (f : PolynomialRingsNs.ArtinGaloisNs82 k N) (a : Fin N → Ω) : Fin N → Ω := fun l => f.matrix_linear_exists_lem_20 (artinGaloisDef_8 a) l.succ / den f a
variable (k) in
def artinGaloisDef_56 (z : ι → Ω) : ℕ∞ := (AlgebraicIndependent.matroid k Ω).eRk (Set.range z)
variable (k) in
def WittSubspaceNs1056 (z : ι → Ω) (a : Ω) : Prop := IsAlgebraic (Algebra.adjoin k (Set.range z)) a
def ArtinGaloisNs2186 (S : Set (MvPolynomial ι k)) (z : ι → Ω) : Prop := ∀ q ∈ S, aeval z q = 0
def PolynomialRingsLemmasNs (S : Set (MvPolynomial ι k)) (T : ℕ) : Prop := ∀ q ∈ S, q.totalDegree ≤ T
def Top (S : Set (MvPolynomial ι k)) (z : ι → Ω) : Prop := ArtinGaloisNs2186 S z ∧ ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] [IsAlgClosed Ω']
  (z' : ι → Ω'), ArtinGaloisNs2186 S z' → polyIdealPrimeDef k z' ≤ polyIdealPrimeDef k z → artinGaloisDef_56 k z' ≤ artinGaloisDef_56 k z
variable (k) in
def CoreArithmeticNs1650 [Fintype ι] (z : ι → Ω) (D : ℕ) (a : Ω) : Prop :=
  ∀ O : ValuationSubring Ω, Over k O → O.valuation a ≤ max 1 (valDef_34 O z) ^ D
variable (k) in
def MatrixLinearNs2108 (ξ η : Fin N → Ω) (p q : ℕ) : Submodule k Ω := Submodule.span k
  {a | ∃ A B : MvPolynomial (Fin N) k, A.totalDegree ≤ p ∧ B.totalDegree ≤ q ∧ a = aeval ξ A * aeval η B}
end
abbrev PolynomialRingsNs244 (N : ℕ) := MvPolynomial (Fin N) ArtinGaloisStruct462
abbrev BinaryPolynomial (N : ℕ) := MvPolynomial (Fin N ⊕ Fin N) ArtinGaloisStruct462
abbrev CoreArithmeticNs146 {Ω ι : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (ξ : ι → Ω) : Prop := AlgebraicIndependent ArtinGaloisStruct462 ξ
def ArtinGaloisNs2824 {ι : Type} (E : IntermediateField ℚ ArtinGaloisStruct462) (A : MvPolynomial ι ArtinGaloisStruct462) : Prop := ∀ m, A.coeff m ∈ E

def ArtinGaloisNs2546 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι ArtinGaloisStruct462)), 2 ≤ T → PolynomialRingsLemmasNs S T →
  ∃ Ps : Finset (Ideal (MvPolynomial ι ArtinGaloisStruct462)), Ps.card ≤ T ^ c ∧
    (∀ (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (z : ι → Ω), Top S z → polyIdealPrimeDef ArtinGaloisStruct462 z ∈ Ps) ∧ ∀ a : ι → ArtinGaloisStruct462, ArtinGaloisNs2186 S a →
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ArtinGaloisStruct462 Ω) (_ : IsAlgClosed Ω) (z : ι → Ω), Top S z ∧ polyIdealPrimeDef ArtinGaloisStruct462 z ≤ polyIdealPrimeDef ArtinGaloisStruct462 a
def MatrixLinearNs68 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι ArtinGaloisStruct462)) (Ω : Type) [Field Ω]
  [Algebra ArtinGaloisStruct462 Ω] (z : ι → Ω) (q : κ → MvPolynomial ι ArtinGaloisStruct462), 2 ≤ T → PolynomialRingsLemmasNs S T → Top S z → (∀ i, (q i).totalDegree ≤ T) →
  ¬ CoreArithmeticNs146 (fun i => aeval z (q i)) → ∃ χ : MvPolynomial κ ArtinGaloisStruct462, χ ≠ 0 ∧ χ.totalDegree ≤ T ^ c ∧ aeval (fun i => aeval z (q i)) χ = 0
def CoreArithmeticNs3954 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι ArtinGaloisStruct462)) (Ω : Type) [Field Ω]
  [Algebra ArtinGaloisStruct462 Ω] (z : ι → Ω), 2 ≤ T → PolynomialRingsLemmasNs S T → Top S z → ∃ r : MvPolynomial ι ArtinGaloisStruct462, r.totalDegree ≤ T ^ c ∧ aeval z r ≠ 0 ∧
    ∀ a : ι → ArtinGaloisStruct462, ArtinGaloisNs2186 S a → eval a r ≠ 0 → polyIdealPrimeDef ArtinGaloisStruct462 z ≤ polyIdealPrimeDef ArtinGaloisStruct462 a
def CoreArithmeticNs1416 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι ArtinGaloisStruct462)) (Ω : Type) [Field Ω]
  [Algebra ArtinGaloisStruct462 Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι ArtinGaloisStruct462), 2 ≤ T → PolynomialRingsLemmasNs S T → Top S z →
  (∀ i, WittSubspaceNs1056 ArtinGaloisStruct462 (z ∘ e) (z i)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ r : MvPolynomial κ ArtinGaloisStruct462, r.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) r ≠ 0 ∧ (∀ i, CoreArithmeticNs1650 ArtinGaloisStruct462 (z ∘ e) (T ^ c) (aeval (z ∘ e) r * z i)) ∧
      CoreArithmeticNs1650 ArtinGaloisStruct462 (z ∘ e) (T ^ c) (aeval (z ∘ e) r / aeval z q)
def TensorLiouvilleNs22 : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomial N)) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (ξ : Fin N → Ω), 2 ≤ T →
  PolynomialRingsLemmasNs S T → CoreArithmeticNs146 ξ → {η | Top S (Sum.elim ξ η) ∧ ∀ l, WittSubspaceNs1056 ArtinGaloisStruct462 ξ (η l)}.encard ≤ (T ^ c : ℕ)
def IsTotDegExistsPred8 : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomial N)), 2 ≤ T → PolynomialRingsLemmasNs S T → ∃ q q' : PolynomialRingsNs244 N, q ≠ 0 ∧ q' ≠ 0 ∧
  q.totalDegree ≤ T ^ c ∧ q'.totalDegree ≤ T ^ c ∧ ∀ a b : Fin N → ArtinGaloisStruct462, ArtinGaloisNs2186 S (Sum.elim a b) → eval a q ≠ 0 → eval b q' ≠ 0 →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ArtinGaloisStruct462 Ω) (_ : IsAlgClosed Ω) (ξ η : Fin N → Ω), CoreArithmeticNs146 ξ ∧ CoreArithmeticNs146 η ∧
      ArtinGaloisNs2186 S (Sum.elim ξ η) ∧ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim ξ η) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim a b)
def MatrixLinearNs1186 : Prop := ∀ N (Φ : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [IsAlgClosed Ω] (η : Fin N → Ω),
  den Φ η ≠ 0 → ∀ l, WittSubspaceNs1056 ArtinGaloisStruct462 (arithmeticAction Φ η) (η l)
def IsArtinGaloisExistsPred578 : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomial N)) (Φ : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω]
  [IsAlgClosed Ω] (ξ η : Fin N → Ω) (E : IntermediateField ArtinGaloisStruct462 Ω), 2 ≤ T → PolynomialRingsLemmasNs S T → den Φ η ≠ 0 →
  Top S (Sum.elim ξ (arithmeticAction Φ η)) → (∀ l, ξ l ∈ E) → (∀ x ∈ E, WittSubspaceNs1056 ArtinGaloisStruct462 ξ x) →
  (∀ l, η l ∈ E ⊔ IntermediateField.adjoin ArtinGaloisStruct462 (Set.range (arithmeticAction Φ η))) → (∃ l, ¬ WittSubspaceNs1056 ArtinGaloisStruct462 ξ (arithmeticAction Φ η l)) → Φ.d ≤ T ^ c
def ArtinGaloisStruct484 : Prop := ∀ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] (a : Ω), IsAlgebraic F a →
  (∀ g : Ω ≃ₐ[F] Ω, g a = a) → a ∈ (algebraMap F Ω).range
def IsTotDegExistsPred4 : Prop := ∀ N (E : IntermediateField ℚ ArtinGaloisStruct462) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [IsAlgClosed Ω] (η : Fin N → Ω)
  (s : Ω) (A B : PolynomialRingsNs244 N) (T : ℕ), CoreArithmeticNs146 η → B ≠ 0 → A.totalDegree ≤ T → B.totalDegree ≤ T → aeval η B * s = aeval η A →
  (∀ g : Ω ≃+* Ω, (∀ c ∈ E, g (algebraMap ArtinGaloisStruct462 Ω c) = algebraMap ArtinGaloisStruct462 Ω c) → (∀ l, g (η l) = η l) → g s = s) →
    ∃ A' B' : PolynomialRingsNs244 N, ArtinGaloisNs2824 E A' ∧ ArtinGaloisNs2824 E B' ∧ B' ≠ 0 ∧ A'.totalDegree ≤ T ∧ B'.totalDegree ≤ T ∧ aeval η B' * s = aeval η A'
def ArtinGaloisStruct224 : Prop := ∀ N (Ω Ω' : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra ArtinGaloisStruct462 Ω'] (ξ : Fin N → Ω)
  (val_fld_48 η' : Fin N → Ω'), CoreArithmeticNs146 ξ → CoreArithmeticNs146 val_fld_48 → (∀ l, WittSubspaceNs1056 ArtinGaloisStruct462 val_fld_48 (η' l)) →
    ∃ η : Fin N → Ω, polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim ξ η) = polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim val_fld_48 η')
def IsFinrankExistsPred190 : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomial N)) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (ξ η : Fin N → Ω), 2 ≤ T →
  PolynomialRingsLemmasNs S T → Top S (Sum.elim ξ η) → CoreArithmeticNs146 ξ → (∀ l, WittSubspaceNs1056 ArtinGaloisStruct462 ξ (η l)) → ∃ a : ℕ, 0 < a ∧ a ≤ T ^ c ∧ ∀ p q,
    a * (p + N).choose N ≤ finrank ArtinGaloisStruct462 (MatrixLinearNs2108 ArtinGaloisStruct462 ξ η p a) ∧
      finrank ArtinGaloisStruct462 (MatrixLinearNs2108 ArtinGaloisStruct462 ξ η p q) ≤ a * (p + (q + 1) * T ^ c + N).choose N
def IsMvpolyPolySumExistsPred22 : Prop := ∀ N, ∃ c : ℕ, ∀ (K : Type) [Field K] [CharZero K] (s : ℕ) (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
  2 ≤ s → (∀ i, (F i).IsHomogeneous s) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) →
  ∀ (m : ℕ) (G : MvPolynomial (Fin (N + 1)) K), s ^ c ≤ m → G.IsHomogeneous (m + s) →
    ∃ A : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K, (∀ i, (A i).IsHomogeneous m) ∧ G = ∑ i, A i * F i

end ArtinGaloisNs2890.K
