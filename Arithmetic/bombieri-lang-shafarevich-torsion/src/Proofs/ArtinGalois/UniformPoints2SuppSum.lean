import Proofs.ArtinGalois.UniformPoints2ArtinGaloisNs2372
import Proofs.ArtinGalois.UniformPoints2ComputableIffPred6
import Proofs.ArtinGalois.UniformBoundsNcardAbsLe

set_option autoImplicit false
noncomputable section
namespace UniformPoints2
open MvPolynomial IntermediateField Set
open SmoothHypersurfaces.EffectiveForm (IsArtinGaloisExistsPred460 WittSubspaceNs1056 LinearRecurrenceNatNs8)
open UniformBounds (ArtinGaloisStruct382)
open ArtinGaloisNs3042 (polyIdealPrimeDef)
open PolynomialRingsNs1080.MatrixLinearNs1998
section IsCombinatoricsGraphIffPred16
variable {L : Type} {N s r : ℕ}
def suppSumDef (C : ℕ) (e : ℕ → L) (i : ℕ) (l : Fin C) : L := e (i.pair l)
def IsArtinGaloisExistsPred330 (n m C : ℕ) (e : ℕ → ℂ) (ξ : Fin N → ℂ) (η : ℕ → Fin s ⊕ Fin r → ℂ) (f : ℕ → Option (Fin r) → ℂ) : Prop := let y := pre e n
  ∃ i ≤ n, ¬ PolynomialRingsNs2228 m (suppSumDef C e i) ξ (η i) (f i) ∨ (∃ A ≠ 0, MatrixLinearNs730 n y A ∧ eval (fun l => f i (some l) / f i none) A = 0) ∨ (∃ o, PolynomialRingsNs1260 n y (η i) m (f i o)) ∨ ∃ j ≤ n, j ≠ i ∧
    (∃ a : Fin n → ℂ, (∀ l, WittSubspaceNs1056 n y (a l)) ∧ ∀ o, IsArtinGaloisExistsPred460 n (Sum.elim a (η i)) (η j o) ∧ IsArtinGaloisExistsPred460 n (Sum.elim a (η j)) (η i o)) ∧ (η i = η j ∨ ∃ P, MatrixLinearNs730 n y P ∧ eval (η i) P = 0 ∧ eval (η j) P ≠ 0)
end IsCombinatoricsGraphIffPred16
def IsArtinGaloisIffPred72 (P : ℕ → ℕ → ∀ (k L W : Type) [Field k] [Field L] [Field W] [Algebra k L] [Algebra k W] {N : ℕ}, (Fin N → L) → Prop) : Prop := LinearRecurrenceNatNs8 fun σ C => σ ≤ C ∧ ArtinGaloisStruct382 fun k _ =>
  ∀ (L W : Type) [Field L] [Field W] [Algebra k L] [Algebra k W], ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (ξ : Fin N → L), UniformBounds.GeneralPosition.CutOutInWeight σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) →
    adjoin k (range ξ) = ⊤ → CoreArithmeticNs172 σ k W → Nonempty (W →ₐ[k] L) → P σ C k L W ξ
def IsMvpolyPolyTotDegExistsPred54 : Prop := IsArtinGaloisIffPred72 fun _ C k L W _ _ _ _ _ {N} ξ => ∃ w : Fin C → W, adjoin k (range w) = ⊤ ∧ ∀ j : W →ₐ[k] L, ∃ (a : Fin C → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
  (∀ i, (a i).totalDegree ≤ C) ∧ b.totalDegree ≤ C ∧ ∀ i, j (w i) = aeval ξ (a i) / aeval ξ b
def IsArtinGaloisExistsPred516 : Prop := IsArtinGaloisIffPred72 fun σ C k L W _ _ _ _ _ _ ξ => (⊤ : IntermediateField k W) ≠ ⊥ → ∃ r ≤ σ, ∃ m ≤ σ, ∃ (η : Fin C ⊕ Fin r → W) (f : _), ∀ j : W →ₐ[k] L, ∃ κ : Fin C → k, CombinatoricsGraphNs884 m κ ξ j η f
def IsArtinGaloisEqPred2076 (P : ℕ → (ℕ → Prop) → Prop) : Prop := ∀ m C N s r e (ξ : Fin N → ℂ) (η : ℕ → Fin s ⊕ Fin r → ℂ) f, P (m + C + N + s + r) fun n => IsArtinGaloisExistsPred330 n m C e ξ η f
def IsArtinGaloisExistsPred482 : Prop := IsArtinGaloisEqPred2076 fun _ O => ∃ n, O n
def IsArtinGaloisExistsPred180 : Prop := LinearRecurrenceNatNs8 fun σ c => IsArtinGaloisEqPred2076 fun s O => s ≤ σ → ∃ n ≤ c, O n
def IsArtinGaloisEqPred1948 : Prop := IsArtinGaloisExistsPred482 → IsArtinGaloisExistsPred180
def IsArtinGaloisExistsPred384 (h : ∀ (L : Type) [Field L], Prop) : Prop := LinearRecurrenceNatNs8 fun σ c => ArtinGaloisStruct382 fun k _ => ∀ (L : Type) [Field L] [Algebra k L] m C N s r (ξ : Fin N → L) (W : Fin (c + 1) → IntermediateField k L)
  (κ : Fin (c + 1) → Fin C → k) (η : ∀ i, Fin s ⊕ Fin r → W i) (f : ∀ i, Option (Fin r) → W i), h L → m + C + N + s + r ≤ σ → (∀ i, CombinatoricsGraphNs884 m (κ i) ξ (W i).val (η i) (f i)) →
    ∃ i j, i ≠ j ∧ W i = W j ∧ ((∀ o, (η i o : L) = η j o) ∨ polyIdealPrimeDef k (η i) ≠ polyIdealPrimeDef k (η j))
def IsArtinGaloisEqPred1372 : Prop := IsArtinGaloisExistsPred180 → IsArtinGaloisExistsPred384 fun L _ => Nonempty (L →+* ℂ)
def IsArtinGaloisEqPred1764 : Prop := (IsArtinGaloisExistsPred384 fun L _ => Nonempty (L →+* ℂ)) → IsArtinGaloisExistsPred384 fun _ _ => True
def IsArtinGaloisEqPred764 : Prop := IsArtinGaloisExistsPred516 → (IsArtinGaloisExistsPred384 fun _ _ => True) → IsNcardAbsLePred36 ∧ PolynomialRingsNs4
theorem artin_galois_eq_lem_4166 (artin_galois_eq_lem_276 : IsArtinGaloisExistsPred516) (c : IsArtinGaloisExistsPred482) (s : IsArtinGaloisEqPred1948) (n : IsArtinGaloisEqPred1372) (d : IsArtinGaloisEqPred1764) (t : IsArtinGaloisEqPred764) : IsNcardAbsLePred36 ∧ PolynomialRingsNs4 := t artin_galois_eq_lem_276 (d (n (s c)))
end UniformPoints2
