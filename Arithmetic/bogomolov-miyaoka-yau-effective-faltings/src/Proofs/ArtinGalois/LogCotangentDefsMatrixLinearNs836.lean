module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart2
public import Proofs.ArtinGalois.GeneratedCotangentPolynomialRingsNs116

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Module MvPolynomial

section Defs
variable {E K : Type} [Field E] [Field K] [Algebra E K] {g : ℕ}

def MatrixLinearNs836 (w : Derivation E K K → Fin g → K) (D : Derivation E K K) : Prop :=
  ∀ u, ∃ s, (fun a => D (w u a)) = w s

def IsSubmoduleIffPred24 (w : Derivation E K K → Fin g → K) (p : Derivation E K K → Prop) : Prop :=
  ∃ (m : ℕ) (e : Fin m → Fin g → E), ∀ t : Fin g → K,
    (∃ D, p D ∧ w D = t) ↔ t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a))

def IsMvpolyPolyExistsPred158 {k : Type} [Field k] [Algebra k E] (F : IntermediateField k E) {n : Type} (ξ : n → K) : Prop :=
  ∀ q : MvPolynomial n E, aeval ξ q ≠ 0 → ∃ x : n → E, (∀ l, x l ∈ F) ∧ eval x q ≠ 0 ∧
    ∀ q' : MvPolynomial n E, aeval ξ q' = 0 → eval x q' = 0
end Defs

def IsArtinGaloisEqPred536 : Prop :=
  ∀ G G' : ℕ → ℕ, Arithmetic2.V.EffectiveForm.CoreArithmeticNs78 4 G G' → Arithmetic2.V.EffectiveForm.CoreArithmeticNs3494 G Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.CoreArithmeticNs134 →
    Arithmetic2.V.EffectiveForm.Field.PolynomialRingsNs2248 → Arithmetic2.V.EffectiveForm.IsMvpolyPolyInfPlaceNeZeroPred4 G (Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G) →
    IsMvpolyPolyLogHeightEqZeroPred G' (Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G')

def MatrixLinearNs2620 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
  ∀ (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred →
  ∀ (E K : Type) [Field E] [IsAlgClosed E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (P : G.CoreArithmeticNs62 K), ω.IsAbelianHeightsEqZeroPred8 o ξ → P.ConvexMeasureNs74 ξ →
    IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    IsSubmoduleIffPred24 (fun (D : Derivation E K K) a => ω.value_2 a o ξ D) (fun _ => True) →
    ∀ p q s : G.CoreArithmeticNs62 E, P.Specialises E p → P.Specialises E q → P.Specialises E s → P.Specialises E (p - q + s)

def PolynomialRingsNs854 : Prop := MatrixLinearNs2620 → ∀ A B, IsMvpolyPolyLogHeightEqZeroPred A B → IsMvpolyPolyCardLePred10 A B

def IsArtinGaloisEqPred190 : Prop := ∀ A B, IsMvpolyPolyCardLePred10 A B → coreArithmeticDef_1748

def PolynomialRingsNs430 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
  ∀ (ω : PolynomialRingsNs1216 ρ) (E K : Type) [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.IsAbelianHeightsEqZeroPred8 o ξ → IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    ∀ (s : K) (μ : Fin ω.g → E), (∀ v : Derivation E K K, v s = ∑ a, μ a • ω.value_2 a o ξ v) →
    ∀ v : Derivation E K K, v s = 0

def MvpolyPolyStruct258 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
  ∀ ω : PolynomialRingsNs1216 ρ, ω.IsMvpolyPolySumExistsPred → ω.Closed2 →
  ∀ (E K : Type) [Field E] [IsAlgClosed E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.IsAbelianHeightsEqZeroPred8 o ξ → IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    let w := fun (D : Derivation E K K) a => ω.value_2 a o ξ D
    IsSubmoduleIffPred24 w (MatrixLinearNs836 w) ∧ ∃ C : IntermediateField E K,
      (∀ D, MatrixLinearNs836 w D ↔ ∀ f ∈ C, D f = 0) ∧ ∀ f, (∀ D, MatrixLinearNs836 w D → D f = 0) → f ∈ C

def ArtinGaloisLinearNs : Prop := PolynomialRingsNs430 → MvpolyPolyStruct258

def ArtinGaloisNs700 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
  ∀ (ω : PolynomialRingsNs1216 ρ) (_ : ω.PolynomialRingsNs1508), ω.Closed2 →
  ∀ (E C K : Type) [Field E] [Field C] [Field K] [Algebra k E] [Algebra k C] [Algebra k K] [Algebra E C]
    [Algebra E K] [Algebra C K] [IsScalarTower k E C] [IsScalarTower k E K] [IsScalarTower E C K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.IsAbelianHeightsEqZeroPred8 o ξ → IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    (∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range) →
    ∀ (p : ℕ) (lam : Fin p → Fin ω.g → E), (∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value_2 a o ξ v = 0) →
    ∃ (n : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < n ∧ ω.IsAbelianHeightsEqZeroPred8 o' y ∧
      ∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (∑ a, lam i a • ω.value_2 a o' y D') = n • ∑ a, lam i a • ω.value_2 a o ξ D

def MvpolyPolyStruct348 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
  ∀ ω : PolynomialRingsNs1216 ρ, (∀ b, ω.Λ b = ∅) →
  ∀ (E C : Type) [Field E] [Field C] [Algebra k E] [Algebra.IsAlgebraic k E] [Algebra E C] [Algebra k C]
    [IsScalarTower k E C] (o : Fin (r + 1)) (y : Fin (r + 1) → C), ω.IsAbelianHeightsEqZeroPred8 o y →
    ∀ (p : ℕ) (lam : Fin p → Fin ω.g → E),
    let w := fun (D : Derivation E C C) i => ∑ a, lam i a • ω.value_2 a o y D
    (∃ D : Derivation E C C, D ≠ 0) → (∀ D, w D = 0 → D = 0) → (∀ D, MatrixLinearNs836 w D → D = 0) →
    ∀ F : IntermediateField k E, FiniteDimensional k F → ¬ IsMvpolyPolyExistsPred158 F y

def MatrixLinearNs1810 : Prop := AbcStatement.IsSumLePred70 → MvpolyPolyStruct348

def MvpolyPolyStruct172 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
  ∀ (ω : PolynomialRingsNs1216 ρ) (_ : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred → ω.Closed2 → (∀ b, ω.Λ b = ∅) →
  ∀ (E K : Type) [Field E] [Field K] [Algebra k E] [IsAlgClosure k E] [Algebra E K] [Algebra k K]
    [IsScalarTower k E K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.IsAbelianHeightsEqZeroPred8 o ξ →
    IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    ∀ F : IntermediateField k E, FiniteDimensional k F → IsMvpolyPolyExistsPred158 F ξ →
    IsSubmoduleIffPred24 (fun (D : Derivation E K K) a => ω.value_2 a o ξ D) fun _ => True

def MatrixLinearNs2080 : Prop := MvpolyPolyStruct258 → ArtinGaloisNs700 → MvpolyPolyStruct348 → MvpolyPolyStruct172

def IsArtinGaloisEqPred66 : Prop := MvpolyPolyStruct172 → MatrixLinearNs2620 → IsAbelianHeightsEqPred956

end Corollaries.LogCotangent
