module
public import Proofs.MatrixLinear.CurvesDefsCombinatoricsGraphNs10
public import Proofs.ArtinGalois.CoreArithmeticNs3454PlaneModel
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisNs2542
public import Proofs.MatrixLinear.CoreArithmeticNs3454CoreArithmeticNs3598
public import Proofs.CoreArithmetic.CoreArithmeticNs3454ArtinGaloisNs2936

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Polynomial IntermediateField Arithmetic2.V
open Corollaries.Curves (MatrixLinearNs232 DegreeLe core_arithmetic_eq_lem_2900 CombinatoricsGraphNs10 LinearRecurrenceNs MatrixLinearStruct164 LinIndepSubmoduleBijStruct ArtinGaloisNs2778 WittSubspaceNs276
  IsMatrixLinearExistsPred492 ArtinGaloisStruct368)

def IsArtinGaloisEqPred1306 : Prop := MatrixLinearNs114 → CoreArithmeticNs3598 → CoreArithmeticNs4010 → SchemesCurvesNs378 → ArtinGaloisNs108 →
  ArtinGaloisNs1352 → MatrixLinearNs2162 → MatrixLinearBasisNs2 → ArtinGaloisNs1676 →
  Corollaries.Curves.ArtinGaloisNs2778

def IsArtinGaloisEqPred1052 : Prop := IrredStruct6 → Corollaries.Curves.WittSubspaceNs276

def MatrixLinearNs2332 : Prop := MatrixLinearStruct164 → LinIndepSubmoduleBijStruct → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  MatrixLinearNs232 k K → ∀ t s : K, Transcendental k t → s ≠ 0 → LinearRecurrenceNs k t s → LinearRecurrenceNs k t (t * s) →
    Module.finrank k⟮t⟯ K + 1 ≤ 2 * Corollaries.Curves.genus k K

def ArtinGaloisNs2180 : Prop := MatrixLinearStruct164 → LinIndepSubmoduleBijStruct → ∀ (k K : Type) [Field k] [CharZero k] [Field K]
  [Algebra k K], MatrixLinearNs232 k K → ∀ t s : K, Transcendental k t → s ≠ 0 → LinearRecurrenceNs k t s → LinearRecurrenceNs k t (t * s) →
    ∀ σ : Fin (Corollaries.Curves.genus k K) → K, LinearIndependent k σ → (∀ a, LinearRecurrenceNs k t (σ a)) →
      adjoin k (insert t (Set.range σ)) = ⊤

def CombinatoricsGraphNs1090 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (g : ℕ)
  (σ : Fin g → K), Transcendental k t → FiniteDimensional k⟮t⟯ K → adjoin k (insert t (Set.range σ)) = ⊤ →
    ∃ e : ℕ, e ≤ g * Module.finrank k⟮t⟯ K ^ 2 ∧ k⟮t, ∑ a : Fin g, σ a * (e : K) ^ a.val⟯ = ⊤

def MatrixLinearReducedNs2 : Prop := MatrixLinearStruct164 → LinIndepSubmoduleBijStruct → ∀ g m : ℕ, ∃ n : ℕ, ∀ (k K : Type) [Field k] [CharZero k]
  [Field K] [Algebra k K], MatrixLinearNs232 k K → Corollaries.Curves.genus k K = g → ∀ t y : K, Transcendental k t →
    Module.finrank k⟮t⟯ K = m → LinearRecurrenceNs k t y → k⟮t, y⟯ = ⊤ →
      ∃ G : k[X][X], Corollaries.Curves.IsModel G t y ∧ DegreeLe G n ∧ G.IsPrimitive

def IsArtinGaloisEqPred1456 : Prop := MatrixLinearNs2332 → ArtinGaloisNs2180 → CombinatoricsGraphNs1090 → MatrixLinearReducedNs2 →
  Corollaries.Curves.IsMatrixLinearExistsPred492

def ArtinGaloisStruct452 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (w : Ω[K⁄k]),
  w ∈ core_arithmetic_eq_lem_2900 k K ↔ IsArtinGaloisEqPred1176 k K w

def ArtinGaloisStruct168 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], MatrixLinearNs232 k K →
  2 ≤ Corollaries.Curves.genus k K → ∃ t s : K, Transcendental k t ∧ s ≠ 0 ∧ LinearRecurrenceNs k t s ∧ LinearRecurrenceNs k t (t * s)

def IsArtinGaloisEqPred1358 : Prop := IsMatrixLinearExistsPred426 → SchemesCurvesNs378 → ArtinGaloisNs1676 → ArtinGaloisStruct452 → ArtinGaloisStruct168

def IsCoreArithmeticEqPred532 : Prop := ArtinGaloisStruct168 → MatrixLinearStruct164 → LinIndepSubmoduleBijStruct → (∃ n, ArtinGaloisStruct368 n) → PlaneModel

def ArtinGaloisNs574 : Prop := ArtinGaloisNs2936 → ArtinGaloisConstantsNs4 → CoreArithmeticFractionsNs → Corollaries.Curves.LinIndepStruct14


end Arithmetic2.CoreArithmeticNs3454
