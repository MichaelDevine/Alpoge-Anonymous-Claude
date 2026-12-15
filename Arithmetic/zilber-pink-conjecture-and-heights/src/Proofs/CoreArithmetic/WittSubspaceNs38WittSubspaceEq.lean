module
public import Proofs.WittSubspace.WittSubspaceNs38Bounded2
public import Proofs.LinearRecurrence.ArtinGaloisNs2960SymbolsMvpolyPolySupp

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38
open Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

def IsWittSubspaceEqPred562 (size : ℕ → ℕ) : Prop :=
  ∀ (ackermannBound : ℕ → ℕ) (monoAbsDef : ℕ → ℕ → ℕ), WittSubspaceNs666 ackermannBound monoAbsDef → ∀ (d : ℕ) (G : ℕ → ℕ), (∀ b, ackermannBound (size b) ≤ G b) →
    IsMvpolyPolyInfPlaceNeZeroPred4 d G fun b m => 2 * wittSubspaceDef_570 size monoAbsDef b m

theorem core_arithmetic_eq_of_mono_lem_18 {ackermannBound size G : ℕ → ℕ} {monoAbsDef : ℕ → ℕ → ℕ} (hV : WittSubspaceNs666 ackermannBound monoAbsDef) (hF : IsWittSubspaceEqPred562 size)
    (hS : PolynomialRingsNs352) (hG : Monotone G) (h₅ : ∀ b, 100 * (b + 1) ^ 5 ≤ G b) (hk : ∀ b, ackermannBound (size b) ≤ G b)
    (hD : ArtinGaloisConstantsNs2 G) (IsConvexMeasureExistsPred82 : IsFinrankLogLePred8 G) (hH : IsLogHeightFinrankLogLePred2 G) (hA : IsGaloisFinrankExistsPred G) (hP : WittSubspaceNs686)
    (hX : LinearRecurrenceStruct4) (hM : IsAbsExistsPred172) (d n : ℕ) :
    AbcStatement.SharpInequalityAt d (1 / (n + 1)) (linearRecurrenceDef_166 G (fun b m => 2 * wittSubspaceDef_570 size monoAbsDef b m) d n) :=
  hS d G _ hG h₅ hD IsConvexMeasureExistsPred82 hH hA (hF ackermannBound monoAbsDef hV d G hk) hP hX hM n

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38
