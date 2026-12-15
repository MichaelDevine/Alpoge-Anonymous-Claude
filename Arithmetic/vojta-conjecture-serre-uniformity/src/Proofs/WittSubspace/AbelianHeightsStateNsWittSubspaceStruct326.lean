module
public import Proofs.AbelianHeights.ExplicitInequalitiesAbs278

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsRootsNs.ExplicitInequalities.AbelianHeightsStateNs

open MvPolynomial NumberField Arithmetic2.AbelianHeightsRootsNs

abbrev WittSubspaceStruct326 (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := T ⊕ Fin n

abbrev WittSubspaceStruct210 (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := {b : Fin (k + 1) // b ∉ T} ⊕ (Fin n × Fin (k + 2))

abbrev SchemesCurvesNs6 (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := WittSubspaceStruct326 k n T ⊕ WittSubspaceStruct210 k n T

def mvpolyPolyDef_810 {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (b : Fin (k + 1)) : SchemesCurvesNs6 k n T :=
  if h : b ∈ T then .inl (.inl ⟨b, h⟩) else .inr (.inl ⟨b, h⟩)

def mvpolyPolyAbsDef_14 {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) : MvPolynomial (SchemesCurvesNs6 k n T) ℤ :=
  Fin.cases 0 (fun j => X (mvpolyPolyDef_810 n T j)) a

def absMvpolyPolyDef_4 {k n : ℕ} (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ) :
    WittSubspaceStruct210 k n T → MvPolynomial (SchemesCurvesNs6 k n T) ℤ
  | .inl b => rename (mvpolyPolyDef_810 n T) (E b.1)
  | .inr p => X (.inr (.inr p)) - X (.inl (.inr p.1)) + mvpolyPolyAbsDef_14 n T p.2

def absAbsDef_10 {k n : ℕ} {L : Type} [Field L] (T : Finset (Fin (k + 1))) (ρ : Fin (k + 1) → L)
    (x : Fin n → L) : SchemesCurvesNs6 k n T → L
  | .inl (.inl t) => ρ t
  | .inl (.inr i) => x i
  | .inr (.inl b) => ρ b
  | .inr (.inr p) => x p.1 - InjMvpolyPolyStruct ρ p.2

def finPlaceAbsDef {k n : ℕ} (T : Finset (Fin (k + 1))) (a : Fin n → Fin (k + 2)) : WittSubspaceStruct326 k n T → SchemesCurvesNs6 k n T
  | .inl t => .inl (.inl t)
  | .inr i => .inr (.inr (i, a i))

open Classical in
def finPlaceDef_10 {k n : ℕ} {L : Type} [Field L] [NumberField L] {T : Finset (Fin (k + 1))}
    (u : WittSubspaceStruct326 k n T → L) (w : FinitePlace L) : ℝ :=
  if ∃ s, w (u s) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0

end Arithmetic2.AbelianHeightsRootsNs.ExplicitInequalities.AbelianHeightsStateNs
