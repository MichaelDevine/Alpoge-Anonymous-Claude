import Proofs.WittSubspace.AllDegreesFormCalculusWittSubspaceNs46Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField WittSubspaceNs70

abbrev WittSubspaceStruct70 (ι : Type) (s : ℕ) : Type := ι ⊕ Fin s ⊕ Fin s

abbrev WittSubspaceStruct158 (κ : Type) (s : ℕ) : Type := κ ⊕ Fin s

variable {R : Type} [CommRing R] {ι κ : Type} {s : ℕ}

def mvpolyPolyDef_1106 (z : ι → R) (U V : Fin s → R) : WittSubspaceStruct70 ι s → R := Sum.elim z (Sum.elim U V)

def mvpolyPolyMvpolyDef_82 (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) : WittSubspaceStruct158 κ s → MvPolynomial (WittSubspaceStruct70 ι s) R :=
  Sum.elim (fun i => rename Sum.inl (ρ i))
    fun j => C (m j) * X (Sum.inl (u j)) - X (Sum.inr (Sum.inl j)) * X (Sum.inr (Sum.inr j))

def IsWittSubspaceLtPred54 (u : ℕ → ι) (s : ℕ) : ℕ → WittSubspaceStruct70 ι s := fun j =>
  if h : j < s then Sum.inr (Sum.inl ⟨j, h⟩) else Sum.inl (u j)

def wittSubspaceDef_492 (τ : ι → ℝ) : WittSubspaceStruct70 ι s → ℝ := Sum.elim (fun l => τ l / 2) fun _ => 1 / 4

def wittSubspaceDef_442 (k : ℕ) : ℕ := 8 * k ^ 2

def finrankExpDef_2 (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F)

def IsInfPlaceLePred2 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ) : Prop :=
  ∀ w : InfinitePlace F, finrankExpDef_2 F * c ≤ w (x : F) ∧ w (x : F) ≤ 3 * finrankExpDef_2 F * c

def wittSubspaceDef_466 (K : Type) [CommRing K] (n : ℕ) {ι ι' : Type} (f : ι → ι') :
    CoreArithmeticNs16 K (fun _ : ι => n) →ₐ[K] CoreArithmeticNs16 K (fun _ : ι' => n) :=
  rename fun v : ConvexMeasureNs106 (fun _ : ι => n) => (⟨(f v.1.1, v.1.2), v.2⟩ : ConvexMeasureNs106 (fun _ : ι' => n))

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
