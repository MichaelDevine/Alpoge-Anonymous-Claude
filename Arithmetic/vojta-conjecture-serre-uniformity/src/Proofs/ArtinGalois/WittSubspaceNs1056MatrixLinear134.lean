module
public import Proofs.WittSubspace.WittSubspaceNs82FieldMvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

abbrev matrixLinearDef_134 (r m : ℕ) : CoreArithmeticNs2806 r → ℕ := fun _ => m + 1

def mvpolyPolyDef_18 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) : WittVector p K →+* K :=
  (iterateFrobenius K p m).comp (WittVector.constantCoeff)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def matrixLinearDef_780 (ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)) : ArtinGaloisNs1088 p (Fin 5) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m))) (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) (ρ j)

def submoduleDef_232 (k : ℕ) (ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)) : Submodule K (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) :=
  submoduleAbsDef_20 p K (m + 1) k (matrixLinearDef_780 p K r m ρ)

def submoduleDef_148 (k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)) :
    Submodule K (CoreArithmeticNs16 K (wittSubspaceDef_56 d r m)) :=
  submoduleAbsDef_20 p K (m + 1) k (wittMvpolyDef_12 p K d r m ρ)

def matrixLinearDef_244 (i : Fin d) : CoreArithmeticNs16 K (matrixLinearDef_134 r m) →ₐ[K] CoreArithmeticNs16 K (wittSubspaceDef_56 d r m) :=
  ev (p := p) K (matrixLinearDef_134 r m) (fun y => threeSiteGhzOrWittVar p (wittSubspaceDef_56 d r m) K (y, i))

def mvpolyPolyDef_868 (y : CoreArithmeticNs2806 r) : CoreArithmeticNs16 K (matrixLinearDef_134 r m) := IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (X y)

def wittMvpolyPolyDef_36 : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) :=
  ![threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472, threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.mvpolyPolyDerivDef]

end

section WittSubspaceWeightsNs4
variable (K : Type) [Field K] (d r : ℕ)

def mvpolyPolyMvpolyDef_162 (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K :=
  aeval ![X (CoreArithmeticNs2806.coreArithmeticDef_472, i), X (CoreArithmeticNs2806.mvpolyPolyDerivDef, i)] (h i)

def mvpolyPolyMvpolyDef_404 (val_ne_zero_lem_8 : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K :=
  X (CoreArithmeticNs2806.coreArithmeticDef_472, i) ^ val_ne_zero_lem_8 * mvpolyPolyMvpolyDef_162 K d r h i

def matrixLinearDef_94 (val_ne_zero_lem_8 E : ℕ) (δ : Fin d → ℕ) (i : Fin d) : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K :=
  X (CoreArithmeticNs2806.coreArithmeticDef_472, i) ^ (val_ne_zero_lem_8 + δ i) * (∏ i' ∈ Finset.univ.erase i, X (CoreArithmeticNs2806.coreArithmeticDef_472, i')) ^ E

def IsMvpolyPolyProdLePred (val_ne_zero_lem_8 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) :
    MvPolynomial (CoreArithmeticNs2806 r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), mvpolyPolyMvpolyDef_404 K d r val_ne_zero_lem_8 h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), matrixLinearDef_94 K d r val_ne_zero_lem_8 (E ((i : ℕ) + 1)) δ i

def mvpolyPolySumDef_84 (val_ne_zero_lem_8 : ℕ) (E : ℕ → ℕ) (δ : Fin d → ℕ) (i : Fin d) : ℕ :=
  val_ne_zero_lem_8 + δ i + ∑ i' ∈ Finset.univ.erase i, E ((i' : ℕ) + 1)

def mvpolyPolyDef_144 (c : K) (i : Fin d) : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K :=
  X (CoreArithmeticNs2806.wittSubspaceDef_140, i) * X (CoreArithmeticNs2806.coreArithmeticDef_472, i) + X (CoreArithmeticNs2806.wittSubspaceDef_288, i) * X (CoreArithmeticNs2806.mvpolyPolyDerivDef, i) - C c

end WittSubspaceWeightsNs4

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
