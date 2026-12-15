import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFrames

noncomputable section
namespace Arithmetic2.A
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70

abbrev matrixLinearDef_134 (r m : ℕ) : ArtinGaloisFramesNs r → ℕ := fun _ => m + 1
abbrev primeDef_68 (d r m : ℕ) : ArtinGaloisFramesNs r × Fin d → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def matrixLinearDef_780 : ArtinGaloisNs1088 p (Fin 7) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) := fun j => aeval (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) (rel r j)
def submoduleDef_308 : ArtinGaloisNs1088 p (Fin 7 × Fin d) (CoreArithmeticNs16 K (primeDef_68 d r m)) :=
  fun x => aeval (fun y => threeSiteGhzOrWittVar p (primeDef_68 d r m) K (y, x.2)) (rel r x.1)
def submoduleDef_232 (k : ℕ) : Submodule K (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) := submoduleAbsDef_20 p K (m + 1) k (matrixLinearDef_780 p K r m)
def submoduleDef_148 (k : ℕ) : Submodule K (CoreArithmeticNs16 K (primeDef_68 d r m)) := submoduleAbsDef_20 p K (m + 1) k (submoduleDef_308 p K d r m)
def matrixLinearDef_244 (i : Fin d) : CoreArithmeticNs16 K (matrixLinearDef_134 r m) →ₐ[K] CoreArithmeticNs16 K (primeDef_68 d r m) :=
  ev (p := p) K (matrixLinearDef_134 r m) (fun y => threeSiteGhzOrWittVar p (primeDef_68 d r m) K (y, i))
def matrixLinearDef_766 : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) :=
  ![threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K ArtinGaloisFramesNs.absDef_20, threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K ArtinGaloisFramesNs.matrix_linear_eq_lem_4104]
def mvpolyPolyDef_868 (y : ArtinGaloisFramesNs r) : CoreArithmeticNs16 K (matrixLinearDef_134 r m) := IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (X y)
end

section
variable (K : Type) [Field K] (d r : ℕ)
def mvpolyPolyMvpolyDef_162 (h : MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K :=
  aeval ![X (ArtinGaloisFramesNs.a, i), X (ArtinGaloisFramesNs.c, i) - X (ArtinGaloisFramesNs.a, i)] h
def mvpolyPolyDef_1000 (κ : ℕ) (i : Fin d) : ℕ := SchemesCurvesNs400 d κ ((i : ℕ) + 1)
def matrixLinearDef_94 (κ δ : ℕ) (i : Fin d) : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K :=
  X (ArtinGaloisFramesNs.c, i) ^ δ * X (ArtinGaloisFramesNs.m, i) ^ mvpolyPolyDef_1000 d κ i * (∏ i' ∈ Finset.univ.erase i, X (ArtinGaloisFramesNs.c, i')) ^ mvpolyPolyDef_1000 d κ i
def IsMvpolyPolyProdLePred (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), mvpolyPolyMvpolyDef_162 K d r h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), matrixLinearDef_94 K d r κ δ i
def mvpolyPolyDef_1310 (j : Fin 7) (i : Fin d) : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K :=
  rename (fun y => (y, i)) (map (Int.castRingHom K) (rel r j))
end

def matrixLinearDef_364 (r s l m : ℕ) : ℕ := MatrixLinearNs1090 m * ((r - 1) * l - s * r)
def matrixLinearDef_1506 (r s l m : ℕ) : ℕ := 3 * (6 * r ^ 4) * (2 * MatrixLinearNs1090 m * (l + s))
def sumDef_324 (d κ δ : ℕ) (i : Fin d) : ℕ := δ + ∑ i' ∈ Finset.univ.erase i, mvpolyPolyDef_1000 d κ i'
def matrixLinearDef_218 (d κ : ℕ) (i : Fin d) : ℕ := mvpolyPolyDef_1000 d κ i

end Arithmetic2.A
