module
public import Proofs.WittSubspace.WittSubspaceNs66DefsPrime202

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V.EffectiveForm
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.WittSubspaceWeightNs10.Core (PolynomialRingsNs1582)

section Defs
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

def matrixDef_470 (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι) (j : ℕ) : MatrixLinearNs166 K (m + 1) ι :=
  (wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K) (ρ i)).coeff j

def mvpolyPolyCoeffDef_38 (x : ArtinGaloisNs1088 p ι Ω) (v : ConvexMeasureNs106 fun _ : ι => m + 1) : Ω := (x v.1.1).coeff v.1.2

def mvpolyPolyDef_1300 (T : Finset ι) (x : ArtinGaloisNs1088 p ι Ω) :
    MatrixLinearNs166 K (m + 1) ι →ₐ[K] MvPolynomial (ConvexMeasureNs106 fun _ : ι => m + 1) Ω :=
  aeval fun v => if v.1.1 ∈ T then C (mvpolyPolyCoeffDef_38 (m := m) x v) else X v
end Defs

def IsWittMvpolyPolyLtPred16 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K]
  [CharP K p] [Field Ω] [Algebra K Ω] (ρ : ι → MvPolynomial ι (WittVector p K)) (x : ArtinGaloisNs1088 p ι Ω)
  (i l : ι) (j : ℕ) (hj : j < m + 1),
  ev K (fun _ : ι => m + 1) x (pderiv ⟨(l, j), hj⟩ (matrixDef_470 (m := m) ρ i j)) =
    aeval (fun l => (x l).coeff 0) (pderiv l ((ρ i).map WittVector.constantCoeff)) ^ p ^ j

def IsMvpolyPolyIdealExistsPred68 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K] [Field Ω]
  [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : ArtinGaloisNs1088 p ι Ω),
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  ∀ (G : Set (MatrixLinearNs166 K (m + 1) ι)) (f : MatrixLinearNs166 K (m + 1) ι) (s : MvPolynomial (ConvexMeasureNs106 fun _ : ι => m + 1) Ω),
    eval (mvpolyPolyCoeffDef_38 x) s ≠ 0 →
    s * mvpolyPolyDef_1300 T x f ∈ Ideal.span (mvpolyPolyDef_1300 T x '' G) →
    ∃ s' : MatrixLinearNs166 K (m + 1) ι, ev K (fun _ : ι => m + 1) x s' ≠ 0 ∧ s' * f ∈ Ideal.span G

def IsWittSubspaceEqPred18 : Prop := IsWittMvpolyPolyLtPred16 → IsMvpolyPolyIdealExistsPred68 → IsWittSubspaceEqPred846

end Arithmetic2.V.WittSubspaceNs66
