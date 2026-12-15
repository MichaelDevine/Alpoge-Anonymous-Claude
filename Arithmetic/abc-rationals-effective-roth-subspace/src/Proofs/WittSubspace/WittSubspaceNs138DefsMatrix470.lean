import Proofs.WittSubspace.WittSubspaceNs138DefsPrime202

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

section Defs
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

def matrixDef_470 (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι) (j : ℕ) :
    WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι :=
  (WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K) (ρ i)).coeff j

def mvpolyPolyCoeffDef_38 (x : ArtinGaloisNs1088 p ι Ω) (v : ConvexMeasureNs106 fun _ : ι => m + 1) : Ω := (x v.1.1).coeff v.1.2

def mvpolyPolyDef_1300 (T : Finset ι) (x : ArtinGaloisNs1088 p ι Ω) :
    WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι →ₐ[K] MvPolynomial (ConvexMeasureNs106 fun _ : ι => m + 1) Ω :=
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
  ∀ (G : Set (WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι)) (f : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι) (s :
      MvPolynomial (ConvexMeasureNs106 fun _ : ι => m + 1) Ω),
    eval (mvpolyPolyCoeffDef_38 x) s ≠ 0 →
    s * mvpolyPolyDef_1300 T x f ∈ Ideal.span (mvpolyPolyDef_1300 T x '' G) →
    ∃ s' : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι, ev K
        (fun _ : ι => m + 1) x s' ≠ 0 ∧ s' * f ∈ Ideal.span G

def IsWittSubspaceEqPred18 : Prop := IsWittMvpolyPolyLtPred16 → IsMvpolyPolyIdealExistsPred68 → IsWittSubspaceEqPred846

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
