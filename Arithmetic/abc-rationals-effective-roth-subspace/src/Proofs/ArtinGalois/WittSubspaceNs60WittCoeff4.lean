import Proofs.WittSubspace.WittSubspaceNs60SpecializePart2

noncomputable section

namespace ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def wittCoeffDef_4 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

def wittMvpolyPolyDef_44 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) :
    WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι :=
  (threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

theorem coeff_eq_of_witt_lem_56 {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type} [CommRing S] [CharP S p]
    (y : WittVector p S) : wittCoeffDef_4 p n S y = y.coeff 0 ^ p ^ (n - 1) :=
  rfl

end ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60
