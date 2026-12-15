module
public import Proofs.WittSubspace.WittSubspaceNs1048MapsConvexMeasureNs106
import Proofs.WittSubspace.WittSubspaceNs648WittCoeffSum

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

def coeffSumProdDef (c : ℕ → ℕ) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) (ν : S) : S :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (p ^ n), (c i : S) * (ξ.coeff k * ν ^ p ^ k) ^ i

variable (p) in
structure WittWittStruct (c : ℕ → ℕ) : Prop where
  zero : c 0 = 1
  one : c 1 = 1
  add : ∀ (S : Type) [CommRing S], (p : S) = 0 → ∀ (n : ℕ) (ν : S), ν ^ p ^ n = 0 → ∀ ξ η : WittVector p S,
    coeffSumProdDef c n (ξ + η) ν = coeffSumProdDef c n ξ ν * coeffSumProdDef c n η ν

theorem witt_eq_lem_118 (c : ℕ → ℕ) (n : ℕ) {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (ξ : WittVector p S) (ν : S) : f (coeffSumProdDef c n ξ ν) = coeffSumProdDef c n (WittVector.map f ξ) (f ν) := by
  simp [coeffSumProdDef, WittVector.map_coeff]

theorem witt_subspace_exists_lem_58 : ∃ c, WittWittStruct p c := by
  obtain ⟨b, polynomial_rings_eq_lem_496, hb1, hb⟩ := WittSubspaceNs648.witt_subspace_eq_lem_3004 p
  refine ⟨fun i => (PadicInt.toZMod (b i)).val, by simp [polynomial_rings_eq_lem_496, ZMod.val_one], by simp [hb1, ZMod.val_one], ?_⟩
  intro S _ hS n ν hν ξ η
  let f : ℤ_[p] →+* S := (ZMod.castHom (ringChar.dvd hS) S).comp PadicInt.toZMod
  have hf (i : ℕ) : ((PadicInt.toZMod (b i)).val : S) = f (b i) := ZMod.natCast_val _
  simpa only [coeffSumProdDef, WittSubspaceNs648.wittCoeffSumDef, hf] using WittSubspaceNs648.witt_subspace_eq_of_witt_lem_44 polynomial_rings_eq_lem_496 (hb n) f hν ξ η

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
