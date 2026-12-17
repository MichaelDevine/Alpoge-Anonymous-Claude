module
public import Proofs.WittVector.WittMvpolySubmodule23
import Proofs.WittVector.WittMvpolyPoly6

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

def wittFinsetCoeffDef_4 (c : ℕ → ℕ) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) (ν : S) : S :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (p ^ n), (c i : S) * (ξ.coeff k * ν ^ p ^ k) ^ i

variable (p) in
structure WittStruct2 (c : ℕ → ℕ) : Prop where
  zero : c 0 = 1
  one : c 1 = 1
  add : ∀ (S : Type) [CommRing S], (p : S) = 0 → ∀ (n : ℕ) (ν : S), ν ^ p ^ n = 0 → ∀ ξ η : WittVector p S,
    wittFinsetCoeffDef_4 c n (ξ + η) ν = wittFinsetCoeffDef_4 c n ξ ν * wittFinsetCoeffDef_4 c n η ν

theorem witt_eq_of_ring_hom_lem_11 (c : ℕ → ℕ) (n : ℕ) {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (ξ : WittVector p S) (ν : S) : f (wittFinsetCoeffDef_4 c n ξ ν) = wittFinsetCoeffDef_4 c n (WittVector.map f ξ) (f ν) := by
  simp [wittFinsetCoeffDef_4, WittVector.map_coeff]

theorem aux_exists_lem_163 : ∃ c, WittStruct2 p c := by
  obtain ⟨b, aux_sym_989, hb1, hb⟩ := AuxNs3822.aux_eq_lem_13967 p
  refine ⟨fun i => (PadicInt.toZMod (b i)).val, by simp [aux_sym_989, ZMod.val_one], by simp [hb1, ZMod.val_one], ?_⟩
  intro S _ hS n ν hν ξ η
  let f : ℤ_[p] →+* S := (ZMod.castHom (ringChar.dvd hS) S).comp PadicInt.toZMod
  have hf (i : ℕ) : ((PadicInt.toZMod (b i)).val : S) = f (b i) := ZMod.natCast_val _
  simpa only [wittFinsetCoeffDef_4, AuxNs3822.wittFinsetCoeffDef_2, hf] using AuxNs3822.of_witt_ring_hom_lem_3 aux_sym_989 (hb n) f hν ξ η

end aux_sym_4249.AuxNs4096.aux_sym_9450
