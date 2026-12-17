module
public import Proofs.General.TraceDefs

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open Polynomial
open scoped Polynomial.Bivariate

variable {R : Type} [CommRing R] {n : ℕ}

variable (R) in
def auxDef_12916 : AuxStruct2 R where
  size _ := 0
  size_zero := rfl
  size_one := rfl
  aux_sym_8390 _ := rfl
  aux_sym_9371 _ _ := le_rfl
  aux_sym_7953 _ _ := Nat.zero_le _

@[simp] theorem aux_eq_zero_lem_1565 (x : R) : (auxDef_12916 R).size x = 0 := rfl

theorem aux_le_lem_10174 (x : R) : (auxDef_12916 R).size x ≤ n := Nat.zero_le n

theorem poly_eq_lem_38 (p : R[X]) : (auxDef_12916 R).aux_decl_80.size p = p.natDegree :=
  le_antisymm ((auxDef_12916 R).le_of_poly_coeff_lem_13 le_rfl fun _ => le_rfl) ((auxDef_12916 R).poly_le_lem_43 p)

section Map
variable {S : Type} [CommRing S] (ν : AuxStruct2 R) (f : R →+* S)

theorem le_of_poly_lem_89 (p : R[X]) : (auxDef_12916 S).aux_decl_80.size (p.map f) ≤ ν.aux_decl_80.size p :=
  ν.le_of_poly_ring_hom_lem_2 _ f (fun _ => Nat.zero_le _) p

theorem le_of_poly_lem_119 (u : R[X][Y]) : (auxDef_12916 S).aux_sym_3472.size (u.map (mapRingHom f)) ≤ ν.aux_sym_3472.size u :=
  ν.le_of_poly_ring_hom_lem _ f (fun _ => Nat.zero_le _) u

theorem le_of_poly_lem_97 (p : R[X]) : (auxDef_12916 R).aux_decl_80.size p ≤ ν.aux_decl_80.size p := by
  simpa using le_of_poly_lem_89 ν (RingHom.id R) p

theorem le_of_poly_lem_85 (u : R[X][Y]) : (auxDef_12916 R).aux_sym_3472.size u ≤ ν.aux_sym_3472.size u := by
  simpa using le_of_poly_lem_119 ν (RingHom.id R) u

variable {ν}

theorem AuxNs1363.AuxNs5898.aux_sym_327 {κ : Type} {N : ℕ} {t : AuxNs1363 κ N R} (h : t.AuxNs5898 ν n) :
    t.AuxNs5898 (auxDef_12916 R) n :=
  ⟨fun c => (le_of_poly_lem_85 ν _).trans (h.eqn c), fun γ => (le_of_poly_lem_97 ν _).trans (h.trace γ)⟩

end Map

end aux_sym_5167.aux_sym_3096
