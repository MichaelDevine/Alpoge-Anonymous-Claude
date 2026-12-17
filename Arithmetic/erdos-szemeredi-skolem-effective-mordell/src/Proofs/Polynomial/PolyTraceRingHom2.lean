module
public import Proofs.Polynomial.PolyTraceRingHom4

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {R S : Type} [CommRing R] [CommRing S] {ν : AuxStruct2 R} {n : ℕ} {s : AuxNs1294} {ψ φ : Type}

theorem AuxNs1363.AuxNs5898.of_ring_hom_lem_30 {κ : Type} {N : ℕ} {t : AuxNs1363 κ N R} (h : t.AuxNs5898 ν n) (f : R →+* S) :
    (t.ringHomDef_94 f).AuxNs5898 (auxDef_12916 S) n :=
  ⟨fun c => (le_of_poly_lem_119 ν f (t.χ c)).trans (h.eqn c),
    fun γ => (le_of_poly_lem_89 ν f (t.τ γ)).trans (h.trace γ)⟩

theorem AuxNs1848.AuxNs5898.of_ring_hom_lem_30 {t : AuxNs1848 s R} (h : t.AuxNs5898 ν n) (f : R →+* S) :
    (t.ringHomDef_94 f).AuxNs5898 (auxDef_12916 S) n :=
  ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    Nat.zero_le _, Nat.zero_le _, fun η => (le_of_poly_lem_119 ν f (t.aux_sym_9082 η)).trans (h.aux_sym_9082 η),
    fun η => (le_of_poly_lem_89 ν f (t.denom η)).trans (h.denom η),
    fun η => (le_of_poly_lem_89 ν f (t.fld_1956 η)).trans (h.fld_1956 η), h.fld_462⟩

theorem aux_sym_10522.AuxNs5898.of_ring_hom_lem_30 {t : aux_sym_10522 s φ R} (h : t.AuxNs5898 ν n) (f : R →+* S) :
    (t.ringHomDef_94 f).AuxNs5898 (auxDef_12916 S) n :=
  ⟨fun _ _ => Nat.zero_le _, fun c η => (h.table c η).of_ring_hom_lem_30 f⟩

theorem AuxNs484.AuxNs5898.of_ring_hom_lem_30 {t : AuxNs484 R} (h : t.AuxNs5898 ν n) (f : R →+* S) :
    (t.ringHomDef_94 f).AuxNs5898 (auxDef_12916 S) n :=
  ⟨(le_of_poly_lem_119 ν f t.num).trans h.num, (le_of_poly_lem_119 ν f t.den).trans h.den,
    (le_of_poly_lem_119 ν f t.fld_2484).trans h.fld_2484,
    (le_of_poly_lem_119 ν f t.fld_918).trans h.fld_918,
    (le_of_poly_lem_89 ν f t.n).trans h.poly, (le_of_poly_lem_89 ν f t.fld_1584).trans h.fld_1584,
    h.fld_462, (le_of_poly_lem_89 ν f t.a).trans h.inverse, (le_of_poly_lem_119 ν f t.χ).trans h.eqn,
    Nat.zero_le _⟩

theorem AuxNs1784.AuxNs5898.of_ring_hom_lem_30 {t : AuxNs1784 s φ R} (h : t.AuxNs5898 ν n) (f : R →+* S) :
    (t.ringHomDef_94 f).AuxNs5898 (auxDef_12916 S) n :=
  ⟨h.base.of_ring_hom_lem_30 f, h.classes.of_ring_hom_lem_30 f, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩

theorem AuxNs4206.AuxNs5898.of_ring_hom_lem_30 {t : AuxNs4206 s ψ φ R} (h : t.AuxNs5898 ν n) (f : R →+* S) :
    (t.ringHomDef_94 f).AuxNs5898 (auxDef_12916 S) n :=
  ⟨h.base.of_ring_hom_lem_30 f, h.classes.of_ring_hom_lem_30 f, fun c => (h.pair c).of_ring_hom_lem_30 f,
    fun _ _ _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩

end aux_sym_5167.aux_sym_3096
