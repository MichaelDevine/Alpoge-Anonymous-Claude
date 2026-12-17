module
public import Proofs.WittVector.WittMvpolySubmodule124

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs5079
open MvPolynomial

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def auxDef_156 (l : ι) (i : ℕ) (h : i < dep l) : aux_sym_384 dep := ⟨(l, i), h⟩

theorem aux_eq_lem_6485 {u v : aux_sym_384 dep} (h₁ : u.1.1 = v.1.1) (h₂ : u.1.2 = v.1.2) : u = v := by
  obtain ⟨⟨a, i⟩, _⟩ := u; obtain ⟨⟨b, j⟩, _⟩ := v
  obtain rfl : a = b := h₁; obtain rfl : i = j := h₂; rfl

theorem coeff_eq_lem_45 {l : ι} {i : ℕ} (h : i < dep l) :
    (aux_sym_3790 p dep K l).coeff i = X (auxDef_156 l i h) := by
  unfold aux_sym_3790; exact dite_eq_left h

theorem coeff_lem_88 (v : aux_sym_384 dep) : (aux_sym_3790 p dep K v.1.1).coeff v.1.2 = X v := by
  unfold aux_sym_3790; exact dite_eq_left v.2

variable [Fact p.Prime]

theorem witt_ring_hom_lem_10 (v : aux_sym_384 dep) :
    aux_sym_1175 p dep K (X v) =
      (WittVector.map (C : AuxStruct4 K dep →+* AuxStruct4 (AuxStruct4 K dep) dep) (aux_sym_3790 p dep K v.1.1) +
        aux_sym_3790 p dep (AuxStruct4 K dep) v.1.1).coeff v.1.2 := by
  simp [aux_sym_1175, ev, aux_sym_3628.map]

theorem witt_coeff_iff_lem_4 {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  simp only [TruncatedWittVector.ext_iff, WittVector.coeff_truncate, Fin.forall_iff]

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs5079
