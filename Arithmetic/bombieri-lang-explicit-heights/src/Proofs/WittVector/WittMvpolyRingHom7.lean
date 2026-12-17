module
public import Proofs.WittVector.WittMvpolySubmodule23

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs5079
open MvPolynomial

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def auxDef_156 (l : ι) (i : ℕ) (h : i < dep l) : aux_sym_384 dep := ⟨(l, i), h⟩

theorem aux_eq_lem_6485 {u v : aux_sym_384 dep} (h₁ : u.1.1 = v.1.1) (h₂ : u.1.2 = v.1.2) : u = v :=
  Subtype.ext (Prod.ext h₁ h₂)

theorem coeff_eq_lem_45 {l : ι} {i : ℕ} (h : i < dep l) : (aux_sym_3790 p dep K l).coeff i = X (auxDef_156 l i h) := by
  simp only [aux_sym_3790, WittVector.coeff_mk, h, dite_true]
  rfl

theorem coeff_lem_88 (v : aux_sym_384 dep) : (aux_sym_3790 p dep K v.1.1).coeff v.1.2 = X v :=
  coeff_eq_lem_45 v.2

variable [Fact p.Prime]

theorem witt_ring_hom_lem_10 (v : aux_sym_384 dep) :
    aux_sym_1175 p dep K (X v) =
      (WittVector.map (C : AuxStruct4 K dep →+* AuxStruct4 (AuxStruct4 K dep) dep) (aux_sym_3790 p dep K v.1.1) +
        aux_sym_3790 p dep (AuxStruct4 K dep) v.1.1).coeff v.1.2 :=
  aeval_X _ _

theorem witt_coeff_iff_lem_4 {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs5079
