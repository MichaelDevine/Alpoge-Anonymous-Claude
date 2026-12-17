module
public import Proofs.Polynomial.PolyRingHomFinset8

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

def AuxNs175.aux_decl_324 (g : ℕ) (hg : 2 ≤ g) : AuxNs175 g := ⟨4, by simp only [Finset.mem_Icc]; omega⟩

abbrev AuxNs1294.auxDef_2542 (s : AuxNs1294) (c : Fin (auxDef_6044 s.σ.g 4)) : auxDef_12251 s.σ.g :=
  .inl ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, c⟩

structure AuxNs6733 (s : AuxNs1294) (φ : Type) extends AuxStruct161 s φ where
  pivot : Fin (auxDef_6044 s.σ.g 4)
  line : φ → Fin (auxDef_6044 s.σ.g 4) → s.auxDef_1933
  aux_sym_1865 : ∀ f l, line f l ∈ lines f
  aux_sym_10904 : φ → Fin (auxDef_6044 s.σ.g 4) → auxDef_12251 s.σ.g → Fin s.auxDef_3911
  aux_sym_9169 : φ → Fin (auxDef_6044 s.σ.g 4) → Fin (auxDef_6044 s.σ.g 4) → auxDef_12251 s.σ.g → Fin s.auxDef_3911
  fld_1461 : ∀ f l c i, (aux_sym_9169 f l c i : ℕ) = aux_sym_10904 f l i + if i = s.auxDef_2542 c then 1 else 0
  index : φ → Fin (auxDef_6044 s.σ.g 4) → ℕ

structure AuxNs1784 (s : AuxNs1294) (φ : Type) (R : Type) [CommRing R] where
  base : AuxNs1848 s R
  classes : aux_sym_10522 s φ R
  θ : φ → Fin (auxDef_6044 s.σ.g 4) → R
  M : φ → Fin (auxDef_6044 s.σ.g 4) → R

namespace AuxNs1784

variable {s : AuxNs1294} {φ R S : Type} [CommRing R] [CommRing S] (t : AuxNs1784 s φ R)

def ringHomDef_94 (f : R →+* S) : AuxNs1784 s φ S where
  base := t.base.ringHomDef_94 f
  classes := t.classes.ringHomDef_94 f
  θ c i := f (t.θ c i)
  M c i := f (t.M c i)

structure AuxNs5487 (c : AuxNs6733 s φ) : Prop where
  base : t.base.AuxNs5487
  classes : t.classes.AuxNs5487 c.toAuxStruct161 t.base
  fld_1469 : ∀ f, t.classes.scale f (.inr true) = 1
  fld_1056 : ∀ f a, t.θ f a * t.classes.scale f (s.auxDef_2542 a) = t.base.aux_sym_4614 ^ (8 * c.ε f)
  fld_1550 : ∀ f (i : auxDef_13761 s.σ.g), 6 ≤ i.1.1 → i.1.1 ≤ 9 →
    t.classes.scale f (.inl i) = t.base.aux_sym_4614 ^ (c.A * c.ε f)
  dual : ∀ f a, ∑ l, t.M f l * ((t.classes.table f (c.line f l)).τ (c.aux_sym_9169 f l a)).coeff (c.index f l) =
    if a = c.pivot then t.base.U * t.base.q ^ (8 * c.ε f) * t.classes.scale f (s.auxDef_2542 a) else 0

def aux_sym_69 (c : AuxNs6733 s φ) (f : φ) : Set R :=
  t.classes.aux_sym_69 c.toAuxStruct161 t.base f ∪ Set.range (t.θ f) ∪ Set.range (t.M f)

def aux_sym_199 (c : AuxNs6733 s φ) (f : φ) : R := t.base.aux_sym_7085 * t.base.aux_sym_4614 ^ c.ε f

end AuxNs1784

end aux_sym_5167.aux_sym_3096
