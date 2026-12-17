module
public import Proofs.IntermediateField.IntermediateFieldPolyTraceDefs
public import Proofs.Polynomial.PolyRingHomFinset5
public import Proofs.Polynomial.PolyCoeffSumDefs

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

abbrev AuxNs175 (g : ℕ) : Type := {k : ℕ // k ∈ Finset.Icc 4 (8 * (8 * g - 8) + 2)}

abbrev auxDef_6044 (g k : ℕ) : ℕ := (2 * k - 1) * (g - 1)

abbrev auxDef_13761 (g : ℕ) : Type := Σ k : AuxNs175 g, Fin (auxDef_6044 g k.1)

abbrev auxDef_12251 (g : ℕ) : Type := auxDef_13761 g ⊕ Bool

structure AuxNs1294 : Type 1 where
  σ : AuxNs38
  β : AuxNs4401 σ
  basis : auxDef_13761 σ.g → σ.aux_sym_4509
  aux_sym_702 : ∀ i, σ.wt (basis i) = i.1.1

namespace AuxNs1294

variable (s : AuxNs1294)

abbrev auxDef_1933 : Type := s.σ.Γ ⊕ auxDef_58 (Fin s.β.r)

abbrev auxDef_3911 : ℕ := s.σ.auxDef_1669 * s.β.d + 1

def auxDef_10157 : s.auxDef_1933 → s.σ.Γ := Sum.elim id fun _ => s.σ.aux_decl_918

def auxDef_922 : s.auxDef_1933 → ℕ := Sum.elim (fun _ => 1) fun _ => s.β.d

def auxDef_5715 : auxDef_12251 s.σ.g → ℕ := Sum.elim (fun i => i.1.1) fun _ => 0

end AuxNs1294

structure AuxNs1848 (s : AuxNs1294) (R : Type) [CommRing R] where
  core : s.σ.AuxInd2 → R
  branch : s.β.CoeffInd → R
  left : ∀ k : AuxNs175 s.σ.g, Fin (auxDef_6044 s.σ.g k.1) → auxDef_43 (k.1 * s.σ.auxDef_1669 ^ 2) → R
  U : R
  aux_sym_7085 : R
  q : R
  aux_sym_4614 : R
  aux_sym_9082 : s.auxDef_1933 → R[X][Y]
  denom : s.auxDef_1933 → R[X]
  fld_1956 : s.auxDef_1933 → R[X]
  fld_462 : s.auxDef_1933 → ℕ

namespace AuxNs1848

variable {s : AuxNs1294} {R S : Type} [CommRing R] [CommRing S] (b : AuxNs1848 s R)

def ringHomDef_94 (f : R →+* S) : AuxNs1848 s S where
  core l := f (b.core l)
  branch l := f (b.branch l)
  left k a c := f (b.left k a c)
  U := f b.U
  aux_sym_7085 := f b.aux_sym_7085
  q := f b.q
  aux_sym_4614 := f b.aux_sym_4614
  aux_sym_9082 η := (b.aux_sym_9082 η).map (mapRingHom f)
  denom η := (b.denom η).map f
  fld_1956 η := (b.fld_1956 η).map f
  fld_462 := b.fld_462

abbrev aux_sym_4716 (c : s.σ.Γ) : R[X][Y] := AuxNs38.aux_sym_4716 b.core c

abbrev aux_sym_1845 (c : s.σ.Γ) (t : s.σ.aux_sym_4509) : R[X][Y] := AuxNs38.aux_sym_1845 b.core c t

abbrev aux_sym_42 (i : Fin s.β.r) : R := AuxNs4401.auxDef_7728 b.branch i

def aux_sym_177 (q : aux_sym_5642 (Fin s.β.r)) : R := (b.aux_sym_42 q.1 - b.aux_sym_42 q.2.1) * b.branch (.inverse q.2.2.1 q.2.2.2)

def auxDef_6200 : s.auxDef_1933 → R[X] := Sum.elim (fun _ => X) fun _ => AuxNs4401.polyCoeffSumDef_2 b.branch

def aux_decl_415 : s.auxDef_1933 → R := Sum.elim (fun _ => 0) fun v => b.aux_sym_42 v.1.2.1

def aux_sym_91 : s.auxDef_1933 → R := Sum.elim (fun _ => 1) fun v => b.aux_sym_42 v.1.2.2 - b.aux_sym_42 v.1.2.1

def aux_sym_8676 : s.auxDef_1933 → R := Sum.elim (fun _ => 1) fun v => b.branch (.inverse v.1.2.2 v.1.2.1)

def aux_sym_4650 (η : s.auxDef_1933) : R[X] := C (b.aux_sym_8676 η) * (b.auxDef_6200 η - C (b.aux_decl_415 η))

def aux_sym_6956 : s.auxDef_1933 → R[X][Y]
  | .inl c => derivative (b.aux_sym_4716 c) ^ s.σ.auxDef_1669
  | .inr v => C ((polyDef_109 b.aux_sym_177 v).comp (b.aux_sym_4650 (.inr v)))

def aux_sym_288 (sc : auxDef_12251 s.σ.g → R) (η : s.auxDef_1933) : AuxNs3029 (auxDef_12251 s.σ.g) R where
  G := b.aux_sym_4716 (s.auxDef_10157 η)
  π := b.auxDef_6200 η
  b := b.aux_decl_415 η
  ρ := b.aux_sym_91 η
  fld_1836 := b.aux_sym_8676 η
  D := b.denom η
  num c := C (C (sc c)) * match c with
    | .inl i => b.aux_sym_1845 (s.auxDef_10157 η) (s.basis i) * b.aux_sym_9082 η ^ i.1.1
    | .inr true => b.aux_sym_6956 η
    | .inr false => Y
  wt := s.auxDef_5715

structure AuxNs5487 : Prop where
  core : AuxNs38.Core b.core
  branch : AuxNs4401.AuxNs364 b.branch b.core
  independent : ∀ k, AuxNs38.AuxNs348 b.core (fun a => s.basis ⟨k, a⟩) (b.left k)
  fld_1939 : b.U * b.aux_sym_7085 = 1
  fld_2027 : b.q * b.aux_sym_4614 = 1
  nonzero : ∀ η, AuxNs6744 (b.fld_462 η) (b.fld_1956 η) (b.denom η)
  aux_sym_9082 : ∀ η, b.aux_sym_4716 (s.auxDef_10157 η) ∣
    b.aux_sym_9082 η * (derivative (b.aux_sym_4716 (s.auxDef_10157 η)) ^ s.σ.auxDef_1669 * C (derivative (b.auxDef_6200 η))) -
      C (C (b.aux_sym_91 η)) * b.aux_sym_6956 η * C ((b.denom η).comp (b.aux_sym_4650 η))

end AuxNs1848

structure AuxStruct161 (s : AuxNs1294) (φ : Type) where
  lines : φ → Set s.auxDef_1933
  ε : φ → ℕ
  aux_sym_4997 : ∀ f, ε f ≤ 1
  A : ℕ

structure aux_sym_10522 (s : AuxNs1294) (φ : Type) (R : Type) [CommRing R] where
  scale : φ → auxDef_12251 s.σ.g → R
  table : φ → s.auxDef_1933 → AuxNs1363 (auxDef_12251 s.σ.g) s.auxDef_3911 R

namespace aux_sym_10522

variable {s : AuxNs1294} {φ R S : Type} [CommRing R] [CommRing S] (t : aux_sym_10522 s φ R)

def ringHomDef_94 (f : R →+* S) : aux_sym_10522 s φ S where
  scale c i := f (t.scale c i)
  table c η := (t.table c η).ringHomDef_94 f

def AuxNs5487 (c : AuxStruct161 s φ) (b : AuxNs1848 s R) : Prop :=
  ∀ f, ∀ η ∈ c.lines f, (t.table f η).AuxNs545 (b.aux_sym_288 (t.scale f) η) s.σ.auxDef_1669 (s.auxDef_922 η)

def aux_sym_69 (c : AuxStruct161 s φ) (b : AuxNs1848 s R) (f : φ) : Set R :=
  insert (b.aux_sym_4614 ^ c.ε f) (⋃ η ∈ c.lines f, (t.table f η).aux_decl_325)

end aux_sym_10522

end aux_sym_5167.aux_sym_3096
