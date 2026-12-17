module
public import Proofs.Polynomial.PolyRingHomFinset8

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

def AuxNs175.aux_decl_225 (g : ℕ) (hg : 2 ≤ g) : AuxNs175 g := ⟨4 * (8 * g - 8), by simp only [Finset.mem_Icc]; omega⟩

structure AuxNs4972 (s : AuxNs1294) (ψ φ : Type) extends AuxStruct161 s φ where
  pivot : Fin (auxDef_6044 s.σ.g (4 * (8 * s.σ.g - 8)))
  first : ψ → s.σ.Γ
  second : ψ → s.σ.Γ
  power : ℕ
  power_pos : 0 < power
  fld_391 : φ → Set (aux_sym_5642 (Fin s.β.r))
  root : Fin s.β.r
  aux_sym_939 : ∀ f, AuxNs150.AuxNs5212 (fld_391 f) Finset.univ root
  ne_of_mem : ∀ f, ∀ q ∈ fld_391 f, q.2.2.1 ≠ q.2.2.2
  fld_2657 : ∀ f v, auxDef_4903 (fld_391 f) v → .inr v ∈ lines f
  raise : φ → Fin s.β.r → Fin s.β.r → ℕ
  lower : φ → Fin s.β.r → Fin s.β.r → ℕ

abbrev AuxNs4972.auxDef_4502 {s : AuxNs1294} {ψ φ : Type} (c : AuxNs4972 s ψ φ) : auxDef_13761 s.σ.g :=
  ⟨AuxNs175.aux_decl_225 s.σ.g s.σ.two_le, c.pivot⟩

structure AuxNs484 (R : Type) [CommRing R] where
  num : R[X][Y]
  den : R[X][Y]
  fld_2484 : R[X][Y]
  fld_918 : R[X][Y]
  n : R[X]
  fld_1584 : R[X]
  fld_462 : ℕ
  a : R[X]
  χ : R[X][Y]
  lcInv : R

namespace AuxNs484

variable {R S : Type} [CommRing R] [CommRing S] (P : AuxNs484 R)

def ringHomDef_94 (f : R →+* S) : AuxNs484 S where
  num := P.num.map (mapRingHom f)
  den := P.den.map (mapRingHom f)
  fld_2484 := P.fld_2484.map (mapRingHom f)
  fld_918 := P.fld_918.map (mapRingHom f)
  n := P.n.map f
  fld_1584 := P.fld_1584.map f
  fld_462 := P.fld_462
  a := P.a.map f
  χ := P.χ.map (mapRingHom f)
  lcInv := f P.lcInv

def polyCoeffDef_32 : R[X] := C P.lcInv * P.χ.coeff 0

variable {s : AuxNs1294} (b : AuxNs1848 s R) (A B : s.σ.Γ) (e : ℕ)

structure AuxNs5487 : Prop where
  fraction : b.aux_sym_4716 A ∣ b.aux_sym_1845 A (s.σ.s B 1) * P.den - b.aux_sym_1845 A (s.σ.s B 0) * P.num
  nonzero : AuxNs6744 P.fld_462 P.fld_1584 P.n
  polar : b.aux_sym_4716 A ∣ derivative (b.aux_sym_4716 A) ^ s.σ.auxDef_1669 * P.fld_2484 - C P.n
  wronskian : b.aux_sym_4716 A ∣
    aux_decl_533 (b.aux_sym_4716 A) P.den P.num * P.fld_918 - C (P.n * P.polyCoeffDef_32 ^ e)
  fld_2830 : AuxNs5820 s.σ.auxDef_1669 P.χ
  poly_coeff_fld : ∀ j, (P.χ.coeff j).natDegree ≤ (s.σ.auxDef_1669 - j) * s.σ.auxDef_1669
  eqn : b.aux_sym_4716 A ∣ ∑ j ∈ Finset.range (s.σ.auxDef_1669 + 1), C (P.χ.coeff j) *
    (b.aux_sym_1845 A (s.σ.s B 0) * s.σ.polyDef_147 b.aux_sym_4716 (b.aux_sym_1845 A) B) ^ j *
      b.aux_sym_1845 A (s.σ.s A 0) ^ (s.σ.auxDef_1669 * (s.σ.auxDef_1669 - j))
  aux_sym_9797 : AuxNs5820 (s.σ.auxDef_1669 * s.σ.auxDef_1669) P.polyCoeffDef_32
  aux_sym_1393 : P.polyCoeffDef_32 ^ e ∣ 1 - P.a * P.n

def aux_sym_69 : Set R :=
  insert b.U (polyCoeffDef_23 (b.aux_sym_4716 A) ∪ polyCoeffDef_23 P.num ∪ polyCoeffDef_23 P.den ∪ polyCoeffDef_23 P.fld_2484 ∪
    polyCoeffDef_23 P.fld_918 ∪ coeffDef_19 P.n ∪ coeffDef_19 P.a ∪ coeffDef_19 (P.polyCoeffDef_32 ^ e) ∪
      ⋃ i, polyCoeffDef_23 (b.aux_sym_1845 A (s.basis i) %ₘ b.aux_sym_4716 A))

end AuxNs484

structure AuxNs4206 (s : AuxNs1294) (ψ φ : Type) (R : Type) [CommRing R] where
  base : AuxNs1848 s R
  classes : aux_sym_10522 s φ R
  pair : ψ → AuxNs484 R
  part : φ → Fin s.β.r → Fin s.β.r → R
  fld_1917 : φ → Fin s.β.r → Fin s.β.r → R

namespace AuxNs4206

variable {s : AuxNs1294} {ψ φ R S : Type} [CommRing R] [CommRing S] (t : AuxNs4206 s ψ φ R)

def ringHomDef_94 (f : R →+* S) : AuxNs4206 s ψ φ S where
  base := t.base.ringHomDef_94 f
  classes := t.classes.ringHomDef_94 f
  pair c := (t.pair c).ringHomDef_94 f
  part c i j := f (t.part c i j)
  fld_1917 c i j := f (t.fld_1917 c i j)

variable (c : AuxNs4972 s ψ φ)

def small (f : φ) : R := if c.ε f = 0 then t.base.U else t.base.aux_sym_7085

def auxDef_5467 (f : φ) : R := if c.ε f = 0 then t.base.aux_sym_7085 else t.base.U

structure AuxNs5487 : Prop where
  base : t.base.AuxNs5487
  classes : t.classes.AuxNs5487 c.toAuxStruct161 t.base
  pair : ∀ f, (t.pair f).AuxNs5487 t.base (c.first f) (c.second f) c.power
  aux_sym_2450 : ∀ f, t.classes.scale f (.inl c.auxDef_4502) = t.base.q ^ (8 * (8 * s.σ.g - 8) * c.ε f)
  fld_1550 : ∀ f (i : auxDef_13761 s.σ.g), 4 * (8 * s.σ.g - 8) < i.1.1 →
    t.classes.scale f (.inl i) = t.base.aux_sym_4614 ^ (c.A * c.ε f)
  part : ∀ f i j, i ≠ j → (t.base.aux_sym_42 j - t.base.aux_sym_42 i) * t.small c f ^ c.raise f i j =
    t.small c f ^ c.lower f i j * t.part f i j
  fld_1917 : ∀ f i j, i ≠ j → t.part f i j * t.fld_1917 f i j = t.small c f

def aux_sym_69 : ψ ⊕ φ → Set R
  | .inl f => (t.pair f).aux_sym_69 t.base (c.first f) c.power
  | .inr f => insert (t.small c f) (t.classes.aux_sym_69 c.toAuxStruct161 t.base f ∪ t.base.aux_sym_177 '' c.fld_391 f ∪
      Set.range (fun aux_sym_9412 : Fin s.β.r × Fin s.β.r => t.part f aux_sym_9412.1 aux_sym_9412.2) ∪
      Set.range fun aux_sym_9412 : Fin s.β.r × Fin s.β.r => t.fld_1917 f aux_sym_9412.1 aux_sym_9412.2)

def aux_sym_199 : ψ ⊕ φ → R
  | .inl _ => t.base.aux_sym_7085
  | .inr f => t.auxDef_5467 c f * t.base.aux_sym_4614 ^ c.ε f

end AuxNs4206

end aux_sym_5167.aux_sym_3096
