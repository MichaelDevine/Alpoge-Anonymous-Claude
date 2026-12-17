module
public import Proofs.IntermediateField.IntermediateFieldPolyMatrix10

@[expose] public section

noncomputable section

open Polynomial IntermediateField
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

structure AuxNs3029 (κ : Type) (R : Type) [CommRing R] where
  G : R[X][Y]
  π : R[X]
  b : R
  ρ : R
  fld_1836 : R
  D : R[X]
  num : κ → R[X][Y]
  wt : κ → ℕ

structure AuxNs1363 (κ : Type) (N : ℕ) (R : Type) [CommRing R] where
  χ : κ → R[X][Y]
  τ : (κ → Fin N) → R[X]

variable {κ : Type} {N : ℕ} {R S : Type} [CommRing R] [CommRing S]

namespace AuxNs3029

variable (L : AuxNs3029 κ R)

def ringHomDef_94 (f : R →+* S) : AuxNs3029 κ S where
  G := L.G.map (mapRingHom f)
  π := L.π.map f
  b := f L.b
  ρ := f L.ρ
  fld_1836 := f L.fld_1836
  D := L.D.map f
  num c := (L.num c).map (mapRingHom f)
  wt := L.wt

def aux_sym_4650 : R[X] := C L.fld_1836 * (L.π - C L.b)

def aux_sym_271 {K : Type} [Field K] [Algebra R K] (x : K) : K := aeval x L.aux_sym_4650

def aux_sym_42 {K : Type} [Field K] [Algebra R K] (x y : K) (c : κ) : K :=
  aevalAeval x y (L.num c) / aeval (L.aux_sym_271 x) L.D ^ L.wt c

structure AuxNs1637 (n m : ℕ) : Prop where
  fld_362 : AuxNs5820 n L.G
  fld_672 : AuxNs5820 m L.π
  unit : L.ρ * L.fld_1836 = 1

end AuxNs3029

namespace AuxNs1363

variable (t : AuxNs1363 κ N R)

def ringHomDef_94 (f : R →+* S) : AuxNs1363 κ N S where
  χ c := (t.χ c).map (mapRingHom f)
  τ γ := (t.τ γ).map f

def aux_decl_325 : Set R := (⋃ c, polyCoeffDef_23 (t.χ c)) ∪ ⋃ γ, coeffDef_19 (t.τ γ)

structure AuxNs545 [Fintype κ] (L : AuxNs3029 κ R) (n m : ℕ) : Prop where
  monic : ∀ c, AuxNs5820 (n * m) (t.χ c)
  eqn : ∀ c, L.G ∣ ∑ j ∈ Finset.range (n * m + 1), C (((t.χ c).coeff j).comp L.aux_sym_4650) * L.num c ^ j *
    C (L.D.comp L.aux_sym_4650) ^ (L.wt c * (n * m - j))
  trace : ∀ γ, t.τ γ * L.D ^ (∑ c, L.wt c * γ c) =
    (polyDef_28 n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)

structure AuxNs1608 [Fintype κ] {k K : Type} [Field k] [Field K] [Algebra k K] (t : AuxNs1363 κ N k) (T : K)
    (u : κ → K) : Prop where
  eqn : ∀ c, aevalAeval T (u c) (t.χ c) = 0
  trace : ∀ γ : κ → Fin N, Algebra.trace k⟮T⟯ K (∏ c, u c ^ (γ c : ℕ)) = aeval (AdjoinSimple.gen k T) (t.τ γ)

end AuxNs1363

end aux_sym_5167.aux_sym_3096
