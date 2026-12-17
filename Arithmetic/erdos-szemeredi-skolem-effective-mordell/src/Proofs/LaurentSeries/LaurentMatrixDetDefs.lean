import Mathlib

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968

structure AuxStruct209 (R : Type) [CommRing R] (g : ℕ) where
  aux_sym_7455 : Finset ℕ
  f : ℕ → R⸨X⸩

namespace AuxStruct209
variable {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : AuxStruct209 R g)

def c (j : ℕ) (w : ℤ) : R := (C.f j).coeff (w - j)

def ring : Subalgebra R R⸨X⸩ := Algebra.adjoin R (Set.range C.f)

structure AuxNs91 : Prop where
  card : C.aux_sym_7455.card = g
  range : ∀ i ∈ C.aux_sym_7455, 1 ≤ i ∧ i < 2 * g
  one : C.f 0 = 1
  zero : ∀ j ∈ C.aux_sym_7455, C.f j = 0
  aux_sym_8234 : ∀ j ∉ C.aux_sym_7455, ∀ i ∉ C.aux_sym_7455, (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0
  mul : ∀ i j, C.f i * C.f j ∈ Submodule.span R (Set.range C.f)

def map (ρ : R →+* R') : AuxStruct209 R' g := ⟨C.aux_sym_7455, fun j => (C.f j).map ρ⟩

def AuxNs4645 (μ : Rˣ) (C' : AuxStruct209 R g) : Prop := C'.aux_sym_7455 = C.aux_sym_7455 ∧ ∀ j w, C'.c j w = (μ ^ w : Rˣ) * C.c j w

def AuxNs124 : Prop := ∀ j, ∀ w < 0, C.c j w = 0

def top : ℕ := C.aux_sym_7455.sup id

def AuxNs285 : Prop := C.f (2 * g) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 ∧
  ∀ h < 2 * g, h ∉ C.aux_sym_7455 → (C.f (C.top + 2 * g - h)).coeff (-(C.top : ℤ)) = 0

def aux_sym_71 (i : ℕ) (y : R⸨X⸩) : R := y.coeff (-(i : ℤ)) - ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))

def aux_sym_211 : R := (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.aux_sym_7455} => C.aux_sym_71 C.top (HahnSeries.single
  (2 * g + 1 : ℤ) 1 * C.f h'.1 * LaurentSeries.derivative R (C.f (C.top + 2 * g - h.1)))).det

end AuxStruct209

variable {R : Type} [CommRing R] {g : ℕ}

def AuxNs2916 (k : ℕ) (y : R⸨X⸩) : Prop := y.coeff (-(k : ℤ)) = 1 ∧ ∀ n < -(k : ℤ), y.coeff n = 0

def auxDef_8378 (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : Prop := ∀ (n : ℤ) (y : R⸨X⸩), (∀ m < n, y.coeff m = 0) →
  (∀ m < n, (Φ y).coeff m = 0) ∧ (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n

def AuxStruct209.AuxNs199 (C C' : AuxStruct209 R g) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : Prop :=
  auxDef_8378 μ Φ ∧ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = C'.ring

def AuxStruct209.aux_sym_9380 (C : AuxStruct209 R g) : Prop := ∃ T : R⸨X⸩, AuxNs2916 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ C.ring

def aux_sym_8337 (g : ℕ) : Finset (ℕ × ℤ) := Finset.range (4 * g + 2) ×ˢ Finset.Icc (-(2 * g : ℤ)) ((4 * g + 2) ^ 2)

def finsetDef_352 (g : ℕ) : Finset (ℕ × ℤ) := Finset.Icc (2 * g) (4 * g + 1) ×ˢ Finset.Icc (1 : ℤ) ((4 * g + 2) ^ 2)

end aux_sym_5167.aux_sym_7962.AuxNs3968
