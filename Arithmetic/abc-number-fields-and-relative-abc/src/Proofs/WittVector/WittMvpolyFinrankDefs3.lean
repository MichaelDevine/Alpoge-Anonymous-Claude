import Foundations.WittVector.WittMvpolyPoly3
import Proofs.WittVector.WittMvpolySubmodule23

section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs27
open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

structure AuxNs6552 (R : Type) [CommRing R] [Algebra K R] (s H : ℕ) where
  F : ℕ → Submodule K R
  mono : Monotone F
  one : (1 : R) ∈ F 0
  mul : ∀ {a b x y}, x ∈ F a → y ∈ F b → x * y ∈ F (a + b)
  fin : ∀ D, Module.Finite K (F D) ∧ Module.finrank K (F D) ≤ H * (D + 1) ^ s
abbrev aux_sym_7179 (R : Type) [CommRing R] (s m : ℕ) := MvPolynomial (Fin s × Fin m) R
def aux_sym_1715 {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : ℕ := if v.1 = i then p ^ (v.2 + 1 : ℕ) else 0
def aux_sym_10461 {s m : ℕ} (v : Fin s × Fin m) : ℕ := (v.2 + 1) * p ^ (v.2 + 1 : ℕ)
def aux_sym_8264 {R σ : Type} [CommRing R] [Algebra K R] (x : σ → R)
    (P : MvPolynomial σ (WittVector p K)) : R :=
  eval₂ ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) x P
def aux_sym_1036 {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) : WittVector p A :=
  eval₂ (aux_sym_6310.aux_sym_2745 p K A) x P
def aux_sym_317 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) : WittVector p A :=
  WittVector.mk p fun j => match j with | 0 => x₀ | j + 1 => if h : j < m then y ⟨j, h⟩ else 0
structure AuxNs419 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : AuxNs6552 K R s H) (g : ℕ) (y : R)
    (ξ : Fin s → R) where
  i₀ : Fin s
  P : MvPolynomial (Option (Fin s)) (WittVector p K)
  u : R
  u' : R
  deg : P.totalDegree < g
  mem : y ∈ Φ.F 1 ∧ (∀ i, ξ i ∈ Φ.F 1) ∧ u ∈ Φ.F 1 ∧ u' ∈ Φ.F 1
  zero : aux_sym_8264 p K (fun o : Option (Fin s) => o.elim y ξ) P = 0
  hu : u * aux_sym_8264 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none P) = 1
  hu' : u' * aux_sym_8264 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i₀) P) = 1
def AuxNs419.M {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : AuxNs6552 K R s H} {g : ℕ} {y : R}
    {ξ : Fin s → R} (E : AuxNs419 p K Φ g y ξ) : R :=
        -(E.u * aux_sym_8264 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P))
structure AuxNs150 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : AuxNs6552 K R s H) (g : ℕ)
    (B : Type) where
  ξ : B → Fin s → R
  aux_sym_444 : B → Fin s → R
  inv : ∀ β i, ξ β i * aux_sym_444 β i = 1 ∧ ξ β i ∈ Φ.F 1 ∧ aux_sym_444 β i ∈ Φ.F 1
  root : B
  par : B → B
  rk : B → ℕ
  aux_sym_8621 : ∀ β, rk β ≤ s
  aux_sym_10494 : rk root = 0
  pos : B → Fin s
  E : ∀ β, β ≠ root → AuxNs419 p K Φ g (ξ (par β) (pos β)) (ξ β)
  step : ∀ β h, rk (par β) < rk β ∧ (E β h).i₀ = pos β ∧ ∀ i ≠ pos β, ξ (par β) i = ξ β i
  jac : B → R
  aux_sym_1200 : jac root = 1
  aux_sym_3320 : ∀ β h, jac β = jac (par β) * (E β h).M
structure AuxNs150.aux_sym_3628 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : AuxNs6552 K R s H} {g : ℕ}
    {B : Type} (𝒯 : AuxNs150 p K Φ g B) (m : ℕ) (A : Type) [CommRing A] [Algebra K A] where
  f : R →ₐ[K] A
  x : B → Fin s → WittVector p A
  aux_sym_5807 : ∀ β i, (x β i).coeff 0 = f (𝒯.ξ β i)
  aux_sym_1626 : ∀ β ≠ 𝒯.root, ∀ i ≠ 𝒯.pos β, ∀ j ≤ m, (x (𝒯.par β) i).coeff j = (x β i).coeff j
  rel : ∀ β h, ∀ j ≤ m, (aux_sym_1036 p K (fun o : Option (Fin s) => o.elim (x (𝒯.par β) (𝒯.pos β)) (x β))
      (𝒯.E β h).P).coeff j = 0
def wittAlgHomCoeffDef_2 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    aux_sym_7179 R s m →ₐ[R] aux_sym_7179 R s m :=
  aeval fun v => ((aux_sym_317 p (A := aux_sym_7179 R s m) 1 (fun j => X (i₀, j)) ^ (e v.1 % (p : ℤ) ^ m).toNat *
    (if v.1 = i₀ then 1 else aux_sym_317 p (A := aux_sym_7179 R s m) 1 fun j => X (v.1, j)) :
        WittVector p (aux_sym_7179 R s m))).coeff (v.2 + 1)

end aux_sym_5167.aux_sym_10678.AuxNs27
