import Proofs.Scheme.SchemeMvpolyRingHom
import Proofs.Scheme.SchemeNumberFieldPolyDefs

namespace aux_sym_1701

open CategoryTheory AlgebraicGeometry MvPolynomial AuxNs1944 AuxNs372 Topology
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

end

variable {K : Type} [Field K]

structure AuxNs461 (k : AuxStruct297) {G ι : Type} [MulAction (AuxNs181 k) G] (x : G → ι → aux_sym_4014) : Prop where
  nonempty : Nonempty G
  ne : ∀ a, x a ≠ 0
  inj : ∀ a b (c : aux_sym_4014), x a = c • x b → a = b
  smul : ∀ (g : AuxNs181 k) a, ∃ c : aux_sym_4014, (fun i => g.1 (x a i)) = c • x (g • a)
  closed : ∀ y : ι → aux_sym_4014, y ≠ 0 → (∀ p : MvPolynomial ι aux_sym_4014,
    (∀ a (c : aux_sym_4014), eval (c • x a) p = 0) → eval y p = 0) → ∃ (a : G) (c : aux_sym_4014), y = c • x a
  aux_sym_4779 : ∀ p q : MvPolynomial ι aux_sym_4014, (∀ a (c : aux_sym_4014), eval (c • x a) (p * q) = 0) →
    (∀ a (c : aux_sym_4014), eval (c • x a) p = 0) ∨ ∀ a (c : aux_sym_4014), eval (c • x a) q = 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure AuxNs104 (e : aux_sym_4014 →+* ℂ) (Λ : AddSubgroup E) {ι : Type} [Fintype ι] (f : E → ι → ℂ) :
    Prop where
  diff : Differentiable ℂ f
  ne : ∀ z, f z ≠ 0
  inj : ∀ z w, (∃ c : ℂ, f z = c • f w) ↔ z - w ∈ Λ
  aux_sym_8220 : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  aux_sym_1588 : ∃ C : Set E, IsCompact C ∧ ∀ z, ∃ w ∈ C, z - w ∈ Λ
  alg : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (y : ι → aux_sym_4014), f z = c • fun i => e (y i)

def complexDef_558 {Λ : AddSubgroup E} {ι : Type} (f : E → ι → ℂ) (σ : RingAut ℂ)
    (φ : E ⧸ Λ →+ E ⧸ Λ) : Prop :=
  ∀ z w : E, φ z = w → ∃ c : ℂ, (fun i => σ (f z i)) = c • f w

structure AuxNs6098 (e : aux_sym_4014 →+* ℂ) {k : AuxStruct297} (A : AuxNs4256 k) {ι : Type} (c : AuxStruct9 A.X ι)
    (Λ : AddSubgroup E) (f : E → ι → ℂ) (u : E →+ aux_sym_3628 A (e.comp (algebraMap k aux_sym_4014))) : Prop where
  surj : Function.Surjective u
  ker : u.ker = Λ
  co : ∀ z, c.aux_sym_6738 (u z).aux_decl_92 (f z)

end aux_sym_1701
