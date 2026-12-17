import Proofs.Matrix.MatrixLinearMap
import Proofs.MvPolynomial.MvpolyMatrixSubmodule26
import Proofs.Scheme.SchemeMvpolyPolyLe

namespace aux_sym_9917.J

open Matrix AuxNs1944 aux_sym_2950 aux_sym_2950.T aux_sym_1701 AuxNs2092.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : AuxStruct297}
  {e : aux_sym_4014 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}

structure aux_sym_2711 (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (Λ : AddSubgroup (Fin g → ℂ))
    (K : AddSubgroup (V (Fin g))) (G : AddSubgroup ((Fin g → ℂ) × V (Fin g))) : Prop where
  sg : aux_sym_4990 Ω
  aux_sym_5846 : AuxNs420 Λ
  le : K ≤ aux_sym_5109 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ aux_sym_5109 g, m • l ∈ K
  left : ∀ z, ∃ a, (z, a) ∈ G
  right : ∀ a, ∃ z, (z, a) ∈ G
  fst : ∀ z, (z, 0) ∈ G ↔ z ∈ Λ
  snd : ∀ a, (0, a) ∈ G ↔ a ∈ K
  aux_sym_5811 : ∀ x, ∃ q : (Fin g → ℂ) → aux_sym_6119 (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (aux_sym_317 4 Ω a b)) = c • q z

def aux_sym_4292 (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ A) (σ : RingAut ℂ) (φ : A → A) : Prop :=
  ∀ x, ∃ q : (Fin g → ℂ) → aux_sym_6119 (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a a', φ (j a) = j a' → aux_sym_5201 Ω a' = z → ∃ c : ℂ, (fun b => σ (aux_sym_317 4 Ω a b)) = c • q z

structure aux_sym_10526 (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ A)
    (φ : AuxNs1944.aux_sym_34 (e '' M) →* Module.End ℤ A) : Prop where
  sg : aux_sym_4990 Ω
  ker : j.ker ≤ aux_sym_5109 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ aux_sym_5109 g, j (m • l) = 0
  mem : ∀ σ a, φ σ (j a) ∈ j.range
  tor : ∀ (n : ℕ) y, n ≠ 0 → n • y = 0 → ∃ S : Finset aux_sym_4014, ∀ σ : AuxNs1944.aux_sym_34 (e '' M),
    (∀ z ∈ S, σ.1 (e z) = e z) → φ σ y = y
  aux_sym_5811 : ∀ σ, aux_sym_4292 Ω j σ.1 (φ σ)

structure aux_sym_9593 {n : Type} [Fintype n] [DecidableEq n] (E : ℚ → aux_sym_4014) (θ : aux_sym_9092 n → aux_sym_4014)
    (Φ : AuxNs181 M →* AddMonoid.End (aux_sym_9092 n ⧸ AuxStruct291 n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, aux_decl_536 E θ g.1 N U ∧ ∀ a : aux_sym_9092 n, N • a ∈ AuxStruct291 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset aux_sym_4014, ∀ g : AuxNs181 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

end aux_sym_9917.J
