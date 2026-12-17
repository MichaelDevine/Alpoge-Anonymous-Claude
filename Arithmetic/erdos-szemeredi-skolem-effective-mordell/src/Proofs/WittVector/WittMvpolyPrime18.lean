module
public import Proofs.WittVector.WittNumberFieldMvpoly20
public import Proofs.MvPolynomial.MvpolyPolyCoprime

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

abbrev aux_decl_560 : Fin 2 → ℕ := fun _ => 2

def auxDef_10857 (a b : ℕ) : Fin 2 → ℝ := ![(a : ℝ), (b : ℝ)]

def wittMvpolyPrimeDef_39 (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) : WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) aux_decl_560) :=
  aeval (aux_sym_3790 p aux_decl_560 (aux_sym_1256.aux_sym_7932 p)) Φ

def mvpolyPrimeLogDef_13 : Prop :=
  ∀ (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), AuxStruct29 a b δ Φ →
  ∃ D : ℤ, D ≠ 0 ∧ aux_sym_17 D ≤ 8 * δ * (Real.log (max 1 (aux_sym_9593 Φ)) + δ) ∧
  ∀ ν : ℕ, 1 ≤ ν → ∀ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ D → (δ + ν + 2) ^ 5 < p →
  ∀ x : Fin 2 → ℤ, ¬ (p : ℤ) ∣ x 0 * x 1 * eval x Φ →
  ∃ (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) aux_decl_560) (e : ℝ),
    e ≤ Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1 ∧
    Q ∈ submoduleDef_45 p aux_decl_560 (aux_sym_1256.aux_sym_7932 p) (auxDef_10857 a b) e ∧
    ev (aux_sym_1256.aux_sym_7932 p) aux_decl_560 (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) x) Q ≠ 0 ∧
    ∀ i : Fin 2, ∃ (K : ℕ) (A : ℕ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) aux_decl_560), K ≤ (δ + ν + 2) ^ 3 ∧
      (∀ j, A j ∈ submoduleDef_45 p aux_decl_560 (aux_sym_1256.aux_sym_7932 p) (auxDef_10857 a b) (e + auxDef_10857 a b i * K - δ * ν)) ∧
      aux_sym_2528 p aux_decl_560 (aux_sym_1256.aux_sym_7932 p) (X i) ^ K * Q = ∑ j ∈ Finset.range (ν + 1),
        (wittMvpolyPrimeDef_39 p Φ).coeff 0 ^ (p * (ν - j)) * (wittMvpolyPrimeDef_39 p Φ).coeff 1 ^ j * A j

end aux_sym_5167.AuxNs191
