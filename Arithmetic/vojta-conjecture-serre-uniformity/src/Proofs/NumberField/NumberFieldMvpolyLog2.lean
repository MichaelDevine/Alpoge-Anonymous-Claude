import Proofs.WittVector.WittNumberFieldMvpoly15
import Proofs.WittVector.WittMvpolySubmodule26

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 auxDef_12142 aux_sym_6521 aux_sym_1981 aux_sym_6686 aux_sym_10288 aux_sym_1369 auxDef_12700 auxDef_709 aux_decl_585 auxDef_6641 aux_sym_671 aux_sym_6111)

section
variable {ι κ : Type} {s : ℕ}

def mvpolyDef_244 (u : ℕ → ι) : ℕ → Unit → MvPolynomial ι ℤ := fun j _ => X (u j)

def auxDef_10361 (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) : auxDef_1121 ι Unit s → ℝ := aux_decl_585 n k τ (mvpolyDef_244 u)

def auxDef_11943 (s : ℕ) (j : ℕ) : auxDef_1121 ι Unit s := aux_sym_671 s j ()

def aux_decl_569 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) : MvPolynomial (auxDef_1121 ι Unit s) R :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (aux_sym_6521 : auxDef_1121 ι Unit s) (E - Finsupp.weight w a))
    (U.coeff a)

def auxDef_2074 {R : Type} [CommRing R] (n k : ℕ) (τ : ι → ℝ) (E : κ → ℕ) (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) :
    auxDef_12142 κ Unit s → MvPolynomial (auxDef_1121 ι Unit s) R
  | Sum.inl i => aux_decl_569 (aux_sym_10288 n k τ) (E i) (ρ i)
  | Sum.inr ((j, f), a) => (![X (Sum.inl (u j)) - X (aux_sym_1981 j f 0) * X (aux_sym_1981 j f 1),
      X (aux_sym_1981 j f 2) * X aux_sym_6521 + X (aux_sym_1981 j f 3) * X (aux_sym_1981 j f 0) - 1] : Fin 2 → MvPolynomial (auxDef_1121 ι Unit s) R) a
end

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

def aux_sym_10904 (q : ℕ) (x : 𝓞 F) : ℕ := Nat.log q ⌊house (x : F)⌋₊

def aux_decl_868 (s : ℕ) (z : ι → 𝓞 F) (u : ℕ → ι) (M : 𝓞 F) : 𝓞 F := M * ∏ j : Fin s, z (u j)

def auxDef_10073 (n k q : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) : auxDef_1121 ι Unit s → 𝓞 F
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, _), a)) => (![z (u j), (q : 𝓞 F) ^ aux_sym_10904 q (z (u j)),
      (q : 𝓞 F) ^ (aux_sym_6111 n k q J + aux_sym_10904 q (z (u j)) + 1) - c j * z (u j), c j] : Fin 4 → 𝓞 F) a

def auxDef_12334 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) : auxDef_1121 ι Unit s → ℕ
  | Sum.inl l => aux_sym_6111 n k q J * aux_sym_10288 n k τ l
  | Sum.inr (Sum.inl _) => aux_sym_6111 n k q J
  | Sum.inr (Sum.inr ((j, _), a)) => (![aux_sym_10904 q (z (u j)), aux_sym_6111 n k q J * aux_sym_10288 n k τ (u j), aux_sym_10904 q (z (u j)) + 1,
      aux_sym_6111 n k q J + 1] : Fin 4 → ℕ) a

def auxDef_7055 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (i : κ) : ℕ :=
  (ρ i).support.sup fun a => Finsupp.weight (aux_sym_10288 n k τ) a
end Field

end aux_sym_5167.aux_sym_10058.AuxNs5223
