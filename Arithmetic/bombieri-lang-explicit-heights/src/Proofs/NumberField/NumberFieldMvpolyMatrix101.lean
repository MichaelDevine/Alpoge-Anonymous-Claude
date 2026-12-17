import Proofs.NumberField.NumberFieldMvpolyPoly8
import Proofs.NumberField.NumberFieldMvpolyMatrix105

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs952

open MvPolynomial Module Height AuxNs3151.AuxNs963

open Classical in
def aux_sym_6468 {F τ : Type} [Field F] {Λ : Set τ} (s : AuxNs134 F Λ) (z : τ → F) {q : ℕ} (y : Fin q → τ → F)
    (b : τ) (a : Fin s.N) : MvPolynomial (Fin q) F :=
  aeval (Sum.elim (fun l => C (z l)) fun l => (if l ∈ Λ then C (z l)⁻¹ else 1) * ∑ j, C (y j l) * X j) (s.σ (a, b))

def auxDef_4812 : Prop :=
  ∀ (F τ : Type) [Field F] (Λ : Set τ) (s : AuxNs134 F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b : τ)
    (a : Fin s.N), (aux_sym_6468 s z y b a).IsHomogeneous s.m

def mvpolyMatrixSumDef_13 : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : AuxNs134 F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (G : Matrix (Fin q) (Fin q) F) (c : Fin q → F)
    (b : τ), s.MvpolyAlgHomStruct2 ρ z → (∀ j, AuxNs410 ρ z (y j)) →
    (∀ a, aux_sym_6468 s z (fun j => ∑ k, G j k • y k + c j • z) b a = subst G.transpose (aux_sym_6468 s z y b a)) ∧
      ∀ p, aux_sym_4174 z (fun j => ∑ k, G j k • y k + c j • z) p = subst G.transpose (aux_sym_4174 z y p)

def AuxNs1910 : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : AuxNs134 F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F), s.MvpolyAlgHomStruct2 ρ z → (∀ j, AuxNs410 ρ z (y j)) →
    ∀ b b' a, C (z b') ^ (s.W + s.k) * aux_sym_6468 s z y b a = C (z b) ^ (s.W + s.k) * aux_sym_6468 s z y b' a

def AuxNs6094 : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : AuxNs134 F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b : τ), s.MvpolyAlgHomStruct2 ρ z →
    (∀ j, AuxNs410 ρ z (y j)) → LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) → z b ≠ 0 →
    ∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (aux_sym_6468 s z y b a) = 0) → t = 0

open Classical in
def AuxNs3456 : Prop :=
  ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (n : ℕ) (τ : Type) [Fintype τ] (Λ : Set τ) (s : AuxNs134 F Λ)
    (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b b' : τ) (a : Fin s.N), Fintype.card τ ≤ n → s.m ≤ n → s.W ≤ n →
    (∀ l, v (z l) ≤ v (z b)) → (∀ l ∈ Λ, z l ≠ 0) → (∀ j l, v (y j l) ≤ v (if l ∈ Λ then z l else z b)) →
    coeffSumDef_11 v (aux_sym_6468 s z y b' a) ≤
        (2 * n + 1) ^ (2 * n) * q ^ s.m * (⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)) * v (z b) ^ s.W ∧
      (IsNonarchimedean v → mvpolyCoeffISupDef v (aux_sym_6468 s z y b' a) ≤
        (⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)) * v (z b) ^ s.W)

open Classical in
def AuxNs5056 : Prop :=
  ∀ (F τ : Type) [Field F] [NumberField F] [Fintype τ] (Λ : Set τ) (z : τ → F) (y : Fin 0 → τ → F),
    logHeight z ≤ auxDef_12036 Λ z y

end aux_sym_5167.AuxNs409.AuxNs952
