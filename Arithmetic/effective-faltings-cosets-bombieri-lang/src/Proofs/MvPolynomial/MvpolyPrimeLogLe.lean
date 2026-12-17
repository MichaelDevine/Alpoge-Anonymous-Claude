import Proofs.MvPolynomial.MvpolyZmodPrime
import Proofs.MvPolynomial.MvpolySubmodulePrime11

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_4249 MvPolynomial aux_sym_10514

section aux_sym_5600
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s k : ℕ}
open Classical in
def mvpolyDef_204 (n : ℕ) (y : ι → ℤ) (w : ℕ → φ → ℤ) (ρ : κ → MvPolynomial ι ℤ) (pl : ℕ → φ → ι) :
    aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => w j f
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => aux_sym_5721 (s := s) (k := k) n 0 ρ (fun j f => X (pl j f)) (.inr (.inr (i, g))) l

open Classical in
def aux_sym_4007 (n : ℕ) (e : ι → ℕ) (pl : ℕ → φ → ι) : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => e (pl j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end aux_sym_5600

def auxDef_1757 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (x : AuxStruct7 ι φ s k), 1 ≤ k →
  ∀ l, (listDef_82 ι κ φ n s k x).τ l ≤ 1

def mvpolyLogCardDef_4 : Prop := mvpolyLogCardDef_5 → logDef_131 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : AuxStruct7 ι φ s k),
    (((Q + 1) * aux_sym_5464 k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ aux_sym_17 (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * aux_sym_5464 k : ℕ) : ℝ) * (aux_sym_17 (y l) - e l * Real.log q) ≤ J) →
    (∀ i, AuxNs296 k ((Q + 1) * aux_sym_5464 k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) → auxDef_4726 x g τ γ →
    LogStruct3 (listDef_82 ι κ φ n s k x) Q J q (mvpolyDef_204 (s := s) (k := k) n y w ρ pl) (aux_sym_4007 (s := s) (k := k) n e pl)

def mvpolyPrimeAevalDef_17 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (pl : ℕ → φ → ι)
  (w : ℕ → φ → ℤ) (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (q p : ℕ) (z : ι → ℤ), p.Prime → ¬ (p : ℤ) ∣ q →
  (∀ i, aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) → (∀ j < s, ∀ f, y (pl j f) = w j f) →
  auxDef_1642 q ((p : ℤ) ^ n) y e z →
  (∀ v, auxDef_1642 q ((p : ℤ) ^ n) (mvpolyDef_204 (s := s) (k := k) n y w ρ pl v) (aux_sym_4007 (s := s) (k := k) n e pl v)
      (aux_sym_5721 (s := s) (k := k) n z ρ (fun j f => X (pl j f)) v)) ∧
    ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)

end aux_sym_5167.E.AuxNs5223
