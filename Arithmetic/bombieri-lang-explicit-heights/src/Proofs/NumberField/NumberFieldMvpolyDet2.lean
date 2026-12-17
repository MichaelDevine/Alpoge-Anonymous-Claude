import Proofs.NumberField.NumberFieldMvpolyMatrix101

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs952

open MvPolynomial Module Height AuxNs3151.AuxNs963

def mvpolyDetISupDef : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (v : AbsoluteValue F ℝ) (n : ℕ) (Λ : Set τ)
    (ρ : ι → MvPolynomial τ F) (s : AuxNs134 F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b₀ : τ) (a N₀ : ℕ)
    (aux_sym_10991 : AuxNs3235 q (N₀ + a * s.m) → (Fin a → Fin s.N) × (Fin N₀ → τ × τ)), 0 < q → Fintype.card τ ≤ n →
    s.m ≤ n → s.W ≤ n → (∀ l ∈ Λ, z l ≠ 0) → s.MvpolyAlgHomStruct2 ρ z → (∀ j, AuxNs410 ρ z (y j)) →
    LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) → z b₀ ≠ 0 →
    let Δ := (matrixCoeffDef_6 fun k => mvpolyProdDef_5 (aux_sym_6468 s z y b₀) (aux_sym_4174 z y) (aux_sym_10991 k).1 (aux_sym_10991 k).2).det
    let R := Fintype.card (AuxNs3235 q (N₀ + a * s.m))
    let N := N₀ + a * s.m
    let S := ⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)
    let M := ⨆ p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ), v (matrixDef_211 Λ z (Fin.cons z y) p.1 p.2)
    let Z := ⨆ l, v (z l)
    v Δ ^ q * Z ^ (q * a * R * s.k + N * R * (q + 1)) ≤
        ((((2 * n + 1) ^ (2 * n) * q ^ s.m) ^ (q * a * R) * (2 * q) ^ (q * N₀ * R) : ℕ) : ℝ) *
          v (z b₀) ^ (q * a * R * (s.W + s.k)) * S ^ (q * a * R) * M ^ (N * R) * Z ^ (2 * q * N₀ * R) ∧
      (IsNonarchimedean v → v Δ ^ q * Z ^ (q * a * R * s.k + N * R * (q + 1)) ≤
        v (z b₀) ^ (q * a * R * (s.W + s.k)) * S ^ (q * a * R) * M ^ (N * R) * Z ^ (2 * q * N₀ * R))

def numberFieldMvpolyFinrankDef_112 : Prop :=
  ∀ (F ι τ : Type) [Field F] [NumberField F] [Fintype τ] (n : ℕ) (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : AuxNs134 F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F), 0 < q → Fintype.card τ ≤ n → s.m ≤ n →
    s.W ≤ n → (∀ l ∈ Λ, z l ≠ 0) → s.MvpolyAlgHomStruct2 ρ z → (∀ j, AuxNs410 ρ z (y j)) →
    LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) →
    ∃ N₀ : ℕ, ∀ a : ℕ, 0 < a →
      ((q + 1 : ℝ) + q * ((a * s.k : ℝ) - 2 * N₀) / (N₀ + a * s.m)) * logHeight z ≤ auxDef_12036 Λ z y +
        q * a / (N₀ + a * s.m) * (aux_decl_970 s.σ + finrank ℚ F * Real.log ((2 * n + 1) ^ (2 * n) * q ^ s.m)) +
        q * N₀ / (N₀ + a * s.m) * (finrank ℚ F * Real.log (2 * q))

def auxDef_10717 : Prop :=
  AuxNs6257 → auxDef_4812 → AuxNs6094 → AuxNs5860 → mvpolySubmoduleIdealDef_3 → mvpolyDetSubmoduleDef_2 → mvpolyDetISupDef →
    AuxNs5265 → numberFieldMvpolyFinrankDef_112

def AuxNs1913 : Prop := AuxNs5056 → numberFieldMvpolyFinrankDef_112 → AuxNs370 → AuxNs6359 → AuxNs409.AuxNs952

end aux_sym_5167.AuxNs409.AuxNs952
