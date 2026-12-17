import Proofs.NumberField.NumberFieldMvpolyLog2

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 auxDef_12142 aux_sym_6521 aux_sym_1981 aux_sym_6686 aux_sym_10288 aux_sym_1369 auxDef_12700 auxDef_709 aux_decl_585 auxDef_6641 aux_sym_671 aux_sym_6111)

def mvpolyPrimeCardDef_4 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (AuxNs265 p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (aux_sym_10288 n k τ) a ≤ E i) ∧
      E i ≤ (n + 1) * k ^ 3) →
  ∀ (m : AuxNs265 p) (z' : auxDef_1121 ι Unit s → AuxNs265 p), m * z' aux_sym_6521 = 1 →
    mvpolyPrimeDef_17 p n s (aux_sym_1369 k) z' (auxDef_2074 n k τ E ρ u) (auxDef_11943 s) g (auxDef_10361 n k τ u) (auxDef_6641 k γ) →
    mvpolyPrimeDef_17 p n s k (fun l => m ^ aux_sym_10288 n k τ l * z' (Sum.inl l)) ρ u g τ γ

def primeCoprimeDef_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (q : ℕ), q.Coprime p → IsUnit ((q : ℕ) : AuxNs265 p)

end aux_sym_5167.aux_sym_10058.AuxNs5223
