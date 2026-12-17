module
public import Proofs.MvPolynomial.MvpolyMatrixIdeal23

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs3151.AuxNs963

open MvPolynomial _root_.Height

def AuxNs1834 : Prop :=
  ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F)
    (b : Fin (r + 1)), matrixDetDef_6 z y ≠ 0 → z b ≠ 0 →
    ∃ (G : Matrix (Fin n) (Fin n) F) (c : Fin n → F), (∀ j l, v (∑ k, G j k * y k l + c j * z l) ≤ 1) ∧
      v (z b) ≤ v G.det * ⨆ I, v (matrixDetDef_6 z y I)

def AuxNs2259 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (s : AuxNs134 ρ)
    (n N₀ a D : ℕ) (τ : Fin D → Fin n → ℤ), N₀ ≤ (s.m + 1) * a → ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (v : AbsoluteValue F ℝ)
    (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (b b₀ : Fin (r + 1))
    (aux_sym_10991 : Fin D → (Fin a → Fin s.N) × (Fin N₀ → Fin (r + 1) × Fin (r + 1))),
    (∀ j, AuxNs332 ρ z (y j)) → z b ≠ 0 → (∀ l, v (z l) ≤ v (z b)) → (∀ j l, v (y j l) ≤ 1) →
      v (mvpolyMatrixEvalDef τ fun k => mvpolyProdDef_5 (mvpolyAevalSumDef_2 s z y b₀) (aux_sym_4174 z y) (aux_sym_10991 k).1 (aux_sym_10991 k).2).det *
          v (z b) ^ (((s.m + 1) * a - N₀) * D) ≤
        Λ * auxDef_6457 s v ^ (a * D) * v (z b₀) ^ ((s.M + s.m + 1) * a * D) ∧
      (IsNonarchimedean v →
        v (mvpolyMatrixEvalDef τ fun k => mvpolyProdDef_5 (mvpolyAevalSumDef_2 s z y b₀) (aux_sym_4174 z y) (aux_sym_10991 k).1 (aux_sym_10991 k).2).det *
            v (z b) ^ (((s.m + 1) * a - N₀) * D) ≤
          auxDef_6457 s v ^ (a * D) * v (z b₀) ^ ((s.M + s.m + 1) * a * D))

def AuxNs1887 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (c : AbsoluteValue F ℝ → ℝ), (∀ v, 1 ≤ c v) →
    (Function.mulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := F) => c v).Finite →
    ∃ C : ℝ, ∀ (α β γ δ : ℕ) (κ π : Type) [Fintype κ] [Fintype π] (u w : F) (Z : κ → F) (P : π → F), u ≠ 0 →
      w ≠ 0 → (∀ v, (v ∈ AdmissibleAbsValues.archAbsVal (K := F) ∨ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := F)) →
        v u ^ α * (⨆ i, v (Z i)) ^ β ≤ c v * v w ^ γ * (⨆ i, v (P i)) ^ δ) →
      β * logHeight Z ≤ δ * logHeight P + C

def numberFieldMvpolyDef_17 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F)
    (s : AuxNs134 ρ), (∀ v, 1 ≤ auxDef_6457 s v) ∧
      (Function.mulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := F) => auxDef_6457 s v).Finite

end aux_sym_5167.AuxNs3151.AuxNs963
