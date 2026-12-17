module
public import Proofs.NumberField.NumberFieldMvpolyMatrix97
public import Proofs.NumberField.NumberFieldMvpolyEval

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs3151.AuxNs963

open MvPolynomial

def mvpolyMatrixSumDef_4 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ),
    (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (n : ℕ) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F)
    (G : Matrix (Fin n) (Fin n) F) (c : Fin n → F), (∀ j, AuxNs332 ρ z (y j)) →
    ∀ j, AuxNs332 ρ z (∑ k, G j k • y k + c j • z)

def mvpolyDetEvalDef : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F)
    (g : MvPolynomial (Fin (r + 1)) F) (s : AuxNs134 ρ), s.mvpolyAevalDef_60 g → ∀ n : ℕ, 0 < n →
    ∃ (N₀ D : ℕ) (τ : Fin D → Fin n → ℤ), 0 < D ∧ mvpolyEvalDef_35 F τ (N₀ + (2 * N₀ + 1) * s.m) ∧
      ∀ (b : Fin (r + 1)) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F), (∀ j, AuxNs332 ρ z (y j)) →
        eval z g ≠ 0 → z b ≠ 0 → matrixDetDef_6 z y ≠ 0 →
        ∃ aux_sym_10991 : Fin D → (Fin (2 * N₀ + 1) → Fin s.N) × (Fin N₀ → Fin (r + 1) × Fin (r + 1)),
          (mvpolyMatrixEvalDef τ fun k => mvpolyProdDef_5 (mvpolyAevalSumDef_2 s z y b) (aux_sym_4174 z y) (aux_sym_10991 k).1 (aux_sym_10991 k).2).det ≠ 0

def auxDef_1069 : Prop :=
  mvpolyDef_222 → auxDef_4572 → mvpolyDef_74 → mvpolySubmoduleDef_7 → mvpolySubmoduleIdealDef_3 → auxDef_10308 → mvpolyDetSubmoduleDef →
    mvpolyDetEvalDef

def mvpolyDetISupDef : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ),
    (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (s : AuxNs134 ρ) (n N₀ D : ℕ) (τ : Fin D → Fin n → ℤ),
    mvpolyEvalDef_35 F τ (N₀ + (2 * N₀ + 1) * s.m) → ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (v : AbsoluteValue F ℝ) (z : Fin (r + 1) → F)
    (y : Fin n → Fin (r + 1) → F) (b b₀ : Fin (r + 1))
    (aux_sym_10991 : Fin D → (Fin (2 * N₀ + 1) → Fin s.N) × (Fin N₀ → Fin (r + 1) × Fin (r + 1))),
    (∀ j, AuxNs332 ρ z (y j)) → z b ≠ 0 → (∀ l, v (z l) ≤ v (z b)) → matrixDetDef_6 z y ≠ 0 →
      v (mvpolyMatrixEvalDef τ fun k => mvpolyProdDef_5 (mvpolyAevalSumDef_2 s z y b₀) (aux_sym_4174 z y) (aux_sym_10991 k).1 (aux_sym_10991 k).2).det ^ n *
          v (z b) ^ (n * ((N₀ + (2 * N₀ + 1) * s.m + 1) * D) + (N₀ + (2 * N₀ + 1) * s.m) * D) ≤
        (Λ * auxDef_6457 s v ^ ((2 * N₀ + 1) * D)) ^ n * v (z b₀) ^ (n * ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) *
          (⨆ I, v (matrixDetDef_6 z y I)) ^ ((N₀ + (2 * N₀ + 1) * s.m) * D) ∧
      (IsNonarchimedean v →
        v (mvpolyMatrixEvalDef τ fun k => mvpolyProdDef_5 (mvpolyAevalSumDef_2 s z y b₀) (aux_sym_4174 z y) (aux_sym_10991 k).1 (aux_sym_10991 k).2).det ^ n *
            v (z b) ^ (n * ((N₀ + (2 * N₀ + 1) * s.m + 1) * D) + (N₀ + (2 * N₀ + 1) * s.m) * D) ≤
          (auxDef_6457 s v ^ ((2 * N₀ + 1) * D)) ^ n * v (z b₀) ^ (n * ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) *
            (⨆ I, v (matrixDetDef_6 z y I)) ^ ((N₀ + (2 * N₀ + 1) * s.m) * D))

def auxDef_10307 : Prop :=
  AuxNs1834 → mvpolyMatrixSumDef_4 → mvpolyMatrixSumDef_8 → mvpolyDef_74 → mvpolySubmoduleDef_7 → mvpolyMatrixDetDef_5 → matrixDetFinrankDef_5 →
    AuxNs2259 → mvpolyDetISupDef

def auxDef_11077 : Prop :=
  mvpolyDetEvalDef → mvpolyDetISupDef → AuxNs1887 → numberFieldMvpolyDef_17 → numberFieldDef_87

end aux_sym_5167.AuxNs3151.AuxNs963
