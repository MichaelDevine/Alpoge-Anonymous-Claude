import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticLtPart2

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def coreArithmeticDef_1752 (D : Derivation K F F) (b : Fin 4 → F) (linear_recurrence_eq_lem_476 : K) (i j : Fin 4) : F :=
  mvpoly_poly_coeff_ne_zero_lem D b j i / (b i * b j * algebraMap K F linear_recurrence_eq_lem_476)

def IsCoreArithmeticEqZeroPred42 (D : Derivation K F F) (b : Fin 4 → F) (linear_recurrence_eq_lem_476 c : K) (w : Valuation F Γ) : Prop :=
  ∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → w (b i) = max (w (b 0)) (w (b 1)) →
    w (b j) = max (w (b 2)) (w (b 3)) → w (coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i j - algebraMap K F c) < 1

def IsCoreArithmeticLePred158 {D : Derivation K F F} {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) : Prop :=
  ∀ e e', C.Edge e e' → ∀ g ∈ T ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
    (C.S e.1).w e.2 (g - algebraMap K F c) < 1 → (C.S e'.1).w e'.2 (g - algebraMap K F c) < 1
end

def CoreArithmeticNs3856.NormStruct28 : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (ζ : K) (B : Set F)
  (C : Complex 2 K F D B fun δ => ArtinGaloisNs1284.sum_eq_lem_2612 D δ a (algebraMap K F ζ)) (X L : Γ) (i : Fin 3),
  ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 → IsDerivNormExistsPred D → MatrixLinearNs232 K F → ArtinGaloisNs1284.CoreArithmeticOneNs D a → ArtinGaloisNs1284.IsArtinGaloisNePred2 K a →
  ArtinGaloisNs1284.ArtinGaloisStruct12 D a ⊆ B → Core C → (∀ x, FinPlaceDetStruct K (C.S x).polynomial_rings_lt_lem_158) → ArtinGaloisNs1284.MatrixLinearNs100 → ArtinGaloisNs1284.Choice → ArtinGaloisNs1284.IsWittSubspaceEqPred →
  (∀ x, ArtinGaloisNs1284.Flat (C.S x) (ArtinGaloisNs1284.lin_indep_exists_lem (algebraMap K F ζ) i a) X ∧
    ArtinGaloisNs1284.IsArtinGaloisExistsPred454 (C.S x) (ArtinGaloisNs1284.lin_indep_exists_lem (algebraMap K F ζ) i a) L) → (∀ x, (C.S x).polynomial_rings_lt_lem_158 2 * L ^ 2 ≤ X) →
  CoreArithmeticNs2236 K fun j => ArtinGaloisNs1284.lin_indep_exists_lem (algebraMap K F ζ) i a j / ArtinGaloisNs1284.lin_indep_exists_lem (algebraMap K F ζ) i a 3

def CoreArithmeticNs3856.CombinatoricsGraphNs26 : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (B : Set F)
  (T : (F → F) → Set F) (C : Complex 2 K F D B T) (Θ : Type) (A : C.V → Θ → Prop)
  (P : (Σ x, (C.S x).Dir) → Θ → Prop) (R : Θ → Θ → Prop), Equivalence R →
  (∀ x θ θ', A x θ → R θ θ' → A x θ') → (∀ x, ∃ θ, A x θ ∧ ∀ d, P ⟨x, d⟩ θ) →
  (∀ e e' θ θ', C.Edge e e' → P e θ → P e' θ' → R θ θ') → ∃ θ, ∀ x, A x θ

def CoreArithmeticNs3856.NormStruct18 : Prop := ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F] (D : Derivation K F F)
  (B : Set F) (T : (F → F) → Set F) (C : Complex 2 K F D B T) (b : Fin 4 → F) (linear_recurrence_eq_lem_476 c c' : K)
  (e e' : Σ x, (C.S x).Dir), (∀ i, b i ≠ 0) → IsCoreArithmeticLePred158 C → (∀ x, FinPlaceDetStruct K (C.S x).polynomial_rings_lt_lem_158) →
  (∀ δ i j, coreArithmeticDef_1752 D b linear_recurrence_eq_lem_476 i j ∈ T δ) → (∀ δ i j, b i / b j ∈ T δ) → ‖c‖ ≤ 1 → ‖c'‖ ≤ 1 → C.Edge e e' →
  IsCoreArithmeticEqZeroPred42 D b linear_recurrence_eq_lem_476 c ((C.S e.1).w e.2) → IsCoreArithmeticEqZeroPred42 D b linear_recurrence_eq_lem_476 c' ((C.S e'.1).w e'.2) → ‖c - c'‖ < 1

def CoreArithmeticNs3856.NormStruct14 : Prop := ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F] (D : Derivation K F F)
  (B : Set F) (T : (F → F) → Set F) (C : Complex 2 K F D B T) (a : Fin 4 → F) (linear_recurrence_eq_lem_476 : K) (mvpolyPolyDef_720 val_fld_3814 : Fin 4 → K)
  (e e' : Σ x, (C.S x).Dir), (∀ i, a i ≠ 0) → IsCoreArithmeticLePred158 C → (∀ x, FinPlaceDetStruct K (C.S x).polynomial_rings_lt_lem_158) →
  (∀ δ i j, la D a i j / algebraMap K F linear_recurrence_eq_lem_476 ∈ T δ) → (∀ δ i j, a i / a j ∈ T δ) →
  (∀ i, ‖mvpolyPolyDef_720 i‖ ≤ 1) → (∀ i, ‖val_fld_3814 i‖ ≤ 1) → mvpolyPolyDef_720 3 = 0 → val_fld_3814 3 = 0 → mvpolyPolyDef_720 0 = mvpolyPolyDef_720 1 + mvpolyPolyDef_720 2 → val_fld_3814 0 = val_fld_3814 1 + val_fld_3814 2 →
  (∀ q : Fin 4 × Fin 4, q.1 ≠ q.2 → max ((C.S e'.1).w e'.2 (a q.1)) ((C.S e'.1).w e'.2 (a q.2)) =
    norm_le_lem ((C.S e'.1).w e'.2) a) → C.Edge e e' →
  IsCoreArithmeticLtPred D a linear_recurrence_eq_lem_476 mvpolyPolyDef_720 ((C.S e.1).w e.2) → IsCoreArithmeticLtPred D a linear_recurrence_eq_lem_476 val_fld_3814 ((C.S e'.1).w e'.2) → ∀ i, ‖mvpolyPolyDef_720 i - val_fld_3814 i‖ < 1

end Arithmetic2.ArtinGaloisNs780
