import Proofs.Matrix.MatrixDetTraceDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671
open Matrix

variable {n : ℕ} (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def submoduleDef_102 (U : Submodule ℚ (Fin n → ℚ)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))

def AuxNs285 (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Prop :=
  J ∈ aux_sym_94 L J₀ ∧ (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧ ∀ x ∈ U, (ad L ℝ J *ᵥ fun i => (x i : ℝ)) ∈ submoduleDef_102 U

def aux_decl_55 (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ γ ∈ Γ, ∃ y' ∈ aux_sym_94 L J₀, y' - J ∈ submoduleDef_102 U ∧ y = aux_sym_47 γ y'}

def auxDef_9182 (S : Set (Fin n → ℝ)) : Prop := ∃ U J, AuxNs285 L J₀ U J ∧ S = aux_decl_55 L J₀ Γ U J

def auxDef_11125 (W : Set (Fin n → ℝ)) : ℤ :=
  (sInf {m | ∃ S, auxDef_9182 L J₀ Γ S ∧ W ⊆ S ∧ dim L J₀ Γ S = m} : ℕ) - (dim L J₀ Γ W : ℤ)

def auxDef_8700 (V W : Set (Fin n → ℝ)) : Prop :=
  auxDef_14139 L J₀ Γ W ∧ W ⊆ V ∧
    ∀ W', auxDef_14139 L J₀ Γ W' → W ⊂ W' → W' ⊆ V → auxDef_11125 L J₀ Γ W < auxDef_11125 L J₀ Γ W'

def finrankLinearMapDef : Prop :=
  (∀ U J, AuxNs285 L J₀ U J → auxDef_14139 L J₀ Γ (aux_decl_55 L J₀ Γ U J) ∧ dim L J₀ Γ (aux_decl_55 L J₀ Γ U J) =
    Module.finrank ℝ ↥(submoduleDef_102 U ⊓ LinearMap.range (ad L ℝ J).mulVecLin) / 2) ∧
  ∀ W, auxDef_14139 L J₀ Γ W → ∃ S, IsLeast {S | auxDef_9182 L J₀ Γ S ∧ W ⊆ S} S

def mvpolyComplexDistDef_13 {κ : Type} (a : ℕ) (f : ℂ → κ → ℂ) : Prop :=
  ∀ j : Fin (a + 1) → κ, ∃ P : MvPolynomial (Fin (a + 1)) ℂ, P ≠ 0 ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, MvPolynomial.eval (fun i => f t (j i)) P = 0

def complexDerivDistDef_20 : Prop :=
  ∀ (y : ℂ → Fin n → ℝ) (B : ℂ → aux_sym_2504 L J₀), DifferentiableOn ℂ B (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0 : ℂ) 1, AuxNs564 L J₀ (y t) (B t)) → (∃ t ∈ Metric.ball (0 : ℂ) 1, y t ≠ y 0) →
    ∃ S, auxDef_9182 L J₀ Γ S ∧ y '' Metric.ball 0 1 ⊆ S ∧ ∀ V a, auxDef_14139 L J₀ Γ V → y '' Metric.ball 0 1 ⊆ V →
      mvpolyComplexDistDef_13 a (fun t (p : Fin n × Fin (aux_sym_3558 L J₀)) => B t p.1 p.2) → dim L J₀ Γ S < a + dim L J₀ Γ V

def submoduleDef_145 : Prop :=
  ∀ V, auxDef_14139 L J₀ Γ V → ∃ 𝒰 : Set (Submodule ℚ (Fin n → ℚ)), 𝒰.Finite ∧ ∀ W, auxDef_8700 L J₀ Γ V W →
    ∃ U ∈ 𝒰, ∃ J, AuxNs285 L J₀ U J ∧ IsLeast {S | auxDef_9182 L J₀ Γ S ∧ W ⊆ S} (aux_decl_55 L J₀ Γ U J)

def aux_decl_398 : Prop :=
  ∀ (n : ℕ) (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ aux_sym_8060 L → AuxNs326 L J₀ Γ →
    auxDef_3 L J₀ Γ ∧ finrankLinearMapDef L J₀ Γ ∧ complexDerivDistDef_20 L J₀ Γ ∧ submoduleDef_145 L J₀ Γ

end aux_sym_6671
