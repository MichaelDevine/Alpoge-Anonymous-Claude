import Mathlib

noncomputable section
namespace aux_sym_6671
open Matrix Complex

structure MatrixSumStruct (n : ℕ) where
  c : Fin n → Matrix (Fin n) (Fin n) ℤ
  alt : ∀ i j k, c i k j = - c j k i
  jac : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k

variable {n : ℕ} (L : MatrixSumStruct n)

def ad (R : Type) [CommRing R] (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  ∑ i, x i • (L.c i).map (Int.cast : ℤ → R)

def aux_sym_9261 (R : Type) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (((L.c i * L.c j).trace : ℤ) : R)

def aux_sym_8060 : Set (Fin n → ℝ) :=
  {J | ad L ℝ J ^ 3 = - ad L ℝ J ∧ (-(aux_sym_9261 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))).PosDef}

variable (J₀ : Fin n → ℝ)

def aux_sym_94 : Set (Fin n → ℝ) := connectedComponentIn (aux_sym_8060 L) J₀

def aux_sym_3558 : ℕ := (ad L ℝ J₀).rank / 2

abbrev aux_sym_2504 := Fin n → Fin (aux_sym_3558 L J₀) → ℂ

def AuxNs564 (J : Fin n → ℝ) (B : aux_sym_2504 L J₀) : Prop :=
  J ∈ aux_sym_94 L J₀ ∧ (ad L ℝ J).map ofReal * Matrix.of B = I • Matrix.of B ∧ (Matrix.of B).rank = aux_sym_3558 L J₀

def aux_sym_47 (γ : GL (Fin n) ℤ) (J : Fin n → ℝ) : Fin n → ℝ := (γ.1.map (Int.cast : ℤ → ℝ)) *ᵥ J

def auxDef_4889 (γ : GL (Fin n) ℤ) : Prop :=
  (∀ x, γ.1 * ad L ℤ x = ad L ℤ (γ.1 *ᵥ x) * γ.1) ∧ aux_sym_47 γ '' aux_sym_94 L J₀ = aux_sym_94 L J₀

def AuxNs326 (Γ : Subgroup (GL (Fin n) ℤ)) : Prop :=
  (∀ γ ∈ Γ, auxDef_4889 L J₀ γ) ∧ ∃ T : Set (GL (Fin n) ℤ), T.Finite ∧
    ∀ γ, auxDef_4889 L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

variable (Γ : Subgroup (GL (Fin n) ℤ))

structure AuxNs2025 (k : ℕ) (f : aux_sym_2504 L J₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ J, AuxNs564 L J₀ J B}
  wt : ∀ J B, AuxNs564 L J₀ J B → ∀ g : Matrix (Fin (aux_sym_3558 L J₀)) (Fin (aux_sym_3558 L J₀)) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ J B, AuxNs564 L J₀ J B →
    f (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) = f B
  bdd : ∃ C : ℝ, ∀ J B, AuxNs564 L J₀ J B →
    ‖f B‖ ^ 2 * ‖((Matrix.of B)ᴴ * aux_sym_9261 L ℂ * Matrix.of B).det‖ ^ k ≤ C

def aux_sym_223 (W : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (aux_sym_2504 L J₀ → ℂ), (∀ f ∈ T, ∃ k, AuxNs2025 L J₀ Γ k f) ∧
    W = {J ∈ aux_sym_94 L J₀ | ∀ f ∈ T, ∀ B, AuxNs564 L J₀ J B → f B = 0}

def auxDef_14139 (W : Set (Fin n → ℝ)) : Prop :=
  aux_sym_223 L J₀ Γ W ∧ W.Nonempty ∧
    ∀ A B, aux_sym_223 L J₀ Γ A → aux_sym_223 L J₀ Γ B → W ⊆ A ∪ B → W ⊆ A ∨ W ⊆ B

def aux_decl_20 (W : Set (Fin n → ℝ)) : Set ℕ :=
  {m | ∃ c : Fin (m + 1) → Set (Fin n → ℝ), StrictMono c ∧ ∀ i, auxDef_14139 L J₀ Γ (c i) ∧ c i ⊆ W}

def dim (W : Set (Fin n → ℝ)) : ℕ := sSup (aux_decl_20 L J₀ Γ W)

def aux_sym_108 (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℝ) :=
  {J ∈ aux_sym_94 L J₀ | J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))}

def AuxNs5216 (S : Set (Fin n → ℝ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧
    (aux_sym_108 L J₀ U).Nonempty ∧ S = {J | ∃ γ ∈ Γ, ∃ J' ∈ aux_sym_108 L J₀ U, J = aux_sym_47 γ J'}

def aux_sym_3781 (W : Set (Fin n → ℝ)) : ℤ :=
  (sInf {m | ∃ S, AuxNs5216 L J₀ Γ S ∧ W ⊆ S ∧ dim L J₀ Γ S = m} : ℕ) - (dim L J₀ Γ W : ℤ)

def auxDef_1201 (V W : Set (Fin n → ℝ)) : Prop :=
  auxDef_14139 L J₀ Γ W ∧ W ⊆ V ∧
    ∀ W', auxDef_14139 L J₀ Γ W' → W ⊂ W' → W' ⊆ V → aux_sym_3781 L J₀ Γ W < aux_sym_3781 L J₀ Γ W'

def auxDef_552 (S V W : Set (Fin n → ℝ)) : Prop :=
  ∃ T, AuxNs5216 L J₀ Γ T ∧ T ⊆ S ∧ Maximal (fun Y => auxDef_14139 L J₀ Γ Y ∧ Y ⊆ V ∩ T) W ∧
    dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ W + dim L J₀ Γ S

def auxDef_13087 : Prop :=
  ∀ S V, AuxNs5216 L J₀ Γ S → auxDef_14139 L J₀ Γ V → V ⊆ S → ∃ 𝒬 : Set (Set (Fin n → ℝ)), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, auxDef_552 L J₀ Γ S V Q) ∧ ∀ W, auxDef_552 L J₀ Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def auxDef_3 : Prop :=
  (∀ J ∈ aux_sym_94 L J₀, auxDef_14139 L J₀ Γ {J' | ∃ γ ∈ Γ, J' = aux_sym_47 γ J}) ∧
  (∀ S, AuxNs5216 L J₀ Γ S → auxDef_14139 L J₀ Γ S) ∧
  IsGreatest (aux_decl_20 L J₀ Γ (aux_sym_94 L J₀)) (aux_sym_3558 L J₀) ∧
  ∀ W, auxDef_14139 L J₀ Γ W → ∃ S, IsLeast {S | AuxNs5216 L J₀ Γ S ∧ W ⊆ S} S

def auxDef_11364 : Prop :=
  ∀ (n : ℕ) (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
    J₀ ∈ aux_sym_8060 L → AuxNs326 L J₀ Γ →
      auxDef_3 L J₀ Γ ∧ (∀ V, auxDef_14139 L J₀ Γ V → {W | auxDef_1201 L J₀ Γ V W}.Finite) ∧ auxDef_13087 L J₀ Γ

end aux_sym_6671
