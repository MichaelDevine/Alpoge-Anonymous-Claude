import Proofs.MvPolynomial.MvpolyMatrixFinrank45

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671
open Matrix

variable {n : ℕ} (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def auxDef_10363 : Prop :=
  ∀ V S, auxDef_14139 L J₀ Γ V → IsLeast {S | AuxNs5216 L J₀ Γ S ∧ V ⊆ S} S → ∃ W, aux_sym_223 L J₀ Γ W ∧ ¬ V ⊆ W ∧
    ∀ T, AuxNs5216 L J₀ Γ T → T ⊆ S → dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ S → V ∩ T ⊆ W

def auxDef_7562 : Prop :=
  ∀ V S, auxDef_14139 L J₀ Γ V → dim L J₀ Γ V = 1 → IsLeast {S | AuxNs5216 L J₀ Γ S ∧ V ⊆ S} S →
    ∃ F : Set (Fin n → ℝ), F.Finite ∧ ∀ T, AuxNs5216 L J₀ Γ T → T ⊆ S → dim L J₀ Γ T + 2 ≤ dim L J₀ Γ S →
      ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, aux_sym_47 γ J ∈ F

def AuxNs1608 (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧ J ∈ submoduleDef_102 U

section
variable {m : ℕ} (L' : MatrixSumStruct m)

def matrixSubmoduleDef_13 (U : Submodule ℚ (Fin m → ℚ)) (φ : Matrix (Fin n) (Fin m) ℚ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, φ *ᵥ (ad L' ℚ x *ᵥ y) = ad L ℚ (φ *ᵥ x) *ᵥ (φ *ᵥ y)

def aux_sym_6318 (P : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {J | ∃ U φ, AuxNs1608 L' U P ∧ matrixSubmoduleDef_13 L L' U φ ∧ J = φ.map (Rat.cast : ℚ → ℝ) *ᵥ P}

def submoduleDef_128 (P : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {J | ∃ G : Submodule ℚ ((Fin m → ℚ) × (Fin n → ℚ)),
    (∀ x ∈ G, ∀ y ∈ G, (ad L' ℚ x.1 *ᵥ y.1, ad L ℚ x.2 *ᵥ y.2) ∈ G) ∧
    (P, J) ∈ Submodule.span ℝ {z | ∃ x ∈ G, z = (fun i => (x.1 i : ℝ), fun i => (x.2 i : ℝ))} ∧
    ∀ b, (0, b) ∈ G → (ad L ℝ J *ᵥ fun i => (b i : ℝ)) = 0}
end

def auxDef_7163 (A V : Set (Fin n → ℝ)) : Prop := ∀ W, aux_sym_223 L J₀ Γ W → A ∩ V ⊆ W → V ⊆ W

def auxDef_8333 : Prop :=
  ∀ (m : ℕ) (L' : MatrixSumStruct m), ∀ P ∈ aux_sym_8060 L', ∀ V, auxDef_14139 L J₀ Γ V →
    (auxDef_7163 L J₀ Γ (aux_sym_6318 L L' P) V → auxDef_9182 L J₀ Γ V) ∧ (auxDef_7163 L J₀ Γ (submoduleDef_128 L L' P) V → auxDef_9182 L J₀ Γ V)

def complexDef_231 (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (aux_sym_2504 L J₀ → ℂ), (∀ f ∈ T, ∃ k ≤ δ, AuxNs2025 L J₀ Γ k f) ∧
    V = {J ∈ aux_sym_94 L J₀ | ∀ f ∈ T, ∀ B, AuxNs564 L J₀ J B → f B = 0}

def auxDef_122 : Prop :=
  (∀ V, aux_sym_223 L J₀ Γ V → ∃ δ, complexDef_231 L J₀ Γ δ V) ∧
    ∀ δ, ∃ C : ℕ, ∀ V, complexDef_231 L J₀ Γ δ V → {W | auxDef_1201 L J₀ Γ V W}.encard ≤ C ∧
      ∀ W, auxDef_1201 L J₀ Γ V W → ∃ Z, complexDef_231 L J₀ Γ C Z ∧ Maximal (fun Y => auxDef_14139 L J₀ Γ Y ∧ Y ⊆ Z) W

structure AuxNs985 where
  r : ℕ
  k : ℕ
  f : Fin r → aux_sym_2504 L J₀ → ℂ
  form : ∀ i, AuxNs2025 L J₀ Γ k (f i)
  ne : ∀ J B, AuxNs564 L J₀ J B → ∃ i, f i B ≠ 0
  sep : ∀ J B J' B', AuxNs564 L J₀ J B → AuxNs564 L J₀ J' B' → (∀ i j, f i B * f j B' = f j B * f i B') →
    ∃ γ ∈ Γ, J' = aux_sym_47 γ J

variable {L J₀ Γ} in
def AuxNs985.AuxNs6552 (c : AuxNs985 L J₀ Γ) (s : Finset ℂ) (d : ℕ) (J : Fin n → ℝ) : Prop :=
  J ∈ aux_sym_94 L J₀ ∧ ∃ E : IntermediateField (Subfield.closure (s : Set ℂ)) ℂ,
    FiniteDimensional (Subfield.closure (s : Set ℂ)) E ∧ Module.finrank (Subfield.closure (s : Set ℂ)) E ≤ d ∧
      ∀ B, AuxNs564 L J₀ J B → ∀ i j, c.f i B / c.f j B ∈ E

def aux_sym_270 (U : Submodule ℚ (Fin n → ℚ)) (N : ℕ) : Prop :=
  U ≤ Submodule.span ℚ {x ∈ U | ∃ a : Fin n → ℤ, (x = fun i => (a i : ℚ)) ∧ ∀ i, |a i| ≤ N}

def auxDef_2724 : Prop :=
  Nonempty (AuxNs985 L J₀ Γ) ∧ ∀ c : AuxNs985 L J₀ Γ, ∃ s, ∀ S, AuxNs5216 L J₀ Γ S → dim L J₀ Γ S = 0 → ∀ J ∈ S, ∃ d, c.AuxNs6552 s d J

def AuxNs92 : Prop :=
  ∀ (c : AuxNs985 L J₀ Γ) s, ∃ e : ℕ, ∀ d J, c.AuxNs6552 s d J → ∃ γ ∈ Γ, ∃ U, IsLeast {U | AuxNs1608 L U (aux_sym_47 γ J)} U ∧
    aux_sym_270 U ((d + 1) ^ e) ∧ IsLeast {S | AuxNs5216 L J₀ Γ S ∧ J ∈ S} (aux_decl_55 L J₀ Γ U (aux_sym_47 γ J))

def AuxNs6114 : Prop :=
  ∀ (c : AuxNs985 L J₀ Γ) s, ∃ e : ℕ, ∀ d J U φ, IsLeast {U | AuxNs1608 L U J} U → matrixSubmoduleDef_13 L L U φ → c.AuxNs6552 s d J →
    c.AuxNs6552 s d (φ.map (Rat.cast : ℚ → ℝ) *ᵥ J) → ∃ N : ℕ, 0 < N ∧ N ≤ (d + 1) ^ e ∧ ∀ a : Fin n → ℤ,
      (fun i => (a i : ℚ)) ∈ U → ∃ b : Fin n → ℤ, ((N : ℚ) • φ *ᵥ fun i => (a i : ℚ)) = fun i => (b i : ℚ)

def auxDef_902 : Prop :=
  ∀ (n : ℕ) (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ aux_sym_8060 L → AuxNs326 L J₀ Γ →
    auxDef_10363 L J₀ Γ ∧ auxDef_7562 L J₀ Γ ∧ auxDef_8333 L J₀ Γ ∧ auxDef_122 L J₀ Γ ∧ auxDef_2724 L J₀ Γ ∧ AuxNs92 L J₀ Γ ∧
      AuxNs6114 L J₀ Γ

end aux_sym_6671
