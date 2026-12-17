import Proofs.Matrix.MatrixDetTraceDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729
open aux_sym_6671 MvPolynomial

def aux_sym_8248 : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ aux_sym_8248 k x

variable {n : ℕ} (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def aux_sym_270 (s : ℕ) : Prop := n ≤ s ∧ ∀ i j k, |L.c i j k| ≤ s

def AuxNs73 (s : ℕ) : Prop := (∀ γ ∈ Γ, auxDef_4889 L J₀ γ) ∧
  ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧ ∀ γ, auxDef_4889 L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def AuxNs5 (W Z : Set (Fin n → ℝ)) : Prop := Maximal (fun Y => auxDef_14139 L J₀ Γ Y ∧ Y ⊆ Z) W

def AuxNs200 (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (aux_sym_2504 L J₀ → ℂ), (∀ f ∈ T, ∃ k ≤ δ, AuxNs2025 L J₀ Γ k f) ∧
    V = {J ∈ aux_sym_94 L J₀ | ∀ f ∈ T, ∀ B, AuxNs564 L J₀ J B → f B = 0}

def AuxNs6479 (C : ℕ → ℕ) : Prop := ∀ V, aux_sym_223 L J₀ Γ V → (∃ δ, AuxNs200 L J₀ Γ δ V) ∧ ∀ δ, AuxNs200 L J₀ Γ δ V →
  {W | auxDef_1201 L J₀ Γ V W}.Finite ∧ {W | auxDef_1201 L J₀ Γ V W}.ncard ≤ C δ ∧
    ∀ W, auxDef_1201 L J₀ Γ V W → ∃ Z, AuxNs200 L J₀ Γ (C δ) Z ∧ AuxNs5 L J₀ Γ W Z

def aux_sym_5807 (M : ℕ) : Subgroup (GL (Fin n) ℤ) :=
  Subgroup.closure {γ | auxDef_4889 L J₀ γ ∧ ∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j}

def aux_sym_1601 {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop := P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R

variable {r : ℕ} (θ : Fin r → aux_sym_2504 L J₀ → ℂ)

def aux_decl_194 (W : Set (Fin n → ℝ)) : Set (Fin r → ℂ) :=
  {x | ∃ J ∈ W, ∃ B, AuxNs564 L J₀ J B ∧ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B}

structure AuxNs400 (M R : ℕ) (ζ : ℂ) : Prop where
  card : r ≤ R
  form : ∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, AuxNs2025 L J₀ (aux_sym_5807 L J₀ M) k (θ i)) ∧
    ∀ j f, AuxNs2025 L J₀ (aux_sym_5807 L J₀ M) (k * j) f → ∀ x ∈ aux_decl_194 L J₀ θ (aux_sym_94 L J₀), ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
        ∀ J B, AuxNs564 L J₀ J B → f B * eval (θ · B) Q = eval (θ · B) P
  ne : 0 ∉ aux_decl_194 L J₀ θ (aux_sym_94 L J₀)
  sep : ∀ J ∈ aux_sym_94 L J₀, ∀ J' ∈ aux_sym_94 L J₀, aux_decl_194 L J₀ θ {J} = aux_decl_194 L J₀ θ {J'} → ∃ γ ∈ aux_sym_5807 L J₀ M, J' = aux_sym_47 γ J
  alg : ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ aux_sym_1601 R P ∧ aeval (fun _ => ζ) P = 0
  eqn : ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, aux_sym_1601 R P) ∧ aux_decl_194 L J₀ θ (aux_sym_94 L J₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def mvpolyComplexCoeffDef_13 (K : Set ℂ) (δ : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (Fin r) ℂ), (∀ P ∈ 𝒢, (P.totalDegree : ℝ) ≤ δ ∧ ∀ m, P.coeff m ∈ K) ∧
    V = {J ∈ aux_sym_94 L J₀ | ∀ P ∈ 𝒢, ∀ x ∈ aux_decl_194 L J₀ θ {J}, eval x P = 0}

def AuxNs317 (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (m : ℕ) (t : Fin m → ℂ) (K₀ : IntermediateField (IntermediateField.adjoin ℚ (Set.range t)) ℂ),
    AlgebraicIndependent ℚ t ∧ FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K₀ ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def submoduleDef_86 (ω : ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ A : Set (Fin n → ℤ), (∀ a ∈ A, ∀ i, (|a i| : ℝ) ≤ ω) ∧
    let U := Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)
    (∀ x ∈ U, ∀ y ∈ U, Matrix.mulVec (ad L ℚ x) y ∈ U) ∧ S = {J | ∃ γ ∈ Γ, ∃ J' ∈ aux_sym_108 L J₀ U, J = aux_sym_47 γ J'}

def AuxNs1384 (K : Set ℂ) (ω ω' : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  {W | auxDef_1201 L J₀ Γ V W}.Finite ∧ ({W | auxDef_1201 L J₀ Γ V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, auxDef_1201 L J₀ Γ V W → (∃ Z, mvpolyComplexCoeffDef_13 L J₀ θ K ω Z ∧ AuxNs5 L J₀ Γ W Z) ∧
      ∃ S, IsLeast {S | AuxNs5216 L J₀ Γ S ∧ W ⊆ S} S ∧ submoduleDef_86 L J₀ Γ ω' S

def AuxNs203 (M : ℕ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), aux_sym_5807 L J₀ M ≤ Γ → Γ ≤ aux_sym_5807 L J₀ 1 → ∀ V, aux_sym_223 L J₀ Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), AuxNs317 D K ∧ ζ ∈ K ∧ mvpolyComplexCoeffDef_13 L J₀ θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → AuxNs317 D K → ζ ∈ K → mvpolyComplexCoeffDef_13 L J₀ θ K δ V →
      AuxNs1384 L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def aux_sym_10288 (s : ℕ) : ℕ := ack 20 (s + 9)
def aux_sym_1797 (n κ δ e : ℕ) : ℕ := aux_sym_8248 (n ^ 2 + 99) (δ + e + κ)

def AuxNs366 (P : ∀ {n : ℕ} (_ : MatrixSumStruct n) (_ : Fin n → ℝ) (_ _ : ℕ), Prop) : Prop :=
  ∀ (n : ℕ) (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) (M s : ℕ), J₀ ∈ aux_sym_8060 L → aux_sym_270 L s → 0 < M → 3 ∣ M → M ≤ s → P L J₀ M s

def auxDef_122 : Prop := AuxNs366 fun L J₀ M _ => ∃ (R r : ℕ) (θ : Fin r → aux_sym_2504 L J₀ → ℂ), ∃ ζ C κ,
  AuxNs400 L J₀ θ M R ζ ∧ AuxNs203 L J₀ θ M ζ C κ
def AuxNs2861 : Prop := AuxNs366 fun {n} L J₀ M _ => ∃ (κ r : ℕ) (θ : Fin r → aux_sym_2504 L J₀ → ℂ), ∃ ζ,
  AuxNs400 L J₀ θ M κ ζ ∧ AuxNs203 L J₀ θ M ζ (aux_sym_1797 n κ) κ
def AuxNs108 : Prop := AuxNs366 fun {n} L J₀ M s => ∀ (r : ℕ) (θ : Fin r → aux_sym_2504 L J₀ → ℂ) ζ,
  AuxNs400 L J₀ θ M s ζ → AuxNs203 L J₀ θ M ζ (aux_sym_1797 n (aux_sym_10288 s)) (aux_sym_10288 s)
def auxDef_2724 : Prop := AuxNs366 fun L J₀ M s => ∃ (r : ℕ) (θ : Fin r → aux_sym_2504 L J₀ → ℂ), ∃ ζ, AuxNs400 L J₀ θ M (aux_sym_10288 s) ζ
def AuxNs2938 : Prop := AuxNs366 fun {n} L J₀ M s => ∃ (r : ℕ) (θ : Fin r → aux_sym_2504 L J₀ → ℂ), ∃ ζ,
  AuxNs400 L J₀ θ M (aux_sym_10288 s) ζ ∧ AuxNs203 L J₀ θ M ζ (aux_sym_1797 n (aux_sym_10288 (aux_sym_10288 s))) (aux_sym_10288 (aux_sym_10288 s))
def auxDef_3690 : Prop := ∀ (n : ℕ) (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  J₀ ∈ aux_sym_8060 L → aux_sym_270 L s → AuxNs73 L J₀ Γ s → AuxNs6479 L J₀ Γ fun δ => ack 22 (δ + s + 1)
def subgroupDef_27 : Prop := ∀ (n : ℕ) (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
  J₀ ∈ aux_sym_8060 L → AuxNs326 L J₀ Γ → ∃ C, AuxNs6479 L J₀ Γ C

theorem aux_le_lem_151 (s : ℕ) : s ≤ aux_sym_10288 s := (Nat.le_add_right s 9).trans (lt_ack_right 20 _).le

theorem aux_lem_19710 (a : AuxNs108) (b : auxDef_2724) : AuxNs2938 := fun n L J₀ M s h₀ h₁ h₂ h₃ h₄ => by
  obtain ⟨r, θ, ζ, h⟩ := b n L J₀ M s h₀ h₁ h₂ h₃ h₄
  exact ⟨r, θ, ζ, h, a n L J₀ M (aux_sym_10288 s) h₀ ⟨h₁.1.trans (aux_le_lem_151 s), fun i j k => (h₁.2 i j k).trans (by exact_mod_cast aux_le_lem_151 s)⟩
    h₂ h₃ (h₄.trans (aux_le_lem_151 s)) r θ ζ h⟩

end aux_sym_4729
