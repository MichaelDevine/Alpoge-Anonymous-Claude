import Proofs.MatrixLinear.PureShimuraSubmoduleSubmodule14

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix

variable {n : ℕ} (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def IsMvpolyPolyAbsExistsPred48 : Prop :=
  ∀ V S, Subvariety L J₀ Γ V → IsLeast {S | WittSubspaceNs904 L J₀ Γ S ∧ V ⊆ S} S → ∃ W, Closed2 L J₀ Γ W ∧ ¬ V ⊆ W ∧
    ∀ T, WittSubspaceNs904 L J₀ Γ T → T ⊆ S → dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ S → V ∩ T ⊆ W

def IsCardAbsExistsPred10 : Prop :=
  ∀ V S, Subvariety L J₀ Γ V → dim L J₀ Γ V = 1 → IsLeast {S | WittSubspaceNs904 L J₀ Γ S ∧ V ⊆ S} S →
    ∃ F : Set (Fin n → ℝ), F.Finite ∧ ∀ T, WittSubspaceNs904 L J₀ Γ T → T ⊆ S → dim L J₀ Γ T + 2 ≤ dim L J₀ Γ S →
      ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, arithmeticAction γ J ∈ F

def MatrixLinearNs622 (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧ J ∈ submoduleSubmoduleDef_14 U

section
variable {m : ℕ} (L' : MatrixMatrixSumStruct m)

def IsSubmoduleMatrixMemPred2 (U : Submodule ℚ (Fin m → ℚ)) (φ : Matrix (Fin n) (Fin m) ℚ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, φ *ᵥ (ad L' ℚ x *ᵥ y) = ad L ℚ (φ *ᵥ x) *ᵥ (φ *ᵥ y)

def matrix_linear_exists_of_coprime_lem_4 (P : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {J | ∃ U φ, MatrixLinearNs622 L' U P ∧ IsSubmoduleMatrixMemPred2 L L' U φ ∧ J = φ.map (Rat.cast : ℚ → ℝ) *ᵥ P}

def IsSubmoduleAbsExistsPred72 (P : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {J | ∃ G : Submodule ℚ ((Fin m → ℚ) × (Fin n → ℚ)),
    (∀ x ∈ G, ∀ y ∈ G, (ad L' ℚ x.1 *ᵥ y.1, ad L ℚ x.2 *ᵥ y.2) ∈ G) ∧
    (P, J) ∈ Submodule.span ℝ {z | ∃ x ∈ G, z = (fun i => (x.1 i : ℝ), fun i => (x.2 i : ℝ))} ∧
    ∀ b, (0, b) ∈ G → (ad L ℝ J *ᵥ fun i => (b i : ℝ)) = 0}
end

def IsMvpolyPolyEqZeroPred34 (A V : Set (Fin n → ℝ)) : Prop := ∀ W, Closed2 L J₀ Γ W → A ∩ V ⊆ W → V ⊆ W

def IsArtinGaloisMemPred36 : Prop :=
  ∀ (m : ℕ) (L' : MatrixMatrixSumStruct m), ∀ P ∈ matrix_linear_nonempty_lem_12 L', ∀ V, Subvariety L J₀ Γ V →
    (IsMvpolyPolyEqZeroPred34 L J₀ Γ (matrix_linear_exists_of_coprime_lem_4 L L' P) V → IsMatrixLinearExistsPred398 L J₀ Γ V) ∧ (IsMvpolyPolyEqZeroPred34 L J₀ Γ (IsSubmoduleAbsExistsPred72 L L' P) V → IsMatrixLinearExistsPred398 L J₀ Γ V)

def IsMvpolyPolyAbsExistsPred30 (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (MatrixLinearNs718 L J₀ → ℂ), (∀ f ∈ T, ∃ k ≤ δ, IsForm L J₀ Γ k f) ∧
    V = {J ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀ | ∀ f ∈ T, ∀ B, IsFrame L J₀ J B → f B = 0}

def Uniform2 : Prop :=
  (∀ V, Closed2 L J₀ Γ V → ∃ δ, IsMvpolyPolyAbsExistsPred30 L J₀ Γ δ V) ∧
    ∀ δ, ∃ C : ℕ, ∀ V, IsMvpolyPolyAbsExistsPred30 L J₀ Γ δ V → {W | Optimal L J₀ Γ V W}.encard ≤ C ∧
      ∀ W, Optimal L J₀ Γ V W → ∃ Z, IsMvpolyPolyAbsExistsPred30 L J₀ Γ C Z ∧ Maximal (fun Y => Subvariety L J₀ Γ Y ∧ Y ⊆ Z) W

structure ConvexMeasureNs240 where
  r : ℕ
  k : ℕ
  f : Fin r → MatrixLinearNs718 L J₀ → ℂ
  form : ∀ i, IsForm L J₀ Γ k (f i)
  ne : ∀ J B, IsFrame L J₀ J B → ∃ i, f i B ≠ 0
  sep : ∀ J B J' B', IsFrame L J₀ J B → IsFrame L J₀ J' B' → (∀ i j, f i B * f j B' = f j B * f i B') →
    ∃ γ ∈ Γ, J' = arithmeticAction γ J

variable {L J₀ Γ} in
def ConvexMeasureNs240.PolynomialRingsLemmasNs (c : ConvexMeasureNs240 L J₀ Γ) (s : Finset ℂ) (d : ℕ) (J : Fin n → ℝ) : Prop :=
  J ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀ ∧ ∃ E : IntermediateField (Subfield.closure (s : Set ℂ)) ℂ,
    FiniteDimensional (Subfield.closure (s : Set ℂ)) E ∧ Module.finrank (Subfield.closure (s : Set ℂ)) E ≤ d ∧
      ∀ B, IsFrame L J₀ J B → ∀ i j, c.f i B / c.f j B ∈ E

def ConvexMeasurePermNs (U : Submodule ℚ (Fin n → ℚ)) (N : ℕ) : Prop :=
  U ≤ Submodule.span ℚ {x ∈ U | ∃ a : Fin n → ℤ, (x = fun i => (a i : ℚ)) ∧ ∀ i, |a i| ≤ N}

def IsArtinGaloisExistsPred90 : Prop :=
  Nonempty (ConvexMeasureNs240 L J₀ Γ) ∧ ∀ c : ConvexMeasureNs240 L J₀ Γ, ∃ s, ∀ S, WittSubspaceNs904 L J₀ Γ S → dim L J₀ Γ S = 0 → ∀ J ∈ S, ∃ d, c.PolynomialRingsLemmasNs s d J

def PolynomialRingsNs24 : Prop :=
  ∀ (c : ConvexMeasureNs240 L J₀ Γ) s, ∃ e : ℕ, ∀ d J, c.PolynomialRingsLemmasNs s d J → ∃ γ ∈ Γ, ∃ U, IsLeast {U | MatrixLinearNs622 L U (arithmeticAction γ J)} U ∧
    ConvexMeasurePermNs U ((d + 1) ^ e) ∧ IsLeast {S | WittSubspaceNs904 L J₀ Γ S ∧ J ∈ S} (absDef_2 L J₀ Γ U (arithmeticAction γ J))

def CoreArithmeticNs3564 : Prop :=
  ∀ (c : ConvexMeasureNs240 L J₀ Γ) s, ∃ e : ℕ, ∀ d J U φ, IsLeast {U | MatrixLinearNs622 L U J} U → IsSubmoduleMatrixMemPred2 L L U φ → c.PolynomialRingsLemmasNs s d J →
    c.PolynomialRingsLemmasNs s d (φ.map (Rat.cast : ℚ → ℝ) *ᵥ J) → ∃ N : ℕ, 0 < N ∧ N ≤ (d + 1) ^ e ∧ ∀ a : Fin n → ℤ,
      (fun i => (a i : ℚ)) ∈ U → ∃ b : Fin n → ℤ, ((N : ℚ) • φ *ᵥ fun i => (a i : ℚ)) = fun i => (b i : ℚ)

def IsDiscrEqPred : Prop :=
  ∀ (n : ℕ) (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ matrix_linear_nonempty_lem_12 L → SchemesCurvesGaloisNs L J₀ Γ →
    IsMvpolyPolyAbsExistsPred48 L J₀ Γ ∧ IsCardAbsExistsPred10 L J₀ Γ ∧ IsArtinGaloisMemPred36 L J₀ Γ ∧ Uniform2 L J₀ Γ ∧ IsArtinGaloisExistsPred90 L J₀ Γ ∧ PolynomialRingsNs24 L J₀ Γ ∧
      CoreArithmeticNs3564 L J₀ Γ

end PureShimura
