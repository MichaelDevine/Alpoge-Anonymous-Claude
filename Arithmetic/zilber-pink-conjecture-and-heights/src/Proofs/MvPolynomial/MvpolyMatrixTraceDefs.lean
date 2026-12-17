import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixSubmodule28
import Proofs.Convex.ConvexMatrixDet2
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {G g r : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure AuxNs1298 {Γ : Type} [Group Γ] (π : Γ →* aux_sym_5458 g) (b : Γ → aux_sym_8656 g r ℚ) (c : Γ → AuxNs4330 r ℚ) : Prop where
  aux_sym_4960 : ∀ γ, (c γ).IsSymm
  aux_sym_1517 : ∀ γ δ, b (γ * δ) = b γ + aux_sym_2041 ℚ (π γ) * b δ
  aux_sym_828 : ∀ γ δ, c (γ * δ) = c γ + c δ + (2 : ℚ)⁻¹ • aux_sym_6869 (b γ) (aux_sym_2041 ℚ (π γ) * b δ)
def traceDef_9 (H : AuxNs196 g ℝ) (x y : aux_sym_8656 g r ℝ) : ℝ := (xᵀ * H * y).trace
structure MvpolySubgroupComplexStruct (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 G d e)) (Γ : Subgroup (aux_sym_5458 G)) (g r : ℕ) extends AuxStruct325 S Γ g where
  v : complexDef_360 G → aux_sym_8656 g r ℝ
  s₁ : complexDef_360 G → AuxNs4330 r ℝ
  s₂ : complexDef_360 G → AuxNs4330 r ℝ
  b : Γ → aux_sym_8656 g r ℚ
  c : Γ → AuxNs4330 r ℚ
  aux_sym_7843 : AuxNs1298 π b c
  ran : ∀ p ∈ S, matrixDef_329 ℝ v {p.2.1} ∧ matrixDef_329 ℝ s₁ {p.2.1} ∧ matrixDef_329 ℝ s₂ {p.2.1} ∧ (s₁ p.2.1).IsSymm ∧ (s₂ p.2.1).IsSymm
  law : ∀ γ : Γ, ∀ p ∈ S, v (auxDef_2809 γ.1 p.2.1) = aux_sym_2041 ℝ (π γ) * v p.2.1 + aux_sym_4062 (b γ) ∧ s₂ (auxDef_2809 γ.1 p.2.1) = s₂ p.2.1 ∧
    s₁ (auxDef_2809 γ.1 p.2.1) = s₁ p.2.1 + aux_sym_4062 (c γ) + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 (b γ)) (aux_sym_2041 ℝ (π γ) * v p.2.1)
  cr : ∀ p ∈ S, ∀ z, aux_sym_1133 ℝ v p.2.1 (I • z) = -(aux_sym_10930 (pr p.2.1) * aux_sym_1133 ℝ v p.2.1 z) ∧
    aux_sym_1133 ℝ s₂ p.2.1 (I • z) = aux_sym_1133 ℝ s₁ p.2.1 z - (2 : ℝ)⁻¹ • aux_sym_6869 (v p.2.1) (aux_sym_1133 ℝ v p.2.1 z)
  aux_sym_6938 : ∀ β, Lift h S β → ∃ C : ℝ, ∀ u ∈ AuxNs14, traceDef_9 (aux_sym_774 (pr (β u).2.1)) (v (β u).2.1) (v (β u).2.1) ≤ C * aux_sym_10288 u ∧
    ∀ i j, |s₂ (β u).2.1 i j| ≤ C * (1 + u.im)
def Stab {Γ : Type} [Group Γ] (π : Γ →* aux_sym_5458 g) (B : Submodule ℚ (aux_sym_8656 g r ℚ)) : Prop := ∀ γ, ∀ x ∈ B, aux_sym_2041 ℚ (π γ) * x ∈ B
def submoduleLinearMapDef_12 {Γ : Type} [Group Γ] (π : Γ →* aux_sym_5458 g) (b : Γ → aux_sym_8656 g r ℚ) (B : Submodule ℚ (aux_sym_8656 g r ℚ)) : Prop :=
  ∀ μ : aux_sym_8656 g r ℚ →ₗ[ℚ] ℚ, (fun γ => μ (b γ)) ∈ aux_decl_4 π → ∀ x ∈ B, μ x = 0
def submoduleLinearMapDef_10 {Γ : Type} (b : Γ → aux_sym_8656 g r ℚ) (c : Γ → AuxNs4330 r ℚ) (B : Submodule ℚ (aux_sym_8656 g r ℚ)) (L : Sub r) : Prop :=
  ∀ (l : AuxNs4330 r ℚ →ₗ[ℚ] ℚ) (μ : aux_sym_8656 g r ℚ →ₗ[ℚ] ℚ), (∀ x ∈ B, ∀ y ∈ B, l (aux_sym_6869 x y) = 0) →
    (∀ γ, l (c γ) + μ (b γ) = 0) → ∀ A ∈ L, l A = 0
structure SubmoduleStruct4 {Γ : Type} [Group Γ] (π : Γ →* aux_sym_5458 g) (b : Γ → aux_sym_8656 g r ℚ) (c : Γ → AuxNs4330 r ℚ)
    (B : Submodule ℚ (aux_sym_8656 g r ℚ)) (L : Sub r) : Prop where
  aux_sym_7843 : AuxNs1298 π b c
  mean : AuxNs4953 π
  aux_sym_472 : Stab π B
  mem : ∀ γ, b γ ∈ B ∧ c γ ∈ L
  aux_sym_6447 : submoduleLinearMapDef_12 π b B
  aux_sym_9757 : submoduleLinearMapDef_10 b c B L
variable {h : MvPolynomial d ℂ} {S : Set (aux_sym_953 G d e)} {Γ : Subgroup (aux_sym_5458 G)}
structure SubmoduleStruct2 (X : MvpolySubgroupComplexStruct h S Γ g r) (B : Submodule ℚ (aux_sym_8656 g r ℚ)) (y : aux_sym_8656 g r ℝ) : Prop where
  aux_sym_472 : Stab X.π B
  mem : ∀ γ, X.b γ ∈ B
  aux_sym_6447 : submoduleLinearMapDef_12 X.π X.b B
  inv : ∀ γ, aux_sym_2041 ℝ (X.π γ) * y = y
  pt : ∀ p ∈ S, X.v p.2.1 - y ∈ aux_sym_9204 ℝ B ∧ ∀ x ∈ aux_sym_9204 ℝ B, aux_sym_10930 (X.pr p.2.1) * x ∈ aux_sym_9204 ℝ B
def aux_sym_1065 (X Y : MvpolySubgroupComplexStruct h S Γ g r) (v₀ : aux_sym_8656 g r ℚ) : Prop := Y.toAuxStruct325 = X.toAuxStruct325 ∧ (∀ x, Y.v x = X.v x - aux_sym_4062 v₀ ∧
    Y.s₁ x = X.s₁ x - (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 v₀) (X.v x) ∧ Y.s₂ x = X.s₂ x) ∧
  ∀ γ, Y.b γ = X.b γ + aux_sym_2041 ℚ (X.π γ) * v₀ - v₀ ∧ Y.c γ = X.c γ + (2 : ℚ)⁻¹ • aux_sym_6869 (X.b γ) (aux_sym_2041 ℚ (X.π γ) * v₀) -
    (2 : ℚ)⁻¹ • aux_sym_6869 v₀ (X.b γ + aux_sym_2041 ℚ (X.π γ) * v₀)
structure AuxNs3239 (X : MvpolySubgroupComplexStruct h S Γ g r) (𝔫 : Lie g) (B : Submodule ℚ (aux_sym_8656 g r ℚ)) (L : Sub r) : Prop where
  mon : AuxNs2788 ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫
  aux_sym_9805 : AuxNs2322 𝔫 B L
  aux_sym_2096 : SubmoduleStruct4 X.π X.b X.c B L
  aux_sym_3635 : ∀ p ∈ S, ∀ q ∈ S, X.v p.2.1 - X.v q.2.1 ∈ aux_sym_9204 ℝ B ∧ X.s₁ p.2.1 - X.s₁ q.2.1 ∈ aux_sym_9204 ℝ L ∧
    X.s₂ p.2.1 - X.s₂ q.2.1 ∈ aux_sym_9204 ℝ L
  aux_sym_9307 : ∀ p ∈ S, (∀ x ∈ B, aux_sym_10930 (X.pr p.2.1) * aux_sym_4062 x ∈ aux_sym_9204 ℝ B ∧ aux_sym_6869 (X.v p.2.1) (aux_sym_4062 x) ∈ aux_sym_9204 ℝ L) ∧
    ∀ a ∈ 𝔫, toR a * X.v p.2.1 ∈ aux_sym_9204 ℝ B
end
def auxDef_13530 (P : ∀ {G g r : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (aux_sym_953 G d e)}
    {Γ : Subgroup (aux_sym_5458 G)}, MvpolySubgroupComplexStruct h S Γ g r → Prop) : Prop :=
  ∀ (G g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 G d e))
    (Γ : Subgroup (aux_sym_5458 G)), MvpolySubgroupComplexStruct6 h S Γ → IsConnected S → ∀ X : MvpolySubgroupComplexStruct h S Γ g r, P X

def aux_sym_3376 : Prop := ∀ (m n : Type) [Fintype m] [Fintype n],
  (∀ (K : Submodule ℚ (Matrix m n ℚ)) (x : Matrix m n ℝ), x ∈ aux_sym_9204 ℝ K ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, x.map l ∈ K) ∧
  ∀ N : Submodule ℝ (Matrix m n ℝ), (∀ μ : Matrix m n ℝ, (∀ x ∈ N, (μᵀ * x).trace = 0) → ∀ l : ℝ →ₗ[ℚ] ℚ,
    ∀ x ∈ N, ((aux_sym_4062 (μ.map l))ᵀ * x).trace = 0) → ∃ K : Submodule ℚ (Matrix m n ℚ), aux_sym_9204 ℝ K = N
def auxDef_5882 : Prop := auxDef_13530 fun X => ∀ v₀, ∃ Y, aux_sym_1065 X Y v₀
def auxDef_1518 : Prop := aux_sym_6704 → complexNormDef_22 → auxDef_5882
def linearMapDef_88 : Prop := auxDef_13530 fun {_ g r _ _ _ _ _ S _} X => ∀ K, Stab X.π K → ∃ P : aux_sym_8656 g r ℝ →ₗ[ℝ] aux_sym_8656 g r ℝ,
  (∀ x, P x ∈ aux_sym_9204 ℝ K) ∧ (∀ x ∈ aux_sym_9204 ℝ K, P x = x) ∧ (∀ γ x, P (aux_sym_2041 ℝ (X.π γ) * x) = aux_sym_2041 ℝ (X.π γ) * P x) ∧
    ∀ p ∈ S, ∀ x y, traceDef_9 (aux_sym_774 (X.pr p.2.1)) (P x) y = traceDef_9 (aux_sym_774 (X.pr p.2.1)) x (P y)
def auxDef_4484 : Prop := aux_sym_10866 → aux_sym_6091 → aux_sym_8373 → linearMapDef_88
def auxDef_11283 : Prop := auxDef_13530 fun {_ g r _ _ _ _ _ S _} X => ∀ K, Stab X.π K → (∀ γ, X.b γ ∈ K) →
  ∃ y : aux_sym_8656 g r ℝ, (∀ γ, aux_sym_2041 ℝ (X.π γ) * y = y) ∧ ∀ p ∈ S, X.v p.2.1 - y ∈ aux_sym_9204 ℝ K
def auxDef_6469 : Prop := aux_sym_4540 → aux_sym_6704 → aux_sym_8014 → aux_sym_5891 → mvpolySubgroupComplexDef_22 → aux_sym_6415 → aux_sym_10454 → linearMapDef_88 → auxDef_11283
def submoduleLinearMapDef_7 : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* aux_sym_5458 g) (b : Γ → aux_sym_8656 g r ℚ) (K : Submodule ℚ (aux_sym_8656 g r ℚ)),
  AuxNs4953 π → (∀ γ δ, b (γ * δ) = b γ + aux_sym_2041 ℚ (π γ) * b δ) →
    (∀ μ : aux_sym_8656 g r ℚ →ₗ[ℚ] ℚ, (∀ x ∈ K, μ x = 0) → (fun γ => μ (b γ)) ∈ aux_decl_4 π) →
    ∃ v₀ : aux_sym_8656 g r ℚ, ∀ γ, b γ + aux_sym_2041 ℚ (π γ) * v₀ - v₀ ∈ K
def aux_sym_1531 : Prop := auxDef_13530 fun {_ g r _ _ _ _ _ S _} X =>
  (∀ μ : aux_sym_8656 g r ℚ, (fun γ => (μᵀ * X.b γ).trace) ∈ aux_decl_4 X.π →
    ∀ p ∈ S, ∀ q ∈ S, ((aux_sym_4062 μ)ᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0) ∧
  ∀ μ : aux_sym_8656 g r ℝ, (∀ p ∈ S, ∀ q ∈ S, (μᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0) → ∀ l : ℝ →ₗ[ℚ] ℚ,
    (fun γ => ((μ.map l)ᵀ * X.b γ).trace) ∈ aux_decl_4 X.π
def auxDef_5796 : Prop := aux_sym_9716 → auxDef_8634 → submoduleLinearMapDef_7 → auxDef_5882 → auxDef_11283 → aux_sym_1531
def submoduleDef_74 : Prop := auxDef_13530 fun {_ _ _ _ _ _ _ _ S _} X =>
  ∀ x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1},
    (∀ γ, aux_sym_2041 ℝ (X.π γ) * x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1}) ∧
    ∀ p ∈ S, aux_sym_10930 (X.pr p.2.1) * x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1}
def auxDef_13652 : Prop := aux_sym_10454 → auxDef_1119 → submoduleDef_74
def aux_sym_4170 : Prop := auxDef_13530 fun X => ∃ v₀ Y B y, aux_sym_1065 X Y v₀ ∧ SubmoduleStruct2 Y B y
def auxDef_11158 : Prop := auxDef_8634 → aux_sym_3376 → submoduleLinearMapDef_7 → auxDef_5882 → auxDef_11283 → aux_sym_1531 → submoduleDef_74 → aux_sym_4170
def linearMapDef_68 : Prop := auxDef_13530 fun {_ g r _ _ _ _ _ S _} X => ∀ B, Stab X.π B → ∀ χ : aux_sym_8656 g r ℝ →ₗ[ℝ] ℝ,
  (∀ γ, ∀ x ∈ aux_sym_9204 ℝ B, χ (aux_sym_2041 ℝ (X.π γ) * x) = χ x) →
    ∃ C : ℝ, ∀ p ∈ S, ∀ x ∈ aux_sym_9204 ℝ B, χ x ^ 2 ≤ C * traceDef_9 (aux_sym_774 (X.pr p.2.1)) x x
def auxDef_4418 : Prop := aux_sym_6704 → auxDef_1119 → linearMapDef_88 → linearMapDef_68
def auxDef_12978 : Prop := auxDef_13530 fun {_ g r _ _ _ _ _ S _} X => ∀ B y, SubmoduleStruct2 X B y → ∀ (l : AuxNs4330 r ℝ →ₗ[ℝ] ℝ) (χ : aux_sym_8656 g r ℝ →ₗ[ℝ] ℝ),
  (∀ x ∈ aux_sym_9204 ℝ B, ∀ x' ∈ aux_sym_9204 ℝ B, l (aux_sym_6869 x x') = 0) → (∀ γ, l (aux_sym_4062 (X.c γ) + aux_sym_6869 (aux_sym_4062 (X.b γ)) y) = χ (aux_sym_4062 (X.b γ))) →
    (∀ x ∈ aux_sym_9204 ℝ B, χ x = 0) ∧ ∀ p ∈ S, ∀ q ∈ S, l (X.s₂ p.2.1 - X.s₂ q.2.1) = 0 ∧
      l (X.s₁ p.2.1 - X.s₁ q.2.1 + (2 : ℝ)⁻¹ • aux_sym_6869 (X.v p.2.1 - X.v q.2.1) y) = 0
def auxDef_10026 : Prop := aux_sym_4540 → aux_sym_6704 → aux_sym_8014 → complexNormDef_22 → mvpolySubgroupComplexDef_22 → complexDerivDef_32 → aux_sym_10454 → auxDef_1119 → linearMapDef_68 → auxDef_12978
def aux_sym_10278 : Prop := auxDef_13530 fun {_ _ _ _ _ _ _ _ S _} X => ∀ B y, SubmoduleStruct2 X B y →
  ∀ 𝔫, AuxNs2788 ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 →
    ∃ v₁ Y L, aux_sym_1065 X Y v₁ ∧ AuxNs3239 Y 𝔫 B L ∧ ∀ γ, aux_sym_2041 ℚ (X.π γ) * v₁ = v₁
def auxDef_4088 : Prop := auxDef_8634 → auxDef_1119 → aux_sym_3376 → auxDef_5882 → auxDef_12978 → aux_sym_10278
def auxDef_13858 : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* aux_sym_5458 g) (b : Γ → aux_sym_8656 g r ℚ) c B L, SubmoduleStruct4 π b c B L →
  ∀ (l : Γ → AuxNs4330 r ℚ →ₗ[ℚ] ℚ) (q : Γ → aux_sym_8656 g r ℚ →ₗ[ℚ] aux_sym_8656 g r ℚ →ₗ[ℚ] ℚ) (μ : Γ → aux_sym_8656 g r ℚ →ₗ[ℚ] ℚ) (m : Γ → ℚ),
    (∀ A, (fun γ => l γ A) ∈ aux_decl_4 π) → (∀ x y, (fun γ => q γ x y) ∈ aux_decl_4 π) → (∀ x, (fun γ => μ γ x) ∈ aux_decl_4 π) →
    m ∈ aux_decl_4 π → (∀ γ, l γ (c γ) + q γ (b γ) (b γ) + μ γ (b γ) + m γ = 0) →
    ∀ γ, (∀ A ∈ L, l γ A = 0) ∧ (∀ x ∈ B, q γ x x = 0 ∧ μ γ x = 0) ∧ m γ = 0
def aux_decl_756 : Prop := aux_sym_9716 → submoduleSumDef_3 → auxDef_13858
def auxDef_5261 : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* aux_sym_5458 g) (b : Γ → aux_sym_8656 g r ℚ) c B L, SubmoduleStruct4 π b c B L →
  ∀ a, aux_sym_2941 a → finsetSumDef_98 π ℚ a → ∀ x ∈ B, ∀ A ∈ L, ∃ (s : Finset Γ) (t : Γ → ℚ), ∀ Y : AuxNs196 (g + r) ℚ, auxDef_2505 Y →
    aux_sym_241 0 a x A * Y - Y * aux_sym_241 0 a x A =
      ∑ γ ∈ s, t γ • (aux_sym_175 (aux_sym_2041 ℚ (π γ)) (b γ) (c γ) * Y * (aux_sym_175 (aux_sym_2041 ℚ (π γ)) (b γ) (c γ))⁻¹ - Y)
def auxDef_5144 : Prop := auxDef_11792 → auxDef_12460 → aux_sym_9716 → auxDef_13858 → auxDef_5261

end aux_sym_2832.aux_sym_5475
