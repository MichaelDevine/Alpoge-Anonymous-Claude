import Proofs.MvPolynomial.MvpolyPolyPowerSeries22
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly171
import Proofs.Polynomial.PolyMatrixDet78

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10769
open Matrix Complex Polynomial
open AuxNs2111 (aux_sym_7951 aux_sym_7954 aux_decl_331 auxDef_7023 ev mvpolyAevalDef_98)
open AuxNs5964 (aux_sym_34 One aux_sym_638)
open aux_sym_7836 (AuxNs5604)
open Lie (aux_sym_1028 AuxNs120)
open NormedSpace (exp)

def aux_sym_8668 {V : Type} [Sub V] (B : V → V → V) : V → V → Prop := Relation.ReflTransGen fun x y => B x y = y - x ∨ B x y = x - y
variable {n m : ℕ}
abbrev aux_decl_38 (α : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℂ := α.map Rat.cast
def aux_sym_255 (y : aux_sym_3583 n ℝ) : aux_sym_3583 n ℂ := -I • aux_sym_135 y
def aux_decl_54 (A : aux_sym_5046 n ℂ) (z : ℂ) : aux_sym_5046 n ℂ := 1 + (z - 1) • (2 : ℂ)⁻¹ • (A ^ 2 + A) + (z⁻¹ - 1) • (2 : ℂ)⁻¹ • (A ^ 2 - A)
def aux_sym_4538 (Q : aux_sym_7951 n ℂ) (A : aux_sym_5046 n ℂ) : ℂ := MvPolynomial.eval (fun i => A i.1 i.2) Q
def auxDef_268 {p : ℕ} [Fact p.Prime] (j : ℚ_[p] →+* ℂ) (a : aux_sym_5046 n ℤ_[p]) : aux_sym_5046 n ℂ := (aux_decl_331 a).map j
def auxDef_6585 (g : aux_sym_5046 n ℂ) : Prop := ∀ z ∈ Subgroup.closure {z : ℂˣ | z.1 ∈ spectrum ℂ g}, IsOfFinOrder z → z = 1
section
variable (L : MatrixSumStruct n)
def aux_sym_8878 (x : aux_sym_3583 n ℂ) : Prop := ad L ℂ x ^ 3 = ad L ℂ x
def AuxNs2478 : Submonoid (aux_sym_5046 n ℂ) := .closure (Set.range fun a => exp (ad L ℂ a))
def aux_sym_4529 {r : ℕ} (e f : Fin r → aux_sym_3583 n ℂ) (σ : ℂ ≃+* ℂ) (a : aux_sym_3583 n ℂ) : Prop := ∀ i, aux_sym_1028 L ℂ a (σ ∘ e i) = 0 ∧ aux_sym_1028 L ℂ a (σ ∘ f i) = 0
structure aux_sym_8586 (μ : aux_sym_3583 n ℂ) (k : ℕ) {d : ℕ} (R : aux_sym_5046 d (aux_sym_7951 n ℂ)) (aux_sym_2682 : aux_sym_3583 n ℂ →ₗ[ℂ] aux_sym_5046 d ℂ) : Prop where
  mul : ∀ g ∈ AuxNs2478 L, ∀ h, R.map (aux_sym_4538 · (g * h)) = R.map (aux_sym_4538 · g) * R.map (aux_sym_4538 · h)
  lie : ∀ a b, aux_sym_2682 (aux_sym_1028 L ℂ a b) = aux_sym_2682 a * aux_sym_2682 b - aux_sym_2682 b * aux_sym_2682 a
  ex : ∀ a, R.map (aux_sym_4538 · (exp (ad L ℂ a))) = exp (aux_sym_2682 a)
  wt : ∀ (P P' : aux_sym_5046 n ℂ) a x (q : ℂ[X]) h, P' * P = 1 → P * diagonal a * P' ∈ AuxNs2478 L → ad L ℂ h = P * diagonal x * P' →
    (∀ J : Fin k → Fin n, q.eval (∏ s, a (J s)) = ∑ s, x (J s)) → aeval (R.map (aux_sym_4538 · (P * diagonal a * P'))) q = aux_sym_2682 h
  top : (k : ℂ) ∈ spectrum ℂ (aux_sym_2682 μ) ∧ ∀ x, aux_sym_8878 L x → (ad L ℂ x ^ 2).trace = (ad L ℂ μ ^ 2).trace → (k : ℂ) ∈ spectrum ℂ (aux_sym_2682 x) →
    aux_sym_8668 (aux_sym_1028 L ℂ) μ x
end

def complexDef_259 : Prop := ∀ (n p : ℕ) [Fact p.Prime] (j : ℚ_[p] →+* ℂ) (a : aux_sym_5046 n ℤ_[p]), (∀ i i', (2 * p : ℤ_[p]) ∣ (a - 1) i i') → auxDef_6585 (auxDef_268 j a)
def auxDef_12293 : Prop := ∀ (n p : ℕ) [Fact p.Prime] (j : ℚ_[p] →+* ℂ) (𝒮 : Set (aux_sym_5046 n ℤ_[p])) (Q : aux_sym_7951 n ℂ), (∀ a ∈ 𝒮, aux_sym_4538 Q (auxDef_268 j a) = 0) →
  (∀ a, (∀ m : ℕ, ∃ b ∈ 𝒮, ∀ i i', (p : ℤ_[p]) ^ m ∣ a i i' - b i i') → aux_sym_4538 Q (auxDef_268 j a) = 0) ∧
  ∀ Θ, (∀ Q', (∀ a ∈ 𝒮, ev (RingHom.id _) Q' (aux_decl_331 a) = 0) → auxDef_7023 j Q' Θ) → ∀ t : ℂ, aux_sym_4538 Q (exp (t • Θ)) = 0
def complexDef_494 : Prop := ∀ (n : ℕ) (Φ : ℕ ⊕ ℕ → MvPolynomial (Fin n) ℂ) (𝔞 : Ideal (MvPolynomial (Fin n) ℂ)) (c : ℕ ⊕ ℕ → ℂ),
  (∀ j, Φ (.inl j) = ∑ i, .X i ^ j) → (∀ F, MvPolynomial.aeval Φ F ∈ 𝔞 → MvPolynomial.eval c F = 0) →
  ∃ x, (∀ f ∈ 𝔞, MvPolynomial.eval x f = 0) ∧ ∀ s, MvPolynomial.eval x (Φ s) = c s
def auxDef_2013 : Prop := ∀ r (A : Matrix (Fin r) (Fin r) ℤ), Lie.aux_sym_7490 A → ¬ (Aᵀ = A ∧ 2 ≤ r) → ∃ μ₀, ∀ μ, Lie.auxDef_4564 A μ → μ ≠ 0 → Lie.aux_sym_5425 A μ μ₀

def complexDef_425 : Prop := ∀ D : AuxStruct54, (∀ g ∈ AuxNs2478 D.L, AuxNs120 D.L g ∧ g⁻¹ ∈ AuxNs2478 D.L ∧ ∀ x, aux_sym_8878 D.L x → aux_sym_8668 (aux_sym_1028 D.L ℂ) x (g *ᵥ x)) ∧
  (∀ y ∈ D.X, aux_sym_8878 D.L (aux_sym_255 y) ∧ aux_sym_8668 (aux_sym_1028 D.L ℂ) (aux_sym_255 D.y₀) (aux_sym_255 y)) ∧ ∀ x x', aux_sym_8668 (aux_sym_1028 D.L ℂ) x x' → aux_sym_8668 (aux_sym_1028 D.L ℂ) x' x ∧ (aux_sym_8878 D.L x → aux_sym_8878 D.L x')
def auxDef_380 : Prop := ∀ (D : AuxStruct54) μ, aux_sym_8878 D.L μ → ∃ k d R aux_sym_2682, aux_sym_8586 D.L μ k (d := d) R aux_sym_2682
def auxDef_13513 : Prop := ∀ (D : AuxStruct54) g, AuxNs120 D.L g → auxDef_6585 g → g ∈ AuxNs2478 D.L
def auxDef_6581 : Prop := ∀ (D : AuxStruct54) (d : ℕ) (aux_sym_2682 : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_5046 d ℂ) x x', (∀ a b, aux_sym_2682 (aux_sym_1028 D.L ℂ a b) = aux_sym_2682 a * aux_sym_2682 b - aux_sym_2682 b * aux_sym_2682 a) →
  (∀ Q, AuxNs2111.AuxNs262 D Q → MvPolynomial.aeval x Q = MvPolynomial.aeval x' Q) → ∀ t : ℂ, (exp (t • aux_sym_2682 x)).trace = (exp (t • aux_sym_2682 x')).trace
def matrixLinearMapComplexDef_9 : Prop := ∀ (D D' : AuxStruct54) α, (∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) → Function.Injective α.mulVec →
  Top.AuxNs781 D' (LinearMap.range α.mulVecLin) → ∃ β : Matrix (Fin D.n) (Fin D'.n) ℂ, β * aux_decl_38 α = 1 ∧
    ∀ x, β * ad D'.L ℂ x = ad D.L ℂ (β *ᵥ x) * β
def auxDef_6783 : Prop := ∀ (D : AuxStruct54) E r A (P : Lie.AuxNs2409 D.L D.y₀ E (r := r) A ⊤), ¬ (Aᵀ = A ∧ 2 ≤ r) → ∀ x x', aux_sym_8878 D.L x → aux_sym_8878 D.L x' →
  (∀ σ, aux_sym_4529 D.L P.e P.f σ x ↔ aux_sym_4529 D.L P.e P.f σ x') → aux_sym_8668 (aux_sym_1028 D.L ℂ) x x'
def auxDef_13544 : Prop := aux_sym_3199.complexDef_83 → complexDef_425 → auxDef_2013 → auxDef_6783
def matrixSubmoduleComplexDef_8 : Prop := ∀ (D : AuxStruct54) E r A (P : Lie.AuxNs2409 D.L D.y₀ E (r := r) A ⊤), Lie.aux_sym_3590 E → D.y₀ ≠ 0 → Lie.Ab A (Set.range P.μ) →
  ∃ (D' : AuxStruct54) (α : _), Top.aux_sym_10258 D D' α 0 ∧ Function.Injective α.mulVec ∧ Nonempty (Top.AuxStruct28 D' E) ∧ Lie.AuxNs46 D'.L ∧
    (∀ σ, ∃ K : Submodule ℂ (aux_sym_3583 D'.n ℂ), (∀ x, ∀ y ∈ K, aux_sym_1028 D'.L ℂ x y ∈ K) ∧ ∀ a, aux_decl_38 α *ᵥ a ∈ K ↔ aux_sym_4529 D.L P.e P.f σ a) ∧
    ∀ c, ad D'.L ℂ c * aux_decl_38 α = 0 → (∀ b, ad D'.L ℂ b * aux_decl_38 α = 0 → aux_sym_1028 D'.L ℂ c b = 0) → c = 0
def matrixComplexDef_88 (D D' : AuxStruct54) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := ∀ x h h', aux_sym_8878 D'.L (aux_decl_38 α *ᵥ x) → aux_sym_8668 (aux_sym_1028 D'.L ℂ) (aux_decl_38 α *ᵥ x) h' →
  ad D'.L ℂ h' * aux_decl_38 α = aux_decl_38 α * ad D.L ℂ h → (∀ b, ad D'.L ℂ b * aux_decl_38 α = 0 → aux_sym_1028 D'.L ℂ h' b = 0) → aux_sym_8668 (aux_sym_1028 D.L ℂ) x h
def auxDef_7185 : Prop := ∀ D : AuxStruct54, D.AuxNs458 ⊤ D.y₀ → ∃ D' α U₀, D.Hom D' α ∧ Function.Injective α.mulVec ∧ Top.AuxNs3660 D' U₀ ∧
  (∀ x, α *ᵥ x ∈ U₀) ∧ matrixComplexDef_88 D D' α
def auxDef_4512 : Prop := Lie.aux_sym_8163 → Lie.auxDef_10986 → Lie.matrixDef_312 → Top.auxDef_10264 → Top.AuxStruct134 → complexDef_425 → matrixLinearMapComplexDef_9 → auxDef_6783 → matrixSubmoduleComplexDef_8 → auxDef_7185

def matrixLinearMapDef_19 : Prop := (∀ (D : AuxStruct54) U y, D.AuxNs458 U y → ∃ (D₁ : AuxStruct54) (α : _), aux_sym_2902.aux_sym_3505 D₁ D ⊤ α D₁.y₀ y ∧ Function.Injective α.mulVec ∧
    U = LinearMap.range α.mulVecLin) ∧ ∀ (D₁ D : AuxStruct54) (C₁ : D₁.AuxNs171) (C : D.AuxNs171) α y₁ y, aux_sym_2902.aux_sym_3505 D₁ D ⊤ α y₁ y →
  (∀ σ u₁ u, C₁.AuxNs1714 σ y₁ y₁ u₁ → C.AuxNs1714 σ y y u → aux_sym_5838 u₁ u α α) ∧
  ∀ k, (Function.Injective α.mulVec → C.AuxStruct101 k y → ∃ k', k ≤ k' ∧ C₁.AuxStruct101 k' y₁) ∧
    (D₁.Hom D α → y = aux_sym_4062 α *ᵥ y₁ → C₁.AuxStruct101 k y₁ → ∃ k', k ≤ k' ∧ C.AuxStruct101 k' y)
def auxDef_191 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) k y (l : ℕ) [Fact l.Prime], C.AuxStruct101 k y → ∃ ρ : (ℂ ≃+* ℂ) → aux_sym_5046 D.n ℤ_[l],
  (∀ σ, aux_sym_34 k σ → (∀ a, aux_sym_7954 C σ y y a ↔ a = ρ σ) ∧ AuxNs120 D.L (ρ σ) ∧ (∀ i : ℕ, ρ (σ ^ i) = ρ σ ^ i) ∧
    ∀ u, C.AuxNs1714 σ y y u → ∀ j i i', (l : ℤ_[l]) ^ j ∣ ρ σ i i' - u (l ^ j) i i') ∧
  ∀ (k' : Top.aux_sym_6424) (r m : ℕ) σ, FiniteDimensional ℚ k' → k ≤ k' → 0 < r → aux_sym_34 k' σ → ∃ (q : ℕ) (v : AuxNs5604 q), ¬ q ∣ r ∧ One v k' ∧
    ∀ i i', (l : ℤ_[l]) ^ m ∣ ρ σ i i' - ρ v.σ i i'
def complexDef_511 (S : aux_sym_10109) : Prop := ∀ D, Top.auxDef_13952 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∀ y k, AuxNs2521.aux_sym_10453 D r₀ y → (S.C D).AuxStruct101 k y →
  ∃ (c r : ℕ) (k' : Top.aux_sym_6424), 0 < r ∧ FiniteDimensional ℚ k' ∧ ∀ q (v : AuxNs5604 q), ¬ q ∣ r → One v k' → ∃ (e N : ℕ) (δ : aux_sym_5046 D.n ℚ),
    0 < e ∧ 0 < N ∧ AuxNs120 D.L (aux_decl_38 δ) ∧ (minpoly ℚ δ).Separable ∧ (∀ b ∈ aux_sym_638 δ, ‖b‖ = 1 ∧ IsIntegral ℤ (q ^ c * b)) ∧
    ∀ (l : ℕ) [Fact l.Prime] (j : ℚ_[l] →+* ℂ) a, l ≠ q → aux_sym_7954 (S.C D) v.σ y y a → ∃ W ∈ AuxNs2478 D.L, W * aux_decl_38 δ ^ e = auxDef_268 j a ^ N * W
def auxDef_9054 : Prop := aux_sym_2902.aux_sym_3388 → AuxNs5964.detNormAevalDef → AuxNs5964.auxDef_5734 → AuxNs5964.auxDef_1748 → complexDef_259 → auxDef_13513 → ∀ S, AuxNs2424.auxDef_591 S → complexDef_511 S
def auxDef_5481 (S : aux_sym_10109) : Prop := ∀ D, Top.auxDef_13952 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∀ y k, AuxNs2521.aux_sym_10453 D r₀ y → (S.C D).AuxStruct101 k y →
  ∀ (l : ℕ) [Fact l.Prime] (j : ℚ_[l] →+* ℂ), ∃ h, aux_sym_8668 (aux_sym_1028 D.L ℂ) (aux_sym_255 y) h ∧ ∀ Q,
    (∀ σ a, aux_sym_34 k σ → aux_sym_7954 (S.C D) σ y y a → aux_sym_4538 Q (auxDef_268 j a) = 0) → ∀ z, z ≠ 0 → aux_sym_4538 Q (aux_decl_54 (ad D.L ℂ h) z) = 0
def auxDef_2986 : Prop := AuxNs5964.auxDef_5734 → AuxNs5964.polyPrimeComplexDef_3 → complexDef_259 → auxDef_12293 → complexDef_494 → complexDef_425 → auxDef_380 → auxDef_13513 → auxDef_6581 → auxDef_191 → ∀ S, complexDef_511 S → mvpolyAevalDef_98 S → auxDef_5481 S
def submoduleRingHomPrimeDef (S : aux_sym_10109) : Prop := ∀ D y k, (S.C D).AuxStruct101 k y → ∀ (l : ℕ) [Fact l.Prime] (j : ℚ_[l] →+* ℂ), ∃ (s : ℕ) (Z : Fin s → aux_sym_3583 D.n ℂ)
  (g : aux_sym_5046 D.n ℂ), (∀ i, Z i ∈ Submodule.span ℂ (aux_sym_135 '' (aux_sym_4713 (D.aux_decl_364 y) : Set (aux_sym_3583 D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
  g = (List.ofFn fun i => D.e2 (Z i)).prod ∧ ∀ (A : aux_sym_5046 D.n ℚ) (Q : aux_sym_7951 D.n ℂ), (∀ a, A *ᵥ a ∈ D.aux_sym_1508 (D.aux_decl_364 y)) →
    (∀ σ a, aux_sym_34 k σ → aux_sym_7954 (S.C D) σ y y a → aux_sym_4538 Q (auxDef_268 j a * aux_decl_38 A) = 0) →
    ∀ z : ℂ, z ≠ 0 → aux_sym_4538 Q (g * (1 + (z - 1) • D.aux_sym_68 y + (z⁻¹ - 1) • D.pm y) * g⁻¹ * aux_decl_38 A) = 0
def auxDef_7204 : Prop := aux_sym_2902.auxDef_11408 → aux_sym_2902.aux_sym_3388 → auxDef_10135 → AuxNs2521.primeDef_121 → complexDef_425 → matrixLinearMapDef_19 → auxDef_191 → auxDef_7185 → ∀ S, auxDef_5481 S → submoduleRingHomPrimeDef S
def auxDef_7382 : Prop := ∀ S, submoduleRingHomPrimeDef S → AuxNs2521.mvpolySubmoduleComplexDef_9 S

end aux_sym_6671.aux_sym_10769
