import Proofs.PolynomialRings.UniformBoundsCoreArithmeticNs812

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open IntermediateField GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Submodule Set
open Fintype (card)
open DynamicalSetting (ArtinGaloisStruct462)
section IsCombinatoricsGraphIffPred16
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ]
def MatrixLinearNs556 (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ) (m : ℕ) (w : ∀ O : ValuationSubring K, O.ValueGroup) (g : K) : Prop :=
  ∀ O, MatrixLinearRingNs4 k O → ∀ π, MatrixLinearNs1134 O π → ArtinGaloisNs1958 D O m (g * π ^ (m - m ⌈/⌉ μ O)) (w O)
def IsPolynomialRingsEqPred564 (D : σ → Derivation k K K) (m : ℕ) (g : K) : Prop := MatrixLinearNs556 D (fun _ => m) m (fun _ => 1) g
def CoreArithmeticNs1276 (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ) : Prop := ∀ n (x : Fin n → K), ∃ m > 0, ∃ g ≠ 0, ∀ a ∈ insert 1 (range x), MatrixLinearNs556 D μ m (fun _ => 1) (g * a) ∧ IsPolynomialRingsEqPred564 D m (g * a)
def IsMatrixDetProdExistsPred2 (y : σ → K) (D : σ → K → K) {M n : ℕ} (x : Fin M → K) (m : ℕ) (s : Fin n → K) {b l : ℕ} (X : Fin b → K) (e : Fin b → Fin l → K) (h : Fin b → σ → K) (N : ℕ) : Prop :=
  insert 1 (range y) ⊆ range x ∧ (∀ i, X i ≠ 0 ∧ X i ∈ range x ∧ (∀ j, X i * e i j ∈ range x) ∧ ∃ o, s o ≠ 0 ∧ (∀ j, X i * s j / s o ∈ range x) ∧
    s o = (∏ j, e i j) * ((Matrix.of fun a c => D a (h i c)).det / ∏ c, h i c) ^ m) ∧ coreArithmeticDef_62 k x ^ (l + 2 + N) ≤ coreArithmeticDef_62 k (X ^ (l + 2)) * coreArithmeticDef_62 k x ^ N
end IsCombinatoricsGraphIffPred16
abbrev PolynomialRingsNs654 (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] := ∀ (I L : Type) [Field L] [Algebra Ω L], (I → R →ₐ[Ω] L) → ValuationSubring L → ℕ
section
variable (k : Type) {Ω R L κ τ I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] (μ : PolynomialRingsNs654 Ω R) (t : τ → Ω) (y : κ → R)
def PolynomialRingsNs654.mvpoly_poly_eq_lem : ValuationSubring R → ℕ := μ Unit R fun _ => .id Ω R
def IsPolynomialRingsEqPred186 [Algebra Ω L] [Fintype I] [DecidableEq I] [Algebra k L] (ι : I → R →ₐ[Ω] L) (m c : ℕ) {l : ℕ} (b : Fin l → Ω) (g : L) : Prop :=
  ∀ D, ArtinGaloisNs1316 (k := k) (Z t y ι) D → MatrixLinearNs556 D (μ I L ι) m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) g
structure WittSubspaceNs1120 [Algebra k Ω] (D : κ → Derivation Ω R R) : Prop where
  inv : ∀ (I I' L L' : Type) [Field L] [Algebra Ω L] [Field L'] [Algebra Ω L'] [Fintype I] (ι : I → R →ₐ[Ω] L) (e : I' ≃ I) (α : L ≃ₐ[Ω] L') O, MatrixLinearDefsNs2 ι →
    μ I' L' (fun i => (α : L →ₐ[Ω] L').comp (ι (e i))) O = μ I L ι (O.comap (α : L →+* L'))
  fin : ∃ (n : ℕ) (x : Fin n → R), ∀ O, MatrixLinearRingNs4 Ω O → (∀ i, x i ∈ O) → μ.mvpoly_poly_eq_lem O = 1
  matrix_linear_mem_of_mvpoly_poly_lem_134 : CoreArithmeticNs1276 D μ.mvpoly_poly_eq_lem
  IsCoeffAbsExistsPred4 : ∀ m > 0, ∀ n (g : Fin n → R), (∀ i, MatrixLinearNs556 D μ.mvpoly_poly_eq_lem m (fun _ => 1) (g i) ∧ IsPolynomialRingsEqPred564 D m (g i)) → ∃ (l : ℕ) (b : Fin l → Ω),
    ∀ (I : Type) [Fintype I] [DecidableEq I], ∃ c, IsMatrixLinearPropPred30 k Ω R I fun _ _ _ _ _ ι => ∀ J : I → Fin n, IsPolynomialRingsEqPred186 k μ t y ι m c b (∏ i, ι i (g (J i)))
end
def IsPolynomialRingsPropPred60 (k : Type) [Field k] (p : ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ], (τ → Ω) → (κ → R) → (κ → Derivation Ω R R) → PolynomialRingsNs654 Ω R → Prop) : Prop :=
  ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    t y D μ, ArtinGaloisNs k Ω → IsTranscendenceBasis k t → ArtinGaloisNs1316 y D → CoreArithmeticNs184 Ω R → WittSubspaceNs1120 k μ t y D → p Ω R τ κ t y D μ
def IsSubmoduleIffPred4 : Prop := IsMatrixLinearEqPred1128 fun k K _ _ _ _ _ _ _ D => ∀ μ m w, (∃ U : Submodule k K, ∀ g, g ∈ U ↔ MatrixLinearNs556 D μ m w g) ∧ (∀ g, ArtinGaloisNs636 D m w g → MatrixLinearNs556 D μ m w g) ∧
  ∀ g, MatrixLinearNs556 D μ m w g → (∀ m' w' g', MatrixLinearNs556 D μ m' w' g' → MatrixLinearNs556 D μ (m + m') (fun O => w O * w' O) (g * g')) ∧ (∀ w' μ', (∀ O, w O ≤ w' O ∧ (μ' O = 0 ∨ 0 < μ O ∧ μ O ≤ μ' O)) → MatrixLinearNs556 D μ' m w' g) ∧
    ∀ n (x : Fin n → K), (∀ O, MatrixLinearRingNs4 k O → (∀ i, x i ∈ O) → μ O = 1) → ArtinGaloisNs636 D m (fun O => w O * ht x O ^ m) g
def IsProdExistsPred8 : Prop := IsMatrixLinearEqPred1128 fun F K κ _ _ _ _ _ _ D => ∀ m > 0, ∀ s ≠ 0, IsPolynomialRingsEqPred564 D m s → ∀ O : ValuationSubring K, Over F O → ∃ (l : ℕ) (e : Fin l → K) (h : κ → K),
  (∀ j, e j ∈ O) ∧ (∀ i, ∃ A : Fin l → ℤ, h i = ∏ j, e j ^ A j) ∧ s = (∏ j, e j) * (IsDerivExistsPred14 D h / ∏ c, h c) ^ m
def IsPolynomialRingsExistsPred424 : Prop := IsMatrixLinearEqPred1128 fun F K κ _ _ _ _ _ y D => ∀ m > 0, ∀ n (s : Fin n → K), s ≠ 0 → (∀ i, IsPolynomialRingsEqPred564 D m (s i)) → IsSubmoduleAbsExistsPred18 F (range s) →
  ∃ (M b l N c : ℕ) (x : Fin M → K) (X : Fin b → K) (e : Fin b → Fin l → K) (h : Fin b → κ → K) (θ : K), IsMatrixDetProdExistsPred2 (k := F) y (D ·) x m s X e h N ∧ adjoin F (range x) = ⊤ ∧
    θ ≠ 0 ∧ 0 < c ∧ (∀ i, θ * x i ∈ coreArithmeticDef_62 F s ^ c) ∧ ∀ i, ∀ d ≠ (0 : K), ∃ (P : MvPolynomial κ F) (γ : κ →₀ ℕ) (A B : ℕ), γ ∈ P.support ∧
      X i ^ A * (∏ j, e i j) ^ B * (MvPolynomial.aeval (h i) P / (d * ∏ a, h i a ^ γ a)) ∈ coreArithmeticDef_62 F x ^ A
def IsSubmoduleExistsPred64 : Prop := MatrixLinearStruct36 fun Ω R _ _ _ => ∀ M (x : Fin M → R), ∀ θ ≠ (0 : R), 1 ∈ range x → adjoin Ω (range x) = ⊤ → ∀ (τ : Type) [Fintype τ] (δ : τ → Derivation ℤ R R) (V : Submodule Ω R) ρ,
  (∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) → V.FG → ∃ c : ℕ, ∃ d ≠ (0 : R), ∀ l : ℕ, ∃ K : ℕ → Submodule Ω R, Chain2 (δ ·) V K ρ ∧
    (∀ i ≤ ρ, K i ≤ span Ω {θ ^ l} * coreArithmeticDef_62 Ω x ^ c) ∧ θ ^ l * d ∈ K 0
def IsPolynomialRingsExistsPred366 : Prop := IsPolynomialRingsPropPred60 ArtinGaloisStruct462 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), IsArtinGaloisExistsPred242 Ω ψ ∧ (∀ i, MatrixLinearNs556 D μ.mvpoly_poly_eq_lem m (fun _ => 1) (ψ i)) ∧
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), IsMatrixLinearPropPred30 ArtinGaloisStruct462 Ω R (Λ × Fin r) fun _ _ _ _ _ ι => IsPolynomialRingsEqPred186 ArtinGaloisStruct462 μ t y ι m c b (g • matrix_linear_le_of_matrix_lem_2 ψ ι)
def IsSumProdExistsPred12 : Prop := IsPolynomialRingsPropPred60 ArtinGaloisStruct462 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), (∀ i, MatrixLinearNs556 D μ.mvpoly_poly_eq_lem m (fun _ => 1) (ψ i)) ∧
  ∀ n, IsMatrixLinearPropPred30 ArtinGaloisStruct462 Ω R (Fin n) fun _ _ _ _ _ ι => ∃ a : (Fin n → Fin r) → Ω, IsPolynomialRingsEqPred186 ArtinGaloisStruct462 μ t y ι m c b (∑ J, a J • ∏ i, ι i (ψ (J i))) ∧ ∑ J, a J • ∏ i, ψ (J i) ≠ 0
end UniformBounds
