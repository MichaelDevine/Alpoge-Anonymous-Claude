import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1342
open Matrix Finset
abbrev IsMvpolyPolyEqPred104 (r : ℕ) := Fin r → ℤ
abbrev CombinatoricsGraphNs978 (ι : Type) := Matrix ι ι ℂ

section
variable {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (IsMvpolyPolyEqPred104 r)) (ϖ : IsMvpolyPolyEqPred104 r)
def ArtinGaloisNs2632 (I : Finset (Fin r)) (v : IsMvpolyPolyEqPred104 r) : Prop := v ⬝ᵥ A *ᵥ v = 2 ∧ ∀ i ∉ I, v i = 0
def IsPolynomialRingsIffPred48 (I : Finset (Fin r)) (v : IsMvpolyPolyEqPred104 r) : ℤ := ∑ i ∈ Iᶜ, v i
def IsTensorLiouvilleEqPred (I : Finset (Fin r)) : Prop := 2 ≤ #I ∧ ∀ S ⊆ I, S.Nonempty → (∀ i ∈ S, ∀ j ∈ I, A i j ≠ 0 → j ∈ S) → S = I
def wt (m : IsMvpolyPolyEqPred104 r) : IsMvpolyPolyEqPred104 r := ϖ - m ᵥ* A
structure CoreArithmeticNs3552 (I : Finset (Fin r)) (I' : Fin 2 → Finset (Fin r)) (β : Finset (IsMvpolyPolyEqPred104 r)) : Prop where
  sub : ∀ i, I' i ⊆ I ∧ IsTensorLiouvilleEqPred A (I' i)
  IsAbsExistsPred256 : ∀ b ∈ β, ArtinGaloisNs2632 A I b ∧ (∀ μ ∈ 𝓜, b ⬝ᵥ μ = 0) ∧ (∀ i, Odd (IsPolynomialRingsIffPred48 (I' i) b)) ∧ ∀ b' ∈ β, b ≠ b' → b ⬝ᵥ A *ᵥ b' = 0
  core_arithmetic_eq_of_matrix_lem_476 : ∀ i v, ∀ μ ∈ 𝓜, ArtinGaloisNs2632 A I v → v ⬝ᵥ μ ≠ 0 → Even (IsPolynomialRingsIffPred48 (I' i) v) → ArtinGaloisNs2632 A (I' i) v
  tr : ∀ v, ∀ μ ∈ 𝓜, ArtinGaloisNs2632 A I v → v ⬝ᵥ μ ≠ 0 → (∀ b ∈ β, v ⬝ᵥ A *ᵥ b = 0) → ∃ i, Even (IsPolynomialRingsIffPred48 (I' i) v)
  nd : ∀ i, ∃ μ ∈ 𝓜, (∃ j ∈ I' i, μ j ≠ 0) ∧ ∀ u u', u = 0 ∨ ArtinGaloisNs2632 A I u → u' = 0 ∨ ArtinGaloisNs2632 A I u' →
    (∀ j ∈ I' i, (A *ᵥ u) j = (A *ᵥ u') j) → u ⬝ᵥ μ = u' ⬝ᵥ μ
structure MatrixLinearNs2862 (s : Finset (IsMvpolyPolyEqPred104 r)) (col : Finset (Fin r)) : Prop where
  sym : Aᵀ = A
  two : ∀ i, A i i = 2
  neg : ∀ i j, i ≠ j → A i j ≤ 0
  pos : ∀ v : IsMvpolyPolyEqPred104 r, v ≠ 0 → 0 < v ⬝ᵥ A *ᵥ v
  con : IsTensorLiouvilleEqPred A univ
  z : 0 ∈ s ∧ ϖ ≠ 0
  norm_le_lem_972 : ∀ m ∈ s, ∀ i, m + Pi.single i (wt A ϖ m i) ∈ s
  IsMvpolyPolyCardExistsPred10 : ∀ m ∈ s, ∀ i, |wt A ϖ m i| ≤ 1
  deriv_norm_integral_le_lem_2 : ∀ m ∈ s, m ≠ 0 → ∃ i, wt A ϖ m i = -1
  col : ∀ i j, i ≠ j → A i j ≠ 0 → (i ∈ col ↔ j ∉ col)
def Std {n : ℕ} (g : Fin n → Fin r) (k : Fin (n + 1)) (m : IsMvpolyPolyEqPred104 r) : Prop :=
  ∀ i, wt A ϖ m (g i) = (if i.castSucc = k then 1 else 0) - if i.succ = k then 1 else 0
structure CoreArithmeticNs812 (s : Finset (IsMvpolyPolyEqPred104 r)) (I' : Finset (Fin r)) (π : ℤ) {n : ℕ} (g : Fin n → Fin r) : Prop where
  matrix_linear_le_lem_378 : A.submatrix g g = CartanMatrix.A n ∧ 2 ≤ n ∧ ∀ i, g i ∈ I'
  ex : ∃ m ∈ s, Even (IsPolynomialRingsIffPred48 I' m + π) ∧ Std A ϖ g 0 m
  sep : ∀ m ∈ s, ∀ m' ∈ s, (∀ j ∈ I', wt A ϖ m j = wt A ϖ m' j) → Even (IsPolynomialRingsIffPred48 I' m + IsPolynomialRingsIffPred48 I' m')
  iso : ∀ μ ∈ 𝓜, ∀ m ∈ s, ∀ m' ∈ s, Even (IsPolynomialRingsIffPred48 I' m + π) → Even (IsPolynomialRingsIffPred48 I' m' + π) → Std A ϖ g 0 m → Std A ϖ g 0 m' →
    m ⬝ᵥ μ = m' ⬝ᵥ μ
structure IsPolynomialRingsExistsPred124 (s : Finset (IsMvpolyPolyEqPred104 r)) (col : Finset (Fin r)) (I' : Fin 2 → Finset (Fin r)) (β : Finset (IsMvpolyPolyEqPred104 r)) (π : Fin 2 → ℤ) :
    Prop where
  ws : MatrixLinearNs2862 A ϖ s col
  matrix_linear_le_lem_368 : CoreArithmeticNs3552 A 𝓜 univ I' β
  mu : ∀ μ ∈ 𝓜, (∀ v, ArtinGaloisNs2632 A univ v → |v ⬝ᵥ μ| ≤ 1) ∧ ∃ n, ∀ i, ∀ m ∈ s, Even (IsPolynomialRingsIffPred48 (I' i) m + π i) → m ⬝ᵥ μ = n ∨ m ⬝ᵥ μ = n + 1
  cd : #{m ∈ s | Even (IsPolynomialRingsIffPred48 (I' 0) m + π 0)} = #{m ∈ s | Even (IsPolynomialRingsIffPred48 (I' 1) m + π 1)}
  pr : ∃ o N, 0 < N ∧ ∀ i, o ∈ I' i ∧ #{m ∈ s | Even (IsPolynomialRingsIffPred48 (I' i) m + π i) ∧ wt A ϖ m o = 1} = N
  cr : (I' 0 = I' 1 ∧ π 0 = π 1 ∧ 2 * #{m ∈ s | Even (IsPolynomialRingsIffPred48 (I' 0) m + π 0)} ≠ #s) ∨ ∀ m ∈ s, ∀ m' ∈ s,
    (∀ b ∈ β, b ⬝ᵥ wt A ϖ m = 0 ∧ b ⬝ᵥ wt A ϖ m' = 0) → (∀ i, Even (IsPolynomialRingsIffPred48 (I' i) m + IsPolynomialRingsIffPred48 (I' i) m')) → m = m'
  sum_eq_lem_2258 : ∀ i, ∃ (n : ℕ) (g : Fin n → Fin r) (β' : Finset (IsMvpolyPolyEqPred104 r)), CoreArithmeticNs3552 A 𝓜 (I' i) (fun _ => univ.image g) β' ∧
    CoreArithmeticNs812 A 𝓜 ϖ s (I' i) (π i) g
def AbelianHeightsNs136 : Prop := ∃ ϖ s col I' β π, IsPolynomialRingsExistsPred124 A 𝓜 ϖ s col I' β π

variable (s : Finset (IsMvpolyPolyEqPred104 r)) (col : Finset (Fin r))
def sumDef_8 (v m : IsMvpolyPolyEqPred104 r) : ℂ := (-1) ^ ∑ i ∈ col, v i * (wt A ϖ m i - 1)
def zmodDef_102 (v : IsMvpolyPolyEqPred104 r) : CombinatoricsGraphNs978 s := of fun p q => if q.1 = p.1 + v then sumDef_8 A ϖ col v p else 0
def complexAnalyticDef_6 (I : Finset (Fin r)) : Submodule ℂ (CombinatoricsGraphNs978 s) :=
  Submodule.span ℂ (zmodDef_102 A ϖ s col '' {v | ArtinGaloisNs2632 A I v} ∪ (fun i => diagonal fun p : s => (wt A ϖ p i : ℂ)) '' I)
def CoreArithmeticNs3786 (I : Finset (Fin r)) (π : ℤ) : Finset s := {p | Even (IsPolynomialRingsIffPred48 I p.1 + π)}
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (E : IntermediateField ℚ ℂ) (h : ι → ℂ) {T : Type} (ν : T → ι → ℤ)
  (𝔪 h_submodule_hyp_14 : Submodule ℂ (CombinatoricsGraphNs978 ι))
def IsMatrixMemPred10 {a b : Type} (X : Matrix a b ℂ) : Prop := ∀ p q, X p q ∈ E
def matrix_linear_le_lem_12 (ν : ι → ℤ) : CombinatoricsGraphNs978 ι := diagonal fun p => (ν p : ℂ)
def idealSumDef (U : Finset ι) : CombinatoricsGraphNs978 ι := diagonal fun p => if p ∈ U then 1 else 0
def absMeasurableDef (U : Finset ι) : CombinatoricsGraphNs978 ι := diagonal fun p => if p ∈ U then -1 else 1
def AbelianHeightsNs16 (X : CombinatoricsGraphNs978 ι) (W : Submodule ℂ (CombinatoricsGraphNs978 ι)) : Prop := ∀ Z ∈ W, X * Z - Z * X ∈ W
def MatrixLinearNs2128 (ν : ι → ℤ) (X : CombinatoricsGraphNs978 ι) : Prop := ∀ p q, X p q ≠ 0 → (ν q - ν p) ^ 2 = 1
def CoreArithmeticNs782 (C : CombinatoricsGraphNs978 ι) : Prop := ∀ X ∈ 𝔪, C * X = X * C
structure CoreArithmeticNs3798 : Prop where
  lie : ∀ X ∈ 𝔪, AbelianHeightsNs16 X 𝔪
  ne : ∃ X ∈ 𝔪, ¬ CoreArithmeticNs782 𝔪 X
  min : ∀ W ≤ 𝔪, (∀ X ∈ 𝔪, AbelianHeightsNs16 X W) → W = ⊥ ∨ W = 𝔪
structure IsPolynomialRingsEqZeroPred (K K' : CombinatoricsGraphNs978 ι) : Prop where
  inv : K * K' = 1 ∧ IsMatrixMemPred10 E K ∧ IsMatrixMemPred10 E K' ∧ Kᴴ * diagonal h * K = diagonal h
  polynomialRingsDef_124 : ∀ σ, K * matrix_linear_le_lem_12 (ν σ) = matrix_linear_le_lem_12 (ν σ) * K
  matrix_linear_prop_lem_2132 : ∀ X ∈ 𝔪, K * X * K' ∈ 𝔪 ∧ K' * X * K ∈ 𝔪
structure ConvexMeasureSitesNs (U : Finset ι) : Prop where
  convexMeasureDef_652 : IsPolynomialRingsEqZeroPred E h ν 𝔪 (absMeasurableDef U) (absMeasurableDef U)
  matrix_linear_le_lem_2338 : CoreArithmeticNs3798 h_submodule_hyp_14 ∧ h_submodule_hyp_14 ≤ 𝔪 ∧ CoreArithmeticNs782 h_submodule_hyp_14 (idealSumDef U)
  core_arithmetic_eq_of_matrix_lem_476 : ∀ σ, ∀ X ∈ 𝔪, MatrixLinearNs2128 (ν σ) X → idealSumDef U * X = X * idealSumDef U → X ∈ h_submodule_hyp_14
  nd : ∃ σ, ∀ W ≤ 𝔪, (∀ X ∈ h_submodule_hyp_14, MatrixLinearNs2128 (ν σ) X → AbelianHeightsNs16 X W) → AbelianHeightsNs16 (matrix_linear_le_lem_12 (ν σ)) W
  gen : ∃ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℤ) (e : Fin k → CombinatoricsGraphNs978 ι) (c : Fin k → ℂ) (μ : T → Fin k → ℤ), 2 ≤ k ∧ Bᵀ = B ∧
    B.PosDef ∧ (∀ S : Set (Fin k), S.Nonempty → (∀ i ∈ S, ∀ j, B i j ≠ 0 → j ∈ S) → S = Set.univ) ∧ (∃ σ, μ σ ≠ 0) ∧
    (∀ i, B i i = 2 ∧ e i ≠ 0 ∧ IsMatrixMemPred10 E (e i) ∧ (e i)ᴴ * diagonal h + c i • (diagonal h * (e i)ᵀ) = 0 ∧
      (∀ σ, e i * matrix_linear_le_lem_12 (ν σ) - matrix_linear_le_lem_12 (ν σ) * e i = μ σ i • e i) ∧ ∀ j, (i ≠ j → B i j ≤ 0 ∧ e i * (e j)ᵀ = (e j)ᵀ * e i) ∧
        (e j * (e j)ᵀ - (e j)ᵀ * e j) * e i - e i * (e j * (e j)ᵀ - (e j)ᵀ * e j) = B i j • e i) ∧
    IsLeast {W : Submodule ℂ (CombinatoricsGraphNs978 ι) | (∀ X ∈ W, AbelianHeightsNs16 X W) ∧ ∀ i, e i ∈ W ∧ (e i)ᵀ ∈ W} h_submodule_hyp_14
def zmodDef_386 (U : Fin 2 → Finset ι) (K K' : CombinatoricsGraphNs978 ι) : Prop := ∀ σ, ∀ X ∈ 𝔪, MatrixLinearNs2128 (ν σ) X → absMeasurableDef (U 0) * X = -(X * absMeasurableDef (U 0)) →
  absMeasurableDef (U 1) * (K' * X * K) = -(K' * X * K * absMeasurableDef (U 1)) → X = 0
def ArtinGaloisNs842 (U : Fin 2 → Finset ι) (K' : CombinatoricsGraphNs978 ι) : Prop := #(U 0) = #(U 1) ∧ ∀ V : Fin 2 → Finset ι,
  (∀ i, V i = U i ∨ (V i = (U i)ᶜ ∧ #(V i) = #(U i))) → #(U 0) ≤ (idealSumDef (V 1) * K' * idealSumDef (V 0)).rank + 1
structure CoreArithmeticNs1252 (h_submodule_hyp_28 : Submodule ℂ (CombinatoricsGraphNs978 ι)) (U U' : Finset ι) : Prop where
  sub : U' ⊆ U ∧ CoreArithmeticNs782 h_submodule_hyp_28 (idealSumDef U') ∧ (∀ C, CoreArithmeticNs782 h_submodule_hyp_14 C → C * idealSumDef U' = idealSumDef U' * C) ∧ ∀ X ∈ h_submodule_hyp_28, X * idealSumDef U' = 0 → X = 0
  iso : ∀ σ C, CoreArithmeticNs782 h_submodule_hyp_28 C → idealSumDef U' * C * idealSumDef U' * matrix_linear_le_lem_12 (ν σ) = matrix_linear_le_lem_12 (ν σ) * (idealSumDef U' * C * idealSumDef U')
  ext : ∃ Ψ : Matrix ι ι (MvPolynomial (ι × ι) ℤ), let G := fun g : CombinatoricsGraphNs978 ι => Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)
    G 1 = 1 ∧ ∀ g : CombinatoricsGraphNs978 ι, g * (1 - idealSumDef U') = 1 - idealSumDef U' → (∀ C, CoreArithmeticNs782 h_submodule_hyp_28 C → idealSumDef U' * C * idealSumDef U' * g = g * (idealSumDef U' * C * idealSumDef U')) →
      g.det = 1 → (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → G g * idealSumDef U' = g * idealSumDef U' ∧
        (∀ C, CoreArithmeticNs782 h_submodule_hyp_28 C → C * G g = G g * C) ∧ (∀ W : Submodule ℂ (CombinatoricsGraphNs978 ι), (∀ X ∈ h_submodule_hyp_28, AbelianHeightsNs16 X W) → ∃ G', G' * G g = 1 ∧
          ∀ X ∈ W, G g * X * G' ∈ W) ∧ ∀ g', g'ᵀ * diagonal h * g = diagonal h → (G g')ᵀ * diagonal h * G g = diagonal h
end

def IsPolynomialRingsPropPred60 (P : ∀ {r : ℕ} (_ : Matrix (Fin r) (Fin r) ℤ) (_ : Set (IsMvpolyPolyEqPred104 r)) (_ : IsMvpolyPolyEqPred104 r) (s : Finset (IsMvpolyPolyEqPred104 r)),
    IntermediateField ℚ ℂ → (s → ℂ) → ((ℂ ≃+* ℂ) → s → ℤ) → (Finset (Fin r) → Submodule ℂ (CombinatoricsGraphNs978 s)) → Prop) : Prop :=
  ∀ r A ϖ s col (E : IntermediateField ℚ ℂ) (η : Fin r → ℝ) (μ : (ℂ ≃+* ℂ) → IsMvpolyPolyEqPred104 r), MatrixLinearNs2862 A ϖ s col →
    (∀ i, (η i : ℂ) ∈ E ∧ 0 < η i * (-1) ^ μ (.refl ℂ) i) → (∀ σ v, ArtinGaloisNs2632 A univ v → |v ⬝ᵥ μ σ| ≤ 1) →
    P A (Set.range μ) ϖ s E (fun p => ∏ i, (η i : ℂ) ^ p.1 i) (fun σ p => p.1 ⬝ᵥ μ σ) (complexAnalyticDef_6 A ϖ s col)
def CanonicalHeights : Prop := IsPolynomialRingsPropPred60 fun A 𝓜 ϖ s E h ν 𝔪 => CoreArithmeticNs3798 (𝔪 univ) ∧ (∀ C, CoreArithmeticNs782 (𝔪 univ) C → ∃ c : ℂ, C = c • 1) ∧
  (∀ (U : Finset s) C, (∀ X ∈ 𝔪 univ, X * idealSumDef U = idealSumDef U * X → C * X = X * C) → C * idealSumDef U = idealSumDef U * C) ∧ ∀ I I' β, CoreArithmeticNs3552 A 𝓜 I I' β →
    ∀ i π, ConvexMeasureSitesNs E h ν (𝔪 I) (𝔪 (I' i)) (CoreArithmeticNs3786 s (I' i) π) ∧ ∀ o ∈ I' i, ∀ X ∈ 𝔪 (I' i),
      (X * X * idealSumDef (CoreArithmeticNs3786 s (I' i) π)).trace * #{m ∈ s | wt A ϖ m o = 1} =
        (X * X).trace * #{m ∈ s | Even (IsPolynomialRingsIffPred48 (I' i) m + π) ∧ wt A ϖ m o = 1}
def IsMatrixLinearExistsPred534 : Prop := IsPolynomialRingsPropPred60 fun A 𝓜 ϖ s E h ν 𝔪 => ∀ I I' β π, CoreArithmeticNs3552 A 𝓜 I I' β → ∃ K K', (∀ I₁, I ⊆ I₁ → IsPolynomialRingsEqZeroPred E h ν (𝔪 I₁) K K') ∧
  (∀ C, CoreArithmeticNs782 (𝔪 I) C → C * K = K * C) ∧ zmodDef_386 ν (𝔪 I) (fun i => CoreArithmeticNs3786 s (I' i) (π i)) K K' ∧
  ∀ col, IsPolynomialRingsExistsPred124 A 𝓜 ϖ s col I' β π → ArtinGaloisNs842 (fun i => CoreArithmeticNs3786 s (I' i) (π i)) K'
def IsSubmoduleAbsExistsPred60 : Prop := IsPolynomialRingsPropPred60 fun A 𝓜 ϖ s _ h ν 𝔪 => ∀ I' π n (g : Fin n → _), CoreArithmeticNs812 A 𝓜 ϖ s I' π g → IsTensorLiouvilleEqPred A (univ.image g) →
  ∃ U', CoreArithmeticNs1252 h ν (𝔪 I') (𝔪 (univ.image g)) (CoreArithmeticNs3786 s I' π) U'

end PureShimura.MatrixLinearNs1342
