module
public import Proofs.MatrixLinear.CurvesDefsCombinatoricsGraphNs10
public import Proofs.WittSubspace.ArtinGaloisNs60Frames2

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V AbcStatement Finset

structure Base (σ : Type) : Type 1 where
  k : Type
  [field : Field k]
  [charZero : CharZero k]
  b : σ → k
  adjoin_eq : adjoin ℚ (Set.range b) = ⊤

attribute [instance] Base.field Base.charZero

section Defs
variable {k F : Type} [Field k] [Field F]

def IsTendstoExistsPred6 (z : CoreArithmeticNs62 k F) (Γ : Finset k) : Prop := (∀ g ∈ Γ, g ∈ z.A) ∧ ∀ q : ℚ, (q : k) ∈ z.A

def suppCoeffSumDef_12 (z : CoreArithmeticNs62 k F) (B : k[X]) : F[X] := ∑ j ∈ B.support, monomial j (z.val (B.coeff j))

def spec (z : CoreArithmeticNs62 k F) (G : k[X][X]) : F[X][X] := ∑ i ∈ G.support, monomial i (suppCoeffSumDef_12 z (G.coeff i))

def Over {L : Type} [Field L] [Algebra k L] (z : CoreArithmeticNs62 L F) (z₀ : CoreArithmeticNs62 k F) : Prop :=
  ∀ c ∈ z₀.A, algebraMap k L c ∈ z.A ∧ z.val (algebraMap k L c) = z₀.val c

def Birational (G G' : k[X][X]) : Prop := ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y t' y' : K),
  IsModel G t y ∧ IsModel G' t' y'

def IsInfPlaceFinPlaceLePred (w : AbsoluteValue F ℝ) (N : ℕ) (x : F) (B : ℝ) : Prop := w x ≤ N * B ∧ (IsNonarchimedean w → w x ≤ B)

def infPlaceFinPlaceFinrankDef [NumberField F] (a : InfinitePlace F → F) (b : FinitePlace F → F) : ℝ :=
  (∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ w : FinitePlace F, Real.log (w (b w))) / finrank ℚ F

def ConvexMeasurePermNs {L M : Type} [Field L] [Algebra k L] [Fintype M] [NumberField F] (D : M → Derivation k L L) (z : CoreArithmeticNs62 L F)
    (S : Finset L) (Ξ : M → Finset L) (E : ℝ) : Prop :=
  ∀ (a : M → InfinitePlace F → L) (b : M → FinitePlace F → L), (∀ i v, a i v ∈ Ξ i) → (∀ i w, b i w ∈ Ξ i) →
    (∀ w : FinitePlace F, (∀ c ∈ S, w (z.val c) = 1) → ∀ i, w (z.val (b i w)) = 1) →
      ∑ i, infPlaceFinPlaceFinrankDef (fun v => z.val (D i (a i v) / a i v)) (fun w => z.val (D i (b i w) / b i w)) ≤ E

def CoreArithmeticNs3920 {L M : Type} [Field L] [Algebra k L] (D : M → Derivation k L L) (Ξ : M → Finset L) : Prop :=
  ∃ r : M → ℕ, Function.Injective r ∧ ∀ i, ∀ u ∈ Ξ i, D i u ≠ 0 ∧ ∀ j, r i < r j → D j u = 0

variable {K : Type} [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {M : Type} [DecidableEq M]
  (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (j : 𝓑.WittSubspaceNs16 ↪ M)

def matrixDef_28 (a b : 𝓑.WittSubspaceNs16) : P.L := (Matrix.of fun b' c => suppCoeffDef P (.inr (j c)) b')⁻¹ a b

def combinatoricsGraphDef_376 (a : 𝓑.WittSubspaceNs16) (i : M) : P.L := ∑ b, matrixDef_28 P j a b * suppCoeffDef P (.inr i) b

def artin_galois_eq_lem_56 (o : M) (a₀ a : 𝓑.WittSubspaceNs16) (i : M) : P.L :=
  combinatoricsGraphDef_376 P j a i / combinatoricsGraphDef_376 P j a o / (combinatoricsGraphDef_376 P j a₀ i / combinatoricsGraphDef_376 P j a₀ o)

def MatrixLinearNs108 (o : M) (a₀ a₁ : 𝓑.WittSubspaceNs16) (i : M) : P.L := P.pd (.inr i) (artin_galois_eq_lem_56 P j o a₀ a₁ i) / combinatoricsGraphDef_376 P j a₀ i
end Defs

def CoreArithmeticNs48 : Prop := ∀ (σ : Type) [Finite σ] (Γ : (X : Base σ) → Finset X.k), ∃ (n : ℕ) (X : Fin n → Base σ),
  ∀ (F : Type) [Field F] [CharZero F] (b : σ → F), ∃ (i : Fin n) (z : CoreArithmeticNs62 (X i).k F), IsTendstoExistsPred6 z (Γ (X i)) ∧
    ∀ s, (X i).b s ∈ z.A ∧ z.val ((X i).b s) = b s

def CoreArithmeticNs24 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K)
  (D : Derivation k K K), IsModel G t y → ∀ Γ : Finset K, ∃ (Γ₀ : Finset k) (B : k[X]), B.Monic ∧
    (∀ i, B.coeff i ∈ Γ₀) ∧ ∀ (F : Type) [Field F] (z₀ : CoreArithmeticNs62 k F), IsTendstoExistsPred6 z₀ Γ₀ → ∀ t' y' : F,
      (spec z₀ G).evalEval t' y' = 0 → (suppCoeffSumDef_12 z₀ B).eval t' ≠ 0 → ∃ z : CoreArithmeticNs62 K F, IsTendstoExistsPred6 z Γ ∧ Over z z₀ ∧
        z.val t = t' ∧ z.val y = y' ∧ ∀ D' : Derivation ℤ F F, D t = 1 → (∀ c, D' (z₀.val c) = 0) →
          ∀ g ∈ Γ, D' (z.val g) = z.val (D g) * D' t'

def IsMvpolyPolyLogHeightExistsPred22 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K)
  (D : Derivation k K K), IsModel G t y → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (P : MatrixLinearDefsNs2 D ι)
    (Γ : Finset P.L), ∃ (Γ₀ : Finset k) (N : ℕ), ∀ (F : Type) [Field F] (z₀ : CoreArithmeticNs62 k F), IsTendstoExistsPred6 z₀ Γ₀ →
      ∀ T : Set (F × F), (∀ p ∈ T, (spec z₀ G).evalEval p.1 p.2 = 0) → N < (Prod.fst '' T).encard →
        ∃ z : CoreArithmeticNs62 P.L F, IsTendstoExistsPred6 z Γ ∧ Over z z₀ ∧ ∀ i, (z.val (P.x i t), z.val (P.x i y)) ∈ T

def WittSubspaceStruct268 : Prop := ∀ (k : Type) [Field k] [CharZero k] (G : k[X][X]),
  (∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K), MatrixLinearNs232 k K ∧ IsModel G t y) ∨
    ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F] (z : CoreArithmeticNs62 k F), IsTendstoExistsPred6 z Γ →
      ∀ (K : Type) [Field K] [Algebra F K] (t y : K), MatrixLinearNs232 F K → ¬ IsModel (spec z G) t y

def WittSubspaceStruct254 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K),
  MatrixLinearNs232 k K → IsModel G t y → ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F] (z : CoreArithmeticNs62 k F), IsTendstoExistsPred6 z Γ →
    ∀ (K' : Type) [Field K'] [Algebra F K'] (t' y' : K'), IsModel (spec z G) t' y' → genus F K' = genus k K

def WittSubspaceStruct : Prop := ∀ (k : Type) [Field k] [CharZero k] (G G' : k[X][X]), Birational G G' → ∃ Γ : Finset k,
  ∀ (F : Type) [Field F] (z : CoreArithmeticNs62 k F), IsTendstoExistsPred6 z Γ → ∀ (K : Type) [Field K] [Algebra F K] (t y : K),
    IsModel (spec z G) t y → ∃ t' y' : K, IsModel (spec z G') t' y'

def MvpolyPolyLogHeightStruct2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) [Fintype τ] (y : τ → K) (f : K),
  IsAlgebraic (adjoin ℚ (Set.range y)) f → ∃ (Γ : Finset K) (C : ℝ), 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 K F), IsTendstoExistsPred6 z Γ → ht (z.val f) ≤ C * (1 + ∑ i, ht (z.val (y i)))

def ArtinGaloisNs1062 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K) (n : ℕ),
  IsModel G t y → G.IsPrimitive → DegreeLe G n → ∀ (k₀ : Subfield k) (p : Fin (2 * n ^ 2 + 1) → k × k),
    Function.Injective (Prod.fst ∘ p) → (∀ i, (p i).1 ∈ k₀ ∧ (p i).2 ∈ k₀ ∧ G.evalEval (p i).1 (p i).2 = 0) →
      ∃ c : k, c ≠ 0 ∧ ∀ i j, c * (G.coeff i).coeff j ∈ k₀

def IsNcardAbsExistsPred20 : Prop := ∀ n, ∃ c : ℕ, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K), MatrixLinearNs232 k K → IsModel G t y → DegreeLe G n →
    (points_2 k K).encard ≤ c * ((Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard + 1) ∧
      (G.IsPrimitive → {p : k × k | G.evalEval p.1 p.2 = 0}.encard ≤ (points_2 k K).encard + c) ∧ genus k K ≤ c

def IsConvexMeasureExistsPred10 (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], MatrixLinearNs232 k K →
  2 ≤ genus k K → ∃ (G : k[X][X]) (t y : K), IsModel G t y ∧ DegreeLe G (n (genus k K))

def TowerConstants (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ (σ : Type) [Fintype σ] (X : Base σ), ∃ T : Finset X.k, 0 ∉ T ∧
  ∀ (K : Type) [Field K] [Algebra X.k K] (G : X.k[X][X]) (t y : K) (D : Derivation X.k K K), IsModel G t y → D t = 1 →
    ∀ (A M : Type) [Fintype A] [Fintype M] [DecidableEq A] [DecidableEq M] (P : MatrixLinearDefsNs2 D (A ⊕ M)) (S : Finset P.L)
      (Ξ : M → Finset P.L), 0 ∉ S → (∀ c ∈ T, algebraMap X.k P.L c ∈ S) → (∀ a, P.x (.inl a) t ∈ S) →
      CoreArithmeticNs3920 (P.pd ∘ Sum.inr) Ξ → ∀ ε > (0 : ℝ), ∃ Γ : Finset P.L, ∀ d ∈ 𝒟, ∃ C : ℝ,
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (z : CoreArithmeticNs62 P.L F) (H : ℝ), IsTendstoExistsPred6 z Γ → 0 ≤ H →
          (∀ s, ht (z.val (algebraMap X.k P.L (X.b s))) ≤ H) → (∀ i, ht (z.val (P.x i t)) + ht (z.val (P.x i y)) ≤ H) →
            ConvexMeasurePermNs (P.pd ∘ Sum.inr) z S Ξ (2 * ∑ c ∈ S, ht (z.val c) + ε * H + err C (Real.log |(discr F : ℝ)|) / d)

def CoreArithmeticNs166 : Prop := ∀ (σ : Type) [Fintype σ] (X : Base σ) (K : Type) [Field K] [Algebra X.k K]
  (𝓑 : CombinatoricsGraphNs10 X.k K) (y : K), MatrixLinearNs232 X.k K → 2 ≤ genus X.k K →
    ∃ (Ξ Γ : Finset K) (S : Finset X.k) (C : ℝ), (∀ u ∈ Ξ, 𝓑.D u ≠ 0) ∧ 0 ∉ S ∧ 0 ≤ C ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 K F) (E : ℝ) (S' : Finset K), IsTendstoExistsPred6 z Γ → 0 ≤ E →
        (∀ c ∈ S, algebraMap X.k K c ∈ S') → ConvexMeasurePermNs (fun _ : Unit => 𝓑.D) z S' (fun _ => Ξ) E →
          ht (z.val 𝓑.t) + ht (z.val y) ≤ C * (1 + ∑ s, ht (z.val (algebraMap X.k K (X.b s))) + E)

def WittSubspaceStruct124 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], MatrixLinearNs232 k K →
  ∀ (𝓑 : CombinatoricsGraphNs10 k K) (M : Type) [DecidableEq M] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (j : 𝓑.WittSubspaceNs16 ↪ M),
    (∀ a, ∀ i ∉ Set.range j, combinatoricsGraphDef_376 P j a i ≠ 0) ∧ ∀ o ∉ Set.range j, ∀ a₀ a₁, a₀ ≠ a₁ →
      ∀ i ∉ insert o (Set.range j), MatrixLinearNs108 P j o a₀ a₁ i ≠ 0 ∧
        ∀ i' ∉ insert o (Set.range j), i' ≠ i → P.pd (.inr i') (artin_galois_eq_lem_56 P j o a₀ a₁ i) = 0

def WittSubspaceStruct328 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], MatrixLinearNs232 k K →
  ∀ 𝓑 : CombinatoricsGraphNs10 k K, 𝓑.Smooth2 → Nonempty 𝓑.WittSubspaceNs16 → ∀ (M : Type) [Fintype M] [DecidableEq M]
    (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (j : 𝓑.WittSubspaceNs16 ↪ M), ∃ Γ₁ : Finset P.L, ∀ η > (0 : ℝ),
      ∃ (S Γ : Finset P.L) (Ξ : M → Finset P.L) (c : 𝓑.WittSubspaceNs16 → P.L) (h : M → P.L) (m : 𝓑.WittSubspaceNs16 → ℕ)
        (e : 𝓑.WittSubspaceNs16 → 𝓑.WittSubspaceNs16 → ℕ) (n N : ℕ), (∀ g ∈ S, g ∈ P.core_arithmetic_prop_lem_12 (Set.range Sum.inl)) ∧
        (∀ i, ∀ u ∈ Ξ i, u ∈ P.core_arithmetic_prop_lem_12 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0) ∧
        (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.WittSubspaceNs16 * m a) ∧ (∀ i, h i ≠ 0) ∧ 0 < n ∧
        ∀ (F : Type) [Field F] (z : CoreArithmeticNs62 P.L F), IsTendstoExistsPred6 z Γ → ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
          (∀ i, 0 < μ i) →
          (∀ ν : ℝ, 1 ≤ ν → (∀ g ∈ Γ₁, w (z.val g) ≤ ν) → (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
            (∀ i, IsInfPlaceFinPlaceLePred w N (z.val (h i)) (μ i ^ n * ν ^ (η * n))) ∧
            ((∀ i l, w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t)⁻¹) ≤ μ i) → ∀ a i,
              IsInfPlaceFinPlaceLePred w N (z.val (c a * combinatoricsGraphDef_376 P j a i ^ m a))
                ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ (η * m a)))) ∧
          (IsNonarchimedean w → (∀ g ∈ S, w (z.val g) ≤ 1) → (∀ i a, w (z.val (suppCoeffDef P (.inr i) a)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤ μ i ^ n) ∧
              ∀ a b, w (z.val (c a * matrixDef_28 P j a b ^ m a)) ≤ ∏ b', μ (j b') ^ e a b')

def WittSubspaceStruct266 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], MatrixLinearNs232 k K →
  ∀ 𝓑 : CombinatoricsGraphNs10 k K, 𝓑.Smooth2 → ∀ (M : Type) [Fintype M] [DecidableEq M] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M))
    (j : 𝓑.WittSubspaceNs16 ↪ M) (o : M) (a₀ a₁ : 𝓑.WittSubspaceNs16), o ∉ Set.range j → a₀ ≠ a₁ → ∃ (Γ₁ : Finset P.L) (C₁ : ℝ), 0 ≤ C₁ ∧
      ∀ η > (0 : ℝ), ∀ h_step_hyp_29174 : Finset K, (∀ u ∈ h_step_hyp_29174, 𝓑.D u ≠ 0) → ∃ (S₀ Γ : Finset P.L) (Ξ h_step_hyp_16826 : M → Finset P.L) (C : ℝ),
        0 ∉ S₀ ∧ (∀ g ∈ S₀, g ∈ P.core_arithmetic_prop_lem_12 (Set.range Sum.inl)) ∧ CoreArithmeticNs3920 (P.pd ∘ Sum.inr) Ξ ∧
        CoreArithmeticNs3920 (P.pd ∘ Sum.inr) h_step_hyp_16826 ∧ ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.L F) (S : Finset P.L)
          (E H : ℝ), IsTendstoExistsPred6 z Γ → S₀ ⊆ S → 0 ≤ E → 0 ≤ H → (∀ g ∈ Γ₁, ht (z.val g) ≤ H) →
          ConvexMeasurePermNs (P.pd ∘ Sum.inr) z S Ξ E → ConvexMeasurePermNs (P.pd ∘ Sum.inr) z S h_step_hyp_16826 E →
            (∀ i, ConvexMeasurePermNs (fun _ : Unit => P.pd (.inr i)) z S (fun _ => h_step_hyp_29174.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩)
              (C₁ * (E + η * H) + C)) ∧
            ∀ i i', i ∉ insert o (Set.range j) → i' ∉ insert o (Set.range j) →
              (∀ a, ht (z.val (artin_galois_eq_lem_56 P j o a₀ a i)) ≤ C₁ * (E + η * H) + C) ∧
                ht (z.val (MatrixLinearNs108 P j o a₀ a₁ i / MatrixLinearNs108 P j o a₀ a₁ i')) ≤ C₁ * (E + η * H) + C

def CardStruct38 (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], MatrixLinearNs232 k K →
  ∀ (𝓑 : CombinatoricsGraphNs10 k K) (G : k[X][X]) (y : K), 𝓑.Smooth2 → IsModel G 𝓑.t y → ∀ (M : Type) [Fintype M] [DecidableEq M]
    (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (j : 𝓑.WittSubspaceNs16 ↪ M) (o : M) (a₀ a₁ : 𝓑.WittSubspaceNs16), o ∉ Set.range j → a₀ ≠ a₁ →
    genus k K + 2 * n (genus k K) ^ 2 + 2 ≤ Fintype.card M →
      ∃ G' : P.L[X][X], Birational (G.map (mapRingHom (algebraMap k P.L))) G' ∧ DegreeLe G' (n (genus k K)) ∧
        ∀ l l', (G'.coeff l).coeff l' ∈ adjoin ℚ {g | ∃ i i' a, i ∉ insert o (Set.range j) ∧
          i' ∉ insert o (Set.range j) ∧ (g = artin_galois_eq_lem_56 P j o a₀ a i ∨ g = MatrixLinearNs108 P j o a₀ a₁ i / MatrixLinearNs108 P j o a₀ a₁ i')}

def ConvexMeasureConeNs24 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ n, ∃ (N : ℕ) (C₁ : ℝ), ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K] (G : F₀[X][X])
    (t y : K), finrank ℚ F₀ = d → MatrixLinearNs232 F K → 2 ≤ genus F K → IsModel (G.map (mapRingHom (algebraMap F₀ F))) t y →
    DegreeLe G n → (Prod.fst '' {p : F₀ × F₀ | G.evalEval p.1 p.2 = 0 ∧
      C₁ * (1 + height_2 G + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) < ht p.1 + ht p.2}).encard ≤ N

def SchemesCurvesNs38 (n : ℕ → ℕ) (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ g, 2 ≤ g → ∀ η > (0 : ℝ), ∃ (C₁ : ℝ) (N : ℕ),
  ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K]
    (G : F₀[X][X]) (t y : K) (T : Set (F₀ × F₀)) (H : ℝ), finrank ℚ F₀ = d → MatrixLinearNs232 F K → genus F K = g →
    IsModel (G.map (mapRingHom (algebraMap F₀ F))) t y → DegreeLe G (n g) → height_2 G ≤ H →
    (∀ p ∈ T, G.evalEval p.1 p.2 = 0 ∧ ht p.1 + ht p.2 ≤ H) → N < (Prod.fst '' T).encard →
      (∃ (G' : F₀[X][X]) (t' y' : K), IsModel (G'.map (mapRingHom (algebraMap F₀ F))) t' y' ∧ DegreeLe G' (n g) ∧
        height_2 G' ≤ η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C) ∧
      ∃ p ∈ T, ht p.1 + ht p.2 ≤ C₁ * height_2 G + η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C

def ArtinGaloisNs2138 : Prop :=
  (∀ d, ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (T : Set F) (H : ℝ), finrank ℚ F ≤ d → adjoin ℚ T = ⊤ →
    0 ≤ H → (∀ x ∈ T, ht x ≤ H) → Real.log |(discr F : ℝ)| ≤ c * (1 + H)) ∧
  (∀ (d : ℕ) (H : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    {x : F | ht x ≤ H}.encard ≤ B) ∧
  ∀ (F₀ F : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F) (x : F₀), ht (f x) = ht x

def IsMatrixLinearEqPred1892 : Prop := ArtinGaloisNs60.MvpolyPolyStruct220 → CoreArithmeticNs48
def IsWittSubspaceEqPred1440 : Prop := CoreArithmeticNs24 → IsMvpolyPolyLogHeightExistsPred22
def ArtinGaloisPointNs : Prop := LinIndepStruct14 → WittSubspaceStruct268
def IsWittSubspaceEqPred430 : Prop := MatrixLinearStruct164 → LinIndepSubmoduleBijStruct → CombinatoricsGraphNs30 → CoreArithmeticNs24 → WittSubspaceStruct254
def IsWittSubspaceEqPred166 : Prop := CoreArithmeticNs24 → WittSubspaceStruct
def CombinatoricsGraphNs58 : Prop := ArtinGaloisNs60.SumStruct46 → MvpolyPolyLogHeightStruct2
def IsWittSubspaceEqPred1116 : Prop := WittSubspaceNs276 → IsNcardAbsExistsPred20
def ArtinGaloisNs198 : Prop := MatrixLinearStruct164 → LinIndepSubmoduleBijStruct → ∀ n, ArtinGaloisStruct368 n → IsConvexMeasureExistsPred10 n
def IsArtinGaloisEqPred550 : Prop := AbelianHeightsStruct214 → ∀ 𝒟 err, IsLogHeightDiscrFinrankExistsPred12 𝒟 err → TowerConstants 𝒟 err
def WittSubspaceValuesNs4 : Prop := LinIndepSubmoduleBijStruct → CombinatoricsGraphNs30 → MvpolyPolyLogHeightStruct2 → CoreArithmeticNs166
def MatrixLinearWronskianNs : Prop := LinIndepSubmoduleBijStruct → LinIndepMatrixDetStruct6 → WittSubspaceStruct124
def IsWittSubspaceEqPred1200 : Prop := LinIndepSubmoduleBijStruct → LinIndepMatrixDetStruct6 → MatrixLinearFlowNs → MvpolyPolyCardStruct22 → CardStruct88 → CoeffStruct26 →
  MvpolyPolyStruct412 → CombinatoricsGraphNs612 → IsCoreArithmeticExistsPred156 → WittSubspaceStruct328
def IsWittSubspaceEqPred764 : Prop := WittSubspaceStruct124 → CombinatoricsGraphNs30 → WittSubspaceStruct328 → WittSubspaceStruct266
def IsWittSubspaceEqPred1484 : Prop := LinIndepStruct14 → LinIndepSubmoduleBijStruct → LinIndepMatrixDetStruct6 → WittSubspaceStruct124 → WittSubspaceStruct254 → ArtinGaloisNs1062 →
  ∀ n, ArtinGaloisStruct368 n → CardStruct38 n
def CardStruct22 : Prop := CoreArithmeticNs48 → WittSubspaceStruct268 → WittSubspaceStruct254 → MatrixLinearStruct164 → CoreArithmeticNs24 → CoreArithmeticNs166 → ArtinGaloisNs60.SumStruct46 →
  ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → TowerConstants 𝒟 err → ConvexMeasureConeNs24 𝒟 err
def IsMatrixLinearEqPred122 : Prop := CoreArithmeticNs48 → WittSubspaceStruct268 → WittSubspaceStruct254 → MatrixLinearStruct164 → LinIndepSubmoduleBijStruct → MatrixLinearStruct262 → ArtinGaloisInjectiveNs2 →
  IsMvpolyPolyLogHeightExistsPred22 → WittSubspaceStruct → CoreArithmeticNs166 → WittSubspaceStruct266 → ArtinGaloisNs60.SumStruct46 → ∀ n, CardStruct38 n →
    ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → TowerConstants 𝒟 err → SchemesCurvesNs38 n 𝒟 err
def IsWittSubspaceEqPred328 : Prop := IsNcardAbsExistsPred20 → ArtinGaloisNs2138 → ∀ n, IsConvexMeasureExistsPred10 n →
  (∀ d, ConvexMeasureConeNs24 {d} fun C L => C * (1 + L)) → (∀ d, SchemesCurvesNs38 n {d} fun C L => C * (1 + L)) → IsNcardExistsPred
def IsWittSubspaceEqPred1478 : Prop := IsNcardAbsExistsPred20 → ∀ n, IsConvexMeasureExistsPred10 n →
  (ConvexMeasureConeNs24 Set.univ fun C L => C * (1 + L)) → (SchemesCurvesNs38 n Set.univ fun C L => C * (1 + L)) → IsDiscrFinrankLogExistsPred10
def IsCoreArithmeticEqPred2536 : Prop := ArtinGaloisNs2138 → IsDiscrFinrankLogExistsPred10 → IsNcardExistsPred48
def ArtinGaloisNs2654 : Prop := IsNcardAbsExistsPred20 → ArtinGaloisNs2138 → ∀ n, IsConvexMeasureExistsPred10 n →
  (∀ d, ConvexMeasureConeNs24 {d} fun C L => L + C) → (∀ d, SchemesCurvesNs38 n {d} fun C L => L + C) → IsFinrankNcardExistsPred4
def CoreArithmeticNs282 : Prop := IsNcardAbsExistsPred20 → IsFinrankNcardExistsPred4 → IsFinrankNcardAbsExistsPred4

theorem core_arithmetic_prop_of_computable_lem_4 {n : ℕ → ℕ} (compare : IsNcardAbsExistsPred20) (facts : ArtinGaloisNs2138) (model : IsConvexMeasureExistsPred10 n)
    (tower : ∀ 𝒟 err, IsLogHeightDiscrFinrankExistsPred12 𝒟 err → TowerConstants 𝒟 err)
    (abs_le_lem_2164 : ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → TowerConstants 𝒟 err → ConvexMeasureConeNs24 𝒟 err)
    (key : ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → TowerConstants 𝒟 err → SchemesCurvesNs38 n 𝒟 err)
    (field : IsWittSubspaceEqPred328) (coreArithmeticDef_2430 : IsWittSubspaceEqPred1478) (IsSumExistsPred118 : IsCoreArithmeticEqPred2536) (degree : ArtinGaloisNs2654)
    (CombinatoricsGraphNs350 : CoreArithmeticNs282) : IsComputableEqPred := by
  have weak : ∀ L : ℝ, 0 ≤ L → Monotone fun C : ℝ => C * (1 + L) := fun L hL _ _ h =>
    mul_le_mul_of_nonneg_right h (by linarith)
  have core_arithmetic_eq_lem_20108 : ∀ L : ℝ, 0 ≤ L → Monotone fun C : ℝ => L + C := fun L _ _ _ h => by simpa using h
  refine ⟨fun h => field compare facts n model (fun d => abs_le_lem_2164 _ _ weak (tower _ _ (h d)))
    fun d => key _ _ weak (tower _ _ (h d)), fun h => ?_, fun h => ?_⟩
  · have hs := coreArithmeticDef_2430 compare n model (abs_le_lem_2164 _ _ weak (tower _ _ h)) (key _ _ weak (tower _ _ h))
    exact ⟨hs, IsSumExistsPred118 facts hs⟩
  · have hd := degree compare facts n model (fun d => abs_le_lem_2164 _ _ core_arithmetic_eq_lem_20108 (tower _ _ (h d)))
      fun d => key _ _ core_arithmetic_eq_lem_20108 (tower _ _ (h d))
    exact ⟨hd, CombinatoricsGraphNs350 compare hd⟩

end Corollaries.Curves
