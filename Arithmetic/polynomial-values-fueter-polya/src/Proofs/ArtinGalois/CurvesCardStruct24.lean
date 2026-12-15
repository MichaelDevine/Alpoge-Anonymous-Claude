module
public import Proofs.ArtinGalois.CurvesArtinGaloisKernel
public import Proofs.ArtinGalois.CurvesTableMatrixSum28

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128 Finset

section h_step_hyp_13360
variable (G : ℕ → ℕ)

def CardStruct24 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K)
  (P₀ : F[X][X]) (y : K) (g k : ℕ) (H₀ H : ℝ) (q : 𝓑.WittSubspaceNs16 → points_2 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (j : 𝓑.WittSubspaceNs16 ↪ M), Sized2 𝓑 P₀ y g H₀ → H₀ ≤ H → (∀ b, WittSubspaceSystemNs 𝓑 y H (q b)) →
    SchemesCurvesNs390 𝓑 q → Nonempty 𝓑.WittSubspaceNs16 → Fintype.card M ≤ g →
    ∃ (n : ℕ) (Φ : Fin n → K) (Λ : Finset K) (𝒰 : Finset P.L) (S : Finset F) (Ξ : M → Finset P.L)
      (h : M → P.L) (r N : ℕ) (B : Set (points_2 F K)),
      n + 𝒰.card ≤ G (g + k) ∧ (∀ f, CoreArithmeticNs42 F 𝓑.t y (G (g + k)) (G (g + k) * (1 + H)) (Φ f)) ∧
      Λ.card ≤ G g ∧ (∀ f ∈ Λ, (∃ f', Φ f' = f) ∧ CoreArithmeticNs42 F 𝓑.t y (G g) (G g * (1 + H)) f) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ QuotOfSize (G (g + k)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
      (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰 ∧ u ∈ P.core_arithmetic_prop_lem_12 {.inr i}) ∧
      (∀ i, h i ∈ 𝒰) ∧ 0 < r ∧
      0 < N ∧ N ≤ 2 ^ G (g + k) ∧ B.encard ≤ G g ∧
      ∀ (x : M → points_2 F K) (z : CoreArithmeticNs62 P.L F), (∀ i, x i ∉ B ∧ WittSubspaceSystemNs 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        ArtinGaloisStruct94 P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
        ∃ (c : 𝓑.WittSubspaceNs16 → F) (m : 𝓑.WittSubspaceNs16 → ℕ) (e : 𝓑.WittSubspaceNs16 → 𝓑.WittSubspaceNs16 → ℕ),
        (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.WittSubspaceNs16 * m a) ∧ ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
          (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) → (∀ i, 0 < μ i) →
          (∀ ν : ℝ, 1 ≤ ν → (∀ s ∈ S, w s ≤ ν) → (∀ i, ∀ f ∈ Λ, w (value_2 (x i) f) ≤ ν) → (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤
              max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) * μ i ^ r * ν ^ ((r : ℝ) / (k + 1))) ∧
            ((∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) → ∀ a i,
              w (c a * z.val (combinatoricsGraphDef_376 P j a i) ^ m a) ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) *
                ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1))))) ∧
          (IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) → w (N : F) = 1 →
            (∀ i a, w (z.val (suppCoeffDef P (.inr i) a)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤ μ i ^ r) ∧ ∀ a b, w (c a * z.val (matrixDef_28 P j a b) ^ m a) ≤
              ∏ b', μ (j b') ^ e a b')

end h_step_hyp_13360

def IsArtinGaloisEqPred344 : Prop := ProdStruct14 → Arithmetic2.AbelianHeightsRootsNs.Frame.Local2.FinPlaceFinrankLogStruct4 → IsPolynomialRingsLePred138 → MatrixLinearStruct262 → ArtinGaloisStruct440 →
  MatrixLinearFlowNs → LinIndepSubmoduleBijStruct → LinIndepMatrixDetStruct6 → MatrixDetCardStruct6 → MvpolyPolyCardStruct24 → ∀ G G', Lift G G' → IsConvexMeasureExistsPred98 G →
    CardStruct60 G → MvpolyPolyCardStruct4 G → CardCoeffStruct G → CardStruct114 G → MvpolyPolyCardStruct32 G → CardStruct24 G'

def IsArtinGaloisEqPred530 : Prop := Arithmetic2.AbelianHeightsRootsNs.Frame.Local2.InfPlaceFinPlaceLogStruct4 →
  Arithmetic2.AbelianHeightsRootsNs.Frame.Local2.FinPlaceFinrankLogStruct4 → Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.CoreArithmeticNs336 → Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.CoreArithmeticNs3978 →
  Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.CoreArithmeticNs2608 → Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.SumStruct96 → Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.InfPlaceFinPlaceStruct4 → ArtinGaloisKernelNs2 → ProdStruct14 → IsArtinGaloisEqPred1584 → IsArtinGaloisEqPred344 →
    IsArtinGaloisEqPred1926 → IsArtinGaloisEqPred1070


section h_step_hyp_55058
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : CombinatoricsGraphNs10 F K}

open Classical in
def mvpolyPolyDef_1290 (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)) (z : CoreArithmeticNs62 P.L F) (D₀ D₁ : ℕ) :
    Finset (MvPolynomial 𝓑.WittSubspaceNs16 F) :=
  ((Finset.range (Fintype.card 𝓑.WittSubspaceNs16 + 1)) ×ˢ (Finset.Icc D₀ D₁)).image fun p =>
    absZmodDef_42 z (mvpolyPolyDef_744 P p.1 p.2) ^ (D₁.factorial ^ 2 / p.2 ^ 2)
end h_step_hyp_55058

def ArtinGaloisStruct18 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : CombinatoricsGraphNs10 F K) (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.WittSubspaceNs16 → points_2 F K)
  (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)) (z : CoreArithmeticNs62 P.L F), Sized2 𝓑 P₀ y g H → (∀ j, WittSubspaceSystemNs 𝓑 y H (q j)) →
    SchemesCurvesNs390 𝓑 q → ArtinGaloisStruct94 P z (Sum.elim q Empty.elim) → 1 ≤ D₀ →
      SchemesCurvesNs554 ⊥ ((G (g + D₀)).factorial ^ 2) (mvpolyPolyDef_1290 P z D₀ (G (g + D₀)))

def IsArtinGaloisEqPred1460 : Prop := MatrixLinearFlowNs → ∀ G : ℕ → ℕ, MvpolyPolyCardStruct4 G → ArtinGaloisStruct18 G

def IsMvpolyPolyCardLePred34 : Prop := MatrixDetCardStruct6 → MvpolyPolyCardStruct24 → ∀ (F M J A : Type) [Field F] [CharZero F]
  [Fintype J] (L : ℕ) (S : IsSubadditiveTensorNorm F M L) (wt : J → M → ℤ) (u : J → A → F) (H : MvPolynomial A F) (ρ : ℝ)
  (l n p : ℕ), (mvpolyPolyDerivDef_50 u H).support.card ≤ 2 ^ n →
    (∀ β, (mvpolyPolyDerivDef_50 u H).coeff β ∈ S.V (β.sum fun j k => k • wt j) ρ l) →
      ∀ β, (mvpolyPolyDerivDef_50 u (H ^ p)).coeff β ∈ S.V (β.sum fun j k => k • wt j) (p * ρ) (p * (l + n))

def IsProdIffPred2 : Prop := SchemesCurvesNs258 → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : CombinatoricsGraphNs10 F K) (q : 𝓑.WittSubspaceNs16 → points_2 F K) (M : Type) [DecidableEq M] [Fintype M] (x : M → points_2 F K)
  (Γ : Finset K) (L : ℕ) (S : IsSubadditiveTensorNorm F M L) (w : AbsoluteValue F ℝ) (μ : M → ℝ) (ν θ : ℝ),
    (∀ i, 0 < μ i) → 1 ≤ ν → 1 ≤ θ → (∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ i ^ α i) * ν ^ ρ) →
    (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) →
    (∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ w (value_2 (x i) f) ≤ ν ∧ ∀ m < L, 𝓑.D^[m] f ≠ 0 →
      value_2 (x i) (𝓑.D^[m] f) ≠ 0 ∧ w (value_2 (x i) (𝓑.D^[m + 1] f) / value_2 (x i) (𝓑.D^[m] f)) ≤ μ i) →
    (∀ i (c : F), (∃ l ≠ i, c = value_2 (x l) 𝓑.t) ∨ (∃ j, c = value_2 (q j) 𝓑.t) ∨
      (∃ e ≤ Fintype.card 𝓑.WittSubspaceNs16, c = (e : ℕ)) → value_2 (x i) 𝓑.t ≠ c ∧ w (value_2 (x i) 𝓑.t - c)⁻¹ ≤ μ i) →
      ArtinGaloisStruct170 𝓑 q x Γ S

def ArtinGaloisStruct142 : Prop := ∀ (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ) (L l : ℕ),
  (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) → ∃ θ : ℝ, 1 ≤ θ ∧ (IsNonarchimedean w ∨ 2 ≤ θ) ∧
    (∀ j : ℕ, j ≤ L → w (j : F)⁻¹ ≤ θ) ∧
      θ ^ l ≤ max 1 (w ((2 ^ l * L.factorial ^ l : ℕ) : F)) * max 1 (w ((2 ^ l * L.factorial ^ l : ℕ) : F)⁻¹)

def IsMatrixDetExistsPred34 : Prop := SchemesCurvesNs258 → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : CombinatoricsGraphNs10 F K) (y : K) (H : ℝ) (q : 𝓑.WittSubspaceNs16 → points_2 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (j : 𝓑.WittSubspaceNs16 ↪ M) (x : M → points_2 F K) (z : CoreArithmeticNs62 P.L F),
    (∀ i, WittSubspaceSystemNs 𝓑 y H (x i)) → ArtinGaloisStruct94 P z (Sum.elim q x) →
    (Matrix.of fun b c => value_2 (x (j c)) (𝓑.s b)).det ≠ 0 →
      ∃ v : Basis 𝓑.WittSubspaceNs16 F (𝓑.WittSubspaceNs16 → F), (∀ b, v b = fun a => value_2 (x (j b)) (𝓑.s a)) ∧
        (∀ a b, matrixDef_28 P j a b ∈ z.A ∧ z.val (matrixDef_28 P j a b) = v.repr (Pi.single b 1) a) ∧
        ∀ a i, combinatoricsGraphDef_376 P j a i ∈ z.A ∧ z.val (combinatoricsGraphDef_376 P j a i) = v.repr (fun b => value_2 (x i) (𝓑.s b)) a

def MvpolyPolyCardStruct12 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : CombinatoricsGraphNs10 F K) (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.WittSubspaceNs16 → points_2 F K) (M : Type)
  [Fintype M] [DecidableEq M] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (i : M), Sized2 𝓑 P₀ y g H →
    (∀ j, WittSubspaceSystemNs 𝓑 y H (q j)) → SchemesCurvesNs390 𝓑 q → Nonempty 𝓑.WittSubspaceNs16 → 1 ≤ D₀ → ∃ e ≤ Fintype.card 𝓑.WittSubspaceNs16, ∃ D, D₀ ≤ D ∧
      D ≤ G (g + D₀) ∧ MvPolynomial.aeval (fun a => suppCoeffDef P (.inr i) a) (mvpolyPolyDef_744 P e D) ≠ 0

def IsArtinGaloisEqPred1370 : Prop := SchemesCurvesNs258 → MatrixLinearFlowNs → ArtinGaloisStruct440 → MatrixLinearStruct262 → ArtinGaloisInjectiveNs2 →
  ArtinGaloisStruct144 → ∀ G : ℕ → ℕ, MvpolyPolyCardStruct4 G → MvpolyPolyCardStruct12 G

def MvpolyPolyCardStruct6 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : CombinatoricsGraphNs10 F K) (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.WittSubspaceNs16 → points_2 F K)
  (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)) (z : CoreArithmeticNs62 P.L F), Sized2 𝓑 P₀ y g H → (∀ j, WittSubspaceSystemNs 𝓑 y H (q j)) →
    SchemesCurvesNs390 𝓑 q → ArtinGaloisStruct94 P z (Sum.elim q Empty.elim) → Nonempty 𝓑.WittSubspaceNs16 → 1 ≤ D₀ →
      ∃ e ≤ Fintype.card 𝓑.WittSubspaceNs16, ∃ D, D₀ ≤ D ∧ D ≤ G (g + D₀) ∧
        MvPolynomial.aeval 𝓑.s (absZmodDef_42 z (mvpolyPolyDef_744 P e D)) ≠ 0

def IsArtinGaloisEqPred1954 : Prop := SchemesCurvesNs258 → MatrixLinearFlowNs → ∀ G : ℕ → ℕ, MvpolyPolyCardStruct4 G →
  MvpolyPolyCardStruct6 G

def CardStruct8 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : CombinatoricsGraphNs10 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.WittSubspaceNs16 → points_2 F K)
  (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)) (z : CoreArithmeticNs62 P.L F), Sized2 𝓑 P₀ y g H → (∀ j, WittSubspaceSystemNs 𝓑 y H (q j)) →
    SchemesCurvesNs390 𝓑 q → ArtinGaloisStruct94 P z (Sum.elim q Empty.elim) →
      ∃ S : Finset F, S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
        ∀ (w : AbsoluteValue F ℝ) (L : ℕ), IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) →
          w (L.factorial : F) = 1 → ∀ e ≤ Fintype.card 𝓑.WittSubspaceNs16, ∀ (D : ℕ) β, 4 * D ≤ L →
            w ((absZmodDef_42 z (mvpolyPolyDef_744 P e D)).coeff β) ≤ 1

def IsArtinGaloisEqPred42 : Prop := SchemesCurvesNs258 → MatrixLinearFlowNs → ∀ G G' : ℕ → ℕ, Lift G G' → IsConvexMeasureExistsPred98 G →
  CardStruct8 G'

def IsArtinGaloisEqPred1392 : Prop := SchemesCurvesNs258 → ArtinGaloisInjectiveNs2 → ArtinGaloisStruct144 → IsArtinGaloisEqPred1460 →
  IsMvpolyPolyCardLePred34 → IsProdIffPred2 → ArtinGaloisStruct142 → IsMatrixDetExistsPred34 → IsArtinGaloisEqPred1370 →
    IsArtinGaloisEqPred42 → IsArtinGaloisEqPred344

end Corollaries.Curves
