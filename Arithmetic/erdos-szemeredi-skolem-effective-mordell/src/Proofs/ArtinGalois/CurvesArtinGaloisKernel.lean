module
public import Proofs.ArtinGalois.CurvesSchemesCurvesNs258
public import Proofs.CoreArithmetic.CoreArithmeticNs2000CoreArithmeticNs336
public import Proofs.WittSubspace.CoreArithmeticNs2000InfPlaceFin
public import Proofs.WittSubspace.Local2InfPlaceFin

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128 Finset

open Classical in
def ArtinGaloisKernelNs2 : Prop := WittSubspaceStruct124 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  MatrixLinearNs232 k K → ∀ 𝓑 : CombinatoricsGraphNs10 k K, 𝓑.Smooth2 → ∀ (M : Type) [Fintype M] [DecidableEq M]
    (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (j : 𝓑.WittSubspaceNs16 ↪ M) (o : M) (a₀ a₁ : 𝓑.WittSubspaceNs16), o ∉ Set.range j → a₀ ≠ a₁ →
    ∀ (h_step_hyp_6744 : M → Finset P.L) (h_step_hyp_29174 h_step_hyp_61210 : Finset K),
    (∀ i, ∀ u ∈ h_step_hyp_6744 i, u ∈ P.core_arithmetic_prop_lem_12 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0) →
    (∀ u ∈ h_step_hyp_29174, 𝓑.D u ≠ 0) → (∀ u ∈ h_step_hyp_61210, 𝓑.D u ≠ 0) → ∃ Ξ h_step_hyp_16826 : M → Finset P.L,
      CoreArithmeticNs3920 (P.pd ∘ Sum.inr) Ξ ∧ CoreArithmeticNs3920 (P.pd ∘ Sum.inr) h_step_hyp_16826 ∧
      (∀ i, h_step_hyp_6744 i ∪ (h_step_hyp_29174 ∪ h_step_hyp_61210).map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ⊆ Ξ i ∩ h_step_hyp_16826 i) ∧
      (∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ h_step_hyp_16826 i) ∧
      (∀ i ∉ insert o (Set.range j), artin_galois_eq_lem_56 P j o a₀ a₁ i ∈ Ξ i) ∧
      ∀ i, ∀ u ∈ Ξ i ∪ h_step_hyp_16826 i, u ∈ h_step_hyp_6744 i ∨ (∃ f ∈ h_step_hyp_29174 ∪ h_step_hyp_61210, u = P.x (.inr i) f) ∨
        (∃ l, l ≠ i ∧ u = P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∨
          (i ∉ insert o (Set.range j) ∧ u = artin_galois_eq_lem_56 P j o a₀ a₁ i)

def ProdStruct14 : Prop := ∀ (F M : Type) [Field F] [CharZero F] [Fintype M] (L : ℕ) (w : AbsoluteValue F ℝ)
  (μ : M → ℝ) (ν θ : ℝ), (∀ i, 0 < μ i) → 1 ≤ ν → 1 ≤ θ → (IsNonarchimedean w ∨ 2 ≤ θ) →
    (∀ j : ℕ, j ≤ L → w (j : F)⁻¹ ≤ θ) →
      ∃ S : IsSubadditiveTensorNorm F M L, ∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ i ^ α i) * ν ^ ρ

variable (G : ℕ → ℕ)

def CardStruct20 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H₀ H : ℝ) (q : 𝓑.WittSubspaceNs16 → points_2 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (j : 𝓑.WittSubspaceNs16 ↪ M) (o : M) (a₀ a₁ : 𝓑.WittSubspaceNs16), Sized2 𝓑 P₀ y g H₀ → H₀ ≤ H →
    (∀ b, WittSubspaceSystemNs 𝓑 y H (q b)) → SchemesCurvesNs390 𝓑 q → Fintype.card M ≤ g → o ∉ Set.range j → a₀ ≠ a₁ →
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L) (B : Set (points_2 F K)),
      n + 𝒰.card ≤ G g ∧ (∀ f, CoreArithmeticNs42 F 𝓑.t y (G g) (G g * (1 + H₀)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ QuotOfSize (G g) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧ B.encard ≤ G g ∧
      ∀ (x : M → points_2 F K) (z : CoreArithmeticNs62 P.L F), (∀ i, x i ∉ B ∧ WittSubspaceSystemNs 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        ArtinGaloisStruct94 P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
          (Matrix.of fun b c => value_2 (x (j c)) (𝓑.s b)).det ≠ 0 ∧ (∀ a, z.val (combinatoricsGraphDef_376 P j a o) ≠ 0) ∧
          ∀ i ∉ insert o (Set.range j), z.val (combinatoricsGraphDef_376 P j a₀ i) ≠ 0 ∧ z.val (MatrixLinearNs108 P j o a₀ a₁ i) ≠ 0 ∧
            ∀ i' ∉ insert o (Set.range j), i ≠ i' → z.val (artin_galois_eq_lem_56 P j o a₀ a₁ i) ≠ z.val (artin_galois_eq_lem_56 P j o a₀ a₁ i')

def CardStruct130 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K)
  (P₀ : F[X][X]) (y : K) (g k : ℕ) (H₀ H : ℝ) (q : 𝓑.WittSubspaceNs16 → points_2 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (j : 𝓑.WittSubspaceNs16 ↪ M), Sized2 𝓑 P₀ y g H₀ → H₀ ≤ H → (∀ b, WittSubspaceSystemNs 𝓑 y H (q b)) →
    SchemesCurvesNs390 𝓑 q → Fintype.card M ≤ g →
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L) (S : Finset F) (Ξ : M → Finset P.L) (c : 𝓑.WittSubspaceNs16 → F)
      (h : M → P.L) (m : 𝓑.WittSubspaceNs16 → ℕ) (e : 𝓑.WittSubspaceNs16 → 𝓑.WittSubspaceNs16 → ℕ) (r N : ℕ) (B : Set (points_2 F K)),
      n + 𝒰.card ≤ G (g + k) ∧ (∀ f, CoreArithmeticNs42 F 𝓑.t y (G (g + k)) (G (g + k) * (1 + H)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ QuotOfSize (G (g + k)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
      (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰 ∧ u ∈ P.core_arithmetic_prop_lem_12 {.inr i}) ∧
      (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.WittSubspaceNs16 * m a) ∧ (∀ i, h i ∈ 𝒰) ∧ 0 < r ∧
      0 < N ∧ N ≤ 2 ^ G (g + k) ∧ B.encard ≤ G g ∧
      ∀ (x : M → points_2 F K) (z : CoreArithmeticNs62 P.L F), (∀ i, x i ∉ B ∧ WittSubspaceSystemNs 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        ArtinGaloisStruct94 P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) → ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
          (∀ i, 0 < μ i) →
          (∀ ν : ℝ, 1 ≤ ν → (∀ s ∈ S, w s ≤ ν) → (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤
              max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) * μ i ^ r * ν ^ ((r : ℝ) / (k + 1))) ∧
            ((∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) → ∀ a i,
              w (c a * z.val (combinatoricsGraphDef_376 P j a i) ^ m a) ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) *
                ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1))))) ∧
          (IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) → w (N : F) = 1 →
            (∀ i a, w (z.val (suppCoeffDef P (.inr i) a)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤ μ i ^ r) ∧ ∀ a b, w (c a * z.val (matrixDef_28 P j a b) ^ m a) ≤
              ∏ b', μ (j b') ^ e a b')

def CardNcardStruct4 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H₀ : ℝ), Sized2 𝓑 P₀ y g H₀ → 2 ≤ genus F K →
    ∃ (h_step_hyp_29174 : Finset K) (S₀ : Finset F) (B : Set (points_2 F K)), h_step_hyp_29174.card + S₀.card ≤ G g ∧
      (∀ u ∈ h_step_hyp_29174, 𝓑.D u ≠ 0 ∧ CoreArithmeticNs42 F 𝓑.t y (G g) (G g * (1 + H₀)) u) ∧ (∀ s ∈ S₀, s ≠ 0 ∧ ht s ≤ G g * (1 + H₀)) ∧
      B.encard ≤ G g ∧ ∀ (L : Type) [Field L] [Algebra F L] (D : Derivation F L L) (ι : K →ₐ[F] L)
        (z : CoreArithmeticNs62 L F) (O : points_2 F K) (S : Finset L) (E : ℝ), O ∉ B →
        (∀ f ∈ O.1, ι f ∈ z.A ∧ z.val (ι f) = value_2 O f) →
        (∀ s : F, algebraMap F L s ∈ z.A ∧ z.val (algebraMap F L s) = s) → (∀ f, D (ι f) = ι (𝓑.D f)) →
        (∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) → (∀ u ∈ h_step_hyp_29174, u ∈ O.1 ∧ 𝓑.D u ∈ O.1 ∧ value_2 O u ≠ 0) →
        (∀ s ∈ S₀, algebraMap F L s ∈ S) → 0 ≤ E →
        ConvexMeasurePermNs (fun _ : Unit => D) z S (fun _ => h_step_hyp_29174.map ⟨ι, ι.injective⟩) E →
          ht (value_2 O 𝓑.t) + ht (value_2 O y) ≤ G g * (1 + H₀ + E)

def IsArtinGaloisEqPred1584 : Prop := IsPolynomialRingsLePred138 → CombinatoricsGraphNs518 → SchemesCurvesNs258 → LinIndepMatrixDetStruct6 → WittSubspaceStruct124 →
  ∀ G G', Lift G G' → IsConvexMeasureExistsPred98 G → CardStruct20 G'

def IsArtinGaloisEqPred1446 : Prop := ProdStruct14 → Arithmetic2.AbelianHeightsRootsNs.Frame.Local2.FinPlaceFinrankLogStruct4 → IsPolynomialRingsLePred138 → MatrixLinearStruct262 → ArtinGaloisStruct440 →
  MatrixLinearFlowNs → LinIndepSubmoduleBijStruct → LinIndepMatrixDetStruct6 → MatrixDetCardStruct6 → MvpolyPolyCardStruct24 → ∀ G G', Lift G G' → IsConvexMeasureExistsPred98 G →
    CardStruct60 G → MvpolyPolyCardStruct4 G → CardCoeffStruct G → CardStruct114 G → MvpolyPolyCardStruct32 G → CardStruct130 G'

def IsArtinGaloisEqPred1926 : Prop := IsPolynomialRingsLePred138 → SchemesCurvesNs258 → LinIndepSubmoduleBijStruct → ∀ G G', Lift G G' → IsConvexMeasureExistsPred98 G → CardStruct60 G →
  CardNcardStruct4 G'

def IsArtinGaloisEqPred506 : Prop := Arithmetic2.AbelianHeightsRootsNs.Frame.Local2.InfPlaceFinPlaceLogStruct4 →
  Arithmetic2.AbelianHeightsRootsNs.Frame.Local2.FinPlaceFinrankLogStruct4 → Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.CoreArithmeticNs336 → Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.CoreArithmeticNs3978 →
  Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.CoreArithmeticNs2608 → Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.SumStruct96 → Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.InfPlaceFinPlaceStruct4 → ArtinGaloisKernelNs2 → ProdStruct14 → IsArtinGaloisEqPred1584 → IsArtinGaloisEqPred1446 →
    IsArtinGaloisEqPred1926 → IsArtinGaloisEqPred1070

end Corollaries.Curves
