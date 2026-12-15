import Proofs.MatrixLinear.CoreArithmeticNs2568MatrixLinearNs1928
import Proofs.ArtinGalois.XCombinatoricsGraphNs140

open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open Matrix Complex MvPolynomial
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2)
def T.IsLogCardExistsPred10 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.Sized2 PolynomialRingsNs280] (S : WittSubspaceNs1120) : Prop := ∀ D₀, ArtinGaloisNs72 D₀ → ∀ n, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D₀) (PureShimuraBounds.T.CoreArithmeticNs3798 n)) (PureShimuraBounds.T.convex_measure_le_lem_54 1) PureShimuraBounds.T.CoreArithmeticNs3798 fun c : ℕ => ∃ (r : PolynomialRingsNs280 → ℕ → ℕ)
  (z : ∀ D M, IsPolynomialRingsEqPred490 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, CoreArithmeticNs40 D M w (z D M) ((X + 2) ^ c) ∧ PolynomialRingsNs988 D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, ComplexAnalyticNs64 D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', IsPolynomialRingsNeZeroPred D' → IsMatrixPrimeNormExistsPred4 D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ CombinatoricsGraphNs186 ((X + Real.log N + 2) ^ c) d ∧ ∀ α, IsMatrixPrimeNormExistsPred4 D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.ComplexAnalyticNs154 j ∧ CoreArithmeticNs6 D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (coreArithmeticDef_224 α y)) (z D' M')
end PureShimura.CoreArithmeticNs3740
end
set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606
open Matrix Complex NumberField Filter Topology
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 Eqv ConvexMeasureSitesNs CoreArithmeticNs28 CoreArithmeticNs24)
open W (coreArithmeticDef_224 IsMatrixPrimeNormExistsPred4 IsPolynomialRingsNeZeroPred)
open CoreArithmeticNs3740 (ArtinGaloisNs72 polynomial_rings_eq_of_matrix_lem_166)
open E hiding IsDiscrPrimeValExistsPred IsFinrankNcardValLePred CardStruct2 IsAbsExistsPred96 IsArtinGaloisExistsPred26 Ext IsLinearRecurrenceEqPred48 IsMatrixLinearEqPred1140 IsMatrixLinearEqPred1910 IsLinearRecurrenceEqPred110 IsMatrixLinearEqPred332 IsFinrankSubmoduleAbsLePred MatrixLinearNs816 CoreArithmeticNs1250 ArtinGaloisJoinNs CoreArithmeticNs82
open Top (IsMvpolyPolyMvpolyExistsPred18 ArtinGaloisNs1640)
def T.IsPolynomialRingsLePred174 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.Sized2 PolynomialRingsNs280] : Prop := ∀ D D' : PolynomialRingsNs280, ArtinGaloisNs72 D → PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D) (PureShimuraBounds.T.CoreArithmeticNs3798 D')) (PureShimuraBounds.T.convex_measure_le_lem_54 8) PureShimuraBounds.T.CoreArithmeticNs3798 fun n : ℕ => ∀ j : ℕ, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D) (PureShimuraBounds.T.CoreArithmeticNs3798 D')) (PureShimuraBounds.T.CoreArithmeticNs3798 j)) (PureShimuraBounds.T.convex_measure_le_lem_54 8) PureShimuraBounds.T.CoreArithmeticNs3798 fun c : ℕ => ∀ y y' U U' t (B : ℕ) β e e' ψ (P : Polynomial ℚ),
  CoreArithmeticNs4008 D y U t B → MatrixLinearNs2246 D' U' y' → (∃ N ≤ B, D'.SchemesCurvesNs30 (coreArithmeticDef_62 D' U') N) → CoreArithmeticNs6 ψ U U' β e e' → ∃ (K : AlgClosureLoc10) (_ : NumberField K),
  Module.finrank ℚ K ≤ n ∧ ∀ p (E : ℕ) x 𝔱 δ, p.Prime → minpoly ℚ δ = P → WittSubspaceNs24 D y U t E x 𝔱 δ → MatrixLinearNs1280 ψ p E δ →
    (discr K).natAbs ≤ (B + E + 2) ^ c ∧ ∀ p' x' val_fld_846 δ' N, p'.Prime → p ≠ p' → (p * p').Coprime 3 → WittSubspaceNs24 D y U t E x' val_fld_846 δ' →
    MatrixLinearNs1280 ψ p' E δ' → IsMvpolyPolyEqZeroPred22 D K e val_fld_846 → IsLeast {N | IsMatrixExistsPred156 ψ (p * p') N} N → N ≤ (B + E + p + p' + 2) ^ c ∨
      ∃ (D₁ : PolynomialRingsNs280) (Γ : _) (M : ℕ) (A : Finset (MatrixLinearNs898 D D₁)) (𝒢 : _) (Y d R : ℕ), IsSubmoduleLogCardExistsPred Γ M A n Y ∧ MatrixLinearNs1204 Γ M A 𝒢 ∧
        M.Coprime (p * p') ∧ M ≤ N ^ c ∧
        B + E + p + p' ≤ Y ∧ d * Y ^ j < R ∧ IsSumExistsPred4 D₁ Γ {b | ∃ α ∈ A, b = coreArithmeticDef_224 α x} d ∧ PolynomialRingsNs2190 Γ M A p p' E Y R x' ∧
        ∀ (G : Type) [Group G] ρ ρ', CoreArithmeticNs42 D (G := G) ρ → ((∀ g, IsMatrixLtPred28 𝔱 (ρ g)) ∨ (∀ g, IsMatrixLtPred28 val_fld_846 (ρ g)) ∨ (CoreArithmeticNs42 D' ρ' ∧
          ∀ g, CombinatoricsGraphNs26 (ρ g) U U ∧ IsMatrixLtPred28 (prod_eq_of_matrix_sum_lem D U t) (ρ g) ∧ MatrixLinearNs806.IsMatrixMatrixExistsPred14 (ρ g) (ρ' g) U β β)) →
          ∃ G₁ : Subgroup G, G₁.index ≠ 0 ∧ G₁.index ≤ Y ∧ ∀ g ∈ G₁, (ρ g (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢
end PureShimura.PolynomialRingsNs606
end
set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606
open Matrix Complex MvPolynomial
open PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878 Eqv)
open W (coreArithmeticDef_224 IsMatrixPrimeNormExistsPred4 IsPolynomialRingsNeZeroPred CoreArithmeticNs40 CombinatoricsGraphNs186 CoreArithmeticNs86)
open CoreArithmeticNs3740 (ArtinGaloisNs72 polynomial_rings_eq_of_matrix_lem_166)
open E (AlgClosureLoc10 IsMatrixLinearExistsPred124 MatrixLinearNs946 WittSubspaceStruct140)
open MatrixLinearNs806 (MatrixLinearNs1724)
def T.IsInjSumExistsPred10 [PureShimuraBounds.T.Sc] : Prop := ∀ n s, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 n) (PureShimuraBounds.T.CoreArithmeticNs3798 s)) (PureShimuraBounds.T.convex_measure_le_lem_54 1) PureShimuraBounds.T.CoreArithmeticNs3798 fun c : ℕ => ∀ (D : PolynomialRingsNs280) w r (z : _ → Fin r → ℂ) (Δ N M m : ℕ) (x : Fin m → _) (δ : Fin m → Fin s → CoreArithmeticNs1920 D.n ℚ),
  D.n ≤ n → CoreArithmeticNs40 D 3 w z Δ → 0 < M → 3 * N ^ 2 ∣ M → (∀ i, x i ∈ D.X ∧ ∀ j, D.Hom D (δ i j) ∧ CoreArithmeticNs3878 N (δ i j) ∧ coreArithmeticDef_224 (δ i j) (x i) = x i) →
  (Function.Injective fun i => abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef (polynomialRingsDef_842 (δ i)) (x i))) →
  ∃ d : Fin m → ℕ, ∑ i, d i ≤ (Δ + M + 2) ^ c ∧ ∀ i, D.ConvexMeasureNs1540 (polynomialRingsDef_842 (δ i)) (x i) ∧ abelianHeightsDef_396 D (D.core_arithmetic_eq_of_matrix_lem_476 M) (polynomialRingsDef_842 (δ i)) (x i) (d i)
def T.artinGaloisDef_426 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.Sized2 PolynomialRingsNs280] : Prop := ∀ D : PolynomialRingsNs280, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs3798 D) (PureShimuraBounds.T.convex_measure_le_lem_54 1) PureShimuraBounds.T.CoreArithmeticNs3798 fun c : ℕ => ∀ x ∈ D.X, ∀ (a : IsPolynomialRingsEqPred490 D.n ℤ) (B : ℕ), MatrixLinearNs806.CoreArithmeticNs3214 D x (submoduleDef_248 a) →
  ((∀ i, |a i| ≤ B) → ∃ G q m, AbelianHeightsNs410 D a ((B + 2) ^ c) G q m) ∧ (|a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ a| ≤ B → ∃ δ N, N ≤ (B + 2) ^ c ∧ D.Hom D δ ∧ CoreArithmeticNs3878 N δ ∧
    δ ∈ Algebra.adjoin ℚ {ad D.L ℚ (submoduleDef_248 a)} ∧ ∀ b, δ *ᵥ b = b ↔ ad D.L ℚ (submoduleDef_248 a) *ᵥ b = 0)
end PureShimura.PolynomialRingsNs606
end
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix
open L (MatrixLinearNs2814)
def T.MatrixLinearStruct36 [PureShimuraBounds.T.Sc] (𝔨 : ℕ) (P : ℕ → ℕ → ∀ {n : ℕ} (_ : MatrixMatrixSumStruct n) {K : Type} [Field K] [CharZero K], Val K → ℝ → Prop) : Prop :=
  ∀ c, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs3798 c) 𝔨 PureShimuraBounds.T.CoreArithmeticNs3798 fun C : ℕ => ∀ n (L : MatrixMatrixSumStruct n) (K : Type) [Field K] [CharZero K] (v : Val K) (b : ℝ), ConvexMeasureSitesNs2 L v c b → P c C L v b
def T.IsFinrankEqPred26 [PureShimuraBounds.T.Sc] : Prop := T.MatrixLinearStruct36 (PureShimuraBounds.T.convex_measure_le_lem_54 1) fun c C n L K _ _ v b => ∀ h, MatrixLinearNs2588 L c h → ConvexMeasureSitesNs v b h → ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad L K h},
  MatrixLinearNs2280 v (b ^ C) π ∧ ∀ i, ∀ y ∈ wt L h i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = (0 : IsPolynomialRingsEqPred490 n K))
def T.IsArtinGaloisExistsPred356 [PureShimuraBounds.T.Sc] : Prop := T.MatrixLinearStruct36 (PureShimuraBounds.T.convex_measure_le_lem_54 1) fun _ C n L K _ _ v b => IsSubmoduleAbsExistsPred80 L K ≤ G L K ∧ (∀ y g (k : GL (Fin n) K), WittSubspaceNs304 L y g → MatrixLinearNs2814 L k.1 → WittSubspaceNs304 L (k.1 *ᵥ y) (k * g * k⁻¹)) ∧
  ∀ y, IsNilpotent (ad L K y) → ∃ g, WittSubspaceNs304 L y g ∧ WittSubspaceNs304 L (-y) g⁻¹ ∧ ∀ r, 0 ≤ r → r ≤ b → ConvexMeasureSitesNs v r y → MatrixLinearNs2280 v (b ^ C * r) (g.1 - 1)
def T.IsArtinGaloisExistsPred586 [PureShimuraBounds.T.Sc] : Prop := T.MatrixLinearStruct36 (PureShimuraBounds.T.convex_measure_le_lem_54 2) fun c C _ L K _ _ v b => ∀ V h r, MatrixLinearNs2588 L c h → ConvexMeasureSitesNs v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ b →
  (∀ m ∈ V ⊓ lo L (-h) (-1), ConvexMeasureSitesNs v r m → ∃ u, CoreArithmeticNs1252 L v c V h (b ^ C * r) u ∧ u.1 *ᵥ h = h + m) ∧
  ∀ u, CoreArithmeticNs1252 L v c V h r u → u ∈ IsSubmoduleAbsExistsPred80 L K ∧ MatrixLinearNs2280 v (b ^ C * r) (u.1 - 1) ∧ CoreArithmeticNs1252 L v c V h r u⁻¹ ∧ V.map u.1.mulVecLin = V ∧
    (∀ i, ∀ y ∈ lo L (-h) i, u.1 *ᵥ y - y ∈ lo L (-h) (i - 1)) ∧ ∀ r' u', CoreArithmeticNs1252 L v c V h r' u' → u.1 *ᵥ h = u'.1 *ᵥ h → u = u'
def T.CoreArithmeticNs1604 [PureShimuraBounds.T.Sc] : Prop := T.MatrixLinearStruct36 (PureShimuraBounds.T.convex_measure_le_lem_54 3) fun c C n L K _ _ v b => ∀ V h r (Q : ℤ → Submodule K (IsPolynomialRingsEqPred490 n K)) (I : Set ℤ), MatrixLinearNs2588 L c h → ConvexMeasureSitesNs v b h →
  Lie.Sub L V → h ∈ V → 0 ≤ r → b ^ C * r < 1 → 0 ∈ I → (∀ i ∈ I, Q i ≤ V ∧ (∀ x ∈ Q 0, ∀ y ∈ Q i, ad L K x *ᵥ y ∈ Q i) ∧
    MatrixLinearExpansionNs v r (Q i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K (Q i)) →
  ∃ u, CoreArithmeticNs1252 L v c V h (b ^ C * r) u ∧ ∀ i ∈ I, (V ⊓ lo L h i).map u.1.mulVecLin = Q i
def T.IsFinrankExistsPred178 [PureShimuraBounds.T.Sc] : Prop := T.MatrixLinearStruct36 (PureShimuraBounds.T.convex_measure_le_lem_54 4) fun c C _ L K _ _ v b => ∀ V h h' r s, MatrixLinearNs2588 L c h → ConvexMeasureSitesNs v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ s → s ≤ b →
  ((∀ a ∈ V, (∀ y ∈ V, ad L K a *ᵥ y = 0) → a = 0) → MatrixLinearNs2588 L c h' → h' ∈ V → ConvexMeasureSitesNs v s (h' - h) → b ^ C * r < 1 →
    (∀ i, MatrixLinearExpansionNs v r (V ⊓ lo L h' i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K ↥(V ⊓ lo L h' i)) →
    ∃ u u', CoreArithmeticNs1252 L v c V h (b ^ C * r) u ∧ CoreArithmeticNs1252 L v c V (-h) (b ^ C * s) u' ∧ h' = (u * u').1 *ᵥ h) ∧
  ∀ u u', CoreArithmeticNs1252 L v c V h r u → CoreArithmeticNs1252 L v c V (-h) s u' → h' = (u * u').1 *ᵥ h →
    ∀ i, MatrixLinearExpansionNs v (b ^ C * r) (lo L h' i) (lo L h i) ∧ MatrixLinearExpansionNs v (b ^ C * r) (lo L h i) (lo L h' i)
def T.IsConvexMeasureNeZeroPred [PureShimuraBounds.T.Sc] (𝔨 : ℕ) (P : ℕ → ℕ → ∀ {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l},
    ArtinGaloisNs1516 L l c a β B δ w t → Prop) : Prop := ∀ c, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs3798 c) 𝔨 PureShimuraBounds.T.CoreArithmeticNs3798 fun C₀ : ℕ => ∀ C, C₀ ≤ C → PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 c) (PureShimuraBounds.T.CoreArithmeticNs3798 C)) 𝔨 PureShimuraBounds.T.CoreArithmeticNs3798 fun C' : ℕ => ∀ n (L : MatrixMatrixSumStruct n) (l : ℕ) [Fact l.Prime] a β B δ w t
  (d : ArtinGaloisNs1516 L l c a β B δ w t), P C C' d
def T.IsMatrixExistsPred16 [PureShimuraBounds.T.Sc] : Prop := T.IsConvexMeasureNeZeroPred (PureShimuraBounds.T.convex_measure_le_lem_54 5) fun C _ _ L l _ c _ β _ δ w t d => ∀ k ∈ d.P C, ∃ m ∈ PolynomialRingsNs1298 L l ⊓ sum_iff_lem {δ.1, w.1}, ∃ u,
  CoreArithmeticNs1252 L (polynomialRingsDef_1212 l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u ∧ (m * u * t)⁻¹ * (k * t) ∈ d.K'
def T.IsArtinGaloisExistsPred96 [PureShimuraBounds.T.Sc] : Prop := T.IsConvexMeasureNeZeroPred (PureShimuraBounds.T.convex_measure_le_lem_54 6) fun C C' _ L l _ _ a β B δ w t d => ¬ B → ∃ J, CoreArithmeticNs3500 L d.K' (d.P C) δ w t d.e (2 * a + C' * β) 1 J ∧
  l ^ a ≤ l ^ (C' * β) * J
def T.IsArtinGaloisExistsPred396 [PureShimuraBounds.T.Sc] : Prop := T.IsConvexMeasureNeZeroPred (PureShimuraBounds.T.convex_measure_le_lem_54 2) fun _ _ _ L l _ _ _ _ B δ w t _ => B → t ∈ IsSubmoduleAbsExistsPred80 L ℚ_[l] ∧ ∃ s ∈ G L ℚ_[l] ⊓ sum_iff_lem {δ.1, w.1}, s * t * s⁻¹ = t⁻¹
def T.IsArtinGaloisMemPred62 [PureShimuraBounds.T.Sc] : Prop := T.IsConvexMeasureNeZeroPred (PureShimuraBounds.T.convex_measure_le_lem_54 5) fun C C' _ L l _ _ _ β B _ _ t d => B → ∀ k ∈ d.P C, ∀ g ∈ G L ℚ_[l], g.1 * d.e = d.e →
  t⁻¹ * g * k * t ∈ PolynomialRingsNs1298 L l → AbelianHeightsNs314 (polynomialRingsDef_1212 l) (l ^ (C' * β)) (t⁻¹ * k * t)
def T.MatrixLinearStruct122 [PureShimuraBounds.T.Sc] : Prop := T.IsConvexMeasureNeZeroPred (PureShimuraBounds.T.convex_measure_le_lem_54 2) fun C C' n L l _ c a β B δ w t d => B → ∀ u,
  CoreArithmeticNs1252 L (polynomialRingsDef_1212 l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u →
  let S := G L ℚ_[l] ⊓ sum_iff_lem {δ.1, w.1} ⊓ MulAction.stabilizer (PolynomialRingsNs2040 n l) (↑(u * t) : PolynomialRingsNs2040 n l ⧸ d.K')
  l ^ a ≤ l ^ (C' * β) * (PolynomialRingsNs1298 L l).relIndex S ∧ ∀ s ∈ S, AbelianHeightsNs314 (polynomialRingsDef_1212 l) (l ^ (C' * β)) (t⁻¹ * s * t)
def T.IsArtinGaloisExistsPred354 [PureShimuraBounds.T.Sc] : Prop := T.IsConvexMeasureNeZeroPred (PureShimuraBounds.T.convex_measure_le_lem_54 6) fun C C' _ L l _ _ a β B δ w t d => B → ∃ I J, CoreArithmeticNs3500 L d.K' (d.P C) δ w t d.e (2 * a + C' * β) I J ∧
  I * l ^ a ≤ l ^ (C' * β) * J
def T.IsMvpolyPolyExistsPred266 [PureShimuraBounds.T.Sc] : Prop := T.IsConvexMeasureNeZeroPred (PureShimuraBounds.T.convex_measure_le_lem_54 2) fun C C' _ L l _ _ a β _ _ _ t d => ∀ k ∈ d.P C, (∀ k' ∈ d.P C, ∀ κ ∈ d.K', let g := (k * t) * κ * (k' * t)⁻¹
    AbelianHeightsNs314 (polynomialRingsDef_1212 l) (l ^ (4 * a + C' * β)) g ∧ MatrixLinearNs2280 (polynomialRingsDef_1212 l) (l ^ (C' * β)) (g.1 * (1 - d.e₁)) ∧ ∀ y ∈ lo L d.h' 0, ConvexMeasureSitesNs (polynomialRingsDef_1212 l) 1 y →
      ∃ y' ∈ lo L d.h' 0, ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (l ^ (C' * β) / l ^ a) (g.1 *ᵥ y - y')) ∧
  ∀ y, ad L ℚ_[l] y * d.e = 0 → ConvexMeasureSitesNs (polynomialRingsDef_1212 l) 1 ((k * t)⁻¹.1 *ᵥ y) → ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (l ^ (C' * β)) (d.t₀⁻¹.1 *ᵥ y)
end PureShimura.CoreArithmeticNs2568
end
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix NumberField
open L (MatrixLinearNs2814)
open PolynomialRingsNs1684 (CoreArithmeticNs3878)
open E (AlgClosureLoc10 MatrixLinearNs2246)
open PolynomialRingsNs606 (MatrixLinearNs2716 CoreArithmeticNs4008 CoreArithmeticNs638 WittSubspaceNs24 CoreArithmeticNs6 MatrixLinearNs1280 coreArithmeticDef_62 prod_eq_of_matrix_sum_lem)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open W (IsPolynomialRingsNeZeroPred)
def T.IsMatrixLinearEqPred658 [PureShimuraBounds.T.Sc] (𝔨 : ℕ) (P : ℕ → ℕ → ∀ {n n' : ℕ} {L : MatrixMatrixSumStruct n} (_ : MatrixMatrixSumStruct n') {K : Type} [Field K] [CharZero K] {T T' : Submodule K (IsPolynomialRingsEqPred490 n K)},
    MatrixLinearNs932 L T → MatrixLinearNs932 L T' → Val K → ℝ → CoreArithmeticNs1920 n K → Matrix (Fin n') (Fin n) K → Prop) : Prop := ∀ n n', PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 n) (PureShimuraBounds.T.CoreArithmeticNs3798 n')) 𝔨 PureShimuraBounds.T.CoreArithmeticNs3798 fun c₀ : ℕ => ∀ c, c₀ ≤ c → PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 n) (PureShimuraBounds.T.CoreArithmeticNs3798 n')) (PureShimuraBounds.T.CoreArithmeticNs3798 c)) 𝔨 PureShimuraBounds.T.CoreArithmeticNs3798 fun C : ℕ =>
  ∀ (L : MatrixMatrixSumStruct n) (L' : MatrixMatrixSumStruct n') (K : Type) [Field K] [CharZero K] T T' (R : MatrixLinearNs932 L T) (R' : MatrixLinearNs932 L T') (v : Val K) b e e' ψ,
    MatrixLinearNs1610 L' R v R' c b e e' ψ → P c C L' R R' v b e ψ
def T.MatrixLinearNs1840 [PureShimuraBounds.T.Sc] : Prop := T.IsMatrixLinearEqPred658 (PureShimuraBounds.T.convex_measure_le_lem_54 1) fun c C _ _ L _ _ _ _ T _ R _ v b e ψ => R.CoreArithmeticNs3620 v e ψ (b ^ C) ∧ R.CoreArithmeticNs3620 v e e (b ^ C) ∧
  ∀ a ∈ T, MatrixLinearNs2588 L c a → ConvexMeasureSitesNs v (b ^ C) a
def T.IsArtinGaloisExistsPred400 [PureShimuraBounds.T.Sc] : Prop := T.IsMatrixLinearEqPred658 (PureShimuraBounds.T.convex_measure_le_lem_54 4) fun c C _ _ L _ _ _ _ T T' _ _ v b e ψ => ∀ i j, b ^ C < v.ν (ψ i j) → ∃ a r, ConvexMeasureNs1308 L v c e ψ T a ∧ 0 < r ∧
  r ^ c * v.ν (ψ i j) ≤ b ^ C ∧ let V := LinearMap.range e.mulVecLin
  let Q := fun a' => ∃ u u', CoreArithmeticNs1252 L v c V a r u ∧ CoreArithmeticNs1252 L v c V (-a) (b ^ C) u' ∧ a' = (u * u').1 *ᵥ a
  (∃ a' ∈ T', Q a') ∧ ∀ 𝒜, Is L v e ψ 𝒜 → ∀ g ∈ 𝒜, Q (g.1 *ᵥ a)
def T.MatrixLinearNs1186 [PureShimuraBounds.T.Sc] : Prop := ∀ n, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs3798 n) (PureShimuraBounds.T.convex_measure_le_lem_54 1) PureShimuraBounds.T.CoreArithmeticNs3798 fun c₀ : ℕ => ∀ c, c₀ ≤ c → ∀ (L : MatrixMatrixSumStruct n) (K : Type) [Field K] [CharZero K] T (R : MatrixLinearNs932 L T) (e : CoreArithmeticNs1920 n K) μ a,
  (matrix_linear_mem_lem_2370 L K).det ≠ 0 → CoreArithmeticNs3798 L e → R.PolynomialRingsNs1906 e → μ ∈ T → MatrixLinearNs2588 L 1 μ → e *ᵥ μ ≠ 0 → a ∈ T → a ≠ 0 → e *ᵥ a = a → MatrixLinearNs2588 L c a →
  ∃ h x E F B, MatrixLinearNs1262 R T c e μ h x E F h B ∧ ∀ i, ∀ y ∈ wt L a i, e *ᵥ y = y → (i = 0 → y ∈ wt L h 0) ∧ (i ≤ 0 → y ∈ lo L h 0)
def T.IsMvpolyPolyDerivIffPred2 [PureShimuraBounds.T.Sc] : Prop := T.IsMatrixLinearEqPred658 (PureShimuraBounds.T.convex_measure_le_lem_54 5) fun c C _ _ L _ _ _ _ T T' R _ v b e ψ => ∀ μ ∈ T, MatrixLinearNs2588 L 1 μ → e *ᵥ μ ≠ 0 → ∀ i j, b ^ C < v.ν (ψ i j) →
  ∃ h x E F hw B r, MatrixLinearNs1262 R T' c e μ h x E F hw B ∧ 0 < r ∧ r ^ c * v.ν (ψ i j) ≤ b ^ C ∧ ArtinGaloisNs1958 L v T c e ψ h hw r
def T.IsFinrankCardNcardLePred [PureShimuraBounds.T.Sc] : Prop := ∀ d, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs3798 d) (PureShimuraBounds.T.convex_measure_le_lem_54 1) PureShimuraBounds.T.CoreArithmeticNs3798 fun c : ℕ => ∀ (F : AlgClosureLoc10) [NumberField F] (N : ℕ), Module.finrank ℚ F ≤ d → 0 < N →
  {χ : ℂ | χ ∈ F ∧ IsIntegral ℤ (N * χ) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ χ‖ = 1}.encard ≤ (c * N.divisors.card ^ c : ℕ)
def T.MatrixLinearNs2724 [PureShimuraBounds.T.Sc] : Prop := PureShimuraBounds.T.WittSubspaceNs304 .top (PureShimuraBounds.T.convex_measure_le_lem_54 1) PureShimuraBounds.T.CoreArithmeticNs3798 fun c : ℕ => ∀ f, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs3798 f) (PureShimuraBounds.T.convex_measure_le_lem_54 1) PureShimuraBounds.T.CoreArithmeticNs3798 fun H : ℕ => ∃ F : AlgClosureLoc10, CoreArithmeticNs3620 H F ∧ FiniteDimensional ℚ F ∧ f ≤ Module.finrank ℚ F ∧
  (∀ z ∈ F, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F ∧ star z = z) ∧ ∀ (l : ℕ) [Fact l.Prime] (v : CoreArithmeticNs226 l), ∃ s : Finset (ℂ ≃+* ℂ), s.card ≤ c ∧
    ∀ σ, v.ArtinGaloisNs78 σ → ∃ τ ∈ s, CoreArithmeticNs3388 F σ τ
def T.IsTotDegExistsPred4 [PureShimuraBounds.T.Sc] : Prop := ∀ d, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs3798 d) (PureShimuraBounds.T.convex_measure_le_lem_54 1) PureShimuraBounds.T.CoreArithmeticNs3798 fun c : ℕ => ∀ (F K : AlgClosureLoc10) [NumberField F] [NumberField K] (S : Set ℂ) (H : ℕ), Module.finrank ℚ F ≤ d →
  F = IntermediateField.adjoin ℚ S → K ≤ F → (∀ z ∈ S, IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ H) → (discr K).natAbs ≤ (H + 2) ^ c
def T.IsFinrankPrimeValExistsPred [PureShimuraBounds.T.Sc] : Prop := ∀ d, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs3798 d) (PureShimuraBounds.T.convex_measure_le_lem_54 1) PureShimuraBounds.T.CoreArithmeticNs3798 fun c : ℕ => ∀ (F : AlgClosureLoc10) [NumberField F] (q : ℕ) (𝓛 : Finset Nat.Primes) (a : Nat.Primes → ℕ)
  (v : ∀ l : Nat.Primes, CoreArithmeticNs226 l), Module.finrank ℚ F ≤ d → 0 < q → (∀ l ∈ 𝓛, ¬ l.1 ∣ q) → ∃ (π : ℂ) (m : ℕ), π ∈ F ∧ 0 < m ∧
    m ≤ (q + (discr F).natAbs + 2) ^ c ∧ m.Coprime q ∧ IsIntegral ℤ ((π - 1) / q) ∧ ∀ l (σ : ℂ ≃+* ℂ) (k : ℕ),
      (k = a l ∧ l ∈ 𝓛 ∧ ∃ ρ, (v l).ArtinGaloisNs78 ρ ∧ CoreArithmeticNs3388 F σ ρ) ∨ (k = 0 ∧ ¬ (l ∈ 𝓛 ∧ ∃ ρ, (v l).ArtinGaloisNs78 ρ ∧ CoreArithmeticNs3388 F σ ρ)) →
        (v l).ν m ≤ (v l).ν (σ π) * l.1 ^ k ∧ (v l).ν (σ π) * l.1 ^ k ≤ 1
def T.IsCardLePred102 [PureShimuraBounds.T.Sc] : Prop := ∀ k : ℕ, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs3798 k) (PureShimuraBounds.T.convex_measure_le_lem_54 1) PureShimuraBounds.T.CoreArithmeticNs3798 fun c : ℕ => ∀ N : ℕ, 0 < N → N.divisors.card ^ k ≤ c * N ∧ 2 ^ N.primeFactors.card ≤ N.divisors.card
def T.IsPolyLogSuppNeZeroPred [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.Sized2 PolynomialRingsNs280] : Prop := ∀ D : PolynomialRingsNs280, IsPolynomialRingsNeZeroPred D → PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs3798 D) (PureShimuraBounds.T.convex_measure_le_lem_54 1) PureShimuraBounds.T.CoreArithmeticNs3798 fun c : ℕ => ∀ y U t (E : ℕ) x 𝔱 δ, WittSubspaceNs24 D y U t E x 𝔱 δ → ∃ (R : MatrixLinearNs932 D.L (core_arithmetic_le_lem 𝔱)) (q : ℕ),
  q ≤ (E + 2) ^ c ∧ ArtinGaloisNs2632 x δ R (.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) q ∧ (minpoly ℚ δ).natDegree ≤ D.n ∧
    ∀ χ ∈ (minpoly ℚ δ).rootSet ℂ, IsIntegral ℤ (q * χ) ∧ ‖χ‖ = 1
def T.IsArtinGaloisExistsPred156 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.Sized2 PolynomialRingsNs280] : Prop := ∀ D : PolynomialRingsNs280, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs3798 D) (PureShimuraBounds.T.convex_measure_le_lem_54 2) PureShimuraBounds.T.CoreArithmeticNs3798 fun c : ℕ => ∀ y U t (B E q : ℕ) e x 𝔱 δ (R : MatrixLinearNs932 D.L (core_arithmetic_le_lem 𝔱)) F, CoreArithmeticNs4008 D y U t B → CoreArithmeticNs638 D U e →
  WittSubspaceNs24 D y U t E x 𝔱 δ → ArtinGaloisNs2632 x δ R F q → R.PolynomialRingsNs1906 e ∧ IsMatrixMemPred6 F e ∧ e.map star = e ∧ ∃ ε μ w q', q' ≤ (B + q + 2) ^ c ∧ combinatoricsGraphDef_198 D U 𝔱 t e ε μ w q'
def T.IsSubmoduleAbsExistsPred60 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.Sized2 PolynomialRingsNs280] : Prop := ∀ D D' : PolynomialRingsNs280, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D) (PureShimuraBounds.T.CoreArithmeticNs3798 D')) (PureShimuraBounds.T.convex_measure_le_lem_54 1) PureShimuraBounds.T.CoreArithmeticNs3798 fun c : ℕ => PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs3798 D') (PureShimuraBounds.T.convex_measure_le_lem_54 1) PureShimuraBounds.T.CoreArithmeticNs3798 fun H : ℕ => ∃ F₀ : AlgClosureLoc10, CoreArithmeticNs3620 H F₀ ∧ FiniteDimensional ℚ F₀ ∧ (∀ z ∈ F₀, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F₀ ∧ star z = z) ∧
  ∀ y y' U U' β e e' ψ (N N' : ℕ), D.CoreArithmeticNs236 U y → D'.CoreArithmeticNs236 U' y' → CoreArithmeticNs6 ψ U U' β e e' → D.SchemesCurvesNs30 (coreArithmeticDef_62 D U) N → D'.SchemesCurvesNs30 (coreArithmeticDef_62 D' U') N' →
    PolynomialRingsNs8 D.L D'.L e e' ψ ∧ (∀ σ : ℂ ≃+* ℂ, CoreArithmeticNs3388 F₀ σ (.refl ℂ) → e.map σ = e → ψ.map σ = ψ) ∧ ∀ T (R : MatrixLinearNs932 D.L T), R.PolynomialRingsNs1906 e →
      0 < c ∧ PolynomialRingsNs1866 (c * N ^ 2) e ∧ PolynomialRingsNs1866 (c * N' ^ 2) e'
end PureShimura.CoreArithmeticNs2568
end
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix NumberField
open L (MatrixLinearNs2814 matrixDef_210)
open PolynomialRingsNs1684 (CoreArithmeticNs3878)
open E (AlgClosureLoc10 MatrixLinearNs2246)
open PolynomialRingsNs606 (MatrixLinearNs2716 CoreArithmeticNs4008 CoreArithmeticNs638 WittSubspaceNs24 CoreArithmeticNs6 MatrixLinearNs1280 coreArithmeticDef_62 prod_eq_of_matrix_sum_lem IsMatrixExistsPred156 IsMvpolyPolyEqZeroPred22 CoreArithmeticNs42 IsMatrixLtPred28 ConvexMeasureCellNs8 IsSumExistsPred4 PolynomialRingsNs2190 MatrixLinearNs1204 IsSubmoduleLogCardExistsPred MatrixLinearNs898)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166 euclid_norm_eq_lem_8 ArtinGaloisNs72)
open W (IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 coreArithmeticDef_224 CoreArithmeticNs40 artin_galois_iff_lem_86)
def T.IsCardAbsExistsPred6 [PureShimuraBounds.T.Sc] : Prop := ∀ n, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs3798 n) (PureShimuraBounds.T.convex_measure_le_lem_54 2) PureShimuraBounds.T.CoreArithmeticNs3798 fun c : ℕ => ∀ (D : PolynomialRingsNs280) k r (z : _ → Fin r → ℂ) (Δ N M I : ℕ) Γ (𝒢 : MatrixLinearNs1452 D.n × MatrixLinearNs1452 D.n → Set (MatrixLinearNs1452 D.n)), D.n ≤ n →
  CoreArithmeticNs40 D 3 k z Δ → ConvexMeasureCellNs8 D Γ M → (∀ δ, (∀ g ∈ 𝒢 δ, g ∈ Q D ∧ δ.1 ≠ 1 ∧ (∀ a ∈ [δ.1, δ.2], a ∈ Q D ∧ CoreArithmeticNs3878 N a.1) ∧
          ∀ γ ∈ (D.core_arithmetic_eq_of_matrix_lem_476 3).map submoduleZmodDef_2, γ * g ∈ 𝒢 (γ * δ.1 * γ⁻¹, γ * δ.2 * γ⁻¹)) ∧
    ∃ s : Finset (MatrixLinearNs1452 D.n), s.card ≤ I ∧ ∀ g ∈ 𝒢 δ, ∃ a ∈ s, a⁻¹ * g ∈ Γ.map submoduleZmodDef_2) →
  IsSumExistsPred4 D Γ {y | ∃ δ, ∃ g ∈ 𝒢 δ, ∃ x ∈ D.X, coreArithmeticDef_224 δ.1.1 x = x ∧ coreArithmeticDef_224 δ.2.1 x = x ∧ y = coreArithmeticDef_224 g⁻¹.1 x} (I * (Δ + N + 2) ^ c)
def T.IsAbsProdExistsPred10 [PureShimuraBounds.T.Sc] : Prop := ∀ n, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs3798 n) (PureShimuraBounds.T.convex_measure_le_lem_54 3) PureShimuraBounds.T.CoreArithmeticNs3798 fun c : ℕ => ∀ (D : PolynomialRingsNs280) k r (z : _ → Fin r → ℂ) (Δ N M : ℕ) δ w (g : CoreArithmeticNs3436 D M δ w), D.n ≤ n → CoreArithmeticNs40 D 3 k z Δ →
  δ ≠ 1 → ∀ x ∈ D.X, (∀ a ∈ [δ, w], a ∈ Q D ∧ CoreArithmeticNs3878 N a.1 ∧ coreArithmeticDef_224 a.1 x = x) →
  IsSumExistsPred4 D g.Γ {y | ∃ q ∈ g.MatrixLinearNs1282, y = coreArithmeticDef_224 q⁻¹.1 x} ((∏ l ∈ g.T, g.I l) * (Δ + N + 2) ^ c)
def T.IsDiscrFinrankExistsPred2 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.Sized2 PolynomialRingsNs280] : Prop := ∀ D : PolynomialRingsNs280, IsPolynomialRingsNeZeroPred D → ∀ f, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D) (PureShimuraBounds.T.CoreArithmeticNs3798 f)) (PureShimuraBounds.T.convex_measure_le_lem_54 1) PureShimuraBounds.T.CoreArithmeticNs3798 fun c : ℕ => ∀ (F : AlgClosureLoc10) [NumberField F] (ε : CoreArithmeticNs1920 D.n ℂ), SchemesCurvesNs116 F → Module.finrank ℚ F ≤ f → IsMatrixMemPred6 F ε →
  ε * ε = ε → ε ≠ 0 → ε ∈ cen D.L ℂ → (∀ ω ∈ cen D.L ℂ, ∃ z : ℂ, ε * ω = z • ε) → ∃ (D₁ : PolynomialRingsNs280) (q : ℕ), D₁.n ≤ c ∧
    q ≤ ((discr F).natAbs + 2) ^ c ∧ Nonempty (MatrixLinearNs2072 D D₁ F ε q)
def T.IsArtinGaloisExistsPred562 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.Sized2 PolynomialRingsNs280] : Prop := ∀ D D' : PolynomialRingsNs280, IsPolynomialRingsNeZeroPred D → PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D) (PureShimuraBounds.T.CoreArithmeticNs3798 D')) (PureShimuraBounds.T.convex_measure_le_lem_54 3) PureShimuraBounds.T.CoreArithmeticNs3798 fun c₀ : ℕ => ∀ c, c₀ ≤ c → ∀ f, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D) (PureShimuraBounds.T.CoreArithmeticNs3798 D')) (PureShimuraBounds.T.CoreArithmeticNs3798 c)) (PureShimuraBounds.T.CoreArithmeticNs3798 f)) (PureShimuraBounds.T.convex_measure_le_lem_54 3) PureShimuraBounds.T.CoreArithmeticNs3798 fun n : ℕ => PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D) (PureShimuraBounds.T.CoreArithmeticNs3798 D')) (PureShimuraBounds.T.CoreArithmeticNs3798 c)) (PureShimuraBounds.T.CoreArithmeticNs3798 f)) (PureShimuraBounds.T.convex_measure_le_lem_54 3) PureShimuraBounds.T.CoreArithmeticNs3798 fun C : ℕ => ∀ P : Polynomial ℚ, ∃ (K : AlgClosureLoc10) (_ : NumberField K),
  Module.finrank ℚ K ≤ n ∧ f ≤ Module.finrank ℚ K ∧ ∀ y U t (E : ℕ) x 𝔱 δ, minpoly ℚ δ = P → WittSubspaceNs24 D y U t E x 𝔱 δ →
    (discr K).natAbs ≤ (E + 2) ^ C ∧ ∀ y' U' (B : ℕ) β e e' ψ p p' x' val_fld_846 δ' N, CoreArithmeticNs4008 D y U t B → MatrixLinearNs2246 D' U' y' →
      (∃ N ≤ B, D'.SchemesCurvesNs30 (coreArithmeticDef_62 D' U') N) → CoreArithmeticNs6 ψ U U' β e e' → p.Prime → p'.Prime → (p * p').Coprime 3 → MatrixLinearNs1280 ψ p E δ →
      WittSubspaceNs24 D y U t E x' val_fld_846 δ' → MatrixLinearNs1280 ψ p' E δ' → IsMvpolyPolyEqZeroPred22 D K e val_fld_846 → IsLeast {N | IsMatrixExistsPred156 ψ (p * p') N} N →
      ∃ q ≤ (B + E + p + p' + 2) ^ C, Nonempty (CoreArithmeticNs1540 ⟨y, x, x', U, 𝔱, val_fld_846, t, U', β, e, e', ψ, p, p', N, K⟩ c q)
def T.IsMatrixLinearEqPred320 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.Sized2 PolynomialRingsNs280] (𝔨 : ℕ) (P : ℕ → ∀ {D D' : PolynomialRingsNs280} {i : ArtinGaloisNs846 D D'} {c q : ℕ}, CoreArithmeticNs1540 i c q → Prop) : Prop := ∀ D D' : PolynomialRingsNs280, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D) (PureShimuraBounds.T.CoreArithmeticNs3798 D')) 𝔨 PureShimuraBounds.T.CoreArithmeticNs3798 fun c₀ : ℕ => ∀ c, c₀ ≤ c → PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D) (PureShimuraBounds.T.CoreArithmeticNs3798 D')) (PureShimuraBounds.T.CoreArithmeticNs3798 c)) 𝔨 PureShimuraBounds.T.CoreArithmeticNs3798 fun C : ℕ =>
  ∀ (i : ArtinGaloisNs846 D D') q (s : CoreArithmeticNs1540 i c q), P C s
def T.IsCoreArithmeticExistsPred42 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.Sized2 PolynomialRingsNs280] : Prop := T.IsMatrixLinearEqPred320 (PureShimuraBounds.T.convex_measure_le_lem_54 6) fun C _ _ i _ q s => i.N ≤ q ^ C ∨ ∃ τ : CoreArithmeticNs1994 s, i.N ≤ (q * τ.N) ^ C
def T.PolynomialRingsStruct412 [PureShimuraBounds.T.Sc] : Prop := ∀ c₁, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs3798 c₁) (PureShimuraBounds.T.convex_measure_le_lem_54 1) PureShimuraBounds.T.CoreArithmeticNs3798 fun C : ℕ => ∀ (D D' D₁ : PolynomialRingsNs280) (i : ArtinGaloisNs846 D D') c q q₁ (s : CoreArithmeticNs1540 i c q) (τ : CoreArithmeticNs1994 s) (b : MatrixLinearNs2072 D D₁ i.F s.ε q₁) δ w δ₀,
  q * (2 * c₁).factorial * (matrix_linear_mem_lem_2370 D₁.L ℤ).det.natAbs ∣ q₁ → D₁.n + c ≤ c₁ → b.CoreArithmeticNs3786 w s.w.1 → b.CoreArithmeticNs3786 δ δ₀ → MatrixLinearNs44 D.L τ.h s.u δ₀ →
  ∀ l ∈ τ.𝓛, ∀ β, C * q₁.factorization l ≤ β → (∀ ρ, (τ.v l).ArtinGaloisNs78 ρ → CoreArithmeticNs3388 i.F ρ (.refl ℂ) → CoreArithmeticNs3388 s.L ρ (.refl ℂ)) ∧
    ∃ (t₀ : _) (d : ArtinGaloisNs1516 D₁.L l c₁ (τ.a l) β τ.B (convexMeasureDef_662 l δ) (convexMeasureDef_662 l w) t₀), d.t₀ = t₀ ∧ b.PolynomialRingsNs1332 (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x
def T.normSumDef_14 [PureShimuraBounds.T.Sc] : Prop := ∀ c₁, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs3798 c₁) (PureShimuraBounds.T.convex_measure_le_lem_54 2) PureShimuraBounds.T.CoreArithmeticNs3798 fun C : ℕ => ∀ (D D' D₁ : PolynomialRingsNs280) (i : ArtinGaloisNs846 D D') c q q₁ (s : CoreArithmeticNs1540 i c q) (τ : CoreArithmeticNs1994 s) (b : MatrixLinearNs2072 D D₁ i.F s.ε q₁), q ∣ q₁ →
  D₁.n + c ≤ c₁ → Module.finrank ℚ i.F ≤ c₁ → (∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).ArtinGaloisNs78 ρ → CoreArithmeticNs3388 i.F ρ (.refl ℂ) → CoreArithmeticNs3388 s.L ρ (.refl ℂ)) →
  ∃ (δ w t : MatrixLinearNs1452 D₁.n) (δ₀ : _) (m : ℕ), δ ≠ 1 ∧ b.CoreArithmeticNs3786 w s.w.1 ∧ b.CoreArithmeticNs3786 δ δ₀ ∧ MatrixLinearNs44 D.L τ.h s.u δ₀ ∧ 0 < m ∧ m ≤ (q₁ + 2) ^ C ∧
    (∀ a ∈ [δ, w], a ∈ Q D₁ ∧ CoreArithmeticNs3878 (q₁ ^ C) a.1 ∧ coreArithmeticDef_224 a.1 (coreArithmeticDef_224 (matrixMatrixDef_208 ℚ b.ι) i.x) = coreArithmeticDef_224 (matrixMatrixDef_208 ℚ b.ι) i.x) ∧ t ∈ Q D₁ ⊓ sum_iff_lem {δ.1, w.1} ∧
    ∀ l : CoreArithmeticInjNs2, (l.1 ∣ i.p * i.p' → AbelianHeightsNs314 (polynomialRingsDef_1212 l) 1 (convexMeasureDef_662 l t)) ∧ (l ∉ τ.𝓛 → AbelianHeightsNs314 (polynomialRingsDef_1212 l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (convexMeasureDef_662 l t)) ∧ (l ∈ τ.𝓛 →
      AbelianHeightsNs314 (polynomialRingsDef_1212 l) (‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ * l.1 ^ (2 * τ.a l)) (convexMeasureDef_662 l t) ∧ ∀ β t₀ (d : ArtinGaloisNs1516 D₁.L l c₁ (τ.a l) β τ.B (convexMeasureDef_662 l δ) (convexMeasureDef_662 l w) t₀),
        b.PolynomialRingsNs1332 (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x → AbelianHeightsNs314 (polynomialRingsDef_1212 l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (d.t₀⁻¹ * convexMeasureDef_662 l t))
def T.IsFinrankExistsPred100 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.Sized2 PolynomialRingsNs280] : Prop := ∀ D D' : PolynomialRingsNs280, ∀ c f, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D) (PureShimuraBounds.T.CoreArithmeticNs3798 c)) (PureShimuraBounds.T.CoreArithmeticNs3798 f)) (PureShimuraBounds.T.convex_measure_le_lem_54 7) PureShimuraBounds.T.CoreArithmeticNs3798 fun c₁ : ℕ => PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D) (PureShimuraBounds.T.CoreArithmeticNs3798 c)) (PureShimuraBounds.T.CoreArithmeticNs3798 f)) (PureShimuraBounds.T.convex_measure_le_lem_54 7) PureShimuraBounds.T.CoreArithmeticNs3798 fun C₀ : ℕ => ∀ C, C₀ ≤ C → PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs3798 D) (PureShimuraBounds.T.CoreArithmeticNs3798 c)) (PureShimuraBounds.T.CoreArithmeticNs3798 f)) (PureShimuraBounds.T.CoreArithmeticNs3798 C)) (PureShimuraBounds.T.convex_measure_le_lem_54 7) PureShimuraBounds.T.CoreArithmeticNs3798 fun C' : ℕ => ∀ (i : ArtinGaloisNs846 D D') q (s : CoreArithmeticNs1540 i c q) (τ : CoreArithmeticNs1994 s),
  Module.finrank ℚ i.F ≤ f → ∃ (τ' : CoreArithmeticNs1994 s) (q₁ : ℕ), q₁ ≤ (q + 2) ^ C' ∧ τ.N ≤ q₁ ^ C' * τ'.N ∧ Nonempty (MatrixLinearNs2634 τ' c₁ C C' q₁)
def T.IsSubmodulePropPred4 [PureShimuraBounds.T.Sc] (𝔨 : ℕ) (x : PureShimuraBounds.T.CoreArithmeticNs2664) (P : ℕ → ∀ {D D' : PolynomialRingsNs280} {i : ArtinGaloisNs846 D D'} {c q : ℕ} {s : CoreArithmeticNs1540 i c q} {τ : CoreArithmeticNs1994 s} {c₁ C C' q₁ : ℕ}, MatrixLinearNs2634 τ c₁ C C' q₁ → Prop) : Prop :=
  ∀ c c₁, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 x (PureShimuraBounds.T.CoreArithmeticNs3798 c)) (PureShimuraBounds.T.CoreArithmeticNs3798 c₁)) 𝔨 PureShimuraBounds.T.CoreArithmeticNs3798 fun C₀ : ℕ => ∀ C C', C₀ ≤ C → PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 (PureShimuraBounds.T.CoreArithmeticNs2664.core_arithmetic_eq_lem_264 x (PureShimuraBounds.T.CoreArithmeticNs3798 c)) (PureShimuraBounds.T.CoreArithmeticNs3798 c₁)) (PureShimuraBounds.T.CoreArithmeticNs3798 C)) (PureShimuraBounds.T.CoreArithmeticNs3798 C')) 𝔨 PureShimuraBounds.T.CoreArithmeticNs3798 fun k : ℕ => ∀ (D D' : PolynomialRingsNs280) (i : ArtinGaloisNs846 D D') q (s : CoreArithmeticNs1540 i c q) (τ : CoreArithmeticNs1994 s) q₁ (κ : MatrixLinearNs2634 τ c₁ C C' q₁), P k κ
end PureShimura.CoreArithmeticNs2568
end
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix NumberField
open L (MatrixLinearNs2814 matrixDef_210)
open PolynomialRingsNs1684 (CoreArithmeticNs3878)
open E (AlgClosureLoc10)
open PolynomialRingsNs606 (prod_eq_of_matrix_sum_lem CoreArithmeticNs42 IsMatrixLtPred28 ConvexMeasureCellNs8 IsSumExistsPred4 PolynomialRingsNs2190 MatrixLinearNs1204 IsSubmoduleLogCardExistsPred CoreArithmeticNs2236 IsPolynomialRingsLePred174)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166 euclid_norm_eq_lem_8)
open W (coreArithmeticDef_224 artin_galois_iff_lem_86)
def T.IsMatrixLinearMemPred56 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.Sized2 PolynomialRingsNs280] : Prop := T.IsMatrixLinearEqPred320 (PureShimuraBounds.T.convex_measure_le_lem_54 1) fun C D _ i _ _ s => ∀ τ : CoreArithmeticNs1994 s, ∀ l ∈ τ.𝓛, ∀ (Γ : Type) [Group Γ] ρ ρ' (ϱ : Γ →* PolynomialRingsNs2040 D.n l), CoreArithmeticNs92 i ρ ρ' →
  MatrixLinearNs1928 ρ ϱ → let Γ₁ := (CoreArithmeticNs20 τ l).comap ((mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C
def T.IsMatrixLinearMemPred82 [PureShimuraBounds.T.Sc] : Prop := T.IsSubmodulePropPred4 (PureShimuraBounds.T.convex_measure_le_lem_54 2) .top fun _ D _ _ _ _ _ τ _ C _ q₁ κ => ∀ l ∈ τ.𝓛, ∀ k ∈ IsMvpolyPolyTotDegEqZeroPred2 D.L (polynomialRingsDef_1212 l) (l.1 ^ (C * q₁.factorization l))⁻¹,
  mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) k ∈ CoreArithmeticNs20 τ l → ∀ k₁ ∈ G κ.D₁.L ℚ_[l], k₁.1 = κ.b.ext _ k.1 → k₁ ∈ κ.g.P l
def T.IsMatrixLinearExistsPred246 [PureShimuraBounds.T.Sc] : Prop := ∀ C₃ : ℕ, T.IsSubmodulePropPred4 (PureShimuraBounds.T.convex_measure_le_lem_54 3) (PureShimuraBounds.T.CoreArithmeticNs3798 C₃) fun k D _ i _ _ _ τ _ _ _ q₁ κ => ∃ 𝒢, (∀ R : Finset _, ↑R ⊆ κ.g.MatrixLinearNs1282 →
    (∀ q ∈ κ.g.MatrixLinearNs1282, ∃ q' ∈ R, q'⁻¹ * q ∈ κ.g.Γ.map submoduleZmodDef_2) → MatrixLinearNs1204 κ.g.Γ κ.M (κ.b.mvpoly_poly_eq_lem_4 R) 𝒢) ∧
  ∀ (Γ : Type) [Group Γ] ρ, CoreArithmeticNs42 D ρ → (∀ l ∈ τ.𝓛, ∀ ϱ : Γ →* PolynomialRingsNs2040 D.n l, MatrixLinearNs1928 ρ ϱ →
      let Γ₁ := (CoreArithmeticNs20 τ l).comap ((mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C₃) → ∃ Γ₁ : Subgroup Γ, Γ₁.index ≠ 0 ∧
    Γ₁.index ≤ (q₁ * i.N.divisors.card) ^ k ∧ ∀ g ∈ Γ₁, (ρ g (κ.M ^ 3)).map (Int.cast : ℤ → ZMod (κ.M ^ 3)) ∈ 𝒢
def T.IsAnalyticExpEventuallyPred [PureShimuraBounds.T.Sc] : Prop := ∀ n, PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs3798 n) (PureShimuraBounds.T.convex_measure_le_lem_54 1) PureShimuraBounds.T.CoreArithmeticNs3798 fun c : ℕ => ∀ D : PolynomialRingsNs280, D.n ≤ n → ∀ y ∈ D.X, ∀ g : MatrixLinearNs1452 D.n, D.Hom D g.1 →
  (euclid_norm_eq_lem_8 D y (coreArithmeticDef_224 g.1 y - y) ≤ 1 → ∀ j ≤ n, mvpoly_poly_lin_indep_le_lem D y (g ^ j) ≤ c) ∧ ∀ Z : ℕ, g ∈ (D.core_arithmetic_eq_of_matrix_lem_476 3).map submoduleZmodDef_2 →
    (Z + (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 2) ^ c * euclid_norm_eq_lem_8 D y (coreArithmeticDef_224 g.1 y - y) < 1 → ∃ a, IsNilpotent (ad D.L ℚ (submoduleDef_248 a)) ∧
      ad D.L ℚ (submoduleDef_248 a) ∈ Submodule.span ℚ {A | ∃ j ≤ n, A = (g ^ j).1} ∧ Z * euclid_norm_eq_lem_8 D y (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a)) < 1 ∧ (a = 0 → g = 1)
def T.IsMatrixLinearMemPred72 [PureShimuraBounds.T.Sc] : Prop := T.IsSubmodulePropPred4 (PureShimuraBounds.T.convex_measure_le_lem_54 3) .top fun k D _ i _ _ s τ _ _ _ q₁ κ => ∀ q₂ a a', κ.SchemesCurvesNs116 q₂ a → κ.SchemesCurvesNs116 q₂ a' → ∀ j, s.R'.z j ∈ lo D.L (-τ.hw) (-1) →
  ∀ l ∈ τ.𝓛, ∀ σ : ℂ ≃+* ℂ, let ξ := (τ.v l).ν (σ (s.R'.π j * κ.b.J' * polynomial_rings_eq_of_matrix_lem_166 (a * a'⁻¹).1 * κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J' *
      polynomial_rings_eq_of_matrix_lem_166 (a * a'⁻¹)⁻¹.1 * κ.b.J).trace * q₁ ^ k)
    ξ ≤ l.1 ^ (8 * τ.a l) ∧ ((¬ ∃ ρ, (τ.v l).ArtinGaloisNs78 ρ ∧ CoreArithmeticNs3388 i.F σ ρ) → ξ ≤ 1 ∧
      (CoreArithmeticNs3388 (s.L ⊔ s.L') σ (.refl ℂ) → ξ ≤ max (τ.r l) (l.1 ^ τ.a l)⁻¹))
def T.matrix_linear_exists_lem_1118 [PureShimuraBounds.T.Sc] : Prop := T.IsSubmodulePropPred4 (PureShimuraBounds.T.convex_measure_le_lem_54 4) .top fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (q₂ H : ℕ) a a', κ.SchemesCurvesNs116 q₂ a → κ.SchemesCurvesNs116 q₂ a' →
  mvpoly_poly_lin_indep_le_lem κ.D₁ κ.x' (a * a'⁻¹) ≤ H → (q₁ + q₂ + H) ^ k < τ.N → κ.ArtinGaloisNs1868 (a * a'⁻¹).1
def T.MatrixLinearNs1958 [PureShimuraBounds.T.Sc] : Prop := T.IsSubmodulePropPred4 (PureShimuraBounds.T.convex_measure_le_lem_54 2) .top fun k _ _ i _ _ _ _ _ _ _ _ κ => ∀ N : ℕ, 0 < N →
  {A | ∃ d ∈ Q κ.D₁, CoreArithmeticNs3878 N d.1 ∧ κ.ArtinGaloisNs1868 d.1 ∧ A = polynomial_rings_eq_of_matrix_lem_166 d⁻¹.1 * κ.b.J * i.e}.encard ≤ ((2 * N.divisors.card) ^ k : ℕ)
def T.CurveReduction [PureShimuraBounds.T.Sc] : Prop := T.IsSubmodulePropPred4 (PureShimuraBounds.T.convex_measure_le_lem_54 3) .top fun k _ _ _ _ _ _ _ _ _ _ q₁ κ => ∀ (q₂ : ℕ) a y y', κ.SchemesCurvesNs116 q₂ a → y' = a.1 *ᵥ submoduleDef_248 y →
  IsNilpotent (ad κ.D₁.L ℚ y') → κ.ArtinGaloisNs1868 (ad κ.D₁.L ℚ y') → (q₁ + q₂) ^ k * euclid_norm_eq_lem_8 κ.D₁ κ.x' (matrix_linear_prop_of_prime_lem_26 y') < 1 → y = 0
def T.IsMatrixLinearEventuallyPred32 [PureShimuraBounds.T.Sc] : Prop := T.IsSubmodulePropPred4 (PureShimuraBounds.T.convex_measure_le_lem_54 5) .top fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (E Z r : ℕ) (R R' : Finset _), R' ⊆ R →
  κ.g.CoreArithmeticNs82 R' → (q₁ + E) ^ k < τ.N → (q₁ + E) ^ k ≤ Z → r * ((q₁ + E) * i.N.divisors.card) ^ k ≤ R'.card →
  PolynomialRingsNs2190 κ.g.Γ κ.M (κ.b.mvpoly_poly_eq_lem_4 R) i.p i.p' E Z r i.x'
end PureShimura.CoreArithmeticNs2568
end
