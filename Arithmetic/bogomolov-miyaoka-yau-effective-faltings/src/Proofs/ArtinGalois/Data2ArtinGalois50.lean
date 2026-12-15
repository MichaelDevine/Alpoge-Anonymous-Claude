import Proofs.ArtinGalois.Data2SumProdStruct
import Proofs.WittSubspace.ParshinWittSubspaceNs18

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

set_option linter.unusedVariables false

variable {k K : Type} [Field k] [Field K] [Algebra k K] {S : WittSubspaceNs8}

namespace PolynomialRingsNs50

variable (z : PolynomialRingsNs50 k S) (v : k → ℝ) (ν : ℕ) (m : ℕ → ℕ)

def artinGaloisDef_50 (t : CoreArithmeticNs3794 S) (j : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))) : k :=
  ((z.E.submatrix id S.σ).updateRow j fun l => z.complex_analytic_eq_lem_98 ν l t).det / (z.E.submatrix id S.σ).det

def exp_eventually_lem_18 (j : ℕ) : CoreArithmeticNs3794 S → ℝ := Sum.elim (fun _ => (v z.q ^ m j)⁻¹) (Sum.elim (fun _ => (v z.q)⁻¹) fun _ => 0)

def IsConvexMeasureLePred100 : ℝ := Real.log (max 1 (⨆ x : CoreArithmeticNs3794 S × {j : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) // j.1 < ν},
  v (z.artinGaloisDef_50 ν x.1 x.2) * z.exp_eventually_lem_18 v m x.2.1 x.1))

end PolynomialRingsNs50

namespace CombinatoricsGraphNs

variable (z : CombinatoricsGraphNs k S) (J : ℕ) (v : k → ℝ)

def artinGaloisDef_322 (x : Fin S.g × WittSubspaceNs18 S.g J) : ℝ :=
  (2 * S.g - 2) * (max ((z.c x.1).matrixLinearDef_20 v x.2.ν) (artin_galois_exists_lem_16 v z.b z.u 1 - x.2.α * tau_2 v (z.c x.1).q) +
    artin_galois_exists_lem_16 v z.b z.u S.r - artin_galois_exists_lem_16 v z.b z.u 1) + 3 * x.2.z * tau_2 v (z.c x.1).q +
      S.A * ((z.c x.1).delta v (wt v z.b z.ξ) + (z.c x.1).IsConvexMeasureLePred100 v x.2.ν x.2.m)

def artinGaloisDef_808 : ℝ := min ((2 * S.g - 2) * artin_galois_exists_lem_16 v z.b z.u S.r) (⨅ x, z.artinGaloisDef_322 J v x)

def artinGaloisDef_1260 : ℝ := S.m * (S.m - 1) / 2 * z.artinGaloisDef_808 J v + z.convex_measure_eq_lem_7024 v - z.logDef_36 v

end CombinatoricsGraphNs

def SchemesCurvesNs262.gen (D : SchemesCurvesNs262 k K S) (ν : Fin S.g) (n : ℕ) : CoreArithmeticNs3794 S → K :=
  Sum.elim (fun t => (D.G ν _ t.1 * D.X.D (D.G ν _ t.2.1) - D.G ν _ t.2.1 * D.X.D (D.G ν _ t.1)) * D.G ν _ t.2.2)
    (Sum.elim (fun t => if n ≤ t.1.1 then D.G ν _ t.1 * D.G ν _ t.2 else 0) fun t => D.q ν • D.G ν _ t)

namespace ArtinGaloisNs1314

def ArtinGaloisClosureNs {K : Type} [Field K] (A : Subfield K) (f : ConvexMeasureNs42 K → ℝ) : Prop := ∃ n : ℕ, n ≠ 0 ∧ MatrixLinearRingNs2 A fun τ => n * f τ

def IsArtinGaloisLePred116 (g n₀ n₁ A : ℕ) : Prop := IsArtinGaloisPropPred4 fun L Ω F _ _ _ _ _ X β s b => genus Ω F = g →
  ∀ (r J : ℕ) (κ : WittSubspaceNs18 g J) (u : Fin r → Fin s → Ω) (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω)
    (δ θ : ℝ), 0 ≤ δ → 0 ≤ θ → (∀ a, ∀ η ∈ X.R 2 0, ξ a η = mvpoly_poly_eq_lem_28 X b (u a) η) →
    CoreArithmeticNs156 (fun a => β a) X b n₀ n₁ G q κ.ν u δ θ → MatrixLinearReductionNs (fun a => β a) X n₀ n₁ G q κ.ν κ.m δ →
      IsSumExistsPred50 L X β ξ ((2 * g - 2) * (max θ (artin_galois_exists_lem_16 (fun a => β a) b u 1 - κ.α * tau_2 (fun a => β a) q) +
        artin_galois_exists_lem_16 (fun a => β a) b u r - artin_galois_exists_lem_16 (fun a => β a) b u 1) + 3 * κ.z * tau_2 (fun a => β a) q + A * δ)

def IsSumIffPred : Prop := MatrixLinearStruct314 fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v → ∀ (ν : Fin S.g) (n : ℕ),
  (∀ t, ∃ c, (D.abelianHeightsDef_4 ν).artinGaloisDef_1142 v n t = v c) ∧ 0 < detProdDef v ((D.abelianHeightsDef_4 ν).IsSubmoduleAbsExistsPred66 n) ((D.abelianHeightsDef_4 ν).artinGaloisDef_1142 v n) ∧
    ∀ η, η ∈ artin_galois_prop_of_mvpoly_poly_lem_6 v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) n ↔
      ∃ a, norm_integral_eq_of_measurable_lem v ((D.abelianHeightsDef_4 ν).IsSubmoduleAbsExistsPred66 n) ((D.abelianHeightsDef_4 ν).artinGaloisDef_1142 v n) a ≤ 1 ∧ η = ∑ i, a i • D.G ν 2 i

def IsFinPlaceFinrankExistsPred2 : Prop := MatrixLinearStruct314 fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v →
  v (S.L.factorial : k) = 1 → ∀ (ν : Fin S.g) (n : ℕ), 0 ≤ (D.abelianHeightsDef_4 ν).delta v (wt v D.b D.abelian_heights_le_lem_14.ξ) ∧
    0 ≤ (D.abelianHeightsDef_4 ν).matrixLinearDef_20 v n ∧ (∀ δ, (D.abelianHeightsDef_4 ν).delta v (wt v D.b D.abelian_heights_le_lem_14.ξ) ≤ δ →
      CoreArithmeticNs156 v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) n D.u δ ((D.abelianHeightsDef_4 ν).matrixLinearDef_20 v n)) ∧
    ∀ θ, 0 ≤ θ → CoreArithmeticNs156 v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) n D.u 0 θ →
      (D.abelianHeightsDef_4 ν).delta v (wt v D.b D.abelian_heights_le_lem_14.ξ) = 0 ∧ (D.abelianHeightsDef_4 ν).matrixLinearDef_20 v n ≤ θ

def IsArtinGaloisIffPred100 : Prop := MatrixLinearStruct314 fun S k K _ _ _ D => ∀ (v : AbsoluteValue k ℝ) (ν : Fin S.g) (n : ℕ) (m : ℕ → ℕ),
  0 ≤ (D.abelianHeightsDef_4 ν).IsConvexMeasureLePred100 v n m ∧ ∀ δ, 0 ≤ δ → ((D.abelianHeightsDef_4 ν).IsConvexMeasureLePred100 v n m ≤ δ ↔ MatrixLinearReductionNs v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) n m δ)

def ArtinGaloisStruct578 : Prop := ∀ (K : Type) [Field K] (A : Subfield K) (S : WittSubspaceNs8) (z : CombinatoricsGraphNs K S) (J : ℕ), z.IsSumExistsPred2 A →
  ArtinGaloisClosureNs A (fun τ => (z.map τ.φ).artinGaloisDef_808 J τ.v) ∧ ArtinGaloisClosureNs A fun τ => (z.map τ.φ).artinGaloisDef_1260 J τ.v

def CoreArithmeticNs1034 : Prop := MatrixLinearStruct314 fun S Ω F _ _ _ D => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω) (J n' : ℕ)
  (p : Fin n' → MvPolynomial (Fin S.s) ℤ), CoreArithmeticValuesNs L t → IsArtinGaloisLePred116 S.g S.n₀ S.n₁ S.A → IsMvpolyPolyLinIndepIffPred4 p D.b D.u →
    ConvexMeasureNs18 (fun β : ArtinGaloisDefsNs6 L t => D.abelian_heights_le_lem_14.artinGaloisDef_808 J (IsIntegralExistsPred β.1)) → 0 ≤ integrable_integral_eq_of_tendsto_lem fun β : ArtinGaloisDefsNs6 L t => D.abelian_heights_le_lem_14.artinGaloisDef_1260 J (IsIntegralExistsPred β.1)

def ArtinGaloisDegreeNs : Prop := IsArtinGaloisPropPred128 fun I U K _ φ κ _ a => ∀ (S : WittSubspaceNs8) (F : Type) [Field F] [Algebra K F] [MatrixLinearNs232 K F]
  (D : SchemesCurvesNs262 K F S) (J n' : ℕ) (p : Fin n' → MvPolynomial (Fin S.s) ℤ) (A : Subfield K), D.MatrixLinearNs1792 →
  IsArtinGaloisLePred116 S.g S.n₀ S.n₁ S.A → IsMvpolyPolyLinIndepIffPred4 p D.b D.u → D.abelian_heights_le_lem_14.IsSumExistsPred2 A → ∀ ε > (0 : ℝ), ∃ (C : ℝ) (Z : Finset K), (Z : Set K) ⊆ A ∧
    ∀ᶠ i in U, WittSubspaceNs2.FinPlaceStruct2 fun E _ _ _ => ∀ T : Ext E, (∀ c ∈ Z, ArtinGaloisNs846 E (φ i c)) →
      mvpolyPolyDef_48 T (fun v => (D.abelian_heights_le_lem_14.map (φ i)).artinGaloisDef_1260 J v) ∧
        -(finrank ℚ E * (ε * ht (fun t => φ i (a t)) + C)) ≤ T.matrix_linear_eq_lem_60 fun v => (D.abelian_heights_le_lem_14.map (φ i)).artinGaloisDef_1260 J v

structure IsFinPlaceExistsPred2 {E K : Type} [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] (T : Ext E)
    {S : WittSubspaceNs8} (D : SchemesCurvesNs262 ArtinGaloisStruct462 K S) (N J : ℕ) (f : Fin (dim S.g S.m) → K) (y l : AbsoluteValue ArtinGaloisStruct462 ℝ → ℝ) : Prop where
  fs : mvpolyPolyDef_48 T y ∧ mvpolyPolyDef_48 T l
  convex_measure_eq_lem_7024 : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim S.g S.m) → Place ArtinGaloisStruct462 K, (∀ j, (Q j).suppSumProdDef 0 D.X.x) →
    Real.exp (l v) * wittSubspaceDef_946 v D.X D.b S.m f Q ≤ 1
  inf : ∀ v, (2 * S.g - 2) * artin_galois_exists_lem_16 (T.inf v) D.b D.u S.r ≤ y (T.inf v)
  fin : ∀ v, (2 * S.g - 2) * artin_galois_exists_lem_16 (T.fin v) D.b D.u S.r ≤ y (T.fin v) ∨ T.fin v (N.factorial : ArtinGaloisStruct462) = 1 ∧
    ∃ ν : Fin S.g, IsWittSubspaceExistsPred22 (T.fin v) D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) J D.u (y (T.fin v))

def IsLogHeightDiscrFinrankExistsPred14 : Prop := WittSubspaceNs2.FinPlaceStruct2 fun E _ _ _ => ∀ (T : Ext E) (S : WittSubspaceNs8) (K : Type) [Field K] [Algebra ArtinGaloisStruct462 K]
  [MatrixLinearNs232 ArtinGaloisStruct462 K] (D : SchemesCurvesNs262 ArtinGaloisStruct462 K S) (N J : ℕ) (f : Fin (dim S.g S.m) → K) (f₁ : Fin S.g → K) Z V y l, D.MatrixLinearNs1792 →
  S.L ≤ N → LinearRecurrenceNs4 D.X S.m f → IsArtinGaloisPropPred78 D.X D.b S.L₁ f₁ Z V → (∀ a ∈ Z, ArtinGaloisNs846 E a) → (∀ i j, ArtinGaloisNs846 E (val_prod_le_lem D.Q' f i j)) →
  (∀ i j, ArtinGaloisNs846 E (val_prod_le_lem D.Q₁ f₁ i j)) → IsFinPlaceExistsPred2 T D N J f y l → mvpolyPolyDef_48 T (fun v => D.abelian_heights_le_lem_14.artinGaloisDef_1260 J v) →
    T.matrix_linear_eq_lem_60 (fun v => D.abelian_heights_le_lem_14.artinGaloisDef_1260 J v) + T.matrix_linear_eq_lem_60 l ≤ S.m * (S.m - 1) / 2 * T.matrix_linear_eq_lem_60 y + finrank ℚ E * V

def CoreArithmeticNs94 : Prop := ∀ (g n n₀ n₁ A N L₁ J m s n' : ℕ) (A₀ ε : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ), 0 ≤ A₀ →
  IsArtinGaloisLePred116 g n₀ n₁ A → 2 ≤ m → 0 < ε → ∃ A₂ : ℝ, IsMatrixLinearPropPred22 n fun F K _ _ _ _ _ C => ∀ (L : ℕ) (X : Frame ArtinGaloisStruct462 K)
    (b : Fin s → ArtinGaloisStruct462) (e : ∀ w, Fin (dim g w) → K) (r : ℕ) (u : Fin r → Fin s → ArtinGaloisStruct462) (f₁ : Fin g → K) Z V,
      ArtinGaloisNs22 g n₀ n₁ N L C.z X b e → (N + 1) ^ 2 ≤ L₁ → IsArtinGaloisPropPred78 X b L₁ f₁ Z V → ht b ≤ A₀ * (C.H + 1) → CoreArithmeticNs2844 p b u →
        IsWittSubspacePropPred58 g n₀ n₁ N J m X b e u ε (V + ε * (C.H + 1) + A₂)

end ArtinGaloisNs1314

end Arithmetic2.Parshin.Data2
