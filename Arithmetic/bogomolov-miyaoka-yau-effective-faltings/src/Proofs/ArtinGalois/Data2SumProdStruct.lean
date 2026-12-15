import Proofs.ArtinGalois.Data2ProdLe

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

set_option linter.unusedVariables false

def SumProdStruct : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (L : ℕ) (Λ : Finset ℕ) (p : Polynomial k) (c e : k)
  (t : ℝ), β (L.factorial : k) = 1 → (∀ l ∈ Λ, l ≤ L) → p.natDegree < Λ.card → e ≠ 0 →
    (∀ l ∈ Λ, matrix_linear_le_lem_4 β (p.eval (c + l * e)) ≤ t) → matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) p c (β e) ≤ t

def Regular2 : Prop := IsArtinGaloisPropPred94 fun k K _ _ _ X _ b => ∀ w : ℕ, ∀ φ ∈ X.R w 0,
  (∀ w' : ℕ, ∀ ψ ∈ X.R w' 0, φ * ψ ∈ X.R (w + w' : ℕ) 0) ∧
  (∀ ψ ∈ X.R w 0, φ * X.D ψ - ψ * X.D φ ∈ X.R (2 * w + 1 : ℕ) 0) ∧
  (∀ y : Place k K, y.suppSumProdDef 0 X.x → y.suppSumProdDef 0 (φ * derivDef_8 X b ^ w)) ∧
  ∀ y : Place k K, y.suppSumProdDef 0 X.x → y.val X.x ∉ Set.range b → y.suppSumProdDef 0 φ ∧ y.suppSumProdDef 0 (X.D φ)

def IsArtinGaloisNeZeroPred20 : Prop := IsArtinGaloisPropPred94 fun k K _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (N w : ℕ), deg_ne_lem X ≤ N →
  β (N.factorial : k) = 1 → ∀ φ ∈ X.R w 0, (φ ≠ 0 → 0 < mkPlacedTensor (matrix_linear_le_lem_4 β) X b w φ) ∧ ∀ y : Place k K, y.suppSumProdDef 0 X.x →
    y.val X.x ∉ Set.range b → matrix_linear_le_lem_4 β (y.val φ) * (⨅ l, matrix_linear_le_lem_4 β (y.val X.x - b l)) ^ w ≤ mkPlacedTensor (matrix_linear_le_lem_4 β) X b w φ

def IsArtinGaloisLePred6 : Prop := IsArtinGaloisPropPred94 fun k K _ _ _ X s b => ∀ (β : Valuation k ℝ≥0) (L w : ℕ), 0 < w → ConvexMeasureNs1206 X s w L →
  β (L.factorial : k) = 1 → ∀ φ ∈ X.R w 0, ∀ t : ℝ, 0 ≤ t →
    (∀ y ∈ measurableDef_6 X b L, matrix_linear_le_lem_4 β (y.val φ) * (⨅ l, matrix_linear_le_lem_4 β (y.val X.x - b l)) ^ w ≤ t) → mkPlacedTensor (matrix_linear_le_lem_4 β) X b w φ ≤ t

def IsWittSubspacePropPred44 (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (_ : Frame k K) (s : ℕ) (_ : Fin s → k)
    (_ _ M : ℕ) (_ : Fin M → Place k K) (r : ℕ), (Fin r → K) → Prop) : Prop :=
  IsArtinGaloisPropPred94 fun k K _ _ _ X s b => ∀ (L w M : ℕ) (Q : Fin M → Place k K) (r : ℕ) (f : Fin r → K), 0 < w →
    ConvexMeasureNs1206 X s w L → Set.range Q = measurableDef_6 X b L → (∀ i, f i ∈ X.R w 0) → p k K X s b L w M Q r f

def PointBounds : Prop := IsWittSubspacePropPred44 fun k K _ _ _ X s b L w M Q r f =>
  (LinearIndependent k f → LinearIndependent k (val_prod_le_lem Q f)) ∧
  (∀ (r' : ℕ) (g : Matrix (Fin r') (Fin r) k), val_prod_le_lem Q (fun i => ∑ j, g i j • f j) = g * val_prod_le_lem Q f ∧
    val_prod_le_lem Q (fun i => X.D (∑ j, g i j • f j)) = g * val_prod_le_lem Q fun j => X.D (f j)) ∧
  ∀ v : AbsoluteValue k ℝ, (∀ j, ∃ c, c ≠ 0 ∧ wt v b (fun j => (Q j).val X.x) w j = v c) ∧
    (IsNonarchimedean v → v (L.factorial : k) = 1 → ∀ a,
      mkPlacedTensor v X b w (∑ i, a i • f i) = norm_integral_eq_of_measurable_lem v (val_prod_le_lem Q f) (wt v b (fun j => (Q j).val X.x) w) a)

def ConvexMeasureNs44 : Prop := IsArtinGaloisPropPred94 fun k K _ _ _ X _ b => ∀ L, ∃ (M : ℕ) (Q : Fin M → Place k K), Set.range Q = measurableDef_6 X b L

def PolynomialRingsNs74 : Prop := IsWittSubspacePropPred44 fun k K _ _ _ X s b L w M Q r f => LinearRecurrenceNs4 X w f →
  (∃ (σ : Fin r → Fin M) (f' : Fin r → K), LinearRecurrenceNs4 X w f' ∧ (val_prod_le_lem Q f').submatrix id σ = 1) ∧
  ∀ (σ : Fin r → Fin M) (f' : Fin r → K), LinearRecurrenceNs4 X w f' → (val_prod_le_lem Q f').submatrix id σ = 1 →
    ((val_prod_le_lem Q f).submatrix id σ).det ≠ 0 ∧ val_prod_le_lem Q f = (val_prod_le_lem Q f).submatrix id σ * val_prod_le_lem Q f' ∧
      ∀ T : Subfield k, (∀ i j, val_prod_le_lem Q f i j ∈ T) → ∀ i j, val_prod_le_lem Q f' i j ∈ T

def MatrixLinearStruct314 (p : ∀ (S : WittSubspaceNs8) (k K : Type) [Field k] [Field K] [Algebra k K], SchemesCurvesNs262 k K S → Prop) : Prop :=
  ∀ (S : WittSubspaceNs8) (k K : Type) [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (D : SchemesCurvesNs262 k K S), D.MatrixLinearNs1792 → p S k K D

def IsSumIffPred : Prop := MatrixLinearStruct314 fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v → ∀ ν : Fin S.g,
  (∀ t, ∃ c, (D.abelianHeightsDef_4 ν).artinGaloisDef_1142 v ν t = v c) ∧ 0 < detProdDef v ((D.abelianHeightsDef_4 ν).IsSubmoduleAbsExistsPred66 ν) ((D.abelianHeightsDef_4 ν).artinGaloisDef_1142 v ν) ∧
    ∀ η, η ∈ artin_galois_prop_of_mvpoly_poly_lem_6 v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) ν ↔
      ∃ a, norm_integral_eq_of_measurable_lem v ((D.abelianHeightsDef_4 ν).IsSubmoduleAbsExistsPred66 ν) ((D.abelianHeightsDef_4 ν).artinGaloisDef_1142 v ν) a ≤ 1 ∧ η = ∑ i, a i • D.G ν 2 i

def IsFinPlaceFinrankExistsPred2 : Prop := MatrixLinearStruct314 fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v →
  v (S.L.factorial : k) = 1 → ∀ ν : Fin S.g, 0 ≤ (D.abelianHeightsDef_4 ν).delta v (wt v D.b D.abelian_heights_le_lem_14.ξ) ∧ 0 ≤ (D.abelianHeightsDef_4 ν).matrixLinearDef_20 v ν ∧
    CoreArithmeticNs156 v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) ν D.u ((D.abelianHeightsDef_4 ν).delta v (wt v D.b D.abelian_heights_le_lem_14.ξ)) ((D.abelianHeightsDef_4 ν).matrixLinearDef_20 v ν) ∧
    ∀ θ, 0 ≤ θ → CoreArithmeticNs156 v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) ν D.u 0 θ →
      (D.abelianHeightsDef_4 ν).delta v (wt v D.b D.abelian_heights_le_lem_14.ξ) = 0 ∧ (D.abelianHeightsDef_4 ν).matrixLinearDef_20 v ν ≤ θ

def IsArtinGaloisEqPred768 : Prop := ∀ (S : WittSubspaceNs8) (K : Type) [Field K] (A : Subfield K) (z : PolynomialRingsNs50 K S) (ν : ℕ)
  (ω : ConvexMeasureNs42 K → ℕ → Fin S.M → ℝ), z.IsSumExistsPred2 A → (∀ w j, CombinatoricsGraphNs4 A fun τ => ω τ w j) →
    MatrixLinearRingNs2 A (fun τ => (z.map τ.φ).matrixLinearDef_20 τ.v ν) ∧ MatrixLinearRingNs2 A fun τ => (z.map τ.φ).delta τ.v (ω τ)

def ArtinGaloisStruct340 : Prop := ∀ (K : Type) [Field K] (A : Subfield K),
  (∀ (s M w : ℕ) (b : Fin s → K) (ξ : Fin M → K), (∀ i, b i ∈ A) → (∀ j, ξ j ∈ A) → ∀ j,
    CombinatoricsGraphNs4 A fun τ => wt τ.v (fun i => τ.φ (b i)) (fun j => τ.φ (ξ j)) w j) ∧
  ∀ (S : WittSubspaceNs8) (z : CombinatoricsGraphNs K S), z.IsSumExistsPred2 A → MatrixLinearRingNs2 A (fun τ => (z.map τ.φ).sumDef_256 τ.v) ∧ MatrixLinearRingNs2 A fun τ => (z.map τ.φ).wittSubspaceDef_534 τ.v

def Tangent2 : Prop := ∀ (k : Type) [Field k] (s r n' : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → k)
  (u : Fin r → Fin s → k), (IsMvpolyPolyLinIndepIffPred4 p b u → ∀ d : Derivation ℤ k k, ∃ c : Fin r → k, ∀ i, d (b i) = ∑ a, c a * u a i) ∧
  ∀ (I k' : Type) [Field k'] (U : Filter I) (φ : I → k → k'), TensorLiouvilleNs154 U (B := fun _ => k') φ →
    ∀ᶠ i in U, IsMvpolyPolyLinIndepIffPred4 p (fun j => φ i (b j)) (fun a j => φ i (u a j)) ↔ IsMvpolyPolyLinIndepIffPred4 p b u

def ArtinGaloisStruct388 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∃ d : Derivation ℤ Ω Ω, d t = 1 ∧ ∀ c, d (algebraMap L Ω c) = 0

def CoreArithmeticNs56 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ (s N w M r : ℕ) (b : Fin s → Ω) (Q : Fin M → Place Ω F)
  (f : Fin r → F), MatrixLinearNs118 C.X b → 0 < w → ConvexMeasureNs1206 C.X s w N → Set.range Q = measurableDef_6 C.X b N → LinearRecurrenceNs4 C.X w f →
  MatrixLinearLocalNs (C.ν w) (C.X.R w 0) → ∀ ψ : ArtinGaloisDefsNs6 L t → ℝ,
    (∀ β, ψ β = Real.log (detProdDef (IsIntegralExistsPred β.1) (val_prod_le_lem Q f) (wt (IsIntegralExistsPred β.1) b (fun j => (Q j).val C.X.x) w))) →
      ConvexMeasureNs18 ψ ∧ integrable_integral_eq_of_tendsto_lem ψ = -submoduleDef_78 (C.ν w) (C.X.R w 0)

def CoreArithmeticNs1034 : Prop := MatrixLinearStruct314 fun S Ω F _ _ _ D => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω) (n' : ℕ)
  (p : Fin n' → MvPolynomial (Fin S.s) ℤ), CoreArithmeticValuesNs L t → IsArtinGaloisLePred116 S.g S.n₀ S.n₁ S.A → IsMvpolyPolyLinIndepIffPred4 p D.b D.u →
    ConvexMeasureNs18 (fun β : ArtinGaloisDefsNs6 L t => D.abelian_heights_le_lem_14.sumDef_256 (IsIntegralExistsPred β.1)) → 0 ≤ integrable_integral_eq_of_tendsto_lem fun β : ArtinGaloisDefsNs6 L t => D.abelian_heights_le_lem_14.wittSubspaceDef_534 (IsIntegralExistsPred β.1)

def IsArtinGaloisEventuallyPred16 : Prop := IsMatrixLinearPropPred98 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (S : WittSubspaceNs8) (D : SchemesCurvesNs262 k₀ F₀ S), D.X = X₀ →
  D.MatrixLinearNs1792 → ∀ᶠ i in U, (D.push (X i) (φ i) (Φ i) (sp i)).MatrixLinearNs1792 ∧ (D.push (X i) (φ i) (Φ i) (sp i)).abelian_heights_le_lem_14 = D.abelian_heights_le_lem_14.map (φ i)

def mvpolyPolyDef_48 {E : Type} [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462] (T : Ext E) (y : AbsoluteValue ArtinGaloisStruct462 ℝ → ℝ) : Prop :=
  (Function.support fun v => y (T.fin v)).Finite

def ArtinGaloisDegreeNs : Prop := IsArtinGaloisPropPred128 fun I U K _ φ κ _ a => ∀ (S : WittSubspaceNs8) (F : Type) [Field F] [Algebra K F] [MatrixLinearNs232 K F]
  (D : SchemesCurvesNs262 K F S) (n' : ℕ) (p : Fin n' → MvPolynomial (Fin S.s) ℤ) (A : Subfield K), D.MatrixLinearNs1792 →
  IsArtinGaloisLePred116 S.g S.n₀ S.n₁ S.A → IsMvpolyPolyLinIndepIffPred4 p D.b D.u → D.abelian_heights_le_lem_14.IsSumExistsPred2 A → ∀ ε > (0 : ℝ), ∃ (C : ℝ) (Z : Finset K), (Z : Set K) ⊆ A ∧
    ∀ᶠ i in U, WittSubspaceNs2.FinPlaceStruct2 fun E _ _ _ => ∀ T : Ext E, (∀ c ∈ Z, ArtinGaloisNs846 E (φ i c)) →
      mvpolyPolyDef_48 T (fun v => (D.abelian_heights_le_lem_14.map (φ i)).wittSubspaceDef_534 v) ∧
        -(finrank ℚ E * (ε * ht (fun t => φ i (a t)) + C)) ≤ T.matrix_linear_eq_lem_60 fun v => (D.abelian_heights_le_lem_14.map (φ i)).wittSubspaceDef_534 v

def IsFinrankLePred : Prop := WittSubspaceNs2.FinPlaceStruct2 fun E _ _ _ => ∀ T : Ext E, (∀ v, IsNonarchimedean (T.fin v)) ∧
  (∀ y y', mvpolyPolyDef_48 T y → mvpolyPolyDef_48 T y' → mvpolyPolyDef_48 T (fun v => y v + y' v) ∧ T.matrix_linear_eq_lem_60 (fun v => y v + y' v) = T.matrix_linear_eq_lem_60 y + T.matrix_linear_eq_lem_60 y' ∧
    ∀ c : ℝ, (∀ v, y (T.inf v) ≤ y' (T.inf v) + c) → (∀ v, y (T.fin v) ≤ y' (T.fin v)) →
      T.matrix_linear_eq_lem_60 y ≤ T.matrix_linear_eq_lem_60 y' + finrank ℚ E * c) ∧
  (∀ y (c : ℝ), mvpolyPolyDef_48 T y → mvpolyPolyDef_48 T (fun v => c * y v) ∧ T.matrix_linear_eq_lem_60 (fun v => c * y v) = c * T.matrix_linear_eq_lem_60 y) ∧
  (∀ (ι : Type) [Fintype ι] (y : ι → AbsoluteValue ArtinGaloisStruct462 ℝ → ℝ), (∀ i, mvpolyPolyDef_48 T (y i)) →
    mvpolyPolyDef_48 T (fun v => ∑ i, y i v) ∧ T.matrix_linear_eq_lem_60 (fun v => ∑ i, y i v) = ∑ i, T.matrix_linear_eq_lem_60 (y i)) ∧
  ∀ a, ArtinGaloisNs846 E a → mvpolyPolyDef_48 T (fun v => Real.log (v a)) ∧ T.matrix_linear_eq_lem_60 (fun v => Real.log (v a)) = 0

def CoreArithmeticNs202 : Prop := ∀ (κ : Type) [Fintype κ] (a : κ → ArtinGaloisStruct462) (h : ℝ), (∀ t, ht ![a t] ≤ h) → ht a ≤ Fintype.card κ * h

def CombinatoricsGraphNs72 : Prop := ∀ N : ℕ, ∃ A : ℝ, 0 ≤ A ∧ WittSubspaceNs2.FinPlaceStruct2 fun E _ _ _ => ∀ (T : Ext E) (s : ℕ) (b : Fin s → ArtinGaloisStruct462)
  (i j : Fin s) (l : ℕ) (ξ : ArtinGaloisStruct462), s ≤ N → l ≤ N → (∀ i, ArtinGaloisNs846 E (b i)) → ξ = b i + l * (b j - b i) → ξ ∉ Set.range b →
    mvpolyPolyDef_48 T (fun v => -Real.log (⨅ l, v (ξ - b l))) ∧
      T.matrix_linear_eq_lem_60 (fun v => -Real.log (⨅ l, v (ξ - b l))) ≤ finrank ℚ E * (A * (ht b + 1))

structure IsFinPlaceExistsPred2 {E K : Type} [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] (T : Ext E)
    {S : WittSubspaceNs8} (D : SchemesCurvesNs262 ArtinGaloisStruct462 K S) (N : ℕ) (f : Fin (dim S.g S.m) → K) (y l : AbsoluteValue ArtinGaloisStruct462 ℝ → ℝ) : Prop where
  fs : mvpolyPolyDef_48 T y ∧ mvpolyPolyDef_48 T l
  convex_measure_eq_lem_7024 : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim S.g S.m) → Place ArtinGaloisStruct462 K, (∀ j, (Q j).suppSumProdDef 0 D.X.x) →
    Real.exp (l v) * wittSubspaceDef_946 v D.X D.b S.m f Q ≤ 1
  inf : ∀ v, (2 * S.g - 2) * artin_galois_exists_lem_16 (T.inf v) D.b D.u S.r ≤ y (T.inf v)
  fin : ∀ v, (2 * S.g - 2) * artin_galois_exists_lem_16 (T.fin v) D.b D.u S.r ≤ y (T.fin v) ∨ T.fin v (N.factorial : ArtinGaloisStruct462) = 1 ∧
    ∃ (ν : Fin S.g) (θ : ℝ), 0 ≤ θ ∧ CoreArithmeticNs156 (T.fin v) D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) ν D.u 0 θ ∧ (2 * S.g - 2) *
      (θ + artin_galois_exists_lem_16 (T.fin v) D.b D.u S.r - artin_galois_exists_lem_16 (T.fin v) D.b D.u 1) + 3 * ν * tau_2 (T.fin v) (D.q ν) ≤ y (T.fin v)

def IsArtinGaloisEqPred412 : Prop := IsWittSubspacePropPred44 fun k K _ _ _ X s b L w M Q r f => ∀ v : AbsoluteValue k ℝ,
  IsWittSubspaceEqPred1374 v X b L w f = detProdDef v (val_prod_le_lem Q f) (wt v b (fun j => (Q j).val X.x) w)

def IsArtinGaloisPropPred78 {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] (X : Frame ArtinGaloisStruct462 K) {s g : ℕ} (b : Fin s → ArtinGaloisStruct462) (L : ℕ) (f : Fin g → K)
    (Z : Finset ArtinGaloisStruct462) (V : ℝ) : Prop := LinearRecurrenceNs4 X 1 f ∧ WittSubspaceNs2.FinPlaceStruct2 fun E _ _ _ => ∀ T : Ext E, (∀ a ∈ Z, ArtinGaloisNs846 E a) →
  mvpolyPolyDef_48 T (fun v => -Real.log (IsWittSubspaceEqPred1374 v X b L 1 f)) ∧ T.matrix_linear_eq_lem_60 (fun v => -Real.log (IsWittSubspaceEqPred1374 v X b L 1 f)) = finrank ℚ E * V

def CoreArithmeticNs172 : Prop := ∀ (K : Type) [Field K] [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K] (X : Frame ArtinGaloisStruct462 K) (s g L : ℕ)
  (b : Fin s → ArtinGaloisStruct462), MatrixLinearNs118 X b → ConvexMeasureNs1206 X s 1 L → (genus ArtinGaloisStruct462 K = g → 2 ≤ g → ∃ f : Fin g → K, LinearRecurrenceNs4 X 1 f) ∧
    ∀ f : Fin g → K, LinearRecurrenceNs4 X 1 f → ∃ Z V, IsArtinGaloisPropPred78 X b L f Z V

def IsArtinGaloisExistsPred464 : Prop := ∀ g L : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ (K : Type) [Field K] [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K]
  (X : Frame ArtinGaloisStruct462 K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462) (V : ℝ), MatrixLinearNs118 X b → ConvexMeasureNs1206 X s 1 L → WittSubspaceLawsNs2 X b g L V →
    V ≤ A * (ht b + 1)

def IsLogHeightDiscrFinrankExistsPred14 : Prop := WittSubspaceNs2.FinPlaceStruct2 fun E _ _ _ => ∀ (T : Ext E) (S : WittSubspaceNs8) (K : Type) [Field K] [Algebra ArtinGaloisStruct462 K]
  [MatrixLinearNs232 ArtinGaloisStruct462 K] (D : SchemesCurvesNs262 ArtinGaloisStruct462 K S) (N : ℕ) (f : Fin (dim S.g S.m) → K) (f₁ : Fin S.g → K) Z V y l, D.MatrixLinearNs1792 →
  S.L ≤ N → LinearRecurrenceNs4 D.X S.m f → IsArtinGaloisPropPred78 D.X D.b S.L₁ f₁ Z V → (∀ a ∈ Z, ArtinGaloisNs846 E a) → (∀ i j, ArtinGaloisNs846 E (val_prod_le_lem D.Q' f i j)) →
  (∀ i j, ArtinGaloisNs846 E (val_prod_le_lem D.Q₁ f₁ i j)) → IsFinPlaceExistsPred2 T D N f y l → mvpolyPolyDef_48 T (fun v => D.abelian_heights_le_lem_14.wittSubspaceDef_534 v) →
    T.matrix_linear_eq_lem_60 (fun v => D.abelian_heights_le_lem_14.wittSubspaceDef_534 v) + T.matrix_linear_eq_lem_60 l ≤ S.m * (S.m - 1) / 2 * T.matrix_linear_eq_lem_60 y + finrank ℚ E * V

def FinrankStruct2 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (z : Fin 2 → K),
  adjoin k (Set.range z) = ⊤ → ∃ (j : Fin 2) (l l' : ℕ) (X : Frame k K) (s : ℕ) (b : Fin s → k),
    X.x = l' + (z j - l)⁻¹ ∧ MatrixLinearNs118 X b ∧ PolynomialRingsNs34 X b ∧ ∀ i, b i ≠ 0

def IsArtinGaloisExistsPred420 : Prop := IsArtinGaloisPropPred94 fun k K _ _ _ X _ b => ∀ (z : Fin 2 → K) (J : ℕ × ℕ × ℕ) (w : ℕ),
  (J.1 : k) ∉ Set.range b → ∃ μ : K →ₗ[k] k, ∀ φ ∈ X.R w 0, μ φ = core_arithmetic_iff_lem_726 X z J φ

def IsSchemesCurvesEqPred78 : Prop := IsArtinGaloisPropPred94 fun k K _ _ _ X _ b => ∀ (z : Fin 2 → K) (w : ℕ), adjoin k (Set.range z) = ⊤ →
  ∀ φ ∈ X.R w 0, (∀ J : ℕ × ℕ × ℕ, (J.1 : k) ∉ Set.range b → core_arithmetic_iff_lem_726 X z J φ = 0) → φ = 0

def IsMatrixDetExistsPred2 : Prop := IsArtinGaloisPropPred94 fun k K _ _ _ X _ b => ∀ (z : Fin 2 → K) (w r : ℕ) (f : Fin r → K), LinearRecurrenceNs4 X w f →
  (adjoin k (Set.range z) = ⊤ → ∃ J : Fin r → ℕ × ℕ × ℕ, (∀ j, ((J j).1 : k) ∉ Set.range b) ∧
    (Matrix.of fun i j => core_arithmetic_iff_lem_726 X z (J j) (f i)).det ≠ 0) ∧
  ∀ J : Fin r → ℕ × ℕ × ℕ, (∀ j, ((J j).1 : k) ∉ Set.range b) → (Matrix.of fun i j => core_arithmetic_iff_lem_726 X z (J j) (f i)).det ≠ 0 →
    (∃ e : Fin r → K, LinearRecurrenceNs4 X w e ∧ ∀ i j, core_arithmetic_iff_lem_726 X z (J j) (e i) = if i = j then 1 else 0) ∧
    (∀ f' : Fin r → K, LinearRecurrenceNs4 X w f' → (Matrix.of fun i j => core_arithmetic_iff_lem_726 X z (J j) (f' i)).det ≠ 0) ∧
    ∀ φ ∈ X.R w 0, ∀ ψ ∈ X.R w 0, (∀ j, core_arithmetic_iff_lem_726 X z (J j) φ = core_arithmetic_iff_lem_726 X z (J j) ψ) → φ = ψ

def WittSubspaceNs1036 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (z : Fin 2 → K) (g n₀ n₁ : ℕ),
  adjoin k (Set.range z) = ⊤ → (Frame k K → genus k K = g) → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → ∃ (N L : ℕ) (X : Frame k K)
    (s : ℕ) (b : Fin s → k) (e : ∀ w, Fin (dim g w) → K), PolynomialRingsNs34 X b ∧ ArtinGaloisNs22 g n₀ n₁ N L z X b e

def SchemesCurvesNs42 : Prop := IsMatrixLinearPropPred98 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (g n₀ n₁ N L : ℕ) (z : Fin 2 → F₀) (s : ℕ)
  (b : Fin s → k₀) (e : ∀ w, Fin (dim g w) → F₀), ArtinGaloisNs22 g n₀ n₁ N L z X₀ b e →
    ∀ᶠ i in U, ArtinGaloisNs22 g n₀ n₁ N L (fun j => Φ i (z j)) (X i) (fun j => φ i (b j)) fun w j => Φ i (e w j)

def CoreArithmeticNs3786 : Prop := IsMatrixLinearPropPred12 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (g n₀ n₁ N L : ℕ) (z : Fin 2 → F₀) (s : ℕ)
  (b : Fin s → k₀) (X : ∀ i, Frame k (F i)) (e : ∀ i w, Fin (dim g w) → F i),
  (∀ᶠ i in U, ArtinGaloisNs22 g n₀ n₁ N L (fun j => Φ i (z j)) (X i) (fun j => φ i (b j)) (e i)) →
    ∃ (X₀ : Frame k₀ F₀) (e₀ : ∀ w, Fin (dim g w) → F₀), ArtinGaloisNs22 g n₀ n₁ N L z X₀ b e₀ ∧
      ∀ᶠ i in U, (X i).x = Φ i X₀.x ∧ ∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, ∀ j, e i w j = Φ i (e₀ w j)

def IsMatrixLinearPropPred22 (n : ℕ) (p : ∀ (F K : Type) [Field F] [NumberField F] [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K],
    Plane F K n → Prop) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K]
  [MatrixLinearNs232 ArtinGaloisStruct462 K] (C : Plane F K n), p F K C

def WittSubspaceNs60 : Prop := ∀ n, IsMatrixLinearPropPred22 n fun F K _ _ _ _ _ C => ∀ (g n₀ n₁ N L : ℕ) (X : Frame ArtinGaloisStruct462 K) (s : ℕ)
  (b : Fin s → ArtinGaloisStruct462) (e : ∀ w, Fin (dim g w) → K), ArtinGaloisNs22 g n₀ n₁ N L C.z X b e → PolynomialRingsNs34 X b →
    (∀ (γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462) i, ∃ j, γ (b i) = b j) ∧ C.WittSubspaceNs42 F X.x ∧ ∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, ∀ j, C.WittSubspaceNs42 F (e w j)

def CoreArithmeticNs3040 : Prop := IsArtinGaloisPropPred128 fun I U' k₀ _ φ κ _ a => ∀ (U : Ultrafilter I) (F₀ : Type) (K : I → Type) [Field F₀]
  [Algebra k₀ F₀] [∀ i, Field (K i)] [∀ i, Algebra ArtinGaloisStruct462 (K i)] [MatrixLinearNs232 k₀ F₀] [∀ i, MatrixLinearNs232 ArtinGaloisStruct462 (K i)]
  (Φ : ∀ i, F₀ → K i) (X₀ : Frame k₀ F₀) (X : ∀ i, Frame ArtinGaloisStruct462 (K i)) (g n₀ n₁ N L : ℕ) (z : Fin 2 → F₀) (s : ℕ)
  (b : Fin s → k₀) (e : ∀ w, Fin (dim g w) → F₀), U' = U → MatrixLinearNs2860 U φ Φ → (∀ᶠ i in U, (X i).x = Φ i X₀.x) →
  ArtinGaloisNs22 g n₀ n₁ N L z X₀ b e → ∃ C : ℝ, ∀ᶠ i in U, WittSubspaceNs2.FinPlaceStruct2 fun F _ _ _ => (∀ t, ArtinGaloisNs846 F (φ i (a t))) →
    ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ finrank ℚ F * (C * (ht (fun t => φ i (a t)) + 1)) ∧ ∀ v : AbsoluteValue ArtinGaloisStruct462 ℝ,
      IsNonarchimedean v → v (L.factorial : ArtinGaloisStruct462) = 1 → ∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁,
        MatrixLinearExpansionNs v (X i) (fun j => φ i (b j)) w (fun j => Φ i (e w j)) (-Real.log (v M))

def IsMatrixLinearExistsPred472 : Prop := ∀ g n n₀ n₁ : ℕ, 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧
  IsMatrixLinearPropPred22 n fun F K _ _ _ _ _ C => genus ArtinGaloisStruct462 K = g → ∃ (L : ℕ) (X : Frame ArtinGaloisStruct462 K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462)
    (e : ∀ w, Fin (dim g w) → K), ArtinGaloisNs22 g n₀ n₁ N L C.z X b e ∧ ConvexMeasurePermNs C g n₀ n₁ N X b e A

def IsArtinGaloisPropPred132 (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g _ _ _ s r _ _ _ : ℕ) (_ : Frame k K)
    (_ : Fin s → k) (_ : ∀ w, Fin (dim g w) → K), (Fin r → Fin s → k) → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (g n₀ n₁ m s r N L L' L₁ : ℕ) (z : Fin 2 → K)
    (X : Frame k K) (b : Fin s → k) (e : ∀ w, Fin (dim g w) → K) (u : Fin r → Fin s → k),
    ArtinGaloisNs22 g n₀ n₁ N L z X b e → 2 ≤ m → ConvexMeasureNs1206 X s m L' → ConvexMeasureNs1206 X s 1 L₁ → p k K g n₀ n₁ m s r L L' L₁ X b e u

def CoreArithmeticNs3330 : Prop := IsArtinGaloisPropPred132 fun k K _ _ _ g n₀ n₁ m s r L L' L₁ X b e u => ∀ (A : ℕ) (q : Fin g → k)
  (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k), (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, (c ν w).det ≠ 0) →
    ∃ M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁, SchemesCurvesNs262.MatrixLinearNs1792 (S := ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, L, L', L₁, σ, σ', σ₁⟩)
      ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩

def CombinatoricsGraphNs26 : Prop := IsArtinGaloisPropPred132 fun k K _ _ _ g n₀ n₁ m s r L L' L₁ X b e u => ∀ (f' : Fin (dim g m) → K)
  (f₁' : Fin g → K), LinearRecurrenceNs4 X m f' → LinearRecurrenceNs4 X 1 f₁' → ∃ Z : Finset k, ∀ T : Subfield k, (∀ a ∈ Z, a ∈ T) →
    ∀ (A : ℕ) (q : Fin g → k) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k) M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁,
    (∀ ν, q ν ∈ T) → (∀ ν w i j, c ν w i j ∈ T) →
    ∀ D : SchemesCurvesNs262 k K ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, L, L', L₁, σ, σ', σ₁⟩,
      D = ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩ → D.MatrixLinearNs1792 →
        D.abelian_heights_le_lem_14.IsSumExistsPred2 T ∧ (∀ i j, val_prod_le_lem Q' f' i j ∈ T) ∧ ∀ i j, val_prod_le_lem Q₁ f₁' i j ∈ T

def CoreArithmeticNs94 : Prop := ∀ (g n n₀ n₁ A N L₁ m s n' : ℕ) (A₀ ε : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ), 0 ≤ A₀ →
  IsArtinGaloisLePred116 g n₀ n₁ A → 2 ≤ m → 0 < ε → ∃ A₂ : ℝ, IsMatrixLinearPropPred22 n fun F K _ _ _ _ _ C => ∀ (L : ℕ) (X : Frame ArtinGaloisStruct462 K)
    (b : Fin s → ArtinGaloisStruct462) (e : ∀ w, Fin (dim g w) → K) (r : ℕ) (u : Fin r → Fin s → ArtinGaloisStruct462) (f₁ : Fin g → K) Z V,
      ArtinGaloisNs22 g n₀ n₁ N L C.z X b e → (N + 1) ^ 2 ≤ L₁ → IsArtinGaloisPropPred78 X b L₁ f₁ Z V → ht b ≤ A₀ * (C.H + 1) → CoreArithmeticNs2844 p b u →
        IsMatrixLinearExistsPred40 g n₀ n₁ N m X b e u ε (V + ε * (C.H + 1) + A₂)

def WittSubspaceNs4 : Prop := IsMvpolyPolyExistsPred216

def IsArtinGaloisEqPred1992 : Prop := ArtinGaloisStruct524 → SumProdStruct
def IsMatrixLinearEqPred570 : Prop := LinearRecurrenceNs64 → WittSubspaceNs1140 → Regular2
def IsArtinGaloisEqPred1082 : Prop := LinearRecurrenceNs64 → Val.CoreArithmeticNs134 → Regular2 → IsArtinGaloisNeZeroPred20
def IsArtinGaloisEqPred968 : Prop := LinearRecurrenceNs64 → Val.CoreArithmeticNs134 → IsSumEqPred48 → SumProdStruct → Regular2 → IsArtinGaloisLePred6
def IsMatrixLinearEqPred1636 : Prop := LinearRecurrenceNs64 → ArtinGaloisStruct194 → Regular2 → IsArtinGaloisNeZeroPred20 → IsArtinGaloisLePred6 → PointBounds
def IsArtinGaloisEqPred1294 : Prop := LinearRecurrenceNs64 → WittSubspaceNs1140 → ConvexMeasureNs44
def ConvexMeasureNs1516 : Prop := ConvexMeasureNs1754 → PointBounds → PolynomialRingsNs74
def CoreArithmeticNs720 : Prop := LinearRecurrenceNs64 → LinearRecurrenceNs8.CoreArithmeticNs134 → Regular2 → PointBounds → IsSumIffPred
def IsMatrixLinearEqPred1006 : Prop := ArtinGaloisStruct60 → LinearRecurrenceNs8.CoreArithmeticNs134 → PointBounds → IsSumIffPred → IsFinPlaceFinrankExistsPred2
def IsArtinGaloisEqPred486 : Prop := LinearRecurrenceNs8.CoreArithmeticNs134 → IsArtinGaloisEqPred768
def IsArtinGaloisEqPred1522 : Prop := LinearRecurrenceNs8.CoreArithmeticNs134 → IsArtinGaloisEqPred768 → ArtinGaloisStruct340
def IsCoreArithmeticEqPred2788 : Prop := ConvexMeasureNs1754 → Tangent2
def IsArtinGaloisEqPred936 : Prop := LinearRecurrenceNs64 → ArtinGaloisStruct388
def IsArtinGaloisEqPred2142 : Prop := DegStruct10 → IsArtinGaloisLtPred68 → LinearRecurrenceNs8.CoreArithmeticNs134 → PointBounds → CoreArithmeticNs56
def IsArtinGaloisEqPred194 : Prop := ArtinGaloisNs206 → IsCoreArithmeticEqPred2592 → ArtinGaloisStruct60 → IsArtinGaloisMemPred26 → PolynomialRingsNs368 → IsFinPlaceFinrankExistsPred2 → Tangent2 → ArtinGaloisStruct388 → CoreArithmeticNs56 → CoreArithmeticNs1034
def IsArtinGaloisEqPred1940 : Prop := CoreArithmeticNs48.CoreArithmeticNs134 → IsArtinGaloisEventuallyPred16
def IsMatrixLinearEqPred90 : Prop := LinearRecurrenceNs8.CoreArithmeticNs134 → CoreArithmeticNs48.CoreArithmeticNs134 → ArtinGaloisStruct340 → Tangent2 → CoreArithmeticNs1034 → IsArtinGaloisEventuallyPred16 → ArtinGaloisDegreeNs
def IsArtinGaloisEqPred698 : Prop := ArtinGaloisStruct194 → WittSubspaceNs2.WittSubspaceNs188 → IsFinrankLePred
def IsArtinGaloisEqPred354 : Prop := WittSubspaceNs2.WittSubspaceNs188 → IsFinrankLePred → CoreArithmeticNs202
def IsArtinGaloisEqPred2196 : Prop := WittSubspaceNs2.WittSubspaceNs188 → IsFinrankLePred → CombinatoricsGraphNs72
def IsArtinGaloisEqPred852 : Prop := LinearRecurrenceNs64 → WittSubspaceNs1140 → ConvexMeasureNs1754 → IsArtinGaloisEqPred412
def IsCoreArithmeticEqPred1928 : Prop := LinearRecurrenceNs8.CoreArithmeticNs134 → CoreArithmeticNs48.CoreArithmeticNs134 → ConvexMeasureNs44 → ArtinGaloisStruct340 → IsArtinGaloisEqPred412 → CoreArithmeticNs172
def IsArtinGaloisEqPred628 : Prop := WittSubspaceNs2.WittSubspaceNs188 → ConvexMeasureNs1754 → PointBounds → ConvexMeasureNs44 → IsFinrankLePred → CombinatoricsGraphNs72 → IsArtinGaloisEqPred412 → CoreArithmeticNs172 → IsArtinGaloisExistsPred464
def IsWittSubspaceEqPred1214 : Prop := ConvexMeasureNs1754 → PointBounds → PolynomialRingsNs74 → IsFinPlaceFinrankExistsPred2 → IsFinrankLePred → IsArtinGaloisEqPred412 → IsLogHeightDiscrFinrankExistsPred14
def IsArtinGaloisEqPred1858 : Prop := LinearRecurrenceNs64 → ArtinGaloisNs3152.ArtinGaloisStruct266 → FinrankStruct2
def IsArtinGaloisEqPred1452 : Prop := LinearRecurrenceNs64 → WittSubspaceNs1140 → Regular2 → IsArtinGaloisExistsPred420
def PolynomialRingsBoundsNs4 : Prop := LinearRecurrenceNs64 → Val.CoreArithmeticNs134 → IsSumEqPred48 → Regular2 → IsSchemesCurvesEqPred78
def IsArtinGaloisEqPred640 : Prop := ConvexMeasureNs1754 → IsArtinGaloisExistsPred420 → IsSchemesCurvesEqPred78 → IsMatrixDetExistsPred2
def IsWittSubspaceLtPred18 : Prop := CoreArithmeticNs48.CoreArithmeticNs134 → FinrankStruct2 → IsMatrixDetExistsPred2 → WittSubspaceNs1036
def IsSchemesCurvesEqPred132 : Prop := CoreArithmeticNs48.CoreArithmeticNs134 → SchemesCurvesNs42
def IsSchemesCurvesEqPred26 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs48.CoreArithmeticNs134 → IsMatrixDetExistsPred2 → CoreArithmeticNs3786
def IsArtinGaloisEqPred2130 : Prop := CoreArithmeticNs48.CoreArithmeticNs134 → IsMatrixDetExistsPred2 → SchemesCurvesNs42 → WittSubspaceNs60
def IsArtinGaloisEqPred370 : Prop := LinearRecurrenceNs8.CoreArithmeticNs134 → CoreArithmeticNs48.CoreArithmeticNs134 → PointBounds → ConvexMeasureNs44 → ArtinGaloisStruct340 → SchemesCurvesNs42 → CoreArithmeticNs3040
def IsMatrixLinearEqPred1262 : Prop := WittSubspaceNs2.WittSubspaceNs188 → LinearRecurrenceNs8.CoreArithmeticNs134 → CoreArithmeticNs48.CoreArithmeticNs134 → WittSubspaceNs1036 → SchemesCurvesNs42 → WittSubspaceNs60 → CoreArithmeticNs3040 → IsMatrixLinearExistsPred472
def IsMatrixLinearEqPred36 : Prop := CoreArithmeticNs48.CoreArithmeticNs134 → ConvexMeasureNs44 → PolynomialRingsNs74 → CoreArithmeticNs3330
def IsMatrixLinearEqPred822 : Prop := ArtinGaloisStruct60 → CoreArithmeticNs48.CoreArithmeticNs134 → PointBounds → ConvexMeasureNs44 → PolynomialRingsNs74 → CombinatoricsGraphNs26
def IsCoreArithmeticEqPred520 : Prop := WittSubspaceNs2.WittSubspaceNs188 → CoreArithmeticNs48.CoreArithmeticNs134 → Tangent2 → IsArtinGaloisEventuallyPred16 → ArtinGaloisDegreeNs → CoreArithmeticNs202 → IsLogHeightDiscrFinrankExistsPred14 → CoreArithmeticNs3786 → CoreArithmeticNs3330 → CombinatoricsGraphNs26 →
  CoreArithmeticNs94
def IsCoreArithmeticEqPred1626 : Prop := IsArtinGaloisExistsPred94 → CoreArithmeticNs172 → IsMatrixLinearExistsPred472 → CoreArithmeticNs94 → WittSubspaceNs4
def IsArtinGaloisEqPred944 : Prop := WittSubspaceNs2.WittSubspaceNs188 → IsArtinGaloisExistsPred464 → WittSubspaceNs4 → SchemesCurvesGaloisNs

end Arithmetic2.Parshin.Data2
