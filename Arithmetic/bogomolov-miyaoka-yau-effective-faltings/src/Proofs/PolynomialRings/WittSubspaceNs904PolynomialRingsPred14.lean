import Proofs.ArtinGalois.WittSubspaceNs904Power2

noncomputable section

open MvPolynomial Arithmetic2.V Arithmetic2.V.SchemeSetting NumberField Module Height

namespace Arithmetic2.WittSubspaceNs904

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def PolynomialRingsNs1372.IsPolynomialRingsPropPred14 {Y : ArtinGaloisNs80 k K} (Δ : PolynomialRingsNs1372 Y) {F : Type} [Field F] [Algebra k F] (T : Finset F)
    (y : Fin (Y.M + 1) → F) : Prop := ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → ∀ j b, y b ≠ 0 → (∀ i, y i / y b ∈ O) →
  (∃ l, 1 ≤ O.valuation (aeval y (Δ.eqn j l) / y b ^ Δ.deg j)) ∨ ∃ x, O.valuation x < 1 ∧
    ∀ l, O.valuation (aeval y (Δ.eqn j l) / y b ^ Δ.deg j) ^ Δ.weight j ≤ O.valuation x ^ Δ.level

def MvpolyPolyStruct278 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : ArtinGaloisNs80 k K)
  (Δ : PolynomialRingsNs1372 Y) (p m e : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) (q : Fin (p + 1) → MvPolynomial (Fin (Y.M + 1)) k)
  (c : K), (⊤ : IntermediateField ℚ k).FG → Δ.IsFinPlaceEqZeroPred m τ f → c ≠ 0 →
  (∀ i, (q i).IsHomogeneous e ∧ aeval Y.x (q i) = c * f i) →
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {v : Fin p → F | ∃ y, IsArtinGaloisPropPred76 Y y ∧ aeval y G ≠ 0 ∧ Δ.IsPolynomialRingsPropPred14 T y ∧
          ∀ i, v i * aeval y (q 0) = aeval y (q i.succ)}.Finite

def PolynomialRingsStruct160 : Prop := ∀ (k : Type) [Field k] [CharZero k] (V : PolynomialRingsNs1224 k) (F : Type) [Field F]
  [Algebra k F] [FiniteDimensional k F], (⊤ : IntermediateField ℚ k).FG → ¬ V.IsMvpolyPolyExistsPred16 F →
    IsArtinGaloisExistsPred154 k V.SchemesCurvesStruct8

def MvpolyPolyAbsStruct34 : Prop := ∀ (k : Type) [Field k] [CharZero k] (V : PolynomialRingsNs1224 k) (n : ℕ),
  0 < n → (⊤ : IntermediateField ℚ k).FG → IsSchemesCurvesExistsPred108 k V.SchemesCurvesStruct8 n →
    ∃ (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ G ∉ V.ideal ∧
      ∀ (F : Type) [Field F] [Algebra k F], (⊤ : IntermediateField k F).FG →
        {x : Projectivization F (Fin (V.M + 1) → F) | V.IsWittSubspacePropPred52 x.rep ∧ aeval x.rep G ≠ 0}.Finite

def PolynomialRingsStruct448 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : ArtinGaloisNs80 k K)
  (Δ : PolynomialRingsNs1372 Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.IsFinPlaceEqZeroPred m τ f →
  AlgebraicIndependent k τ ∧ (∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i)) ∧
  ∃ D : Fin p → Derivation k K K, (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧
    ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ (u : Fin p → K) (y : K),
      (∀ i, u i ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f)) ∧ matrixDetDerivDef D u ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, (f i / matrixDetDerivDef D u ^ m) ^ Δ.level / y ^ m ∈ O) ∧ (((∀ i, O.valuation (u i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧ (y = x ^ Δ.level ∨ ∃ j, Δ.MvpolyPolyStruct58 O j x ∧ y = x ^ Δ.weight j))

def PolynomialRingsNs1372.ArtinGaloisNs20 {Y : ArtinGaloisNs80 k K} (Δ : PolynomialRingsNs1372 Y) {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 K F)
    (w : FinitePlace F) : Prop := ∀ j b l, aeval Y.x (Δ.eqn j l) ≠ 0 →
  (∀ i, Y.x i / Y.x b ∈ z.A ∧ w (z.val (Y.x i / Y.x b)) ≤ 1) →
  (∀ l', aeval Y.x (Δ.eqn j l') / aeval Y.x (Δ.eqn j l) ∈ z.A ∧
    w (z.val (aeval Y.x (Δ.eqn j l') / aeval Y.x (Δ.eqn j l))) ≤ 1) →
  aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j ∈ z.A → w (z.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j)) < 1 →
    w (z.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j)) ^ Δ.weight j *
      (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level ≤ 1

def IsPolynomialRingsEqZeroPred22 {F : Type} [Field F] (z : CoreArithmeticNs62 K F) (G : Finset K) : Prop :=
  ∀ a ∈ G, a ∈ z.A ∨ (a⁻¹ ∈ z.A ∧ z.val a⁻¹ = 0)

def PolynomialRingsStruct270 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : ArtinGaloisNs80 k K)
  (Δ : PolynomialRingsNs1372 Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.IsFinPlaceEqZeroPred m τ f →
  ∃ (D : Fin p → Derivation k K K) (r : ℕ) (u : Fin r → Fin p → K) (G G₀ : Finset K) (S : Finset k) (C : ℝ),
    (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧ (∀ β, matrixDetDerivDef D (u β) ≠ 0 ∧ ∀ i, u β i ∈ G₀) ∧
    (∀ a ∈ G₀, a ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 K F) (T : Finset F), IsPolynomialRingsEqZeroPred22 z G → (∀ a ∈ G₀, a ∈ z.A) →
      (∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.ArtinGaloisNs20 z w) → ∃ a b, logHeight (fun i => z.val (f i)) ≤
        m * infPlaceFinPlaceDef_4 (fun β => z.val (matrixDetDerivDef D (u β))) (fun β i => z.val (u β i)) a b +
          C * (finrank ℚ F + ∑ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) + ∑ c ∈ T, logHeight₁ c)

def MvpolyPolyLogHeightStruct2 : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι] (g : ι → K) (G₀ : Finset K),
  (∀ a ∈ G₀, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range g)) a) → ∃ (h : MvPolynomial ι ℤ) (C : ℝ),
    aeval g h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 K F), (∀ i, g i ∈ z.A) → (aeval g h)⁻¹ ∈ z.A →
      ∀ a ∈ insert (aeval g h)⁻¹ (G₀ : Set K), a ∈ z.A →
        logHeight₁ (z.val a) ≤ C * (finrank ℚ F + ∑ i, logHeight₁ (z.val (g i)))

def AbelianHeightsNs44 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : ArtinGaloisNs80 k K)
  (Δ : PolynomialRingsNs1372 Y) (p m r : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) (t : Fin r → k), (⊤ : IntermediateField ℚ k).FG →
  IsTranscendenceBasis ℚ t → Δ.IsFinPlaceEqZeroPred m τ f → ∃ G G₀ : Finset K, (∀ i, f i / f 0 ∈ G₀) ∧ ∀ d, ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 K F) (T : Finset F), finrank ℚ F = d → IsPolynomialRingsEqZeroPred22 z G →
      (∀ a ∈ G₀, a ∈ z.A) → (∀ q : ℚ, (q : K) ∈ z.A) → (∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.ArtinGaloisNs20 z w) →
        ∀ a ∈ G₀, logHeight₁ (z.val a) ≤ C * (1 + Real.log |(discr F : ℝ)| +
          ∑ i, logHeight₁ (z.val (algebraMap k K (t i))) + ∑ c ∈ T, logHeight₁ c)

def CoreArithmeticNs1794 {F E : Type} [Field F] [Field E] (π : CoreArithmeticNs62 F E) : Prop := ∀ a, a ∈ π.A ∨ (a⁻¹ ∈ π.A ∧ π.val a⁻¹ = 0)

def MvpolyPolyDerivStruct40 : Prop := ∀ (F E : Type) [Field F] [CharZero F] [Field E] [CharZero E] (r : ℕ) (t : Fin r → F)
  (θ : F) (P : Polynomial (MvPolynomial (Fin r) ℚ)) (t₀ : Fin r → ℚ) (val_fld_6330 : E), AlgebraicIndependent ℚ t →
  IntermediateField.adjoin ℚ (insert θ (Set.range t)) = ⊤ → P.Monic → Irreducible P →
  P.eval₂ (aeval t : MvPolynomial (Fin r) ℚ →ₐ[ℚ] F).toRingHom θ = 0 →
  Polynomial.aeval val_fld_6330 (P.map (eval t₀)) = 0 → Polynomial.aeval val_fld_6330 (P.map (eval t₀)).derivative ≠ 0 →
    ∃ π : CoreArithmeticNs62 F E, CoreArithmeticNs1794 π ∧ θ ∈ π.A ∧ π.val θ = val_fld_6330 ∧ ∀ i, t i ∈ π.A ∧ π.val (t i) = t₀ i

def IsMvpolyPolyLogHeightNeZeroPred : Prop := ∀ (r : ℕ) (ι : Type) [Finite ι] (h : MvPolynomial (Fin r) ℚ) (C : ℝ), h ≠ 0 →
  {c : ι → FractionRing (MvPolynomial (Fin r) ℚ) | ∀ (a : ι → MvPolynomial (Fin r) ℚ) (b : MvPolynomial (Fin r) ℚ)
    (t₀ : Fin r → ℤ), (∀ i, c i * algebraMap _ _ b = algebraMap _ _ (a i)) → eval (fun j => (t₀ j : ℚ)) (h * b) ≠ 0 →
      ∀ i, logHeight₁ (eval (fun j => (t₀ j : ℚ)) (a i) / eval (fun j => (t₀ j : ℚ)) b) ≤
        C * (1 + ∑ j, logHeight₁ (t₀ j : ℚ))}.Finite

def LogHeightDiscrFinrankStruct14 : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [Finite ι] (r : ℕ) (t : Fin r → F)
  (C : ℕ → ℝ), (⊤ : IntermediateField ℚ F).FG → IsTranscendenceBasis ℚ t →
  {σ : ι → F | ∀ (E : Type) [Field E] [NumberField E] (π : CoreArithmeticNs62 F E), CoreArithmeticNs1794 π → (∀ j, t j ∈ π.A) → (∀ i, σ i ∈ π.A) →
    ∀ i, logHeight₁ (π.val (σ i)) ≤
      C (finrank ℚ E) * (1 + Real.log |(discr E : ℝ)| + ∑ j, logHeight₁ (π.val (t j)))}.Finite

def IsPolynomialRingsEqPred1698 : Prop := IdealValProdStruct → IsPrimeEqPred → PolynomialRingsStruct448

def IsPolynomialRingsEqPred794 : Prop := ValStruct → ValStruct30 → PolynomialRingsStruct448 → PolynomialRingsStruct270

def WittSubspaceNs874 : Prop := Frames2 → PolynomialRingsStruct448 → PolynomialRingsStruct270 → MvpolyPolyLogHeightStruct2 → AbelianHeightsNs44

def IsPolynomialRingsEqPred474 : Prop := MvpolyPolyDerivStruct40 → IsMvpolyPolyLogHeightNeZeroPred → LogHeightDiscrFinrankStruct14

def IsPolynomialRingsEqPred140 : Prop :=
  ValStruct30 → MvpolyPolyStruct72 → MvpolyPolyLogHeightStruct2 → AbelianHeightsNs44 → LogHeightDiscrFinrankStruct14 → MvpolyPolyStruct278

def IsPolynomialRingsEqPred616 : Prop := MvpolyPolyStruct278 → PolynomialRingsStruct160

def IsPolynomialRingsEqPred590 : Prop := MvpolyPolyStruct278 → MvpolyPolyAbsStruct34

theorem polynomial_rings_prop_lem_574 (frames : Frames2) (loc : IdealValProdStruct) (ev : IsPrimeEqPred) (matrix_linear_exists_lem_198 : ValStruct)
    (place : ValStruct30) (point : MvpolyPolyStruct72) (alg : MvpolyPolyLogHeightStruct2) (above : MvpolyPolyDerivStruct40)
    (rat : IsMvpolyPolyLogHeightNeZeroPred) (bound : IsPolynomialRingsEqPred1698) (rel : IsPolynomialRingsEqPred794) (height : WittSubspaceNs874)
    (abs_exists_lem_226 : IsPolynomialRingsEqPred474) (image : IsPolynomialRingsEqPred140) (dense : IsPolynomialRingsEqPred616)
    (lang : IsPolynomialRingsEqPred590) : MvpolyPolyStruct278 ∧ PolynomialRingsStruct160 ∧ MvpolyPolyAbsStruct34 :=
  have h := image place point alg (height frames (bound loc ev) (rel matrix_linear_exists_lem_198 place (bound loc ev)) alg) (abs_exists_lem_226 above rat)
  ⟨h, dense h, lang h⟩

end Arithmetic2.WittSubspaceNs904
