import Proofs.ArtinGalois.EArtinGaloisNs846

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm
open Filter hiding map

namespace ProjectiveVarieties.E

structure ArtinGaloisNs2300 where
  (s N n d a b e T : ℕ)
  G : Fin (s + 1) → CombinatoricsGraphNs8 N ℂ
  y : Fin T → ℂ
  g : Matrix (Fin N) (Fin N) ℂ

def ArtinGaloisNs2300.le (D : ArtinGaloisNs2300) (σ : ℕ) : Prop := D.s + D.N + D.n + D.d + D.a + D.b + D.e + D.T ≤ σ ∧ ∀ j, (D.G j).totalDegree ≤ σ

def CompleteVarieties (P : ArtinGaloisNs2300 → ℕ → ℕ → Prop) : Prop := ∀ D, ∃ k, ∀ E, P D k E

def PolynomialRingsNs1106 (P : ArtinGaloisNs2300 → ℕ → ℕ → Prop) : Prop := ∀ E : ℕ → ℕ → ℕ, Computable₂ E →
  LinearRecurrenceNatNs8 fun σ c => ∀ D : ArtinGaloisNs2300, D.le σ → ∃ k ≤ c, P D k (E σ k)

def ArtinGaloisNs2300.CoreArithmeticNs1034 (D : ArtinGaloisNs2300) (k : ℕ) : Prop := ∀ e ≤ k, ConvexMeasureNs14 D.n D.d D.a D.b e D.G

def IsDetCoeffNeZeroPred (D : ArtinGaloisNs2300) (k h_step_hyp_63400 : ℕ) : Prop := D.g.det ≠ 0 → (∀ Y, derivSumMatrixDef Y (idealMatrixDetDef D.G) = 0 → Y = 0) →
  (∀ α, (idealMatrixDetDef D.G).coeff α ∈ artinGaloisDef_934 D.y) → (∀ α, (matrixSumMatrixDef_20 D.g (idealMatrixDetDef D.G)).coeff α ∈ artinGaloisDef_934 D.y) → ∀ i j, WittSubspaceNs1056 k D.y (D.g i j)

def IsAbelianHeightsEqPred1026 (D : ArtinGaloisNs2300) (k h_step_hyp_63400 : ℕ) : Prop := D.CoreArithmeticNs1034 k → (∀ j, ArtinGaloisNs846 (artinGaloisDef_934 D.y) D.d (D.G j)) → IsAbsExistsPred192 D.n D.a D.b k D.G D.y

def IsAbelianHeightsExistsPred30 (D : ArtinGaloisNs2300) (k E : ℕ) : Prop := 0 < D.a ∧ D.b = 0 → D.CoreArithmeticNs1034 k →
  IsMatrixCoeffSumExistsPred2 (artinGaloisDef_934 D.y) (D.N - (D.n + 1)) D.e (idealMatrixDetDef D.G) →
    ∃ p ≤ k, ∃ τ : Fin p → ℂ, IsArtinGaloisExistsPred86 E k D.y τ ∧ ConvexMeasureNs1152 k (idealMatrixDetDef D.G) D.y τ

def IsAbelianHeightsExistsPred236 (D : ArtinGaloisNs2300) (k E : ℕ) : Prop := 0 < D.a ∧ 0 < D.b → D.CoreArithmeticNs1034 k →
  IsMatrixCoeffSumExistsPred2 (artinGaloisDef_934 D.y) (D.N - (D.n + 1)) D.e (idealMatrixDetDef D.G) →
    ∃ p ≤ k, ∃ τ : Fin p → ℂ, IsInjSumExistsPred E k D.y τ ∧ ConvexMeasureNs1152 k (idealMatrixDetDef D.G) D.y τ

def IsComputableMonoExistsPred : Prop := ∀ f : ℕ → ℕ, Computable f → ∃ g : ℕ → ℕ, Computable g ∧ Monotone g ∧ f ≤ g

def ValAbsStruct10 : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → AlgebraicIndependent ℚ τ → π ≠ 0 →
  (∀ O : ValuationSubring K, Over ℚ O → IsMatrixLinearPropPred66 ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ π) →
    ∀ᶠ k in atTop, ∀ E, IsInjSumExistsPred E k y τ

def AbelianHeightsStruct52 : Prop := ∀ (ι K L : Type) [Fintype ι] [Field K] [Field L] (φ : K →+* L) (E k p : ℕ) (y : ι → K)
  (τ' : Fin p → L), IsInjSumExistsPred E k (φ ∘ y) τ' ↔ ∃ τ, τ' = φ ∘ τ ∧ IsInjSumExistsPred E k y τ

def IsSumNeZeroPred32 : Prop := LinearRecurrenceNatNs8 fun σ c => 0 < c ∧ ∀ (k T p q h m : ℕ) (K : Type) [Field K] [CharZero K]
  (y : Fin T → K) (τ : Fin p → K) (z : Fin q → K) (t : Fin h → Fin q → Fin p → K) (π : (Fin m → Fin p) → K)
  (w : AbsoluteValue K ℝ) (v : Fin m → Fin p → K) (matrixLinearDef_900 : Fin m → Fin q → K) (o : Option (Fin p)), k + q + h + m ≤ σ →
  (∀ l, z l ≠ 0) → (∀ j i a, v i a = ∑ l, t j l a * matrixLinearDef_900 i l) →
  (CoreArithmeticNs1474 k (fun _ : Unit => (0 : K)) (fun j (u : Option (Fin p) × (Fin m → Fin q)) =>
      artinGaloisDef_752 (u.1.elim 1 τ * convexMeasureDef_624 π (t j ∘ u.2))) (fun _ _ => 0) → ∀ Λ : ℝ, 1 ≤ Λ → (∀ i l, w (matrixLinearDef_900 i l) ≤ Λ) →
    ((∀ N : ℕ, 0 < N → 1 ≤ w N) → w (o.elim 1 τ * convexMeasureDef_624 π v) ≤ c * Λ ^ m) ∧
      (IsNonarchimedean w → w (c * (o.elim 1 τ * convexMeasureDef_624 π v)) ≤ Λ ^ m)) ∧
  (CoreArithmeticNs1474 k y (fun j => Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => artinGaloisDef_752 (u.1.elim 1 τ * convexMeasureDef_624 π (t j ∘ u.2)))
      fun l : Fin q ⊕ Fin q => artinGaloisDef_702 (t j (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) (fun _ _ => 0) →
    IsNonarchimedean w → w c = 1 → (∀ i, w (y i) ≤ 1) → (∀ i l, w (z l) = 1 → w (matrixLinearDef_900 i l) ≤ 1) →
      w (o.elim 1 τ * convexMeasureDef_624 π v) ≤ 1)

def IsLogHeightFinrankSumLePred2 : Prop := LinearRecurrenceNatNs8 fun σ c => ∀ (k T : ℕ) (K : Type) [Field K] [NumberField K] (y : Fin T → K) (x : K), k + T ≤ σ →
  IsArtinGaloisExistsPred460 k y x → Height.logHeight₁ x ≤ c * (finrank ℚ K + ∑ i, Height.logHeight₁ (y i))

def IsLogHeightDiscrFinrankExistsPred28 : Prop := ∃ E : ℕ → ℕ, Computable E ∧ LinearRecurrenceNatNs8 fun σ c => ∀ (k T p M : ℕ) (K : Type) [Field K] [NumberField K]
  (y : Fin T → K) (τ : Fin p → K), k + T + finrank ℚ K ≤ σ → 0 < M → IsInjSumExistsPred (E σ) k y τ →
  (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → ∀ i, y i ∈ O) → ∀ a, Height.logHeight₁ (τ a) ≤
    c * (1 + Real.log M + Real.log |(discr K : ℝ)|) + (∑ i, Height.logHeight₁ (y i)) / (σ + 1)

def IsAbelianHeightsLePred76 (Q : ∀ (_σ _c s N _n _d _a _b : ℕ) (K : Type) [Field K] [NumberField K] (_ : PolynomialRingsNs1434 s N K), Prop) : Prop :=
  LinearRecurrenceNatNs8 fun σ c => ∀ (s N n d a b : ℕ) (K : Type) [Field K] [NumberField K] (F : PolynomialRingsNs1434 s N K), s + N + n + d + a + b ≤ σ →
    0 < a → ComplexAnalyticNs74 n d a b F → Q σ c s N n d a b K F

def MatrixLinearNs2764 {K : Type} [Field K] (M : ℕ) (P : ValuationSubring K → Prop) : Prop := ∀ O : ValuationSubring K,
  O.valuation (M : K) = 1 → P O

def IdealDiscrFinrankStruct : Prop := ∃ c, ∀ (K : Type) [Field K] [NumberField K] (D : ℕ), 0 < D →
  (∀ I : Ideal (𝓞 K), (D : 𝓞 K) ∈ I → ∃ (x : 𝓞 K) (t : ℕ), x ∈ I ∧ 0 < t ∧ (t : ℝ) ≤ IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) |(discr K : ℝ)| ∧
    PolynomialRingsNs56 (D * IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) |(discr K : ℝ)|) (x : K) ∧ ∀ y ∈ I, x ∣ t * y) ∧
  ∀ y : 𝓞 K, ∃ z : 𝓞 K, PolynomialRingsNs56 (D * IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) |(discr K : ℝ)|) ((y - D * z : 𝓞 K) : K)

def IsDiscrFinrankMatrixExistsPred6 : Prop := LinearRecurrenceNatNs8 fun σ c => ∀ (μ ν K : Type) [Fintype μ] [DecidableEq μ] [Fintype ν] [Field K] [NumberField K]
  (A : Matrix μ ν K) (M : ℕ) (H : ℝ), Fintype.card μ + Fintype.card ν ≤ σ → 0 < M → 1 ≤ H → (∀ i j, PolynomialRingsNs10 H (A i j)) →
  (MatrixLinearNs2764 M fun O => (∀ i j, A i j ∈ O) ∧ ∃ I : μ → ν, O.valuation (A.submatrix id I).det = 1) → ∃ B : Matrix ν μ K,
    A * B = 1 ∧ ∀ i j, PolynomialRingsNs10 (IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) (H * |(discr K : ℝ)|)) (B i j) ∧ MatrixLinearNs2764 M fun O => B i j ∈ O

def CoreArithmeticNs2422 : Prop := ∀ (s N d : ℕ) (k : Type) [Field k] (F : PolynomialRingsNs1434 s N k), (d.factorial : k) ≠ 0 → IsSuppSubsetPred d F →
  ((∀ z : ConvexMeasureNs106 s N → Fin (d + 1), eval (fun q => ((z q : ℕ) : k)) F = 0) → F = 0) ∧ ∀ β, mvpoly_poly_log_height_le_lem_8 d F β ∈
    Submodule.span k (Set.range fun z : ConvexMeasureNs106 s N → Fin (d + 1) => artinGaloisDef_450 F fun q => ((z q : ℕ) : k))

def IsDiscrFinrankCoeffExistsPred : Prop := IsAbelianHeightsLePred76 fun _ c _ N n d _ _ K _ _ F => ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H → (∀ α, PolynomialRingsNs10 H (F.coeff α)) →
  (MatrixLinearNs2764 M fun O => ArtinGaloisNs3078 (N - (n + 1)) d O F) → ∃ e ≤ c, ∃ y : Fin c → K, IsMatrixCoeffSumExistsPred2 (artinGaloisDef_934 y) (N - (n + 1)) e F ∧
    ∀ i, PolynomialRingsNs10 (IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) (H * |(discr K : ℝ)|)) (y i) ∧ MatrixLinearNs2764 (M * d.factorial) fun O => y i ∈ O

def IsFinrankLePred10 : Prop := IsAbelianHeightsLePred76 fun σ c _ _ _ _ _ _ K _ _ F => ∀ (k T p : ℕ) (φ : K →+* ℂ) (y : Fin T → K) (τ : Fin p → K)
  (H : ℝ), k ≤ σ → p ≤ σ → 1 ≤ H → ConvexMeasureNs1152 k (map φ F) (φ ∘ y) (φ ∘ τ) → (∀ i, PolynomialRingsNs10 H (τ i)) →
    IdealFinrankCoeffStruct (c * finrank ℚ K) (IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) H) F

def IsDiscrFinrankAbsEqZeroPred : Prop := IsAbelianHeightsLePred76 fun _ c _ N n d _ b K _ _ F => b = 0 → ∀ M : ℕ, 0 < M →
  (MatrixLinearNs2764 M fun O => ArtinGaloisNs3078 (N - (n + 1)) d O F) → IdealFinrankCoeffStruct (c * finrank ℚ K) (IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) (M * |(discr K : ℝ)|)) F

def IsDiscrFinrankComputableExistsPred10 : Prop := ∀ J : ℕ → ℕ, Computable J → IsAbelianHeightsLePred76 fun σ c _ N n d _ b K _ _ F => 0 < b → finrank ℚ K ≤ σ →
  ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H → (MatrixLinearNs2764 M fun O => ArtinGaloisNs3078 (N - (n + 1)) d O F) → (∀ α, PolynomialRingsNs10 H (F.coeff α)) →
    ∃ c₀ ≤ c, σ ≤ c₀ ∧ ∀ H' : ℝ, 1 ≤ H' → H ≤ H' ^ J c₀ →
      IdealFinrankCoeffStruct (c₀ * finrank ℚ K) (IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) (M * |(discr K : ℝ)|) * H') F

def IsDetExistsPred38 : Prop := LinearRecurrenceNatNs8 fun σ c => 0 < c ∧ ∀ (s N n d a b : ℕ) (k : Type) [Field k] (F : PolynomialRingsNs1434 s N k), s + N + d ≤ σ →
  (c : k) ≠ 0 → 0 < a → 0 < d → IsSuppSubsetPred d F → F ≠ 0 → IsModel n d a b (polyIdealPrimeDef d F) → ∃ I, (matrixDerivCoeffDef_2 I F).det ≠ 0

def IsAbelianHeightsLtPred30 : Prop := IsAbelianHeightsLePred76 fun _ c _ N n d a b _ _ _ F => 0 < c ∧ MatrixLinearNs2764 c fun O => IsMatrixLinearEqPred534 n d a b O F →
  ArtinGaloisNs3078 (N - (n + 1)) d O F

def IsFinrankCoeffLePred : Prop := IsAbelianHeightsLePred76 fun _ c _ N _ _ _ _ K _ _ F => ∀ (g : GL (Fin N) K) (H : ℝ), 1 ≤ H →
  (∀ α, PolynomialRingsNs10 H (F.coeff α) ∧ PolynomialRingsNs10 H ((matrixSumMatrixDef_20 g.val F).coeff α)) → ∀ i j, PolynomialRingsNs10 (IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) H) (g.val i j)

def IsFinrankCoeffExistsPred4 : Prop := IsAbelianHeightsLePred76 fun _ c s N n d a b K _ _ F => ∀ (φ : K →+* ℂ) (H : ℝ), 1 ≤ H → (∀ α, PolynomialRingsNs56 H (F.coeff α)) →
  ∃ (D k e' : ℕ) (G : Fin (s + 1) → CombinatoricsGraphNs8 N (𝓞 K)) (γ : polynomialRingsDef_1168 N n a ℂ) (Z : Set ℂ), 0 < D ∧ (D : ℝ) ≤ IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) H ∧
    n + 1 ≤ N ∧ (∀ j, (G j).IsHomogeneous d) ∧ gen (complexAnalyticDef_134 (algebraMap (𝓞 K) K) G) = gen (mvpoly_poly_log_height_le_lem_8 d F) ∧
    (∃ α, F.coeff α ≠ 0 ∧ IsIntegral ℤ (D / F.coeff α)) ∧ (∀ t ∈ Z, ∃ x : 𝓞 K, φ x = D * t) ∧
    IsSumExistsPred76 Z n a b k e' (complexAnalyticDef_134 (φ.comp (algebraMap (𝓞 K) K)) G) γ ∧ IsMatrixExistsPred94 Z k (complexAnalyticDef_134 (φ.comp (algebraMap (𝓞 K) K)) G)

def IsFinrankCoeffExistsPred6 : Prop := IsAbelianHeightsLePred76 fun _ c _ _ n d a b K _ _ F => ∀ H : ℝ, 1 ≤ H → (∀ α, PolynomialRingsNs56 H (F.coeff α)) → ∃ D : ℕ, 0 < D ∧
  (D : ℝ) ≤ IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) H ∧ ∀ (L : Type) [Field L] [NumberField L] [Algebra K L],
    MatrixLinearNs2764 D fun O : ValuationSubring L => IsIdealExistsPred78 n d a b O (map (algebraMap K L) F)

def IsFinrankCoeffExistsPred2 : Prop := IsAbelianHeightsLePred76 fun _ c _ _ n d a b K _ _ F => ∀ H : ℝ, 1 ≤ H → (∀ α, PolynomialRingsNs56 H (F.coeff α)) → ∃ D : ℕ, 0 < D ∧
  (D : ℝ) ≤ IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) H ∧ ∀ O : ValuationSubring K, MatrixLinearExpansionNs n a b O (D : K) (polyIdealPrimeDef d F)

def IsMatrixCoeffExistsPred2 : Prop := IsAbelianHeightsLePred76 fun _ c s N _ d _ _ K _ _ F => ∀ H : ℝ, 1 ≤ H →
  (∀ (g : Matrix (Fin N) (Fin N) K), (∀ α, PolynomialRingsNs56 H (F.coeff α)) → (∀ i j, PolynomialRingsNs56 H (g i j)) →
    ∀ α, PolynomialRingsNs56 (c * H ^ c) ((matrixSumMatrixDef_20 g F).coeff α)) ∧ ((∀ α, PolynomialRingsNs10 H (F.coeff α)) → ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ c * H ^ c ∧
      ∀ α, PolynomialRingsNs56 (c * H ^ c) ((C ((t : K) ^ ((s + 1) * d)) * F).coeff α))

def IsDiscrFinrankCoeffExistsPred6 : Prop := IsAbelianHeightsLePred76 fun σ c _ N n d a b K _ _ F => ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H →
  (MatrixLinearNs2764 M fun O => IsMatrixLinearEqPred534 n d a b O F) → IdealFinrankCoeffStruct (σ * finrank ℚ K) H F →
    ∃ g : GL (Fin N) K, ∀ α, PolynomialRingsNs56 (IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) (M * |(discr K : ℝ)| * H)) ((matrixSumMatrixDef_20 g.val F).coeff α)

def IsFinrankCoeffExistsPred10 : Prop := IsAbelianHeightsLePred76 fun _ c _ N n d a b K _ _ F => 0 < b → ∀ (M : ℕ) (g : GL (Fin N) K) (H : ℝ), 1 ≤ H →
  (MatrixLinearNs2764 M fun O => IsMatrixLinearEqPred534 n d a b O F) → (∀ α, PolynomialRingsNs56 H ((matrixSumMatrixDef_20 g.val F).coeff α)) →
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) H ∧ IsValMemPred4 M D g

def IsDiscrFinrankAbsExistsPred8 : Prop := LinearRecurrenceNatNs8 fun σ c => ∀ N ≤ σ, ∀ (K : Type) [Field K] [NumberField K] (M D : ℕ) (g : GL (Fin N) K),
  0 < D → IsValMemPred4 M D g → ∃ (γ : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) |(discr K : ℝ)| ∧
    IsValMemPred4 (M * t) 1 (g * γ) ∧ ∀ i j, PolynomialRingsNs56 (IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) (D * |(discr K : ℝ)|)) ((D : K) * γ.val i j)

def IsDiscrFinrankComputableExistsPred12 : Prop := ∃ c₁ : ℕ → ℕ, Computable c₁ ∧ IsAbelianHeightsLePred76 fun σ c _ N n d a b K _ _ F => 0 < b → ∀ (M : ℕ) (H : ℝ), 0 < M →
  1 ≤ H → (MatrixLinearNs2764 M fun O => IsMatrixLinearEqPred534 n d a b O F) → IdealFinrankCoeffStruct (σ * finrank ℚ K) H F → ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧
    (t : ℝ) ≤ IsMvpolyPolyCardExistsPred10 (c₁ N) (finrank ℚ K) |(discr K : ℝ)| ∧ IsValMemPred4 (M * t) 1 g ∧
      ∀ α, PolynomialRingsNs10 (IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) (M * |(discr K : ℝ)| * H)) ((matrixSumMatrixDef_20 g.val F).coeff α)

def IsDiscrFinrankCoeffExistsPred2 (ok : ℕ → ℕ → ℕ → Prop) : Prop := IsAbelianHeightsLePred76 fun σ c _ N n d a b K _ _ F => ok b (finrank ℚ K) σ → ∀ M : ℕ, 0 < M →
  (MatrixLinearNs2764 M fun O => IsMatrixLinearEqPred534 n d a b O F) →
    ∃ g : GL (Fin N) K, ∀ α, PolynomialRingsNs56 (IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) (M * |(discr K : ℝ)|)) ((matrixSumMatrixDef_20 g.val F).coeff α)

def IsPrimeSpectrumIdealNormIdealExistsPred36 : Prop := IsAbelianHeightsLePred76 fun _ c _ N n d a b K _ _ F => ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
  IsModel n d a b (polyIdealPrimeDef d F) → (∀ v ∉ S, GoodReduction n d a b (v.valuation K).valuationSubring (polyIdealPrimeDef d F)) →
    ∃ (u : Kˣ) (g : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) |(discr K : ℝ)| ∧
      MatrixLinearNs2764 (t * ∏ w ∈ S, Ideal.absNorm w.asIdeal) fun O => IsMatrixLinearEqPred534 n d a b O (C (u : K) * matrixSumMatrixDef_20 g.val F)

def IsPrimeSpectrumLogHeightIdealIffPred (ok : ℕ → ℕ → ℕ → Prop) : Prop := LinearRecurrenceNatNs8 fun σ c => ∀ (N n d a b : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (CombinatoricsGraphNs8 N K)), N + d + a + b ≤ σ → 0 < a → ok b (finrank ℚ K) σ →
  IsModel n d a b I → IsMvpolyPolyIdealExistsPred192 I → (∀ v ∉ S, GoodReduction n d a b (v.valuation K).valuationSubring I) →
    ∃ (g : GL (Fin N) K) (G : Set (CombinatoricsGraphNs8 N K)), (∀ f, f ∈ move g I ↔ IsSaturated (Ideal.span G) f) ∧
      ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ (2 * finrank ℚ K) ^ c * SmoothHypersurfaces.EffectiveCase.cond_2 S

def IsLogHeightIdealFinrankIffPred : Prop := ∀ (N d : ℕ) (K : Type) [Field K] [NumberField K] (B : ℝ), 1 ≤ B →
  ∃ T : Finset (Ideal (CombinatoricsGraphNs8 N K)), (T.card : ℝ) ≤ Real.exp (16 * finrank ℚ K ^ 2 * ((d + 1) ^ N) ^ 2 * B) ∧ ∀ J, J ∈ T ↔
    ∃ G : Set (CombinatoricsGraphNs8 N K), (∀ f, f ∈ J ↔ IsSaturated (Ideal.span G) f) ∧
      ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ B

end ProjectiveVarieties.E
