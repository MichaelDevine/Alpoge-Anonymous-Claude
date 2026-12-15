import Proofs.PolynomialRings.ProjectiveVarietiesWittSubspaceNs76

noncomputable section

open MvPolynomial NumberField IsDedekindDomain IsLocalRing SmoothHypersurfaces

namespace ProjectiveVarieties

section Defs
variable {s N n a : ℕ} {A L : Type} [CommRing A] [Field L]

def Flat (I : Ideal (CombinatoricsGraphNs8 N A)) : Prop := ∀ (u : A) f, u ≠ 0 → C u * f ∈ I → f ∈ I

def IsIdealMatrixPrimeExistsPred [IsLocalRing A] (I : Ideal (CombinatoricsGraphNs8 N A)) : Prop := ∀ l : Fin N → A, (∃ i, IsUnit (l i)) →
  ∃ Q P : Ideal (CombinatoricsGraphNs8 N A), Q.IsPrime ∧ P.IsPrime ∧ I ≤ Q ∧ Q ≤ P ∧ (∀ u, C u ∈ Q → u = 0) ∧
    (maximalIdeal A).map C ≤ P ∧ ∑ i, C (l i) * X i ∉ P ∧ ∀ f ∈ P, ∃ h ∉ P, h * f ∈ I ⊔ (maximalIdeal A).map C

def PolynomialRingsNs958 (e e' : ℕ) (I I' : Ideal (CombinatoricsGraphNs8 N A)) (γ γ' : polynomialRingsDef_1168 N n a A) (ι : A →+* L) (g : Matrix (Fin N) (Fin N) L)
    (c₀ : L) : Prop := ∀ (k : Type) [Field k] (φ : L →+* k) (x) (w : Fin (n + 1) → Fin N → k), ArtinGaloisNs2186 I (φ.comp ι) x →
  IsFrame I (φ.comp ι) x w → ArtinGaloisNs2186 I' (φ.comp ι) ((g.map φ).mulVec x) ∧
    IsFrame I' (φ.comp ι) ((g.map φ).mulVec x) (fun i => (g.map φ).mulVec (w i)) ∧ ∀ c, Val e γ (φ.comp ι) x w c →
      Val e' γ' (φ.comp ι) ((g.map φ).mulVec x) (fun i => (g.map φ).mulVec (w i)) (φ c₀ * c)

def MatrixLinearNs120 (O : ValuationSubring L) (F : PolynomialRingsNs1434 s N L) : Prop := (∀ α, F.coeff α ∈ O) ∧ ∃ α, O.valuation (F.coeff α) = 1

def IsMatrixLinearEqPred534 (n d a b : ℕ) (O : ValuationSubring L) (F : PolynomialRingsNs1434 s N L) : Prop :=
  MatrixLinearNs120 O F ∧ IsModel n d a b ((polyIdealPrimeDef d F).comap (map O.subtype))

def IsIdealExistsPred78 (n d a b : ℕ) (O : ValuationSubring L) (F : PolynomialRingsNs1434 s N L) : Prop := MatrixLinearNs120 O F ∧ ∃ I : Ideal (CombinatoricsGraphNs8 N O),
  IsAbsExistsPred10 (I.map (map O.subtype)) = polyIdealPrimeDef d F ∧ IsIdealMatrixPrimeExistsPred I ∧ ∃ e γ, WittSubspaceNs614 n a b e I γ

def CoreArithmeticNs236 (F : PolynomialRingsNs1434 s N L) : Prop := ∀ (K : Type) [Field K] [Algebra L K] (O : ValuationSubring K)
  [PerfectField (ResidueField O)] (g : GL (Fin N) K), Over L O →
    matrixSumMatrixDef_20 g.val (map (algebraMap L K) F) = map (algebraMap L K) F → ∀ i j, g.val i j ∈ O

end Defs

def IsLinIndepMatrixDetIffPred : Prop := ∀ (N n a e : ℕ) (A k : Type) [CommRing A] [Field k] (γ : polynomialRingsDef_1168 N n a A) (φ : A →+* k) (x : Fin N → k)
  (w : Fin (n + 1) → Fin N → k), (∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) c,
    Val e γ φ x (fun i => ∑ j, M i j • w j) c ↔ Val e γ φ x w (c * M.det ^ a)) ∧
  (x ≠ 0 → LinearIndependent k w → ∀ c c', Val e γ φ x w c → Val e γ φ x w c' → c = c') ∧
  ∀ b I, WittSubspaceNs614 n a b e I γ → (∀ c t, Val e γ φ x w c → Val e γ φ (t • x) (fun i => t • w i) (t ^ b * c)) ∧
    (ArtinGaloisNs2186 I φ x → IsFrame I φ x w → ∃ c, c ≠ 0 ∧ Val e γ φ x w c)

def IsIdealEqPred12 : Prop := ∀ (N n d a b : ℕ) (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] (I : Ideal (CombinatoricsGraphNs8 N A)),
  IsModel n d a b I → Flat I → IsIdealMatrixPrimeExistsPred I

def IsMatrixLinearEqPred1894 : Prop := ∀ (N c : ℕ) (A J : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [Fintype J]
  (G : J → CombinatoricsGraphNs8 N A), IdealStruct78 c G → CoreArithmeticNs2844 (gen G) → IsIdealMatrixPrimeExistsPred (gen G)

def IsDerivSumExistsPred4 : Prop := ∀ (N : ℕ) (k E : Type) [Field k] [Field E] [Algebra k E] (x w : Fin N → E),
  IntermediateField.adjoin k (Set.range x) = ⊤ → (∀ f : CombinatoricsGraphNs8 N k, aeval x f = 0 → ∑ i, aeval x (pderiv i f) * w i = 0) →
    ∃ D : Derivation k E E, ∀ i, D (x i) = w i

def IsIdealLinIndepPrimeExistsPred : Prop := ∀ (N n : ℕ) (k E : Type) [Field k] [PerfectField k] [Field E] [Algebra k E] (P : Ideal (CombinatoricsGraphNs8 N k))
  (x : Fin N → E) (D : Fin (n + 1) → Derivation k E E), P.IsPrime → (∀ (K : Type) [Field K] (φ : k →+* K) y,
    ArtinGaloisNs2186 P φ y → ∃ w : Fin (n + 1) → Fin N → K, IsFrame P φ y w) → (∀ f ∈ P, aeval x f = 0) →
  LinearIndependent E (fun i j => D i (x j)) → ∀ f, aeval x f = 0 → f ∈ P

def IsIdealExistsPred66 : Prop := ∀ (N n d a b : ℕ) (L ι : Type) [Field L] [Fintype ι] (I : Ideal (CombinatoricsGraphNs8 N L)) (u v : ι → CombinatoricsGraphNs8 N L)
  (r : ℕ), IsModel n d a b I → (∀ i, (u i).IsHomogeneous r ∧ (v i).IsHomogeneous r) →
  (∀ i j, u i * v j - u j * v i ∈ I) →
  (∀ (k : Type) [Field k] (φ : L →+* k) x, ArtinGaloisNs2186 I φ x → ∃ i, eval₂ φ x (v i) ≠ 0) → ∃ c : L, ∀ i, u i - C c * v i ∈ I

def IsIdealExistsPred32 : Prop := ∀ (N n d a b e e' : ℕ) (A L : Type) [CommRing A] [Field L] (ι : A →+* L) (I I' : Ideal (CombinatoricsGraphNs8 N A))
  (γ γ' : polynomialRingsDef_1168 N n a A) (g : GL (Fin N) L), WittSubspaceNs614 n a b e I γ → WittSubspaceNs614 n a b e' I' γ' →
  IsModel n d a b (IsAbsExistsPred10 (I.map (map ι))) → IsAbsExistsPred10 (I.map (map ι)) = move g (IsAbsExistsPred10 (I'.map (map ι))) →
    ∃ c₀, PolynomialRingsNs958 e e' I I' γ γ' ι g.val c₀

def IsIdealExistsPred18 : Prop := ∀ (N n a b e : ℕ) (A F : Type) [CommRing A] [Field F] (O : ValuationSubring F) (f : A →+* O)
  (I : Ideal (CombinatoricsGraphNs8 N A)) (γ : polynomialRingsDef_1168 N n a A) (x : Fin N → O), WittSubspaceNs614 n a b e I γ → (∃ i, IsUnit (x i)) →
  (∀ g ∈ I, eval₂ f x g = 0) → ∃ (w : Fin (n + 1) → Fin N → O) (c : Oˣ), Val e γ f x w c.val ∧
    IsFrame I (O.subtype.comp f) (fun i => x i) (fun i j => w i j) ∧
    IsFrame I ((residue O).comp f) (fun i => residue O (x i)) (fun i j => residue O (w i j)) ∧
    ∀ v : Fin N → O, (fun i => (v i : F)) ∈ tangent_2 I (O.subtype.comp f) (fun i => x i) →
      ∃ m : Fin (n + 1) → O, v = ∑ i, m i • w i

def IsIdealMatrixDetExistsPred : Prop := ∀ (N n d a b e e' : ℕ) (L : Type) [Field L] (O : ValuationSubring L)
  [PerfectField (ResidueField O)] (I I' : Ideal (CombinatoricsGraphNs8 N O)) (γ γ' : polynomialRingsDef_1168 N n a O) (g : Matrix (Fin N) (Fin N) O) (c₀ : L),
  WittSubspaceNs614 n a b e I γ → WittSubspaceNs614 n a b e' I' γ' → IsIdealMatrixPrimeExistsPred I → (∃ i j, IsUnit (g i j)) →
  PolynomialRingsNs958 e e' I I' γ γ' O.subtype (g.map O.subtype) c₀ →
    1 ≤ O.valuation c₀ ∧ (0 < a → O.valuation c₀ = 1 → IsModel n d a b I' → IsUnit g.det)

def CoreArithmeticNs82 : Prop := ∀ (N n d a b e : ℕ) (L : Type) [Field L] (O : ValuationSubring L) [PerfectField (ResidueField O)]
  (I I' : Ideal (CombinatoricsGraphNs8 N O)) (γ : polynomialRingsDef_1168 N n a O) (g : GL (Fin N) L), 0 < a → WittSubspaceNs614 n a b e I γ → IsIdealMatrixPrimeExistsPred I →
  IsModel n d a b I' → Flat I' → IsAbsExistsPred10 (I.map (map O.subtype)) = move g (IsAbsExistsPred10 (I'.map (map O.subtype))) →
    ∃ t : Lˣ, ∀ i j, (t : L) * g.val i j ∈ O ∧ (t : L)⁻¹ * (g⁻¹).val i j ∈ O

def ArtinGaloisNs8 : Prop := ∀ (N : ℕ) (K L : Type) [Field K] [Field L] [Algebra K L] (O : ValuationSubring K)
  (O' : ValuationSubring L) (f : O →+* O') (I : Ideal (CombinatoricsGraphNs8 N K)), (∀ x : O, (f x : L) = algebraMap K L x) →
    (I.comap (map O.subtype)).map (map O.subtype) = I ∧
    (I.map (map (algebraMap K L))).comap (map O'.subtype) = (I.comap (map O.subtype)).map (map f)

def IsValExistsPred22 : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (F : PolynomialRingsNs1434 s N K), IsSuppSubsetPred d F →
  (F ≠ 0 → (∃ u : Kˣ, MatrixLinearNs120 O (C (u : K) * F)) ∧ (IsModel n d a b (polyIdealPrimeDef d F) → IsMatrixLinearEqPred534 n d a b ⊤ F)) ∧
  (∀ (u : Kˣ) (g : GL (Fin N) K), polyIdealPrimeDef d (C (u : K) * matrixSumMatrixDef_20 g.val F) = move g (polyIdealPrimeDef d F)) ∧
  (IsMatrixLinearEqPred534 n d a b O F → IsIdealExistsPred78 n d a b O F ∧ (∀ (u : K) (g : GL (Fin N) K), O.valuation u = 1 →
      (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) → IsMatrixLinearEqPred534 n d a b O (C u * matrixSumMatrixDef_20 g.val F)) ∧
    ∀ (L : Type) [Field L] [Algebra K L] (O' : ValuationSubring L), O'.comap (algebraMap K L) = O →
      IsMatrixLinearEqPred534 n d a b O' (map (algebraMap K L) F))

def IsMatrixLinearLtPred20 : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] (O : ValuationSubring L) [PerfectField (ResidueField O)]
  (F : PolynomialRingsNs1434 s N L) (u : Lˣ) (g : GL (Fin N) L), 0 < a → 0 < d → IsSuppSubsetPred d F → IsMatrixLinearEqPred534 n d a b O F →
  IsIdealExistsPred78 n d a b O (C (u : L) * matrixSumMatrixDef_20 g.val F) → IsMatrixLinearEqPred534 n d a b O (C (u : L) * matrixSumMatrixDef_20 g.val F) ∧
    (u = 1 → ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O)

def IsMatrixExistsPred208 : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (F : PolynomialRingsNs1434 s N k)
  (Y : Matrix (Fin N) (Fin N) k), (q : k) ≠ 0 → IsSuppSubsetPred d F → CoreArithmeticNs236 F → IsNilpotent Y → derivSumMatrixDef Y F = 0 → Y = 0

def AbelianHeightsNs338 : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (F : PolynomialRingsNs1434 s N k) (y : Fin N → k),
  (q : k) ≠ 0 → IsSuppSubsetPred d F → CoreArithmeticNs236 F → derivSumMatrixDef (Matrix.diagonal y) F = 0 → y = 0

def IsMatrixExistsPred6 : Prop := ∀ (s N d : ℕ) (k : Type) [Field k] [IsAlgClosed k] (F : PolynomialRingsNs1434 s N k) (Y : Matrix (Fin N) (Fin N) k),
  IsSuppSubsetPred d F → derivSumMatrixDef Y F = 0 → ∃ (g : GL (Fin N) k) (y : Fin N → k) (Z : Matrix (Fin N) (Fin N) k), IsNilpotent Z ∧
    Y = g.val * (Matrix.diagonal y + Z) * (g⁻¹).val ∧ derivSumMatrixDef (Matrix.diagonal y) (matrixSumMatrixDef_20 g.val F) = 0 ∧
      derivSumMatrixDef Z (matrixSumMatrixDef_20 g.val F) = 0

def Stab : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (n a b : ℕ) (k : Type) [Field k] (F : PolynomialRingsNs1434 s N k), (q : k) ≠ 0 → 0 < a →
  0 < d → IsSuppSubsetPred d F → F ≠ 0 → IsModel n d a b (polyIdealPrimeDef d F) → ∃ I, (matrixDerivCoeffDef_2 I F).det ≠ 0

def IsSubmoduleIffPred12 : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] [CharZero L] (O : ValuationSubring L) (F : PolynomialRingsNs1434 s N O),
  ComplexAnalyticNs74 n d a b (map O.subtype F) → MatrixLinearNs120 O (map O.subtype F) → ∀ f : CombinatoricsGraphNs8 N O,
    f ∈ Submodule.span O (Set.range (mvpoly_poly_log_height_le_lem_8 d F)) ↔ map O.subtype f ∈ polyIdealPrimeDef d (map O.subtype F) ∧ f.IsHomogeneous d

def IsValExistsPred94 : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (n a b : ℕ) (L : Type) [Field L] [CharZero L]
  (O : ValuationSubring L) (F : PolynomialRingsNs1434 s N L), 0 < a → O.valuation (q : L) = 1 → ComplexAnalyticNs74 n d a b F → IsMatrixLinearEqPred534 n d a b O F →
    ArtinGaloisNs3078 (N - (n + 1)) d O F

def IsIdealCardExistsPred : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (CombinatoricsGraphNs8 N K)), 0 < a →
  IsModel n d a b I → IsMvpolyPolyIdealExistsPred192 I →
    I = ⊥ ∨ ∃ s < (mvpolyPolyMatrixDef_40 N d).card, ∃ F : PolynomialRingsNs1434 s N K, ComplexAnalyticNs74 n d a b F ∧ polyIdealPrimeDef d F = I

def IsFinrankDetCoeffExistsPred : Prop := ∀ s N d r : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : PolynomialRingsNs1434 s N L) (g : GL (Fin N) L)
  (H : ℝ), Module.finrank ℚ L ≤ r → 1 ≤ H → IsSuppSubsetPred d F → (∃ I, (matrixDerivCoeffDef_2 I F).det ≠ 0) →
  (∀ α, PolynomialRingsNs10 H (F.coeff α) ∧ PolynomialRingsNs10 H ((matrixSumMatrixDef_20 g.val F).coeff α)) → ∀ i j, PolynomialRingsNs10 (c * H ^ c) (g.val i j)

def ArtinGaloisNs2378 : Prop := ∀ s N n d a b r : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : PolynomialRingsNs1434 s N L) (H : ℝ),
  Module.finrank ℚ L ≤ r → 1 ≤ H → ComplexAnalyticNs74 n d a b F → (∀ α, PolynomialRingsNs56 H (F.coeff α)) → ∃ D : ℕ, 0 < D ∧
    (D : ℝ) ≤ c * H ^ c ∧ ∀ O : ValuationSubring L, O.valuation (D : L) = 1 → IsIdealExistsPred78 n d a b O F

def IsTendstoCoeffNormIffPred : Prop := (∀ (L : Type) [Field L] [NumberField L] (O : ValuationSubring L), PerfectField (ResidueField O)) ∧
  ∀ s N d : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : PolynomialRingsNs1434 s N L) (H : ℝ), IsSuppSubsetPred d F → 1 ≤ H →
    (∀ (g : Matrix (Fin N) (Fin N) L), (∀ α, PolynomialRingsNs56 H (F.coeff α)) → (∀ i j, PolynomialRingsNs56 H (g i j)) →
      ∀ α, PolynomialRingsNs56 (c * H ^ c) ((matrixSumMatrixDef_20 g F).coeff α)) ∧
    (0 < d → (∀ α, PolynomialRingsNs10 H (F.coeff α)) → ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ c * H ^ c ∧
      ∀ α, PolynomialRingsNs56 (c * H ^ c) ((C ((t : L) ^ ((s + 1) * d)) * F).coeff α))

def IsFinrankValExistsPred6 (a b : ℕ) : Prop := ∀ s N n d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (M : ℕ) (F : PolynomialRingsNs1434 s N K), 0 < M → ComplexAnalyticNs74 n d a b F →
    (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → ArtinGaloisNs3078 (N - (n + 1)) d O F) → MvpolyPolyPrimeSpectrumStruct14 c M F

def WittSubspaceNs344 (a b : ℕ) : Prop := ∀ s N n d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (M : ℕ) (F : PolynomialRingsNs1434 s N K), 0 < M → ComplexAnalyticNs74 n d a b F →
    (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → IsMatrixLinearEqPred534 n d a b O F) →
      ∃ g : GL (Fin N) K, ∀ α, PolynomialRingsNs56 (c * ((M : ℝ) * |(discr K : ℝ)|) ^ c) ((matrixSumMatrixDef_20 g.val F).coeff α)

def IsPrimeSpectrumIdealNormIdealExistsPred50 : Prop := ∀ s N n d a b r : ℕ, 0 < a → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (F : PolynomialRingsNs1434 s N K), ComplexAnalyticNs74 n d a b F →
    IsModel n d a b (polyIdealPrimeDef d F) → (∀ v ∉ S, GoodReduction n d a b (v.valuation K).valuationSubring (polyIdealPrimeDef d F)) →
      ∃ (u : Kˣ) (g : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ c * |(discr K : ℝ)| ^ c ∧ ∀ O : ValuationSubring K,
        O.valuation ((t * ∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : K) = 1 → IsMatrixLinearEqPred534 n d a b O (C (u : K) * matrixSumMatrixDef_20 g.val F)

end ProjectiveVarieties
