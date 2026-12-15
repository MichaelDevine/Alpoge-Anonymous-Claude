import Proofs.WittSubspace.MatrixLinearNs184SetupAlgebraicNumbers

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace MatrixLinearNs184.AbelianHeightsNs16
open Polynomial NumberField Height Module Finset
open Polynomial.Bivariate (swap)
open scoped Classical

def PolynomialRingsNs244 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (p : ℕ), p.Prime → w (p : L) < 1 →
  (∀ n : ℕ, 1 ≤ n → n < p → w (n : L) = 1) ∧
  ∀ (D : ℕ) (u : L), (minpoly ℚ u).natDegree ≤ D → w u < 1 → w u ^ D ≤ w (p : L)

def BinaryPolynomial : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (p : ℕ), p.Prime → w (p : L) < 1 →
  ∀ (ι : Type) [Fintype ι] (a b : ι → L), Fintype.card ι + 1 < p →
    ∃ c : L, ∀ i, w (a i + c * b i) = max (w (a i)) (w (b i))

def MatrixLinearNs1854 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (a b c : L),
  complex_analytic_eq_lem_4 w ![a, 1] ![b, 1] = w (a - b) / (max (w a) 1 * max (w b) 1) ∧ complex_analytic_eq_lem_4 w ![a, 1] ![b, 1] ≤ 1 ∧
  complex_analytic_eq_lem_4 w ![a, 1] ![b, 1] = complex_analytic_eq_lem_4 w ![b, 1] ![a, 1] ∧
  complex_analytic_eq_lem_4 w ![a, 1] ![c, 1] ≤ max (complex_analytic_eq_lem_4 w ![a, 1] ![b, 1]) (complex_analytic_eq_lem_4 w ![b, 1] ![c, 1]) ∧
  (w a ≤ 1 → (complex_analytic_eq_lem_4 w ![a, 1] ![b, 1] < 1 ↔ w (a - b) < 1))

def FinPlaceSumStruct4 : Prop := ∀ (K L : Type) [Field K] [Field L] [NumberField L] (s s' : K →+* L) (p₀ D : ℕ) (Λ : CoreArithmeticNs2200 s s' p₀)
  (a b c : FinitePlace L → L), (∀ w ∈ Λ.S, 0 < Λ.core_arithmetic_mem_lem_6 w) ∧ Λ.convex_measure_eq_zero_lem_24 D a b = Λ.convex_measure_eq_zero_lem_24 D b a ∧
    Λ.convex_measure_eq_zero_lem_24 D a c ≤ Λ.convex_measure_eq_zero_lem_24 D a b + Λ.convex_measure_eq_zero_lem_24 D b c ∧ (1 ≤ D → Λ.convex_measure_eq_zero_lem_24 D a a = 0) ∧
    ∑ w ∈ Λ.S.filter (fun w => ¬ complex_analytic_eq_lem_4 w ![a w, 1] ![b w, 1] < 1), Λ.core_arithmetic_mem_lem_6 w ≤ Λ.convex_measure_eq_zero_lem_24 D a b

def WittSubspaceStruct134 : Prop := ∀ (K L : Type) [Field K] [Field L] [NumberField L] (s s' : K →+* L) (p₀ : ℕ) (Λ : CoreArithmeticNs2200 s s' p₀),
  ∃ Λ' : CoreArithmeticNs2200 s' s p₀, Λ'.wt = Λ.wt

def WittSubspaceStruct214 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : ConvexMeasureNs30 K L) (τ : WittSubspaceSetupNs K L)
  (x : K), S.artinGaloisDef_44 τ (S.matrix_linear_le_lem_12 x) = 0

def PolynomialRingsNs612 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (j : L →+* AlgebraicNumbers),
  (∀ σ : K →+* AlgebraicNumbers, ∃ s : K →+* L, j.comp s = σ) → ∀ (w : FinitePlace L) (p : ℕ), (p : ℤ) ∣ discr K → w (p : L) < 1 →
    ∃ s s' : K →+* L, s ≠ s' ∧ ∀ a : K, w (s a) ≤ 1 → w (s' a - s a) < 1

def AbelianHeightsNs278 : Prop := ∀ (K : Type) [Field K] [NumberField K],
  Real.log |(discr K : ℝ)| ≤ (finrank ℚ K : ℝ) ^ 2 * ∑ p ∈ (discr K).natAbs.primeFactors, Real.log p

def DiscrFinrankLogStruct46 : Prop := ∀ (K : Type) [Field K] [NumberField K] (p₀ : ℕ) (θ : ℝ), 0 ≤ θ →
  (∀ σ σ' : K →+* AlgebraicNumbers, σ ≠ σ' → ¬ MatrixLinearReductionNs σ σ' p₀ θ) →
    Real.log |(discr K : ℝ)| ≤ (finrank ℚ K : ℝ) ^ 2 * ((finrank ℚ K : ℝ) ^ 2 * θ + 2 * p₀)

def IsLogPrimeEqPred {L : Type} [Field L] (v : AbsoluteValue L ℝ) (r : ℕ) : ℝ :=
  if IsNonarchimedean v then 0 else 2 * r * Real.log r

def PolynomialRingsNs1846 : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (r r' : ℕ) (S : Matrix (Fin r) (Fin r') L),
  (∀ c, S.mulVec c = 0 → c = 0) → ∃ g : Fin r' ↪ Fin r, (S.submatrix g id).det ≠ 0 ∧
    ∀ l a, v ((S * (S.submatrix g id)⁻¹) l a) ≤ 1

def PolynomialRingsNs1210 : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (r r' : ℕ) (M M' : Matrix (Fin r) (Fin r) L)
  (S T : Matrix (Fin r) (Fin r') L) (la la' : Fin r → L) (a a' : ℝ), M.det ≠ 0 → M'.det ≠ 0 →
  (∀ c, T.mulVec c = 0 → c = 0) → M * S = Matrix.diagonal la * (M * T) → M' * S = Matrix.diagonal la' * (M' * T) →
  0 < a → (∀ I : Finset (Fin r), I.card = r' → a ≤ ∏ i ∈ I, v (la i)) →
  (∀ I : Finset (Fin r), I.card = r' → ∏ i ∈ I, v (la' i) ≤ a') →
    Real.log a - Real.log a' ≤ defect v M + defect v M' + 2 * IsLogPrimeEqPred v r

def PolynomialRingsNs1130 : Prop := ∀ (L : Type) [Field L] [NumberField L] (r : ℕ) (M : Matrix (Fin r) (Fin r) L), M.det ≠ 0 →
  (∀ S : Finset (FinitePlace L), ∑ w ∈ S, defect w.1 M ≤ ∑ i, logHeight (M i) + finrank ℚ L * (r * Real.log r)) ∧
  ∀ v : InfinitePlace L, defect v.1 M ≤ ∑ i, logHeight (M i) + finrank ℚ L * (r * Real.log r)

def PolynomialRingsNs1896 : Prop := ∀ (L ArtinGaloisNs1088 ι : Type) [Field L] [Fintype ι] (V V' : Submodule L (ArtinGaloisNs1088 → L)) (g : ι → ArtinGaloisNs1088 → L)
  (Z Z' : Finset ArtinGaloisNs1088), V' ≤ V → Submodule.span L (Set.range g) = V →
  (∀ φ ∈ V, (∀ z ∈ Z, φ z = 0) ↔ ∀ z ∈ Z', φ z = 0) →
  ∃ (z z' : Fin (artinGaloisDef_56 V Z) ↪ ArtinGaloisNs1088) (c : Fin (artinGaloisDef_56 V Z) → ι), (∀ i, z i ∈ Z) ∧ (∀ i, z' i ∈ Z') ∧
    (Matrix.of fun i l => g (c l) (z i)).det ≠ 0 ∧ (Matrix.of fun i l => g (c l) (z' i)).det ≠ 0 ∧
    ∀ (v : AbsoluteValue L ℝ) (s t : ArtinGaloisNs1088 → L) (a a' : ℝ), (∀ φ ∈ V', s * φ ∈ V ∧ t * φ ∈ V) →
      (∀ i, t (z i) ≠ 0 ∧ t (z' i) ≠ 0) → 0 < a →
      (∀ I : Finset (Fin (artinGaloisDef_56 V Z)), I.card = artinGaloisDef_56 V' Z → a ≤ ∏ i ∈ I, v (s (z i) / t (z i))) →
      (∀ I : Finset (Fin (artinGaloisDef_56 V Z)), I.card = artinGaloisDef_56 V' Z → ∏ i ∈ I, v (s (z' i) / t (z' i)) ≤ a') →
        Real.log a - Real.log a' ≤ defect v (Matrix.of fun i l => g (c l) (z i)) +
          defect v (Matrix.of fun i l => g (c l) (z' i)) + 2 * IsLogPrimeEqPred v (artinGaloisDef_56 V Z)

def SchemesCurvesNs568 : Prop := ∀ (K L : Type) [Field K] [Field L] [NumberField L] (s s' : K →+* L) (p₀ D n k j : ℕ)
  (Λ : CoreArithmeticNs2200 s s' p₀) (U : ℝ) (A A' : Set L) (Z Z' : Finset (L × L)) (α β α' β' : FinitePlace L → L),
  (finrank ℚ L : ℝ) ≤ U → ConvexMeasureNs1754 U n A → ConvexMeasureNs1754 U n A' → n ^ 2 = k + 1 → j * D ≤ k →
  (∀ z, z ∈ Z ∨ z ∈ Z' → z.1 ∈ A ∧ z.2 ∈ A') →
  (∀ G ∈ box k k, (∀ z ∈ Z, ev G z = 0) ↔ ∀ z ∈ Z', ev G z = 0) → 2 * artinGaloisDef_56 (submoduleDef_96 L k k) Z + 1 ≤ p₀ →
  ∃ T ⊆ Z, ∃ T' ⊆ Z', T.card = artinGaloisDef_56 (submoduleDef_96 L k k) Z ∧ T'.card = artinGaloisDef_56 (submoduleDef_96 L k k) Z ∧
    j * (∑ z ∈ T, Λ.convex_measure_eq_zero_lem_24 D (fun w => α w * z.1 + β w) (fun w => α' w * z.2 + β' w) -
      ∑ z ∈ T', Λ.convex_measure_eq_zero_lem_24 D (fun w => α w * z.1 + β w) (fun w => α' w * z.2 + β' w) -
      ((artinGaloisDef_56 (submoduleDef_96 L k k) Z : ℝ) - artinGaloisDef_56 (submoduleDef_96 L (k - j * D) (k - j * D)) Z) * Λ.wt) ≤
        16 * artinGaloisDef_56 (submoduleDef_96 L k k) Z * n * U

def CoeffNatDegStruct : Prop := ∀ (L : Type) [Field L] (p q p' q' : ℕ) (G H : L[X][X]),
  (G ∈ box p q → H ∈ box p' q' → G * H ∈ box (p + p') (q + q')) ∧ (G ∈ box p q → H ∈ box p q → G + H ∈ box p q) ∧
  (∀ c : L, G ∈ box p q → c • G ∈ box p q) ∧ (G ∈ box p q ↔ swap G ∈ box q p) ∧
  (G ≠ 0 → H ≠ 0 → polyNatDegDef (G * H) = polyNatDegDef G + polyNatDegDef H ∧ natDegDef_22 (G * H) = natDegDef_22 G + natDegDef_22 H) ∧
  (G ∈ box p q ↔ G.natDegree ≤ q ∧ ∀ l, (G.coeff l).natDegree ≤ p) ∧
  (∀ z : L × L, ev (swap G) z.swap = ev G z) ∧ polyNatDegDef (swap G) = natDegDef_22 G ∧ natDegDef_22 (swap G) = polyNatDegDef G ∧
  (∀ m, MatrixLinearNs232 m G → MatrixLinearNs232 m (swap G)) ∧
  finrank L (Submodule.span L (box p q : Set L[X][X])) = (p + 1) * (q + 1) ∧
  ∀ φ, φ ∈ submoduleDef_96 L p q ↔ ∃ G ∈ box p q, ev G = φ

def CardStruct110 : Prop := ∀ (L : Type) [Field L] (m : ℕ) (towerBound : L[X][X]) (x : L), MatrixLinearNs232 m towerBound →
  convex_measure_eq_lem_120 towerBound x ≠ 0 ∧ (matrix_linear_nonempty_lem_12 towerBound x).card ≤ natDegDef_22 towerBound ∧ ∀ y, y ∈ matrix_linear_nonempty_lem_12 towerBound x ↔ ev towerBound (x, y) = 0

def CardStruct48 : Prop := ∀ (L : Type) [Field L] (p q : ℕ) (A B : Finset L), p < A.card →
  (q < B.card → (∀ G ∈ box p q, (∀ z ∈ A ×ˢ B, ev G z = 0) → G = 0) ∧ artinGaloisDef_56 (submoduleDef_96 L p q) (A ×ˢ B) = (p + 1) * (q + 1)) ∧
  ∀ y : L, artinGaloisDef_56 (submoduleDef_96 L p q) (A ×ˢ {y}) = p + 1 ∧ ∀ G ∈ box p q, (∀ x ∈ A, ev G (x, y) = 0) → ∀ x, ev G (x, y) = 0

def SubmoduleDegStruct : Prop := ∀ (L ι : Type) [Field L] (k : ℕ) (g g' : ι → L[X]), Submodule.span L (Set.range g) = degreeLT L (k + 1) →
  Submodule.span L (Set.range g') = degreeLT L (k + 1) →
    Submodule.span L (Set.range fun (a : ι × ι) (z : L × L) => (g a.1).eval z.1 * (g' a.2).eval z.2) = submoduleDef_96 L k k

def SchemesCurvesNs34 : Prop := ∀ (L W : Type) [Field L] [AddCommGroup W] [Module L W] [FiniteDimensional L W] (towerBound : L[X][X]) (p q : ℕ)
  (ψ : W →ₗ[L] L[X][X]), towerBound ≠ 0 → polyNatDegDef towerBound ≤ p → natDegDef_22 towerBound ≤ q → (∀ c, ψ c ∈ box p q) →
  (p + 1) * (q + 1) < finrank L W + (p + 1 - polyNatDegDef towerBound) * (q + 1 - natDegDef_22 towerBound) → ∃ c, c ≠ 0 ∧ towerBound ∣ ψ c

def ArtinGaloisNs674 : Prop := ∀ (L : Type) [Field L] (m p q : ℕ) (towerBound G : L[X][X]) (Z : Finset (L × L)), MatrixLinearNs232 m towerBound → G ∈ box p q →
  ¬ towerBound ∣ G → (∀ z ∈ Z, ev towerBound z = 0 ∧ ev G z = 0) → Z.card ≤ m ^ 2 * (p + q)

def MatrixLinearNs1582 : Prop := ∀ (L : Type) [Field L] (m k : ℕ) (towerBound : L[X][X]) (Z : Finset (L × L)), MatrixLinearNs232 m towerBound → m ≤ k →
  (∀ z ∈ Z, ev towerBound z = 0) → 2 * m ^ 2 * k < Z.card →
    artinGaloisDef_56 (submoduleDef_96 L k k) Z + polyNatDegDef towerBound * natDegDef_22 towerBound = (polyNatDegDef towerBound + natDegDef_22 towerBound) * (k + 1)

def PolynomialRingsNs1868 : Prop := ∀ (L ι κ : Type) [Field L] [NumberField L] [Fintype κ] (row : ι → κ → L) (J : ℝ) (c : κ → L), 0 ≤ J →
  (∀ i, logHeight (row i) ≤ J) → c ≠ 0 → (∀ i, row i ⬝ᵥ c = 0) → ∃ c' : κ → L, c' ≠ 0 ∧ (∀ i, row i ⬝ᵥ c' = 0) ∧
    logHeight c' ≤ Fintype.card κ * J + finrank ℚ L * (Fintype.card κ : ℝ) ^ 2

def PolynomialRingsNs2338 : Prop := ∀ (L : Type) [Field L] [NumberField L] (m M : ℕ) (U : ℝ) (towerBound : L[X][X]) (Z : Finset (L × L)),
  MatrixLinearNs232 m towerBound → 2 ≤ M → (finrank ℚ L : ℝ) ≤ U →
  (∀ z ∈ Z, ev towerBound z = 0 ∧ logHeight₁ z.1 ≤ 2 * U ∧ logHeight₁ z.2 ≤ 2 * U) → 3 * m ^ 3 * M < Z.card →
  ∃ WittSubspaceNs304 : Finset (L × L), WittSubspaceNs304.card ≤ 3 * m ^ 3 * M ∧ ∀ z, ev towerBound z = 0 → z ∉ WittSubspaceNs304 →
    natDegDef_22 towerBound * (M - 1 : ℝ) * logHeight₁ z.2 ≤ polyNatDegDef towerBound * M * logHeight₁ z.1 + 44 * m ^ 4 * M ^ 2 * U

def PolynomialRingsNs2174 : Prop := ∀ (L : Type) [Field L] (m E : ℕ) (G : L[X][X]) (B₀ B₁ h_step_hyp_60380 B₁' : L[X]), G ∈ box m m →
  B₀.natDegree ≤ E → B₁.natDegree ≤ E → h_step_hyp_60380.natDegree ≤ E → B₁'.natDegree ≤ E →
  ∃ H ∈ box (m * E) (m * E), ∀ x y : L, B₁.eval x ≠ 0 → B₁'.eval y ≠ 0 →
    (ev H (x, y) = 0 ↔ ev G (B₀.eval x / B₁.eval x, h_step_hyp_60380.eval y / B₁'.eval y) = 0)

def ArtinGaloisNs1898 : Prop := ∀ (L : Type) [Field L] (m : ℕ) (CoreArithmeticNs1748 : L[X][X]), CoreArithmeticNs1748 ≠ 0 → CoreArithmeticNs1748 ∈ box m m →
  (∃ F : Finset L[X][X], F.card ≤ 2 * m ∧ (∀ z, ev CoreArithmeticNs1748 z = 0 → ∃ towerBound ∈ F, ev towerBound z = 0) ∧ ∀ towerBound ∈ F, towerBound ∣ CoreArithmeticNs1748 ∧
    ∀ Z : Finset (L × L), (∀ z ∈ Z, ev towerBound z = 0) → Set.InjOn Prod.fst (Z : Set (L × L)) →
      Set.InjOn Prod.snd (Z : Set (L × L)) → m < Z.card → MatrixLinearNs232 m towerBound) ∧
  ∃ B : Finset L, B.card ≤ m ∧ ∀ x, x ∉ B → convex_measure_eq_lem_120 CoreArithmeticNs1748 x ≠ 0

def ArtinGaloisNs714 : Prop := ∀ (L : Type) [Field L] [CharZero L] (m : ℕ) (towerBound : L[X][X]), MatrixLinearNs232 m towerBound →
  ∃ B : Finset L, B.card ≤ 2 * m ^ 3 + m ∧ ∀ x, x ∉ B → (convex_measure_eq_lem_120 towerBound x).Splits → (matrix_linear_nonempty_lem_12 towerBound x).card = natDegDef_22 towerBound

def IsMvpolyPolyPrimeLePred54 : Prop := ∀ (L : Type) [Field L] (m : ℕ) (O₁ O₂ : L[X][X]), MatrixLinearNs232 m O₁ → MatrixLinearNs232 m O₂ →
  ∃ P Q : L[X], P.natDegree ≤ 3 * m ^ 2 ∧ Q.natDegree ≤ 3 * m ^ 2 ∧
    ∀ x, Full O₁ O₂ x → Q.eval x ≠ 0 ∧ P.eval x = Q.eval x * absDef_232 O₁ O₂ x

end MatrixLinearNs184.AbelianHeightsNs16
