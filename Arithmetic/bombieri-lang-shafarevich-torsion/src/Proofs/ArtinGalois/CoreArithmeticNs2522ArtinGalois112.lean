import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisStruct642
import Proofs.WittSubspace.CoreArithmeticNs2522WittSubspace174
import Proofs.AbelianHeights.CoreArithmeticNs2522ArtinGaloisNs2078

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix SchemesCurvesGaloisNs4 NumberField IntermediateField

def artinGaloisDef_112 (g k : ℕ) : ℕ := 16 * k * wittSubspaceDef_174 g (16 * k)

def CoreArithmeticNs2390 (n : ℕ) (u : AlgebraicNumbers) (v : Set AlgebraicNumbers) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p),
  n < p → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def IsAbsExistsPred264 (n : ℕ) {g : ℕ} (y : MatrixLinearNs1568 (Fin g) 8 → AlgebraicNumbers) : Prop :=
  ∀ a b : MatrixLinearNs1568 (Fin g) 8, CoreArithmeticNs2390 n (y a) (y '' {b' | ∃ t, PolynomialRingsNs1402.up b' = PolynomialRingsNs1402.up b + 2 • t})

def IsPrimeLtPred12 (n : ℕ) (z : AlgebraicNumbers) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p) (γ : RingAut AlgebraicNumbers),
  n < p → IsNormAbsPrimeLePred ι 1 γ → γ z = z

def IsArtinGaloisExistsPred12 {g N M s : ℕ} (w : MatrixLinearNs1568 (Fin g) s → MatrixLinearNs1568 (Fin g) N → AlgebraicNumbers) : Prop := ∃ (e : AlgebraicNumbers →+* ℂ) (Ω : _) (κ : ℂ),
  MatrixLinearNs1282 Ω ∧ κ ≠ 0 ∧ ∀ l b, core_arithmetic_nonempty_lem N Ω (core_arithmetic_eq_lem_118 M (PolynomialRingsNs1402.up l)) b = κ * e (w l b)

structure ArtinGaloisNs2698 (g k m : ℕ) where
  classes : Set (MatrixLinearNs1568 (Fin g) k)
  table : MatrixLinearNs1568 (Fin g) (16 * k * artinGaloisDef_112 g k) → MatrixLinearNs1568 (Fin g) (16 * k) → AlgebraicNumbers
  matrixMatrixDef_44 : MatrixLinearNs1568 (Fin g) 8 → AlgebraicNumbers
  value : Fin m → MatrixLinearNs1568 (Fin g) (16 * k * artinGaloisDef_112 g k) → AlgebraicNumbers
  origin : Fin m → AlgebraicNumbers
  forms : List ((Fin (wittSubspaceDef_174 g (16 * k)) → Fin m) → AlgebraicNumbers)

namespace ArtinGaloisNs2698
variable {g k m : ℕ} (c : ArtinGaloisNs2698 g k m)

def IsArtinGaloisMemPred54 (b : MatrixLinearNs1568 (Fin g) (16 * k)) : Prop :=
  ∀ a ∈ c.classes, (k : ℤ) ∣ (PolynomialRingsNs1402.up b).1 ⬝ᵥ (PolynomialRingsNs1402.up a).2 - (PolynomialRingsNs1402.up b).2 ⬝ᵥ (PolynomialRingsNs1402.up a).1

structure CoreArithmeticModelNs (K : AlgClosureLoc10) (n : ℕ) : Prop where
  ne_zero : k ≠ 0
  zero_mem : ∃ a ∈ c.classes, PolynomialRingsNs1402.up a = 0
  core_arithmetic_prop_of_inj_lem_36 : IsArtinGaloisExistsPred12 (M := artinGaloisDef_112 g k) c.table
  matrix_linear_eq_zero_of_matrix_sum_lem : Submodule.span AlgebraicNumbers (Set.range c.value) = Submodule.span AlgebraicNumbers ((fun b l => c.table l b) '' {b | c.IsArtinGaloisMemPred54 b})
  kernel : ∀ v, (∀ l, ∑ μ, v μ * ∏ j, c.value (μ j) l = 0) ↔ v ∈ Submodule.span AlgebraicNumbers {Q | Q ∈ c.forms}
  nat_deg_ne_zero_of_coeff_lem : (∀ i, c.origin i ∈ K) ∧ ∀ Q ∈ c.forms, ∀ μ, Q μ ∈ K
  zero : ∀ l, PolynomialRingsNs1402.up l = 0 → (∀ i, c.value i l = c.origin i) ∧
    ∀ b b', PolynomialRingsNs1402.up b' = (2 * k) • PolynomialRingsNs1402.up b → c.table l b' = c.matrixMatrixDef_44 b
  core_arithmetic_eq_of_log_prime_lem : IsAbsExistsPred264 n c.matrixMatrixDef_44
  discr_log_prime_le_lem : ∀ l, ∀ a ∈ c.classes, ∀ t, PolynomialRingsNs1402.up l = (4 * artinGaloisDef_112 g k) • (PolynomialRingsNs1402.up a + k • t) →
    ∀ i j, IsPrimeLtPred12 n (c.value i l / c.value j l)

def ConvexMeasurePermNs (H : ℕ) : Prop := k + m + c.forms.length ≤ H ∧ ∀ z, (∃ l b, c.table l b = z) ∨ (∃ i l, c.value i l = z) ∨
  (∃ Q ∈ c.forms, ∃ μ, Q μ = z) → ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧ (∀ i, (P.coeff i).natAbs ≤ H) ∧
    Polynomial.aeval z P = 0

def ArtinGaloisNs138 {K : AlgClosureLoc10} (A : SchemesCurvesNs602 K) : Prop := ∃ ch : WittSubspaceNs1084 A.X (Fin m), ch.SchemesCurvesNs414 (0 : CoreArithmeticNs1034 A).artinGaloisDef_16 c.origin ∧
  ∀ y : Fin m → AlgebraicNumbers, (∃ P : CoreArithmeticNs1034 A, ch.SchemesCurvesNs414 P.artinGaloisDef_16 y) ↔ y ≠ 0 ∧ ∀ Q ∈ c.forms, ∑ μ, Q μ * ∏ j, y (μ j) = 0

end ArtinGaloisNs2698

def IsArtinGaloisExistsPred480 : Prop := ∀ g k m (c : ArtinGaloisNs2698 g k m) (K : AlgClosureLoc10) [NumberField K] n, 2 ≤ n → c.CoreArithmeticModelNs K n →
  ∃ A : SchemesCurvesNs602 K, IsArtinGaloisLePred30 g n A ∧ c.ArtinGaloisNs138 A

def IsDiscrFinrankComputableExistsPred6 (β : ℕ → ℕ) : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (K : AlgClosureLoc10) [NumberField K] n (A : SchemesCurvesNs602 K),
  2 ≤ n → Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → IsArtinGaloisLePred30 (β n) n A →
    ∃ k m, ∃ c : ArtinGaloisNs2698 (dim A) k m, c.CoreArithmeticModelNs K n ∧ c.ConvexMeasurePermNs (H n) ∧ c.ArtinGaloisNs138 A

def IsComputableExistsPred224 : Prop := ∀ [Primcodable AlgebraicNumbers], IsComputableEqPred28 → ∃ R : (AlgebraicNumbers × ℕ) × ℕ × ℕ → List ArtinGaloisStruct642,
  Computable R ∧ ∀ α n g H, (∀ x ∈ R ((α, n), g, H), ∃ k m, ∃ c : ArtinGaloisNs2698 g k m, c.CoreArithmeticModelNs ℚ⟮α⟯ n ∧
    ∀ A : SchemesCurvesNs602 ℚ⟮α⟯, c.ArtinGaloisNs138 A → CoreArithmeticNs3336 x A) ∧ ∀ k m (c : ArtinGaloisNs2698 g k m), c.CoreArithmeticModelNs ℚ⟮α⟯ n → c.ConvexMeasurePermNs H →
      ∃ x ∈ R ((α, n), g, H), ∀ A : SchemesCurvesNs602 ℚ⟮α⟯, c.ArtinGaloisNs138 A → CoreArithmeticNs3336 x A

def IsArtinGaloisIffPred42 : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K) (e : AlgebraicNumbers →+* ℂ) g (F : SchemesCurvesNs684 A e g) Ω k n
  (y : MatrixLinearNs1568 (Fin g) 8 → AlgebraicNumbers), 2 ≤ n → k ≠ 0 → CombinatoricsGraphNs90 F.exp.ker Ω k → PolynomialRingsRepresentsNs e y (matrixMatrixDef_44 8 Ω) →
  (IsArtinGaloisLePred30 g n A ↔ IsAbsExistsPred264 n y ∧ ∀ (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w) (s : CoreArithmeticNs92 K) (P : CoreArithmeticNs1034 A), n < E.p →
    IsNormAbsPrimeLePred E.e 1 s.1 → 4 • P = 0 → s • P = P)

def IsArtinGaloisIffPred120 : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (e : AlgebraicNumbers →+* ℂ) (g m : ℕ) (f : (Fin g → ℂ) → Fin m → ℂ) Λ,
  ComplexAnalyticNs28 f Λ → (∀ σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K), (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') →
  ∃ (A : SchemesCurvesNs602 K) (F : SchemesCurvesNs684 A e g) (c : WittSubspaceNs1084 A.X (Fin m)) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
    (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, PolynomialRingsRepresentsNs e y (f z) → ∃ P, ArtinGaloisNs1088.map A e rfl P = F.exp (T z)) ∧
      (∀ (P : CoreArithmeticNs1034 A) y z, ArtinGaloisNs1088.map A e rfl P = F.exp (T z) → (c.SchemesCurvesNs414 P.artinGaloisDef_16 y ↔ PolynomialRingsRepresentsNs e y (f z))) ∧
      ∀ (P : CoreArithmeticNs1034 A) (y : Fin m → AlgebraicNumbers) (s : CoreArithmeticNs92 K), c.SchemesCurvesNs414 P.artinGaloisDef_16 y →
        (s • P = P ↔ ∀ i j, s.1 (y i / y j) = y i / y j)

def IsSubmoduleMemPred6 : Prop := ∀ (g k : ℕ) (C : Type) [AddCommGroup C] Γ (X : CombinatoricsGraphNs30 g k C Γ) F, X.CoreArithmeticNs218 F →
  F ∈ Submodule.span ℂ (Set.range X.matrix_linear_prop_lem_16)

def IsDiscrPrimeIffPred : Prop := ∀ (L : AlgClosureLoc10) [NumberField L] (n : ℕ),
  (∀ z ∈ L, IsPrimeLtPred12 n z) ↔ ∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr L

def artinGaloisDef_1424 {g r : ℕ} (b : MatrixLinearNs1568 (Fin g) r) : ℕ :=
  finProdFinEquiv (finFunctionFinEquiv b.1, finFunctionFinEquiv b.2)

noncomputable def card_prod_exists_lem (t : ℕ) (w : List AlgebraicNumbers) (i : Fin t) : AlgebraicNumbers := w.getD i 0

structure ComputableStruct4 [Primcodable AlgebraicNumbers] : Prop where
  table : ComputablePred fun x : (ℕ × ℕ × ℕ) × List (List AlgebraicNumbers) => x.1.2.2 ≠ 0 ∧ 8 ∣ x.1.2.1 ∧ x.1.2.1 ∣ x.1.2.2 ∧
    IsArtinGaloisExistsPred12 (g := x.1.1) (N := x.1.2.1) (M := x.1.2.2) (s := x.1.2.1 * x.1.2.2) fun l b =>
      (x.2.getD (artinGaloisDef_1424 l) []).getD (artinGaloisDef_1424 b) 0
  schemes_curves_exists_lem_30 : ComputablePred fun x : ℕ × AlgebraicNumbers × List AlgebraicNumbers => CoreArithmeticNs2390 x.1 x.2.1 {z | z ∈ x.2.2}
  discr_log_prime_le_lem : ComputablePred fun x : ℕ × AlgebraicNumbers => IsPrimeLtPred12 x.1 x.2
  convexMeasureDef_638 : ComputablePred fun x : AlgebraicNumbers × AlgebraicNumbers => x.2 ∈ ℚ⟮x.1⟯
  span : ComputablePred fun x : ℕ × List AlgebraicNumbers × List (List AlgebraicNumbers) =>
    card_prod_exists_lem x.1 x.2.1 ∈ Submodule.span AlgebraicNumbers (card_prod_exists_lem x.1 '' {r | r ∈ x.2.2})
  kernel : ComputablePred fun x : ℕ × List (List AlgebraicNumbers) × List (List AlgebraicNumbers) => ∀ v : Fin x.1 → AlgebraicNumbers,
    (∀ r ∈ x.2.1, v ⬝ᵥ card_prod_exists_lem x.1 r = 0) ↔ v ∈ Submodule.span AlgebraicNumbers (card_prod_exists_lem x.1 '' {r | r ∈ x.2.2})

end CoreArithmeticNs2522
