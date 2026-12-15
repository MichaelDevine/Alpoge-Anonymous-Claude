import Proofs.ArtinGalois.ArtinGaloisNs2890ArtinGaloisStruct14
import Proofs.ArtinGalois.KArtinGalois8
import Proofs.WittSubspace.AbelianHeightsNs16PolynomialRingsNs244
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.K
open MvPolynomial Module
open PolynomialRingsNs (ArtinGaloisStruct462)
open ArtinGaloisNs3042 (polyIdealPrimeDef Over valDef_34)

variable {N : ℕ}
instance sum_exists_of_lin_indep_lem {ι : Type} [Fintype ι] (x : ι → ArtinGaloisStruct462) : NumberField (IntermediateField.adjoin ℚ (Set.range x)) :=
  { to_finiteDimensional :=
      IntermediateField.finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral }
def complexAnalyticDef {ι : Type} [Fintype ι] (x : ι → ArtinGaloisStruct462) : ℝ :=
  Height.logHeight (fun i => (⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ :
    IntermediateField.adjoin ℚ (Set.range x))) / finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))
def log_height_finrank_eq_lem (u : ArtinGaloisStruct462) : ℝ := complexAnalyticDef ![u, 1]
def computable_eq_lem_34 (a : Fin N → ArtinGaloisStruct462) : ℝ := complexAnalyticDef (artinGaloisDef_8 a)
structure ArtinGaloisNs2264 (E : IntermediateField ℚ ArtinGaloisStruct462) (p₀ D : ℕ) (θ : ℝ) where
  X : Type
  v : X → AbsoluteValue ArtinGaloisStruct462 ℝ
  τ : X → ArtinGaloisStruct462 ≃+* ArtinGaloisStruct462
  M : (X → ℝ) →ₗ[ℝ] ℝ
  sum_le_lem_288 : ∀ x, IsNonarchimedean (v x)
  int : ∀ x (n : ℕ), 1 ≤ n → n ≤ p₀ → v x n = 1
  law : ∀ x a, τ x a ∈ E → v x a ≤ 1 → v x (τ x a - a) < 1
  abelian_heights_eq_lem_3072 : ∀ x a, (minpoly ℚ a).natDegree ≤ D → v x a < 1 → v x a ≤ Real.exp (-1)
  deriv_norm_eventually_lem : ∀ x, ∃ ϖ, v x ϖ = Real.exp (-1)
  one : M 1 = 1
  pos : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → (∃ C, ∀ x, f x ≤ C) → 0 ≤ M f
  tac_step_26 : ∀ (r : ℕ) (A : Matrix (Fin r) (Fin r) ArtinGaloisStruct462) (f : X → ℝ), A.det ≠ 0 → (∃ C, ∀ x, |f x| ≤ C) →
    (∀ x, f x ≤ MatrixLinearNs184.defect (v x) A) → θ * M f ≤ ∑ i, complexAnalyticDef (A i) + r * Real.log r
def matrix_det_ne_zero_of_lin_indep_lem_4 (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (u u' : ArtinGaloisStruct462) : ℝ :=
  Real.log (max 1 (Real.exp 1 * (v (u - u') / (max (v u) 1 * max (v u') 1))))
variable {E : IntermediateField ℚ ArtinGaloisStruct462} {p₀ D : ℕ} {θ : ℝ}
def ArtinGaloisNs2264.convex_measure_eq_zero_lem_24 (μ : ArtinGaloisNs2264 E p₀ D θ) (a b : μ.X → ArtinGaloisStruct462) : ℝ := μ.M fun x => matrix_det_ne_zero_of_lin_indep_lem_4 (μ.v x) (a x) (b x)
def ArtinGaloisNs2264.artinGaloisDef_44 (μ : ArtinGaloisNs2264 E p₀ D θ) (c : μ.X → ArtinGaloisStruct462) (ψ : (Fin N → ArtinGaloisStruct462) → ArtinGaloisStruct462) (a b : Fin N → ArtinGaloisStruct462) : ℝ :=
  μ.convex_measure_eq_zero_lem_24 (fun x => (μ.τ x).symm (c x * ψ (μ.τ x ∘ a))) fun x => c x * ψ b
def ConvexMeasureDynNs (E : IntermediateField ℚ ArtinGaloisStruct462) (T : ℕ) (ψ : (Fin N → ArtinGaloisStruct462) → ArtinGaloisStruct462) (B : PolynomialRingsNs244 N) : Prop := ∃ A : PolynomialRingsNs244 N, ArtinGaloisNs2824 E A ∧ ArtinGaloisNs2824 E B ∧
  A.totalDegree ≤ T ∧ B.totalDegree ≤ T ∧ ∀ y, eval y B ≠ 0 → ψ y = eval y A / eval y B
def ArtinGaloisNs1940 {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (ξ η : Fin N → Ω) (k : ℕ) (P : (Fin N → ArtinGaloisStruct462) → (Fin N → ArtinGaloisStruct462) → Prop) : Prop :=
  ∀ q : BinaryPolynomial N, q.totalDegree ≤ k → aeval (Sum.elim ξ η) q ≠ 0 → ∃ a b, P a b ∧
    polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim ξ η) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim a b) ∧ eval (Sum.elim a b) q ≠ 0
def CoreArithmeticNs3798 (Φ : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (H : ℝ) (a : Fin N → ArtinGaloisStruct462) : Prop := den Φ a ≠ 0 ∧ computable_eq_lem_34 a ≤ H ∧ computable_eq_lem_34 (arithmeticAction Φ a) ≤ H
def WittSubspaceNs282 (Φ : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (U : ℝ) (a : Fin N → ArtinGaloisStruct462) : Prop := den Φ a ≠ 0 ∧ computable_eq_lem_34 a ≤ computable_eq_lem_34 (arithmeticAction Φ a) + U
def absMeasurableDef (f : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (A : PolynomialRingsNs244 N) (m : ℕ) (y : Fin N → ArtinGaloisStruct462) : ArtinGaloisStruct462 := eval y A / den f y ^ m
def CoreArithmeticNs82 (f : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (n₀ : ℕ) {n : ℕ} (A : Fin n → PolynomialRingsNs244 N) (m : ℕ) : Prop := ∀ v : AbsoluteValue ArtinGaloisStruct462 ℝ,
  IsNonarchimedean v → (∀ j : ℕ, 1 ≤ j → j ≤ n₀ → v j = 1) → ∀ y y', den f y ≠ 0 → den f y' ≠ 0 → arithmeticAction f y = arithmeticAction f y' →
    (∀ i, ∃ u, v (absMeasurableDef f (A i) m y - u) < v u ∧ v (absMeasurableDef f (A i) m y' - u) < v u) → y = y'
def Lift {K : Type} [Field K] {e : ℕ} (σ : K →+* ArtinGaloisStruct462) (f : ArtinGaloisNs82 K N e) (g : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) : Prop :=
  g.d = e ∧ ∀ i, g.F i = map σ (f.F i)

structure PolynomialRingsNs1332 (L : Type) [Field L] [NumberField L] (p₀ : ℕ) where
  S : Finset (NumberField.FinitePlace L)
  p : NumberField.FinitePlace L → ℕ
  τ : NumberField.FinitePlace L → L ≃+* L
  prime : ∀ w ∈ S, (p w).Prime ∧ p₀ < p w ∧ w (p w : L) < 1
  law : ∀ w ∈ S, ∀ a, w (τ w a) = w a ∧ (w a ≤ 1 → w (τ w a - a) < 1)
def MatrixLinearReductionNs {K : Type} [Field K] (σ σ' : K →+* ArtinGaloisStruct462) (p₀ : ℕ) (θ : ℝ) : Prop := ∀ Y : Finset ArtinGaloisStruct462,
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* ArtinGaloisStruct462) (s s' : K →+* L), j.comp s = σ ∧ j.comp s' = σ' ∧
    (∀ y ∈ Y, y ∈ j.range) ∧ ∃ Λ : PolynomialRingsNs1332 L p₀, (∀ w ∈ Λ.S, ∀ a, Λ.τ w (s a) = s' a) ∧
      θ * finrank ℚ L ≤ ∑ w ∈ Λ.S, -Real.log (w (Λ.p w : L))

def PolynomialRingsStruct318 : Prop := (∀ (L ι : Type) [Field L] [NumberField L] [Fintype ι] (j : L →+* ArtinGaloisStruct462) (x : ι → L),
    complexAnalyticDef (j ∘ x) = Height.logHeight x / finrank ℚ L) ∧
  (∀ N (a : Fin N → ArtinGaloisStruct462), 0 ≤ computable_eq_lem_34 a ∧ (∀ l, log_height_finrank_eq_lem (a l) ≤ computable_eq_lem_34 a) ∧ ∀ H : ℝ, (∀ l, log_height_finrank_eq_lem (a l) ≤ H) → computable_eq_lem_34 a ≤ N * H) ∧
  ∀ (ι : Type) (s : Finset ι) (u : ArtinGaloisStruct462) (t : ι → ArtinGaloisStruct462) (H : ℝ), log_height_finrank_eq_lem u ≤ H → (∀ i ∈ s, log_height_finrank_eq_lem (t i) ≤ H) →
    log_height_finrank_eq_lem (∑ i ∈ s, (u - t i)) ≤ s.card * (2 * H + 2)
def IsMvpolyPolyEqPred84 : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ σ' : K →+* ArtinGaloisStruct462) (p₀ D : ℕ) (θ : ℝ)
  (E : IntermediateField ℚ ArtinGaloisStruct462) [FiniteDimensional ℚ E], 0 < θ → 1 ≤ D → MatrixLinearReductionNs σ σ' p₀ θ → ∃ μ : ArtinGaloisNs2264 E p₀ D (θ / D), ∀ x a, μ.τ x (σ a) = σ' a
def IsMvpolyPolyAbsExistsPred12 : Prop := ∀ (K : Type) [Field K] (p₀ : ℕ) (θ : ℝ) (σ σ' : K →+* ArtinGaloisStruct462), MatrixLinearReductionNs σ σ' p₀ θ → MatrixLinearReductionNs σ' σ p₀ θ
def IsMatrixLinearEqPred1560 : Prop := ∀ (K : Type) [Field K] [NumberField K] (p₀ : ℕ) (θ : ℝ) (K₁ : IntermediateField ℚ K), 0 ≤ θ →
  (∀ σ σ' : K →+* ArtinGaloisStruct462, MatrixLinearReductionNs σ σ' p₀ θ → ∀ a ∈ K₁, σ a = σ' a) →
    discrLogAbsDef_2 K₁ ≤ (finrank ℚ K : ℝ) ^ 2 * ((finrank ℚ K : ℝ) ^ 2 * θ + 2 * p₀)
def IsFinrankEqZeroPred4 : Prop := ∀ E p₀ D θ (μ : ArtinGaloisNs2264 E p₀ D θ), (∀ a b, μ.convex_measure_eq_zero_lem_24 a b = μ.convex_measure_eq_zero_lem_24 b a) ∧
  (∀ a b c, μ.convex_measure_eq_zero_lem_24 a c ≤ μ.convex_measure_eq_zero_lem_24 a b + μ.convex_measure_eq_zero_lem_24 b c) ∧ ∀ [FiniteDimensional ℚ E],
    finrank ℚ E ^ 2 ≤ D → ∀ u : μ.X → ArtinGaloisStruct462, (∀ x, u x ∈ E) → μ.convex_measure_eq_zero_lem_24 (fun x => (μ.τ x).symm (u x)) u = 0
def ArtinGaloisStruct360 : Prop := ∀ E p₀ D θ (μ : ArtinGaloisNs2264 E p₀ D θ) [FiniteDimensional ℚ E] (M : ℕ), 0 < θ → 1 ≤ M →
  finrank ℚ E ≤ D → ∃ c : Fin (2 * M + 1) → μ.X → ArtinGaloisStruct462, (∀ i x, c i x ∈ E) ∧ ∀ (J : Type) (s : Finset J) (u t : J → ArtinGaloisStruct462)
    (H ε : ℝ), (∀ j ∈ s, u j ∈ E ∧ u j ≠ 0 ∧ log_height_finrank_eq_lem (u j) ≤ H ∧ ∀ i, μ.convex_measure_eq_zero_lem_24 (fun x => c i x * u j) (fun x => c i x * t j) ≤ ε) →
    s.card * ((2 * M + 1) * ε + (2 * H + 4) / (θ * M)) < 1 → ∃ x, ∀ j ∈ s, μ.v x (t j - u j) < μ.v x (u j)
def IsMatrixDetLogNeZeroPred : Prop := ∀ N, ∃ c : ℕ, ∀ E p₀ D θ (μ : ArtinGaloisNs2264 E p₀ D θ) [FiniteDimensional ℚ E]
  (Φ Φ' : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (ξ η : Fin N → Ω) (R : ℕ) (H β₀ : ℝ) (cc : μ.X → ArtinGaloisStruct462) ψ B,
  2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → finrank ℚ E ≤ R → 1 ≤ H → H ≤ θ * R → CoreArithmeticNs146 ξ → ConvexMeasureDynNs E R ψ B → aeval η B ≠ 0 →
  ArtinGaloisNs1940 ξ η (Φ.d ^ c) (fun a b => CoreArithmeticNs3798 Φ H a ∧ CoreArithmeticNs3798 Φ' H b ∧ μ.artinGaloisDef_44 cc ψ a b ≤ β₀) → ∃ q : BinaryPolynomial N, q.totalDegree ≤ Φ.d ^ c ∧
    aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b, polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim ξ η) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 →
      CoreArithmeticNs3798 Φ H a → CoreArithmeticNs3798 Φ' H b → μ.artinGaloisDef_44 cc ψ a b ≤ β₀ + 1 / R
def IsCardExistsPred134 : Prop := ∀ N, ∃ c : ℕ, ∀ (S : Set (BinaryPolynomial N)) (Φ Φ' : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω]
  (ξ η : Fin N → Ω) (R : ℕ) (U h₀ : ℝ), 2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → 1 ≤ U → 0 ≤ h₀ → PolynomialRingsLemmasNs S R → Top S (Sum.elim ξ η) →
  CoreArithmeticNs146 ξ → (∀ l, WittSubspaceNs1056 ArtinGaloisStruct462 ξ (η l)) →
  ArtinGaloisNs1940 ξ η (Φ.d ^ c) (fun a b => WittSubspaceNs282 Φ U a ∧ WittSubspaceNs282 Φ' U b ∧ computable_eq_lem_34 (arithmeticAction Φ a) ≤ U ∧ ∀ l, log_height_finrank_eq_lem (arithmeticAction Φ' b l) ≤ h₀) →
  ∃ q : BinaryPolynomial N, q.totalDegree ≤ Φ.d ^ c ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b,
    polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim ξ η) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → WittSubspaceNs282 Φ U a → WittSubspaceNs282 Φ' U b →
      ∀ l, log_height_finrank_eq_lem (arithmeticAction Φ' b l) ≤ (1 + 1 / R) * h₀ + R ^ c * (U + computable_eq_lem_34 (arithmeticAction Φ a))
def IsArtinGaloisExistsPred38 : Prop := ∀ N, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : ArtinGaloisNs82 K N e) (X Y : Set (ArtinGaloisStruct14 K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.PolynomialRingsNs4 X Y → AbelianHeightsNs112 U X → AbelianHeightsNs112 U Y → GeneralPosition (e ^ c) X → ∀ σ g, Lift σ f g → ∀ a, den g a ≠ 0 →
    e * computable_eq_lem_34 a ≤ computable_eq_lem_34 (arithmeticAction g a) + e ^ c * U
def IsPolyCoeffNatDegNeZeroPred8 : Prop := ∀ N, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : ArtinGaloisNs82 K N e) (X Y : Set (ArtinGaloisStruct14 K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.PolynomialRingsNs4 X Y → AbelianHeightsNs112 U X → AbelianHeightsNs112 U Y → GeneralPosition (e ^ c) X → ∃ (n m : ℕ) (A : Fin n → MvPolynomial (Fin N) K),
    n ≤ e ^ c ∧ m ≤ e ^ c ∧ (∀ i, A i ≠ 0 ∧ (A i).totalDegree ≤ e ^ c) ∧ ∀ σ g, Lift σ f g →
      CoreArithmeticNs82 g (e ^ c) (fun i => map σ (A i)) m ∧ ∀ (a : Fin N → K) (t : K), t • artinGaloisDef_8 a ∈ X → ∀ i,
        log_height_finrank_eq_lem (absMeasurableDef g (map σ (A i)) m (σ ∘ a)) ≤ e ^ c * U

def abelian_heights_le_lem_94 {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (f : ℕ → PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (j : ℕ) (a : Fin N → Ω) (n : ℕ) : Fin N → Ω :=
  Nat.rec a (fun n b => arithmeticAction (f (j + n)) b) n
def ConvexMeasureSitesNs2 {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (f : ℕ → PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (j n : ℕ) (a : Fin N → Ω) : Prop :=
  ∀ i < n, den (f (j + i)) (abelian_heights_le_lem_94 f j a i) ≠ 0
structure ConvexMeasureNs1968 (N L W c₀ p₀ : ℕ) where
  (D : ℕ) (θ U : ℝ)
  E : IntermediateField ℚ ArtinGaloisStruct462
  μ : ArtinGaloisNs2264 E p₀ D θ
  fin : FiniteDimensional ℚ E
  (f f' : ℕ → PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N)
  Dg : (Fin N → ArtinGaloisStruct462) → (Fin N → ArtinGaloisStruct462) → Prop
  (n m : ℕ → ℕ)
  A : ∀ j, Fin (n j) → PolynomialRingsNs244 N
  finrank_le_fld_8 : finrank ℚ E ≤ W ∧ finrank ℚ E ^ 2 ≤ D
  hU : 1 ≤ U ∧ U ≤ θ * W ^ c₀
  deg : ∀ j < L, W ≤ (f j).d ∧ (f j).d ≤ W ^ 2 ∧ (f' j).d = (f j).d ∧ ∀ i, ArtinGaloisNs2824 E ((f' j).F i)
  cr : ∀ j < L, ∀ a, (den (f j) a ≠ 0 → W * computable_eq_lem_34 a ≤ computable_eq_lem_34 (arithmeticAction (f j) a) + U) ∧
    (den (f' j) a ≠ 0 → W * computable_eq_lem_34 a ≤ computable_eq_lem_34 (arithmeticAction (f' j) a) + U)
  core_arithmetic_dvd_lem_44 : ∀ j < L, n j ≤ W ^ c₀ ∧ m j ≤ W ^ c₀ ∧ CoreArithmeticNs82 (f' j) (W ^ c₀) (A j) (m j) ∧
    ∀ i, ArtinGaloisNs2824 E (A j i) ∧ (A j i).totalDegree ≤ W ^ c₀
  dg : ∀ a b, Dg a b → ConvexMeasureSitesNs2 f 0 L a ∧ ConvexMeasureSitesNs2 f' 0 L b ∧ ∀ j ≤ L, computable_eq_lem_34 (abelian_heights_le_lem_94 f 0 a j) ≤ U ∧ computable_eq_lem_34 (abelian_heights_le_lem_94 f' 0 b j) ≤ U ∧
    (∀ l, abelian_heights_le_lem_94 f 0 a j l ∈ E ∧ abelian_heights_le_lem_94 f' 0 b j l ∈ E) ∧ (∀ x, μ.τ x ∘ abelian_heights_le_lem_94 f 0 a j = abelian_heights_le_lem_94 f' 0 b j) ∧
    (j < L → ∀ i, eval (abelian_heights_le_lem_94 f' 0 b j) (A j i) ≠ 0 ∧ log_height_finrank_eq_lem (absMeasurableDef (f' j) (A j i) (m j) (abelian_heights_le_lem_94 f' 0 b j)) ≤ U)
def IsPolynomialRingsLePred174 : Prop := ∀ N c₀, ∃ L k : ℕ, ∀ W, k ≤ W → ∀ w : ConvexMeasureNs1968 N L W c₀ (W ^ k), ∃ (q q' : PolynomialRingsNs244 N) (G : Fin N → PolynomialRingsNs244 N), q ≠ 0 ∧
  q' ≠ 0 ∧ q.totalDegree ≤ W ^ k ∧ q'.totalDegree ≤ W ^ k ∧ (∀ l, (G l).totalDegree ≤ W ^ k) ∧
    ∀ a b, w.Dg a b → eval a q ≠ 0 → eval b q' ≠ 0 → ∀ l, eval a q * b l = eval a (G l)
def IsPolynomialRingsEqPred248 : Prop := CoreArithmeticNs3954 → CoreArithmeticNs1416 → TensorLiouvilleNs22 → IsTotDegExistsPred8 → MatrixLinearNs1186 → IsArtinGaloisExistsPred578 → ArtinGaloisStruct484 → IsTotDegExistsPred4 → ArtinGaloisStruct224 → PolynomialRingsStruct318 → IsFinrankEqZeroPred4 → ArtinGaloisStruct360 → IsMatrixDetLogNeZeroPred → IsCardExistsPred134 → IsPolynomialRingsLePred174
def matrix_linear_prop_lem_2058 : Prop := PolynomialRingsStruct318 → IsMvpolyPolyEqPred84 → IsMvpolyPolyAbsExistsPred12 → IsMatrixLinearEqPred1560 → IsArtinGaloisExistsPred38 → IsPolyCoeffNatDegNeZeroPred8 → IsPolynomialRingsLePred174 → ∀ N, IsMatrixLinearEqPred740 N

end ArtinGaloisNs2890.K
