module
public import Proofs.CoreArithmetic.CompleteVarietiesLinearRecurrence166
public import Proofs.SchemesCurves.CompleteVarietiesSchemesCurves680
public import Proofs.PolynomialRings.MatrixLinearNs2526DefsPolynomialRingsMem

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties
open AbcStatement NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

def WittSubspaceNs188 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (w : Place F) (x y : F), w.norm (x * y) = w.norm x * w.norm y ∧ w.norm x⁻¹ = (w.norm x)⁻¹ ∧ 0 ≤ w.norm x ∧
    (w.norm x = 0 ↔ x = 0) ∧ w.norm (x + y) ≤ w.bound 2 * max (w.norm x) (w.norm y)) ∧
  (∀ (w : Place F) (N N' : ℕ+), 1 ≤ w.bound N ∧ w.bound (N * N') = w.bound N * w.bound N' ∧ 0 ≤ w.logNorm ∧
    (w.bound N ≠ 1 → w.logNorm ≤ Real.log (w.bound N))) ∧
  (∀ x : F, x ≠ 0 → {w : Place F | w.norm x ≠ 1}.Finite ∧ ∑ᶠ w : Place F, Real.log (w.norm x) = 0) ∧
  (∀ N : ℕ+, ∑ᶠ w : Place F, Real.log (w.bound N) = 2 * finrank ℚ F * Real.log (N : ℕ)) ∧
  ∀ (ι : Type) [Fintype ι] (x : ι → F), x ≠ 0 → logHeight x = ∑ᶠ w : Place F, Real.log (⨆ i, w.norm (x i))

open Classical in
def IsAbelianHeightsExistsPred190 {F ι : Type} [Field F] [NumberField F] (w : Place F) (u : ι → F) : ℝ :=
  if ∃ i, w.norm (u i) ≠ 1 then w.logNorm else 0

def AbelianHeightsConstantsNs {K ι : Type} [Field K] [CharZero K] {n : ℕ} (g : ℕ) (τ : Fin n → K) (deriv_sum_eq_of_coeff_lem : Fin n → Derivation ℚ K K)
    (t : ι → K) (b : K) : Prop := ∀ O : ValuationSubring K, SchemesCurvesSchemeNs O t →
  ∃ u : Fin n → K, (∀ i, AlgOfSize g τ (u i)) ∧ 1 ≤ O.valuation (b * (Matrix.of fun i j => deriv_sum_eq_of_coeff_lem j (u i) / u i).det)

def IsFinrankLogSuppExistsPred (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)),
  IsWittSubspaceLePred70 g P T → CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T → ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F),
    IsWittSubspaceMemPred14 (e g (finrank ℚ F)) (P.x ∘ T) z → Exceptional (e g (finrank ℚ F)) (z.val ∘ P.x ∘ T) ∨
    ∀ ℓ : Place F → ℝ, ℓ.support.Finite → (∀ w : Place F, ∃ u : Fin P.n → P.K, (∀ i, AlgOfSize g (P.x ∘ T) (u i)) ∧
      P.matrixDetDef_90 u ≠ 0 ∧ ℓ w ≤ Real.log (w.norm (z.val (P.matrixDetDef_90 u))) - IsAbelianHeightsExistsPred190 w (z.val ∘ u) +
        Real.log (w.bound (factorial_2 g))) →
      ∑ᶠ w, ℓ w ≤ 1 / (g + 1) * logHeight (z.val ∘ P.x) + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def IsAbelianHeightsEqPred954 : Prop := IsFinrankLogSuppExistsPred (wittSubspaceDef_390 G) fun g d L => L + G (g + d)
def IsAbelianHeightsEqPred1016 : Prop := IsFinrankLogSuppExistsPred (fun g _ => G g) fun g d L => G (g + d) * (1 + L)

def ValStruct60 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (α β : Type) [Fintype α] [Fintype β] (a : α → E.K) (b : β → E.K),
  E.ConvexMeasureNs1988 g a → E.ConvexMeasureNs1988 g b → (∀ O : ValuationSubring E.K, SchemesCurvesSchemeNs O a → ∃ j, 1 ≤ O.valuation (b j)) →
  ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 E.K F) (w : Place F), IsWittSubspaceMemPred14 (G g) E.y z →
    (∀ i, w.norm (z.val (a i)) ≤ w.bound (factorial_2 g)) → ∃ j, 1 ≤ w.bound (factorial_2 (G g)) * w.norm (z.val (b j))

def ArtinGaloisStruct518 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s : ℕ) (t : Fin s → P.K) (b : P.K),
  IsWittSubspaceLePred70 g P T → CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T → s ≤ g → (∀ j, AlgOfSize g (P.x ∘ T) (t j)) → AlgOfSize g (P.x ∘ T) b →
  AbelianHeightsConstantsNs g (P.x ∘ T) P.deriv_sum_eq_of_coeff_lem t b → ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F) (w : Place F),
    IsWittSubspaceMemPred14 (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ w.bound (factorial_2 g)) →
      ∃ u : Fin P.n → P.K, (∀ i, AlgOfSize g (P.x ∘ T) (u i)) ∧ P.matrixDetDef_90 u ≠ 0 ∧ -Real.log (w.norm (z.val b)) ≤
        Real.log (w.norm (z.val (P.matrixDetDef_90 u))) + Real.log (w.bound (factorial_2 (G g)))

def IsValExistsPred54 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s : ℕ) (t : Fin s → P.K) (b : P.K),
  IsWittSubspaceLePred70 g P T → CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T → s ≤ g → (∀ j, AlgOfSize g (P.x ∘ T) (t j)) → AlgOfSize g (P.x ∘ T) b →
  (∀ O : ValuationSubring P.K, SchemesCurvesSchemeNs O t → ∃ I : Fin P.n → Fin s, 1 ≤ O.valuation (b * matrix_linear_eq_lem_128 P.deriv_sum_eq_of_coeff_lem (t ∘ I))) →
  ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F) (w : Place F),
    IsWittSubspaceMemPred14 (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ w.bound (factorial_2 g)) →
      ∃ u : Fin P.n → P.K, (∀ i, AlgOfSize (G g) (P.x ∘ T) (u i)) ∧ P.matrixDetDef_90 u ≠ 0 ∧ -Real.log (w.norm (z.val b)) ≤
        Real.log (w.norm (z.val (P.matrixDetDef_90 u))) - IsAbelianHeightsExistsPred190 w (z.val ∘ u) + Real.log (w.bound (factorial_2 (G g)))

def ArtinGaloisStruct56 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (q s m : ℕ) (t : Fin q → Fin s → P.K)
  (a : Fin q → P.K) (σ : Fin (P.n + 1) → P.K), IsWittSubspaceLePred70 g P T → s ≤ g → 0 < m → m ≤ g →
  (∀ i j, AlgOfSize g (P.x ∘ T) (t i j)) → (∀ i, a i ≠ 0 ∧ AlgOfSize g (P.x ∘ T) (a i)) →
  (∀ l, AlgOfSize g (P.x ∘ T) (σ l)) → σ 0 ≠ 0 → (AlgebraicIndependent ℚ fun l : Fin P.n => σ l.succ / σ 0) →
  (∀ i (O : ValuationSubring P.K), SchemesCurvesSchemeNs O (t i) → ∀ l, σ l * a i ^ m ∈ O) →
  ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F), IsWittSubspaceMemPred14 (G g) (P.x ∘ T) z →
    Exceptional (G g) (z.val ∘ P.x ∘ T) ∨ ∀ c : Place F → Fin q,
      (∀ (w : Place F) j, w.norm (z.val (t (c w) j)) ≤ w.bound (factorial_2 g)) → logHeight (z.val ∘ P.x) ≤
        G g * ((∑ᶠ w : Place F, -Real.log (w.norm (z.val (a (c w))))) + finrank ℚ F * G g)

def ArtinGaloisNs2880 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (q s : ℕ) (𝒜 : V.MatrixLinearNs52 q s)
  (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F), P.pt ∈ (𝒜.U 0).1 → ∃ z : CoreArithmeticNs62 V.K F,
    z.val = P.value_2 ∧ ∀ g, 𝒜.PolynomialRingsNs10 g → Exceptional (G g) (P.value_2 ∘ 𝒜.τ) ∨ IsWittSubspaceMemPred14 g 𝒜.τ z

def IsAbelianHeightsExistsPred206 : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (q s : ℕ) (𝒜 : V.MatrixLinearNs52 q s)
  (deriv_sum_eq_of_coeff_lem : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (K D : V.SchemesCurvesNs8) (φ κ h : V.K) (i : Fin (q + 1)), 𝒜.PolynomialRingsNs10 g →
  (∀ a b, deriv_sum_eq_of_coeff_lem b (𝒜.τ a) = if a = b then 1 else 0) → (∃ x, x ∈ (𝒜.U i).1) → K.IsSchemesCurvesIffPred46 (φ • finrankSubmoduleMatrixDef 𝒜.τ) →
  K.IsSchemesCurvesMemPred18 (𝒜.U i) κ → D.IsClosedExistsPred2 → 𝒜.MvpolyPolyStruct58 g D i h → AbelianHeightsConstantsNs (G g) 𝒜.τ deriv_sum_eq_of_coeff_lem (𝒜.t i) (κ / φ * h)

def AbelianHeightsStruct226 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (τ : Fin V.dim → V.K),
  AlgebraicIndependent ℚ τ → (∀ f, ∃ g, AlgOfSize g τ f) ∧
    ∃ deriv_sum_eq_of_coeff_lem : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K), ∀ a b, deriv_sum_eq_of_coeff_lem b (τ a) = if a = b then 1 else 0

def WittSubspaceNs268 : Prop := WittSubspaceNs188 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsValExistsPred32 G → ValStruct60 G'
def CoreArithmeticNs1378 : Prop := WittSubspaceNs188 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → NcardAbsStruct10 G →
  (TensorLiouvilleTellNs.IsFinrankExistsPred64 G → IsAbelianHeightsEqPred954 G') ∧ (CoreArithmeticNs3310.AbelianHeightsPointNs4 G → IsAbelianHeightsEqPred1016 G')
def WittSubspaceNormsNs : Prop := WittSubspaceNs188 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → NcardAbsStruct10 G → ValStruct60 G → ArtinGaloisStruct518 G'
def WittSubspaceNs1118 : Prop := WittSubspaceNs188 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → ValStruct60 G → IsValExistsPred54 G'
def PolynomialRingsNs1220 : Prop := WittSubspaceNs188 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → ValStruct60 G → Lang.IsMvpolyPolyLogHeightExistsPred46 G →
  ArtinGaloisStruct56 G'
def PolynomialRingsNs1858 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → ArtinGaloisNs2880 G'
def SchemesCurvesNs950 : Prop := SchemesCurvesStruct272 → SchemesCurvesNs884 → InjStruct16 →
  ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsAbelianHeightsExistsPred206 G'
def PolynomialRingsNs812 : Prop := SchemesCurvesNs884 → SchemesCurvesStruct86 → MatrixLinearNs2526.PolynomialRingsStruct130 → AbelianHeightsStruct226
def PolynomialRingsNs980 : Prop := WittSubspaceNs188 → SchemesCurvesNs524 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → ValStruct60 G →
  ArtinGaloisNs2880 G → IsCoreArithmeticLePred46 G'
def CoreArithmeticNs3132 : Prop := WittSubspaceNs188 → AbelianHeightsStruct226 → SchemesCurvesNs884 → InjStruct16 → SchemesCurvesStruct44 →
  ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → ArtinGaloisNs2880 G → IsCoreArithmeticLePred46 G → IsAbelianHeightsExistsPred206 G → ArtinGaloisStruct518 G →
    IsValExistsPred54 G → ArtinGaloisStruct56 G →
      (IsAbelianHeightsEqPred954 G → IsCoreArithmeticEqPred1300 G') ∧ (IsAbelianHeightsEqPred1016 G → IsCoreArithmeticEqPred2884 G')

end Arithmetic2.CompleteVarieties
