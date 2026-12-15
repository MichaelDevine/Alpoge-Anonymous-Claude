import Proofs.PolynomialRings.PolynomialRingsNs966ConvexMeasureNs2086

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966

structure CoreArithmeticNs2252 (n : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  τ : Fin n → K
  D : Basis (Fin n) K (Derivation ℚ K K)
  basis : IsTranscendenceBasis ℚ τ
  dual : IsPolynomialRingsEqPred858 D τ
  fg : (⊤ : IntermediateField ℚ K).FG

attribute [instance] CoreArithmeticNs2252.field CoreArithmeticNs2252.charZero

namespace CoreArithmeticNs2252
variable {n r : ℕ} (X : CoreArithmeticNs2252 n)

def ConvexMeasureNs1988 (s : ℕ) (e : Fin r → X.K) : Prop := r ≤ s ∧ ∀ i, AlgOfSize s X.τ (e i)
def Le (O : ValuationSubring X.K) (m : ℕ) (f : X.K) (u : Fin n → X.K) : Prop :=
  O.valuation f ≤ O.valuation (matrixLinearDef_1496 X.D u) ^ m
def CoreArithmeticNs2582 (t : Fin r → X.K) (m : ℕ) (f : X.K) : Prop := ∀ O, IsDivisorial n O → SchemesCurvesSchemeNs O t → ∃ u, X.Le O m f u
def IsValExistsPred52 (t : Fin r → X.K) (m : ℕ) (f : X.K) : Prop :=
  ∀ O, IsDivisorial n O → SchemesCurvesSchemeNs O t → ∃ u, (∀ i, O.valuation (u i) = 1) ∧ X.Le O m f u
def CoreArithmeticNs524 (O : ValuationSubring X.K) (e : ℕ) (f : X.K) : Prop :=
  ∀ B, 1 ≤ B → (∀ l, O.valuation (X.τ l) ≤ B) → O.valuation f ≤ B ^ e
def IsValExistsPred84 (O : ValuationSubring X.K) (L m : ℕ) (f : X.K) : Prop := ∃ u, (∀ i, O.valuation (u i) = 1) ∧
  (X.Le O m f u ∨ ∃ π, O.valuation π < 1 ∧ π ^ L * matrixLinearDef_1496 X.D u ≠ 0 ∧ X.CoreArithmeticNs524 O (2 * n) (π ^ L * matrixLinearDef_1496 X.D u)⁻¹)
def ArtinGaloisNs3030 (s : ℕ) (b : X.K) (S : Set X.K) : Prop :=
  ∃ O l, ArtinGaloisNs30 s X.τ O ∧ AlgOfSize s X.τ l ∧ b * l ∉ O ∧ ∀ f ∈ S, f * l ∈ O
end CoreArithmeticNs2252

structure ComplexAnalyticNs64 {n : ℕ} (B : CoreArithmeticNs2252 n) : Type 1 where
  Y : CoreArithmeticNs2252 n
  ι : B.K →+* Y.K
  map : ι ∘ B.τ = Y.τ
  r : ℕ
  t : Fin r → Y.K
  a : Y.K

structure PolynomialRingsNs108 (n : ℕ) : Type 1 where
  B : CoreArithmeticNs2252 n
  N : ℕ
  y : Fin N → B.K
  m : ℕ
  log : Set (ComplexAnalyticNs64 B)
  reg : Set (ComplexAnalyticNs64 B)
  one : ∃ i, y i = 1
  basis : ∀ l, ∃ i, y i = B.τ l
  sub : reg ⊆ log
  nonempty : reg.Nonempty
  ne : ∀ C ∈ log, C.a ≠ 0
  cover : ∀ O : ValuationSubring B.K, (∀ q : ℚ, (q : B.K) ∈ O) → ∃ C ∈ log, ∃ O', SchemesCurvesSchemeNs O' C.t ∧ O'.comap C.ι = O

namespace PolynomialRingsNs108
variable {n : ℕ} (P : PolynomialRingsNs108 n)

def PolynomialRingsNs10 (s : ℕ) : Prop := CoreArithmeticNs2844 s P.B.τ ∧ P.B.ConvexMeasureNs1988 s P.y ∧ P.m ≤ s ∧
  ∀ C ∈ P.log, CoreArithmeticNs2844 s C.Y.τ ∧ C.Y.ConvexMeasureNs1988 s C.t ∧ AlgOfSize s C.Y.τ C.a
def CoreArithmeticNs3540 (L : ℕ) (f : P.B.K) : Prop := (∀ C ∈ P.log, C.Y.CoreArithmeticNs2582 C.t (P.m * L) (C.a ^ L * C.ι f)) ∧
  ∀ C ∈ P.reg, C.Y.IsValExistsPred52 C.t (P.m * L) (C.a ^ L * C.ι f)
def WittSubspaceNs266 (L : ℕ) (f : P.B.K) : Prop := ∀ i, (∀ C ∈ P.log, C.Y.CoreArithmeticNs2582 C.t P.m (C.a * C.ι (P.y i * f))) ∧
  ∀ C ∈ P.reg, ∀ O, SchemesCurvesSchemeNs O C.t → C.Y.IsValExistsPred84 O L P.m (C.a * C.ι (P.y i * f))
end PolynomialRingsNs108

def IsPolynomialRingsIffPred32 : Prop := ∀ (n : ℕ) (Y : CoreArithmeticNs2252 n), (∀ (X : CoreArithmeticNs2252 n) (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ →
    (∀ j a, ι (X.D j a) = Y.D j (ι a)) ∧ (∀ u, ι (matrixLinearDef_1496 X.D u) = matrixLinearDef_1496 Y.D (ι ∘ u)) ∧
    (∀ s a, AlgOfSize s Y.τ (ι a) ↔ AlgOfSize s X.τ a) ∧ ∀ O, ∃ O' : ValuationSubring Y.K, O'.comap ι = O) ∧
  ∀ K : IntermediateField ℚ Y.K, (∀ l, Y.τ l ∈ K) → ∃ (X : CoreArithmeticNs2252 n) (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ ∧ Set.range ι = K

def IsMvpolyPolyPrimeExistsPred56 : Prop := ∀ (n : ℕ) (X : CoreArithmeticNs2252 n) (O : ValuationSubring X.K),
  (∀ q : MvPolynomial (Fin n) ℚ, Prime q → SchemesCurvesSchemeNs O X.τ → O.valuation (aeval X.τ q) < 1 →
    (∀ c : MvPolynomial (Fin n) ℚ, ¬ q ∣ c → O.valuation (aeval X.τ c) = 1) →
      IsDivisorial n O ∧ ∀ u, aeval X.τ q * matrixLinearDef_1496 X.D u ∈ O) ∧
  (∀ l, IsSubmoduleEqPred28 X.τ l O → IsDivisorial n O ∧ ∀ u, matrixLinearDef_1496 X.D u ∈ O) ∧
  ∀ π ≠ (0 : X.K), IsDivisorial n O → O.valuation π < 1 →
    ∃ u₀, (∀ i, O.valuation (u₀ i) = 1) ∧ ∀ u, X.Le O 1 (π * matrixLinearDef_1496 X.D u) u₀

def IsPolynomialRingsMemPred12 : Prop := ∀ (n e : ℕ) (P : PolynomialRingsNs108 n) (b Δ : P.B.K), P.WittSubspaceNs266 (e + 2 * n * P.m + 1) b →
  (∀ C ∈ P.log, ∀ O, SchemesCurvesSchemeNs O C.t → C.Y.CoreArithmeticNs524 O e (C.ι Δ) ∧ C.Y.CoreArithmeticNs524 O e (C.a * C.ι (Δ * b))) →
    P.CoreArithmeticNs3540 (e + 2 * n * P.m + 1) (b ^ (e + 2 * n * P.m + 1) * Δ)

variable (G : ℕ → ℕ)

def ArtinGaloisNs2168 : Prop := ∀ (n : ℕ) (X : CoreArithmeticNs2252 n), (∃ s, CoreArithmeticNs2844 s X.τ) ∧ ∀ s, CoreArithmeticNs2844 s X.τ →
  ∃ (d : ℕ) (y : Fin (d + 2) → X.K) (T : Fin n → Fin (d + 2)), Function.Injective y ∧ y 0 = 0 ∧ y 1 = 1 ∧ gen y = ⊤ ∧
    y ∘ T = X.τ ∧ X.ConvexMeasureNs1988 (2 * s + 2) y

def IsMvpolyPolyValExistsPred2 : Prop := ∀ (s n : ℕ) (X : CoreArithmeticNs2252 n), CoreArithmeticNs2844 s X.τ →
  (∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ Bounded2 (G s) H ∧ ∀ O : ValuationSubring X.K, SchemesCurvesSchemeNs O X.τ →
    O.valuation (aeval X.τ H) = 1 → ∀ x, IsIntegral (ring X.τ) x → ∀ j, X.D j x ∈ O) ∧
  (∃ (N : ℕ) (e : Fin N → X.K), X.ConvexMeasureNs1988 (G s) e ∧
    ∀ x, IsIntegral (ring X.τ) x → (∀ l O, IsSubmoduleEqPred28 X.τ l O → x / X.τ l ^ s ∈ O) → x ∈ submodule_abs_le_of_matrix_lem e) ∧
  ∀ (N : ℕ) (w : Fin N → X.K) (O : ValuationSubring X.K), X.ConvexMeasureNs1988 s w →
    ((∀ i, X.τ i ∈ gen w) → SchemesCurvesSchemeNs O w → ∀ φ ∉ O, ∃ O', ArtinGaloisNs30 (G s) X.τ O' ∧ SchemesCurvesSchemeNs O' w ∧ φ ∉ O') ∧
    (ArtinGaloisNs30 s X.τ O → (∃ l, w l ∉ O) → ∃ a : Fin N → ℤ, a ≠ 0 ∧ (∀ i, (a i).natAbs ≤ 2 ^ G s) ∧
      ∀ c : Fin N → ℚ, ∑ i, c i • w i ∈ O → ∑ i, c i * a i = 0)

def IsMvpolyPolyLogHeightExistsPred : Prop := ∀ s n : ℕ, n ≤ s → ∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ Bounded2 (G s) H ∧
  (∀ c : MvPolynomial (Fin n) ℤ, c ≠ 0 → Bounded2 s c → ∃ c', Bounded2 (G s) c' ∧ H = c * c') ∧
    ∀ (X : CoreArithmeticNs2252 n) (O : ValuationSubring X.K) (x : X.K), AlgOfSize s X.τ x → X.CoreArithmeticNs524 O (G s) (aeval X.τ H * x)

def IsPolynomialRingsEqPred1676 : Prop :=
  ∀ (s n : ℕ) (X Y : CoreArithmeticNs2252 n) (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ → CoreArithmeticNs2844 s Y.τ → CoreArithmeticNs2844 (G s) X.τ

def IsPolynomialRingsExistsPred130 : Prop := ∀ (s n : ℕ) (P : PolynomialRingsNs108 n), P.PolynomialRingsNs10 s → ∃ (N : ℕ) (e : Fin N → P.B.K), P.B.ConvexMeasureNs1988 (G s) e ∧
  ∀ f, P.CoreArithmeticNs3540 1 f → f ∈ submodule_abs_le_of_matrix_lem e

def IsPolynomialRingsExistsPred320 : Prop := ∀ (s n m N r : ℕ) (X : CoreArithmeticNs2252 n) (e : Fin N → X.K) (t : Fin r → X.K), CoreArithmeticNs2844 s X.τ → X.ConvexMeasureNs1988 s e →
  X.ConvexMeasureNs1988 s t → m ≤ s → ∀ f ∈ submodule_abs_le_of_matrix_lem e, X.CoreArithmeticNs2582 t m f → ∀ O, SchemesCurvesSchemeNs O t → ∃ u, X.ConvexMeasureNs1988 (G s) u ∧ X.Le O m f u

def IsAbsLePred106 : Prop := ∀ (s n m N r : ℕ) (X : CoreArithmeticNs2252 n) (e : Fin N → X.K) (t : Fin r → X.K) (b : X.K), CoreArithmeticNs2844 s X.τ →
  X.ConvexMeasureNs1988 s e → X.ConvexMeasureNs1988 s t → m ≤ s → ¬ X.CoreArithmeticNs2582 t m b → X.ArtinGaloisNs3030 (G s) b {f | f ∈ submodule_abs_le_of_matrix_lem e ∧ X.CoreArithmeticNs2582 t m f}

def IsValAbsExistsPred4 : Prop := ∀ (s n m r : ℕ) (X : CoreArithmeticNs2252 n) (t : Fin r → X.K) (b : X.K) (O : ValuationSubring X.K)
  (u : Fin n → X.K), CoreArithmeticNs2844 s X.τ → X.ConvexMeasureNs1988 s t → m ≤ s → AlgOfSize s X.τ b → SchemesCurvesSchemeNs O t → X.ConvexMeasureNs1988 s u →
  (∀ i, O.valuation (u i) = 1) → matrixLinearDef_1496 X.D u ≠ 0 → X.Le O m b u ∨ (∃ u', X.ConvexMeasureNs1988 (G s) u' ∧
    (∀ i, O.valuation (u' i) = 1) ∧ O.valuation (matrixLinearDef_1496 X.D u) < O.valuation (matrixLinearDef_1496 X.D u')) ∨
      X.ArtinGaloisNs3030 (G s) b {f | X.IsValExistsPred52 t m f}

def IsAbsLePred22 : Prop := ∀ (s n L m r : ℕ) (X : CoreArithmeticNs2252 n) (t : Fin r → X.K) (b : X.K) (O : ValuationSubring X.K),
  CoreArithmeticNs2844 s X.τ → X.ConvexMeasureNs1988 s t → L ≤ s → m ≤ s → AlgOfSize s X.τ b → SchemesCurvesSchemeNs O t →
    X.IsValExistsPred84 O L m b ∨ X.ArtinGaloisNs3030 (G s) b {f | X.IsValExistsPred52 t m f}

def WittSubspaceNs278 : Prop := ∀ (s n L N : ℕ) (P : PolynomialRingsNs108 n) (e : Fin (N + 1) → P.B.K), P.PolynomialRingsNs10 s → P.B.ConvexMeasureNs1988 s e → L ≤ s →
  (∃ l, ¬ P.WittSubspaceNs266 L (e l)) → ∃ e' : Fin N → P.B.K, P.B.ConvexMeasureNs1988 (G s) e' ∧ (∀ i, e' i ∈ submodule_abs_le_of_matrix_lem e) ∧
    ∀ f ∈ submodule_abs_le_of_matrix_lem e, (∀ i, P.CoreArithmeticNs3540 1 (P.y i * f)) → f ∈ submodule_abs_le_of_matrix_lem e'

def IsPolynomialRingsExistsPred400 : Prop := ∀ (s n L N : ℕ) (P : PolynomialRingsNs108 n) (e : Fin N → P.B.K), P.PolynomialRingsNs10 s → P.B.ConvexMeasureNs1988 s e → L ≤ s →
  ∀ f ∈ submodule_abs_le_of_matrix_lem e, f ≠ 0 → (∀ i, P.CoreArithmeticNs3540 1 (P.y i * f)) → ∃ b ∈ submodule_abs_le_of_matrix_lem e, b ≠ 0 ∧ AlgOfSize (G s) P.B.τ b ∧ P.WittSubspaceNs266 L b

def IsPolynomialRingsExistsPred74 : Prop := ∀ (s n : ℕ) (P : PolynomialRingsNs108 n) (f : P.B.K), P.PolynomialRingsNs10 s → f ≠ 0 → (∀ i, P.CoreArithmeticNs3540 1 (P.y i * f)) →
  ∃ (L : ℕ) (F : P.B.K), 0 < L ∧ L ≤ G s ∧ F ≠ 0 ∧ AlgOfSize (G s) P.B.τ F ∧ P.CoreArithmeticNs3540 L F

def IsPolynomialRingsEqPred428 : Prop := MatrixLinearNs2526.PolynomialRingsStruct130 → MatrixLinearNs2526.PolynomialRingsStruct226 → IsPolynomialRingsIffPred32
def IsPolynomialRingsEqPred1164 : Prop := ArtinGaloisNs2168 → IsMvpolyPolyPrimeLtPred4 → IsPadicNormPadicValExpExistsPred → IsMvpolyPolyPrimeExistsPred56
def IsPolynomialRingsEqPred1522 : Prop := IsMvpolyPolyPrimeExistsPred56 → IsPolynomialRingsMemPred12
def IsPolynomialRingsEqPred336 : Prop := ArtinGaloisNs2168 → ∀ G G', Lift G G' → IsMvpolyPolyValExistsPred G → IsPolynomialRingsExistsPred324 G → IsPolynomialRingsExistsPred268 G → CutOutInWeight G →
  IsMvpolyPolyValExistsPred2 G'
def PolynomialRingsNs836 : Prop := ∀ G G', Lift G G' → IsMvpolyPolyLogHeightExistsPred G'
def IsPolynomialRingsEqPred1632 : Prop := IsPolynomialRingsIffPred32 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → AbelianHeightsNs20 G → IsPolynomialRingsEqPred1676 G'
def IsPolynomialRingsEqPred1342 : Prop := MatrixLinearNs2526.MvpolyPolyPrimeStruct40 → IsPolynomialRingsIffPred32 → IsMvpolyPolyPrimeExistsPred56 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G →
  IsMvpolyPolyValExistsPred2 G → IsMvpolyPolyLogHeightExistsPred G → IsPolynomialRingsExistsPred130 G'
def IsPolynomialRingsEqPred504 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → NcardAbsStruct10 G → IsMvpolyPolyValExistsPred2 G → IsPolynomialRingsExistsPred320 G → IsAbsLePred106 G'
def IsPolynomialRingsEqPred436 : Prop := MatrixLinearNs2156 → MvpolyPolyValStruct4 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → ArtinGaloisNs748 G → CoreArithmeticNs50 G → IsValAbsExistsPred4 G'
def IsPolynomialRingsEqPred470 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → IsValAbsExistsPred4 G → IsAbsLePred22 G'
def AbelianHeightsNs58 : Prop := IsPolynomialRingsIffPred32 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsMvpolyPolyValExistsPred2 G → IsAbsLePred106 G → IsAbsLePred22 G →
  WittSubspaceNs278 G'
def IsPolynomialRingsEqPred1562 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → WittSubspaceNs278 G → IsPolynomialRingsExistsPred400 G'
def IsPolynomialRingsEqPred1622 : Prop := IsPolynomialRingsIffPred32 → IsPolynomialRingsMemPred12 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsMvpolyPolyLogHeightExistsPred G → IsPolynomialRingsExistsPred130 G →
  IsPolynomialRingsExistsPred400 G → IsPolynomialRingsExistsPred74 G'

end Arithmetic2.MilnorWood.Cone
