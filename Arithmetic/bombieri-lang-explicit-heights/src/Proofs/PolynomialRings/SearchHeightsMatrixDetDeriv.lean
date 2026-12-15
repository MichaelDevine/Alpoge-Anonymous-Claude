import Proofs.LinearRecurrence.SearchHeightsLinearRecurrenceNat
import Proofs.SchemesCurves.HyperbolicHyperbolicFinite

noncomputable section

namespace Arithmetic2.SearchHeights

open MvPolynomial NumberField Module Height AbcStatement V.SchemeSetting V.EffectiveForm

def matrixDetDerivDef {K : Type} [Field K] [CharZero K] {n : ℕ} (δ : Fin n → Derivation ℚ K K) (z : Fin n → K) : K :=
  (Matrix.of fun i j => δ j (z i)).det

def General (K : Type) [Field K] [CharZero K] : Prop := ∀ (n : ℕ) (δ : Basis (Fin n) K (Derivation ℚ K K)), 0 < n →
  ∃ (m : ℕ) (f : Fin (n + 1) → K), (AlgebraicIndependent ℚ fun i : Fin n => f i.succ / f 0) ∧
    ∀ i (O : ValuationSubring K), (∀ q : ℚ, (q : K) ∈ O) →
      f i ∈ Submodule.span O {w | ∃ z : Fin m → Fin n → O, w = ∏ e, matrixDetDerivDef δ fun a => z e a}

def matrixLinearDef_1236 (N : ℕ) (x : ℕ → ℂ) : IntermediateField ℚ ℂ := .adjoin ℚ (x '' Set.Iio N)

def AbelianHeightsNs112 (c : ℕ → ℕ) (N : ℕ) (x : ℕ → ℂ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (i : F →+* ℂ) (y : Fin N → F),
  (∀ j, i (y j) = x j) → logHeight (Fin.cons 1 y : Fin (N + 1) → F) ≤ c (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def ArtinGaloisNs50 : Prop := ∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧ ∃ P : (ℕ × List SearchProcedure) × ℕ → Prop, REPred P ∧ ∀ N E,
  (∀ s, P ((N, E), s) → ∀ x, IsLinearRecurrenceExistsPred2 E x → AbelianHeightsNs112 (c s) N x) ∧
    ((∀ x, IsLinearRecurrenceExistsPred2 E x → General (matrixLinearDef_1236 N x)) → ∃ s, P ((N, E), s))

def CoreArithmeticNs3118 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K),
  P.M + P.r ≤ g → AlgebraicIndependent ℚ (P.x ∘ T) → (∀ b, AlgOfSize g (P.x ∘ T) (P.x b)) → (∀ j, Bounded2 g (P.g j)) →
  m + (P.n + 1) ≤ g → (∀ i, QuotOfSize g P.x (f i / P.matrixDetDef_90 (P.x ∘ T) ^ m)) → (∃ j, P.g j = 1) →
  (∀ i, P.IsSumProdExistsPred2 m 0 (f i)) → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (G g) (y ∘ T) ∨
      logHeight y / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

abbrev ArtinGaloisNs2698 : Type := SearchProcedure × List SearchProcedure × List SearchProcedure × ℕ × List (SearchProcedure × SearchProcedure) × List SearchProcedure ×
  List (List (ℕ × List (SearchProcedure × List (List ℕ))))

def MatrixLinearNs602 (Q : SearchProcedure) (a : ℂ) (t : ℕ → ℂ) : Prop := Q.val (computable_eq_lem_6 a t) = 0 ∧ (Q.tendsto_exists_lem 0).val (computable_eq_lem_6 a t) ≠ 0

namespace ArtinGaloisNs2698

variable (c : ArtinGaloisNs2698) (N : ℕ) (T : List ℕ) (η : ℕ → ℂ)

def artinGaloisDef_50 (j : ℕ) : ℂ := (c.2.1.getD j []).val (computable_eq_lem_6 (1 / c.1.val (IsCoreArithmeticExistsPred22 T η)) (IsCoreArithmeticExistsPred22 (List.range N) η))

def MatrixLinearNs108 (l j : ℕ) : ℂ := 0 - ((c.2.2.1.getD j []).tendsto_exists_lem (l + 1)).val (computable_eq_lem_6 (c.artinGaloisDef_50 N T η j) (IsCoreArithmeticExistsPred22 T η)) /
  ((c.2.2.1.getD j []).tendsto_exists_lem 0).val (computable_eq_lem_6 (c.artinGaloisDef_50 N T η j) (IsCoreArithmeticExistsPred22 T η))

def sum_eq_lem_32 (i : ℕ) : ℂ :=
  (c.2.2.2.2.1.getD i ([], [])).1.val (c.artinGaloisDef_50 N T η) / (c.2.2.2.2.1.getD i ([], [])).2.val (c.artinGaloisDef_50 N T η)

def mvpolyPolyMvpolyDef (b : ℕ) (I : List ℕ) : ℂ := (Matrix.of fun a l : Fin T.length =>
  (c.MatrixLinearNs108 N T η l (I.getD a 0) * c.artinGaloisDef_50 N T η b - c.artinGaloisDef_50 N T η (I.getD a 0) * c.MatrixLinearNs108 N T η l b) /
    c.artinGaloisDef_50 N T η b ^ 2).det

def CoreArithmeticModelNs : Prop := c.1.val (IsCoreArithmeticExistsPred22 T η) ≠ 0 ∧ c.artinGaloisDef_50 N T η 0 = 1 ∧ c.2.2.1.length = c.2.1.length ∧
  (∀ j < c.2.1.length, c.artinGaloisDef_50 N T η j ≠ 0 ∧ MatrixLinearNs602 (c.2.2.1.getD j []) (c.artinGaloisDef_50 N T η j) (IsCoreArithmeticExistsPred22 T η)) ∧
  (∀ i < N, η i = 0 ∨ ∃ j < c.2.1.length, η i = c.artinGaloisDef_50 N T η j) ∧
  (∀ l < T.length, MatrixLinearNs602 (c.2.2.2.2.2.1.getD l []) (IsCoreArithmeticExistsPred22 T η l)
    (IsCoreArithmeticExistsPred22 (List.range T.length) fun i => c.sum_eq_lem_32 N T η (i + 1) / c.sum_eq_lem_32 N T η 0)) ∧
  ∀ i < T.length + 1, ∀ b < c.2.1.length, let e := (c.2.2.2.2.2.2.getD i []).getD b (0, [])
    (e.1 + 1) * c.sum_eq_lem_32 N T η i = (e.2.map fun u => u.1.val (fun j => c.artinGaloisDef_50 N T η j / c.artinGaloisDef_50 N T η b) *
      ((List.range c.2.2.2.1).map fun k => c.mvpolyPolyMvpolyDef N T η b (u.2.getD k [])).prod).sum

end ArtinGaloisNs2698

def Below (N : ℕ) (η x : ℕ → ℂ) : Prop := Specialises (fun i : Fin N => η i) fun i => x i

def PolynomialRingsNs958 (s : ℕ) (T : List ℕ) (x : ℕ → ℂ) : Prop := Exceptional s fun l : Fin T.length => x (T.get l)

def WittSubspaceStruct6 (s N r : ℕ) (x : ℕ → ℂ) : Prop := ∀ T : List ℕ, T.length = r → (∀ i ∈ T, i < N) → PolynomialRingsNs958 s T x

def ArtinGaloisNs14 (N : ℕ) (T : List ℕ) (Q : List SearchProcedure) (x : ℕ → ℂ) : Prop :=
  ∀ i < N, i ∈ T ∨ MatrixLinearNs602 (Q.getD i []) (x i) (IsCoreArithmeticExistsPred22 T x)

def IsPolynomialRingsEqPred1444 : Prop := (SchemesCurvesNs14 fun (a : (ℕ × List ℕ) × ArtinGaloisNs2698) η => a.2.CoreArithmeticModelNs a.1.1 a.1.2 η) ∧
  SchemesCurvesNs14 fun (a : (ℕ × List ℕ) × List SearchProcedure) η => ArtinGaloisNs14 a.1.1 a.1.2 a.2 η

def IsComputableExistsPred140 : Prop := ∃ σ : List ℕ × ArtinGaloisNs2698 → ℕ, Computable σ ∧ ∀ G : ℕ → ℕ, CoreArithmeticNs3118 G → ∀ N T c η x s,
  (∀ i ∈ T, i < N) → ArtinGaloisNs1996 T η → ArtinGaloisNs2698.CoreArithmeticModelNs c N T η → Below N η x → σ (T, c) ≤ s →
    PolynomialRingsNs958 (G s + s) T x ∨ AbelianHeightsNs112 (fun d => d * G (s + d)) N x

def MvpolyPolyIdealStruct122 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (δ : Basis (Fin n) K (Derivation ℚ K K))
  (η : Fin N → K), 0 < n → IntermediateField.adjoin ℚ (Set.range η) = ⊤ → General K →
    ∃ (M m : ℕ) (x : Fin (M + 1) → K) (f : Fin (n + 1) → K), x 0 = 1 ∧ (∀ b, x b ≠ 0) ∧ (∀ i, η i = 0 ∨ ∃ j, η i = x j) ∧
      (AlgebraicIndependent ℚ fun i : Fin n => f i.succ / f 0) ∧ ∀ i b,
        f i ∈ Submodule.span (Algebra.adjoin ℚ (Set.range fun j => x j / x b))
          (Set.range fun I : Fin m → Fin n → Fin (M + 1) => ∏ e, matrixDetDerivDef δ fun a => x (I e a) / x b)

def AbelianHeightsStruct226 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (t : Fin n → K), IsTranscendenceBasis ℚ t →
  (∃ δ : Basis (Fin n) K (Derivation ℚ K K), ∀ l a, δ l (t a) = if l = a then 1 else 0) ∧ ∀ a : K, ∃ Q : SearchProcedure,
    Q.val (computable_eq_lem_6 a ((List.ofFn t).getD · 0)) = 0 ∧ (Q.tendsto_exists_lem 0).val (computable_eq_lem_6 a ((List.ofFn t).getD · 0)) ≠ 0

def IsPolynomialRingsExistsPred336 : Prop := ∀ N T Q η, T ≠ [] → (∀ i ∈ T, i < N) → ArtinGaloisNs1996 T η → ArtinGaloisNs14 N T Q η → General (matrixLinearDef_1236 N η) →
  ∃ c : ArtinGaloisNs2698, c.CoreArithmeticModelNs N T η

def IsPolynomialRingsExistsPred164 : Prop := ∀ N T Q x, T.Nodup → (∀ i ∈ T, i < N) → ArtinGaloisNs14 N T Q x →
  ∃ η, ArtinGaloisNs1996 T η ∧ ArtinGaloisNs14 N T Q η ∧ Below N η x

def MatrixLinearNs1894 : Prop := ∀ N T Q, (∀ i ∈ T, i < N) →
  (∃ Z : Finset (ℕ → ℂ), ∀ η, ArtinGaloisNs1996 T η → ArtinGaloisNs14 N T Q η → ∃ ζ ∈ Z, Below N η ζ ∧ Below N ζ η) ∧
    ∀ η x, ArtinGaloisNs1996 T x → ArtinGaloisNs14 N T Q η → Below N η x → ∃ σ : ℂ →+* ℂ, ∀ i < N, σ (η i) = x i

def IsSchemesCurvesEqPred78 : Prop := ∃ l : (ℕ × ℕ) × ℕ → List (List SearchProcedure), Computable l ∧ ∀ s N T x, (∀ i ∈ T, i < N) →
  WittSubspaceStruct6 s N (T.length + 1) x → PolynomialRingsNs958 (s * s + s + 1) T x ∨ T.Nodup ∧ ∃ Q ∈ l ((N, T.length), s), ArtinGaloisNs14 N T Q x

def WittSubspaceNs264 : Prop := ∀ s N x, WittSubspaceStruct6 s N 1 x → AbelianHeightsNs112 (fun d => d * (N * (s + 1))) N x

def ArtinGaloisNs1844 : Prop := ∃ P : ((ℕ × List SearchProcedure) × List ℕ × List SearchProcedure) × ℕ → Prop, REPred P ∧ ∀ N E T Q, (∀ i ∈ T, i < N) →
  (∀ s, P (((N, E), T, Q), s) → ∀ G : ℕ → ℕ, CoreArithmeticNs3118 G → T.Nodup → ∀ x, IsLinearRecurrenceExistsPred2 E x → ArtinGaloisNs14 N T Q x →
    PolynomialRingsNs958 (G s + s) T x ∨ AbelianHeightsNs112 (fun d => d * G (s + d)) N x) ∧
  (T ≠ [] → (∀ x, IsLinearRecurrenceExistsPred2 E x → General (matrixLinearDef_1236 N x)) → ∃ s₀, ∀ s, s₀ ≤ s → P (((N, E), T, Q), s))

def PolynomialRingsStruct32 : Prop := (∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ),
    HasTrdeg k K n → (0 < n → IsSchemesCurvesExistsPred108 k K n) → General K) ∧
  ∀ (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L], K ≃+* L → General K → General L

def IsMvpolyPolyNeZeroPred56 : Prop := ∀ (k : IntermediateField ℚ ℂ) [NumberField k] (N : ℕ) (S Δ : Set (Fin N → ℂ))
  (y : Fin N → ℂ) (b : Fin N) (e : ℕ) (h : MvPolynomial (Fin N) k), Hyperbolic.IsPolynomialRingsExistsPred476 S Δ → y b = 1 →
  (∀ x : Fin N → ℂ, x ≠ 0 → (∀ a (f : MvPolynomial (Fin N) k), f.IsHomogeneous a → aeval y f = 0 → aeval x f = 0) →
    x ∈ S) → h.IsHomogeneous e → (∀ x ∈ Δ, aeval x h = 0) → aeval y h ≠ 0 →
      General (IntermediateField.adjoin k (Set.range y))

def CoreArithmeticNs3036 : Prop := MvpolyPolyStruct146 → ComputableStruct8 → ComputableComputableStruct → IsPolynomialRingsEqPred1444

def PolynomialRingsNs754 : Prop := IsMvpolyPolyDerivIffPred → CombinatoricsGraphNs518 → MvpolyPolyStruct146 → IsMatrixDetSumExistsPred8 → AbelianHeightsStruct226 → IsComputableExistsPred140

def MatrixLinearNs474 : Prop := MatrixDetInjStruct2 → PrimeStruct158 → MvpolyPolyIdealStruct122

def PolynomialRingsNs812 : Prop := IsMvpolyPolyDerivIffPred → SchemesCurvesStruct112 → AbelianHeightsStruct226

def PolynomialRingsNs124 : Prop := IsMvpolyPolyDerivIffPred → AbelianHeightsStruct226 → MvpolyPolyIdealStruct122 → IsPolynomialRingsExistsPred336

def PolynomialRingsNs616 : Prop := IsMvpolyPolyDerivIffPred → IsPolynomialRingsExistsPred164

def PolynomialRingsNs1872 : Prop := IsMvpolyPolyDerivIffPred → MatrixLinearNs1894

def PolynomialRingsBoundsNs4 : Prop := IsMvpolyPolyDerivIffPred → CombinatoricsGraphNs518 → MvpolyPolyStruct146 → LinearRecurrenceNs44 → IsSchemesCurvesEqPred78

def PolynomialRingsNs416 : Prop := IsMvpolyPolyDerivIffPred → CombinatoricsGraphNs518 → MvpolyPolyStruct146 → LinearRecurrenceNs44 → ComputableStruct8 → ComputableComputableStruct → IsMvpolyPolyLogHeightExistsPred →
  ComputableStruct2 → IsPolynomialRingsEqPred1444 → IsComputableExistsPred140 → IsPolynomialRingsExistsPred336 → IsPolynomialRingsExistsPred164 → MatrixLinearNs1894 → ArtinGaloisNs1844

def LinearRecurrenceNs56 : Prop := (∃ G, Computable G ∧ Monotone G ∧ CoreArithmeticNs3118 G) → CombinatoricsGraphNs518 → LinearRecurrenceNs44 → IsSchemesCurvesEqPred78 →
  WittSubspaceNs264 → ArtinGaloisNs1844 → ArtinGaloisNs50

def MatrixLinearNs292 : Prop := SchemesCurvesStruct278 → SchemesCurvesStruct112 → MatrixDetInjStruct2 → PolynomialRingsStruct32

def PolynomialRingsNs866 : Prop := Hyperbolic.MvpolyPolyAbsStruct4 → PolynomialRingsStruct32 → IsMvpolyPolyNeZeroPred56

end Arithmetic2.SearchHeights
