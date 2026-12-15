module
public import Proofs.WittSubspace.LogCotangentMvpolyPolyPred22
public import Proofs.WittSubspace.LogCotangentSchemesCurvesNs168
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial GeneratedCotangent Arithmetic2.V Arithmetic2.V.EffectiveForm

def IsMvpolyPolyMvpolyExistsPred8 (g : ℕ) {γ k : Type} [Field k] (c : γ → k) {r : ℕ} (p : MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∃ q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, Bounded2 g q ∧ aeval (Sum.elim (fun j => C (c j)) X) q = p

def polynomialRingsDef_1208 {γ k K : Type} [Field k] [Field K] [Algebra k K] (c : γ → k) (U : Finset γ) {r : ℕ}
    (ξ : Fin (r + 1) → K) (T : Finset (Fin (r + 1))) : U ⊕ T → K :=
  Sum.elim (fun j => algebraMap k K (c j)) fun t => ξ t

def PolynomialRingsNs1216.SchemesCurvesNs168.PolynomialRingsNs1340 {γ k : Type} [Fintype γ] [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (Φ : ω.SchemesCurvesNs168 o ξ) (g : ℕ) (c : γ → k) (U : Finset γ)
    (T : Finset (Fin (r + 1))) : Prop :=
  gen c = ⊤ ∧ Fintype.card γ + r + ω.g + 1 ≤ g ∧ (∀ a b l, IsMvpolyPolyMvpolyExistsPred8 g c (ω.c a b l)) ∧
    (∃ a : Fin Φ.n → Fin ω.g, ∀ i j, Φ.e i (a j) = if i = j then 1 else 0) ∧
    AlgebraicIndependent ℚ (polynomialRingsDef_1208 c U ξ T) ∧ (∀ j, AlgOfSize g (fun j : U => c j) (c j)) ∧
    ∀ l, AlgOfSize g (polynomialRingsDef_1208 c U ξ T) (ξ l) ∧ ∀ i, AlgOfSize g (polynomialRingsDef_1208 c U ξ T) (Φ.D i (ξ l))

def IsTendstoExistsPred6 (g : ℕ) {τ K F : Type} [Field K] [Field F] (y : τ → K) (z : Arithmetic2.V.CoreArithmeticNs62 K F) : Prop :=
  ∀ a, AlgOfSize g y a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0)

variable (G G' : ℕ → ℕ)

def IsMvpolyPolyExistsPred276 : Prop :=
  ∀ (E : ArtinGaloisNs758) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.ConvexMeasureNs1988 g w → gen w = ⊤ →
    ∃ h : MvPolynomial ι ℤ, Bounded2 (G g) h ∧ aeval w h ≠ 0 ∧ ∀ (F : Type) [Field F] (w' : ι → F), Specialises w w' →
      aeval w' h ≠ 0 → ∃ z : Arithmetic2.V.CoreArithmeticNs62 E.K F, IsTendstoExistsPred6 g E.y z ∧ ∀ l, z.val (w l) = w' l

def MvpolyPolyStruct230 : Prop :=
  ∀ (E : ArtinGaloisNs758) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.ConvexMeasureNs1988 g w → ∀ (L : Type) [Field L] [CharZero L]
    (x : ι → L), (∀ h : MvPolynomial ι ℤ, Bounded2 (G g) h → aeval w h = 0 → aeval x h = 0) → Specialises w x

def CoreArithmeticNs3088 : Prop :=
  ∀ (E : ArtinGaloisNs758) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K) (f : E.K), E.ConvexMeasureNs1988 g c →
    E.ConvexMeasureNs1988 g y → AlgOfSize g E.y f → (∀ O : ValuationSubring E.K, (∀ a ∈ gen c, a ∈ O) → (∀ i, y i ∈ O) → f ∈ O) →
    ∀ (F : Type) [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 E.K F), IsTendstoExistsPred6 (G g) E.y z →
      ∀ (w : AbsoluteValue F ℝ) (μ ν : ℝ), 1 ≤ μ → 1 ≤ ν → (∀ i, w (z.val (y i)) ≤ μ) →
        (∀ a, QuotOfSize (G g) c a → a ∈ z.A → w (z.val a) ≤ ν) →
        w (z.val f) ≤ G g * ν * μ ^ G g ∧ (IsNonarchimedean w → w (z.val f) ≤ ν * μ ^ G g)

def PolynomialRingsNs1216.mvpolyPolyDef_786 {γ k F : Type} [Fintype γ] [Field k] [Field F] [NumberField F] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : PolynomialRingsNs1216 ρ) (G : ℕ → ℕ) (g : ℕ) (c : γ → F) (x : Fin (r + 1) → F) : ℝ :=
  (1 / (g + 1) : ℝ) * logHeight x + G g * (ω.IsPrimeSpectrumIdealNormIdealExistsPred14 x + ∑ j, logHeight₁ (c j)) +
    G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def IsMvpolyPolyExistsPred280 : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (_ : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred →
    ω.Closed2 → PolynomialRingsNs1504 g θ ρ ω → ∀ (K : Type) [Field K] [CharZero K] [Algebra k K] (o : Fin (r + 1))
      (ξ : Fin (r + 1) → K), ω.IsMvpolyPolyEqZeroPred o ξ →
      ∃ (Φ : ω.SchemesCurvesNs168 o ξ) (T : Finset (Fin (r + 1))), Φ.PolynomialRingsNs1340 (G g) (fun _ : Unit => θ) ∅ T

def IsMvpolyPolyEqPred6 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.SchemesCurvesNs168 o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.PolynomialRingsNs1340 g c U T →
    ∀ (F : Type) [Field F] [NumberField F] (z : Arithmetic2.V.CoreArithmeticNs62 K F), IsTendstoExistsPred6 (G g) (polynomialRingsDef_1208 c U ξ T) z → ∀ a b,
      infPlaceFinPlaceDef_4 (B := Option {β : K × Fin Φ.n // AlgOfSize g (polynomialRingsDef_1208 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0})
        (fun β => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (fun β (_ : Unit) => β.elim 1 fun β => z.val β.1.1)
        a b ≤ ω.mvpolyPolyDef_786 G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def IsMvpolyPolyEqPred96 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.SchemesCurvesNs168 o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.PolynomialRingsNs1340 g c U T → ω.IsMvpolyPolyPropPred22 o ξ →
    ∀ (ι' : Type) (σ : ι' → MvPolynomial (Fin (r + 1)) k), (∀ i, IsMvpolyPolyMvpolyExistsPred8 g c (σ i)) → ω.IsMvpolyPolyValExistsPred4 o ξ σ →
    ∀ (O : ValuationSubring K) (b : Fin (r + 1)), (∀ a, algebraMap k K a ∈ O) → ξ b ≠ 0 → (∀ l, ξ l / ξ b ∈ O) →
      (∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (σ i)) < 1) →
      ∃ u i, AlgOfSize (G g) (polynomialRingsDef_1208 c U ξ T) u ∧ Φ.D i u / u ∉ O

def IsMvpolyPolyNeZeroPred16 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.SchemesCurvesNs168 o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.PolynomialRingsNs1340 g c U T → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 →
    ∀ (ι' : Type) [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k), Fintype.card ι' ≤ g →
    (∀ i, AlgOfSize g (polynomialRingsDef_1208 c U ξ T) (aeval (fun l => ξ l / ξ b) (τ i))) →
    (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), PolynomialRingsNs808 k (fun l => ξ l / ξ b) x →
      (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
    ∀ O : ValuationSubring K, (∀ a, algebraMap k K a ∈ O) → (∀ l, ξ l / ξ b ∈ O) →
      (∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (τ i)) < 1) →
      ∃ u i, AlgOfSize (G g) (polynomialRingsDef_1208 c U ξ T) u ∧ u ∈ O ∧ u⁻¹ ∈ O ∧ Φ.D i u ∉ O

def IsMvpolyPolyEqPred30 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.SchemesCurvesNs168 o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.PolynomialRingsNs1340 g c U T → ω.IsMvpolyPolyPropPred22 o ξ →
    ∀ (ι' : Type) [Fintype ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ), (∀ i, (σ i).IsHomogeneous e) →
    Fintype.card ι' ≤ g → (∀ i, IsMvpolyPolyMvpolyExistsPred8 g c (σ i)) → ω.IsMvpolyPolyValExistsPred4 o ξ σ →
    ∀ (F : Type) [Field F] [NumberField F] (z : Arithmetic2.V.CoreArithmeticNs62 K F), IsTendstoExistsPred6 (G g) (polynomialRingsDef_1208 c U ξ T) z → ∀ V : Finset (FinitePlace F),
      IsFinrankSumExistsPred e (fun l => z.val (ξ l)) (fun i => z.val (aeval ξ (σ i))) V ≤
        G g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          ω.mvpolyPolyDef_786 G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def IsMvpolyPolyNeZeroPred50 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.SchemesCurvesNs168 o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.PolynomialRingsNs1340 g c U T → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 →
    ∀ (ι' : Type) [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k), Fintype.card ι' ≤ g →
    (∀ i, AlgOfSize g (polynomialRingsDef_1208 c U ξ T) (aeval (fun l => ξ l / ξ b) (τ i))) →
    (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), PolynomialRingsNs808 k (fun l => ξ l / ξ b) x →
      (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
    ∀ (F : Type) [Field F] [NumberField F] (z : Arithmetic2.V.CoreArithmeticNs62 K F), IsTendstoExistsPred6 (G g) (polynomialRingsDef_1208 c U ξ T) z → ∀ V : Finset (FinitePlace F),
      (∀ w ∈ V, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) →
      ∑ w ∈ V, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i)))) ≤
        ω.mvpolyPolyDef_786 G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def IsMvpolyPolyNeZeroPred12 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.SchemesCurvesNs168 o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.PolynomialRingsNs1340 g c U T → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 →
    ∀ s : MvPolynomial (Fin (r + 1)) k, IsMvpolyPolyMvpolyExistsPred8 g c s → aeval (fun l => ξ l / ξ b) s ≠ 0 →
    (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical →
    ∀ (F : Type) [Field F] [NumberField F] (z : Arithmetic2.V.CoreArithmeticNs62 K F), IsTendstoExistsPred6 (G g) (polynomialRingsDef_1208 c U ξ T) z → ∀ V : Finset (FinitePlace F),
      (∀ w ∈ V, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) →
      ∑ w ∈ V, (-Real.log (w (z.val (aeval (fun l => ξ l / ξ b) s))) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
        ω.mvpolyPolyDef_786 G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def MvpolyPolyStruct92 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
    ∀ (ω : PolynomialRingsNs1216 ρ) (_ : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred → ω.Closed2 → ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1))
      (ζ : Fin (r + 1) → K), ω.IsMvpolyPolyEqZeroPred o ζ → ∀ b, ω.Λ b = ∅ →
      ∃ d : Fin ω.g → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k, ∀ (L : Type) [Field L] [Algebra k L]
        (x : Fin (r + 1) → L), ω.IsAbelianHeightsEqZeroPred8 b x → ∀ (D : Derivation k L L) l,
          D (x l) = ∑ a, ω.value_2 a b x D * aeval x (d a l)

def CombinatoricsGraphNs528 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → IsMvpolyPolyExistsPred276 G'
def PolynomialRingsNs2326 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → PolynomialRingsNs10.PolynomialRingsNs292 G → MvpolyPolyStruct230 G'
def ArtinGaloisBoundsNs2 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → CoreArithmeticNs3088 G'
def PolynomialRingsNs946 : Prop := MvpolyPolyStruct256 → ∀ G G', CoreArithmeticNs3170 G → PolynomialRingsNs54 G → PolynomialRingsNs788 G G' → IsMvpolyPolyExistsPred280 G'
def WittSubspaceNs644 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → IsMvpolyPolyEqPred6 G'
def PolynomialRingsNs1562 : Prop := ∀ G G' G'', CoreArithmeticNs78 1 G G' → CoreArithmeticNs78 1 G' G'' → PolynomialRingsNs54 G → MvpolyPolyStruct230 G → PolynomialRingsNs788 G G' → IsMvpolyPolyEqPred96 G''
def ArtinGaloisNs3172 : Prop := ∀ G G' G'', CoreArithmeticNs78 1 G G' → CoreArithmeticNs78 1 G' G'' → PolynomialRingsNs54 G → MvpolyPolyStruct230 G → PolynomialRingsNs788 G G' → IsMvpolyPolyNeZeroPred16 G''
def WittSubspaceNs290 : Prop :=
  ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → CoreArithmeticNs3088 G → IsMvpolyPolyEqPred6 G → IsMvpolyPolyEqPred96 G → IsMvpolyPolyEqPred30 G'
def WittSubspaceValuesNs6 : Prop :=
  ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → CoreArithmeticNs3088 G → IsMvpolyPolyEqPred6 G → IsMvpolyPolyNeZeroPred16 G → IsMvpolyPolyNeZeroPred50 G'
def ArtinGaloisValuesNs : Prop :=
  ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → IsMvpolyPolyEqPred6 G → IsMvpolyPolyNeZeroPred50 G → IsMvpolyPolyNeZeroPred12 G'
def WittSubspaceNs1112 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → IsMvpolyPolyExistsPred276 G → IsMvpolyPolyExistsPred280 G → IsMvpolyPolyEqPred30 G →
  IsMvpolyPolyNeZeroPred50 G → IsMvpolyPolyNeZeroPred12 G → IsMvpolyPolyCardLePred10 G (wittSubspaceDef_390 G) →
  IsMvpolyPolyEqPred10 G' (wittSubspaceDef_390 G') ∧ IsMvpolyPolyEqPred44 G' (wittSubspaceDef_390 G')
def MatrixLinearNs172 : Prop := ArtinGaloisNs1264 → MvpolyPolyStruct256 → MvpolyPolyStruct92
def WittSubspaceNs718 : Prop := MvpolyPolyStruct92 → ∀ G G' G'', CoreArithmeticNs78 1 G G' → CoreArithmeticNs78 1 G' G'' → PolynomialRingsNs54 G →
  PolynomialRingsNs788 G G' → PolynomialRingsNs1036 G → IsPolynomialRingsExistsPred202 G → IsPolynomialRingsEqPred1072 G → IsPolynomialRingsLePred200 G → IsMvpolyPolyExistsPred276 G →
  IsMvpolyPolyEqPred30 G → IsDiscrFinrankLogExistsPred20 G'' (wittSubspaceDef_390 G'')
def MatrixLinearNs2842 : Prop := MvpolyPolyStruct256 → MvpolyPolyStruct224

end Corollaries.LogCotangent
