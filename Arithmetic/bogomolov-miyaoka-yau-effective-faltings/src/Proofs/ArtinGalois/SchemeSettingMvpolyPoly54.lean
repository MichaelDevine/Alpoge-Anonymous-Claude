module
public import Proofs.PolynomialRings.SchemeSettingSearchProcedure
public import Proofs.ArtinGalois.SchemeSettingMvpolyPoly1370

@[expose] public section

namespace Arithmetic2.V.SchemeSetting
def mvpolyPolyDef_54 (h : IsPolynomialRingsExistsPred194) : ℕ → ℕ :=
  EffectiveForm.jump fun g => PolynomialRingsNs264.coreArithmeticDef_2072 g + sumDef_120 h g
end Arithmetic2.V.SchemeSetting

noncomputable section
namespace Arithmetic2.V.SchemeSetting
open NumberField Module MvPolynomial Arithmetic2.V.EffectiveForm

structure SchemesCurvesNs632 {K : Type} [Field K] [CharZero K] {a : ℕ} (y : Fin a → K) (n : ℕ) where
  s : ℕ
  x : Fin n ⊕ Fin s → K
  ρ : Fin s → MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ
  inv : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ
  ne : ∀ i, x i ≠ 0
  root : ∀ i, aeval (Sum.elim y x) (ρ i) = 0
  unit : aeval (Sum.elim y x) (inv * (Matrix.of fun i j => pderiv (.inr (.inr j)) (ρ i)).det) = 1
  top : gen (Sum.elim y x) = ⊤

def IsArtinGaloisExistsPred {K : Type} [Field K] [CharZero K] {a n J : ℕ} {y : Fin a → K} (A : Fin J → SchemesCurvesNs632 y n) : Prop :=
  ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) → ∃ j, ∀ i, (A j).x i ∈ O

def PolynomialRingsStruct268 : Prop := ∀ (K : Type) [Field K] [CharZero K] (a n : ℕ) (Y : Fin a ⊕ Fin n → K) (ϑ : K),
  AlgebraicIndependent ℚ Y → IsAlgebraic (gen Y) ϑ → (gen fun o : Option _ => o.elim ϑ Y) = ⊤ →
    ∃ (J : ℕ) (A : Fin J → SchemesCurvesNs632 (Y ∘ .inl) n), IsArtinGaloisExistsPred A
def IsCardExistsPred110 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (K ι : Type) [Field K] [CharZero K] [Fintype ι] (a n : ℕ)
  (Y : Fin a ⊕ Fin n → K) (w : ι → K), a + n + Fintype.card ι ≤ g → AlgebraicIndependent ℚ Y →
    (∀ l, AlgOfSize g Y (w l)) → gen (Sum.elim Y w) = ⊤ → ∃ J ≤ G g, ∃ A : Fin J → SchemesCurvesNs632 (Y ∘ .inl) n,
      IsArtinGaloisExistsPred A ∧ ∀ j, (A j).s ≤ G g ∧ (∀ i, AlgOfSize (G g) Y ((A j).x i)) ∧ (∀ i, Bounded2 (G g) ((A j).ρ i)) ∧
        Bounded2 (G g) (A j).inv
def IsArtinGaloisExistsPred480 (G : ℕ → ℕ) : Prop := ∀ (a n : ℕ) (w : List SearchProcedure) (c : List PolynomialRingsNs1712),
  polynomialRingsDef_118 (a, n, w) c = true → ∀ (K : Type) [Field K] [CharZero K] (x : ℕ → K),
    (AlgebraicIndependent ℚ fun i : Fin (a + n) => x i) → (SearchProcedure.coeff_le_lem_2 (a + n) w).val x = 0 →
    (gen fun i : Fin (a + n + 1) => x i) = ⊤ → let g := G (Encodable.encode c)
      ∃ J ≤ g, ∃ A : Fin J → SchemesCurvesNs632 (fun i : Fin a => x i) n, IsArtinGaloisExistsPred A ∧ ∀ j, (A j).s ≤ g ∧
        (∀ i, QuotOfSize g (fun i : Fin (a + n + 1) => x i) ((A j).x i)) ∧ (∀ i, Bounded2 g ((A j).ρ i)) ∧
          Bounded2 g (A j).inv
def IsArtinGaloisLePred168 (G : ℕ → ℕ) : Prop := ∀ (g a n : ℕ) (w : List SearchProcedure), a + n + w.length ≤ g →
  (∀ p ∈ w, p.length ≤ 2 ^ g ∧ ∀ m ∈ p, m.2.length ≤ g ∧ ∀ i ∈ m.2, i ≤ g) → Encodable.encode (a, n, w) ≤ G g
def SumStruct170 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ)
  (y : Fin 0 → K) (A : SchemesCurvesNs632 y n), HasTrdeg k K n → IsIdealPrimeSumExistsPred n (Algebra.adjoin k (Set.range A.x)) ∧
    ∀ q, ∀ z ∈ IsIdealAbsPrimeExistsPred (Algebra.adjoin k (Set.range A.x)) q, ∃ c : Fin n → K,
      (∀ i, c i ∈ IsIdealAbsPrimeExistsPred (Algebra.adjoin k (Set.range A.x)) q) ∧
        KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (A.x (.inl i))

def BigDivisorial (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) {n : ℕ} (t : Fin n → K)
    (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → PluriForm k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD k n t : PluriForm k K n m)
  IndependentRatios k n m ω ∧ ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)
def BombieriLangWith (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : PolynomialRingsNs1224 k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.SchemesCurvesStruct8),
    let w := IsCardAbsSumLePred2 V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, AlgOfSize g t (w o)) →
      (∀ i, QuotOfSize g w (f i)) → BigDivisorial k m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.IsWittSubspacePropPred52 x → x b ≠ 0 →
        (Exceptional (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def SchemesCurvesNs148 : Prop := SchemesCurvesStruct88 → PolynomialRingsStruct268
def IsArtinGaloisEqPred1366 : Prop := IsMvpolyPolyDerivIffPred → PolynomialRingsStruct268 → IsPolynomialRingsExistsPred194
def IsArtinGaloisEqPred1596 : Prop := IsMvpolyPolyDerivIffPred → ∀ G G', Lift G G' → IsArtinGaloisExistsPred480 G'
def IsArtinGaloisEqPred758 : Prop := ∀ G G', Lift G G' → IsArtinGaloisLePred168 G'
def IsArtinGaloisLePred186 : Prop := V.AbelianHeightsStruct214 → IsMvpolyPolyDerivIffPred → ∀ h G G', Lift G G' → (∀ b, sumDef_120 h b ≤ G b) →
  PolynomialRingsNs10.CoreArithmeticNs134 G → Field.IsMvpolyPolyDerivExistsPred16 G → IsArtinGaloisLePred168 G → IsArtinGaloisExistsPred480 G → IsCardExistsPred110 G'
def IsArtinGaloisEqPred440 : Prop := SchemesCurvesStruct278 → SchemesCurvesStruct112 → MatrixDetInjStruct2 → SumStruct170 →
  PrimeStruct98 → PrimeSumStruct6 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsCardExistsPred110 G →
    PolynomialRingsNs264.LangVojtaWith G → BombieriLangWith G'
def IsArtinGaloisEqPred1084 : Prop := ∀ G, BombieriLangWith G → BombieriLang

def IsComputableEqPred68 (h : IsPolynomialRingsExistsPred194) : Prop :=
  Computable (mvpolyPolyDef_54 h) ∧ IsCardExistsPred110 (mvpolyPolyDef_54 h) ∧ BombieriLangWith (mvpolyPolyDef_54 h)

end Arithmetic2.V.SchemeSetting
