import Proofs.ArtinGalois.ConeConvexMeasureNs108
import Proofs.ArtinGalois.ConePlace

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open MvPolynomial NumberField Height Module Real Arithmetic2.V.EffectiveForm PolynomialRingsNs966 MatrixLinearNs110

def CoreArithmeticNs2252.ConvexMeasureNs16 {n : ℕ} (X : CoreArithmeticNs2252 n) {E : Type} [Field E] (val : X.K → E) (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] (ρ : E →+* L) (x : L), AlgOfSize s (ρ ∘ val ∘ X.τ) x → ∃ a, AlgOfSize s X.τ a ∧ ρ (val a) = x

namespace System
variable (Q : System) {n : ℕ} (X : CoreArithmeticNs2252 n)

def SchemesCurvesNs180 (s : ℕ) (x : Fin Q.N → X.K) : Prop := Q.PolynomialRingsNs10 s ∧ CoreArithmeticNs2844 s X.τ ∧ Q.IsMvpolyPolyPropPred X s x ∧ ∀ z ∈ Q.forms x,
  X.ConvexMeasureNs1988 s z.2 ∧ ∀ p ∈ Q.matrix_linear_eq_lem_10600, ∃ a, AlgOfSize s X.τ a ∧ a ^ Q.wt p = z.2 p

def AbelianHeightsNs520 (x : Fin Q.N → X.K) (s m j L : ℕ) (f : X.K) : Prop := ∀ p, ∀ a ≠ (0 : X.K), Q.pow x p ≠ 0 →
  AlgOfSize s X.τ a → (∀ (r : ℕ) (t : Fin r → X.K), X.ConvexMeasureNs1988 s t → (∀ O, SchemesCurvesSchemeNs O t → Q.Below x O a) →
    X.CoreArithmeticNs2582 t m (Q.pow x p ^ L * a ^ j * f)) ∧ ∀ z ∈ Q.forms x, ∀ l, aeval (Q.tensorLiouvilleDef_6 a⁻¹ z.2) (Q.δ z.1 l) ≠ 0 →
      ∃ (Y : CoreArithmeticNs2252 n) (ι : Y.K →+* X.K) (x' z' : Fin Q.N → Y.K) (b : Y.K), Q.IsArtinGaloisPropPred8 ι x a z l x' z' ∧
        gen (Fin.append x' z') = ⊤ ∧ ι b = Q.pow x p ^ L * a ^ j * f ∧
          Y.IsValExistsPred52 (Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z') m b

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

def IsFinPlaceGaloisExistsPred (x : Fin Q.N → F) (x' : Fin Q.N → E) : Prop := Q.IsWittSubspacePropPred52 x' ∧ Q.CombinatoricsGraphNs2 x' ∧
  ∃ (E₁ : Type) (_ : Field E₁) (_ : NumberField E₁) (_ : Algebra F E₁) (_ : Algebra E E₁) (_ : IsScalarTower F E E₁)
    (_ : IsGalois F E₁) (ν : E₁), ν ≠ 0 ∧ algebraMap F E₁ ∘ x = Q.tensorLiouvilleDef_6 ν (algebraMap E E₁ ∘ x')

variable (F) in
def ArtinGaloisNs3078 (x : Fin Q.N → E) (v : FinitePlace E) : Prop := ∃ z ∈ Q.forms x, ∃ p ∈ Q.matrix_linear_eq_lem_10600, z.2 p ≠ 0 ∧
  ∀ a, a ^ Q.wt p = z.2 p → (∀ p', v (Q.tensorLiouvilleDef_6 a⁻¹ z.2 p') ≤ 1) ∧ (∃ l, v (aeval (Q.tensorLiouvilleDef_6 a⁻¹ z.2) (Q.δ z.1 l)) = 1) ∧
    IsFinPlaceExistsPred10 F v (Set.range (Fin.append (Q.tensorLiouvilleDef_6 a⁻¹ x) (Q.tensorLiouvilleDef_6 a⁻¹ z.2)))

def IsInfPlaceFinPlaceAbsExistsPred (x : Fin Q.N → E) (h : ℝ) : Prop := ∃ (a : InfinitePlace E → E) (b : FinitePlace E → E),
  (∀ v, Q.WittSubspaceWeightNs2 x v.1 (a v)) ∧ (∀ v, Q.WittSubspaceWeightNs2 x v.1 (b v)) ∧ {v : FinitePlace E | v (b v) ≠ 1}.Finite ∧
    ∑ v : InfinitePlace E, v.mult * log (v (a v)) + ∑ᶠ v : FinitePlace E, log (v (b v)) ≤ h

end System

def IsFinPlaceEqPred : Prop := ∀ (Q : System) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (x : Fin Q.N → F) (x' : Fin Q.N → E) (S : Set (FinitePlace F)), Q.CoreArithmeticNs134 → Q.IsFinPlaceGaloisExistsPred x x' → Q.AbsStruct18 x S →
    ∀ v ∉ InjSurjStruct E S, v (Q.W : E) = 1 → Q.ArtinGaloisNs3078 F x' v

def IsFinrankExistsPred124 : Prop := ∀ (Q : System) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (x : Fin Q.N → F) (x' : Fin Q.N → E) (h : ℝ), Q.CoreArithmeticNs134 → Q.IsFinPlaceGaloisExistsPred x x' → Q.IsInfPlaceFinPlaceAbsExistsPred x' (finrank F E * h) →
    ∃ (E₁ : Type) (_ : Field E₁) (_ : NumberField E₁) (_ : Algebra F E₁), Q.IsInfPlaceFinPlaceAbsExistsPred (algebraMap F E₁ ∘ x) (finrank F E₁ * h)

def IsWittSubspaceExistsPred246 : Prop := ∀ (n : ℕ) (K E : Type) [Field K] [CharZero K] [Field E] [CharZero E] [IsAlgClosed E]
  (τ : Fin n → K) (t : Fin n → E), AlgebraicIndependent ℚ τ → ∃ z : ArtinGaloisDefsNs6 K E, (∀ l, τ l ∈ z.A ∧ z.val (τ l) = t l) ∧
    ∀ e, ¬ Exceptional e t → ∀ f, AlgOfSize e τ f → f ∈ z.A

variable (G G' : ℕ → ℕ)

def ArtinGaloisStruct378 : Prop := ∀ (g N : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin N → F), N ≤ g →
  ∃ (s n : ℕ) (T : Fin n → Fin N), g ≤ s ∧ n ≤ N ∧ G^[99] s ≤ G' g ∧ ¬ Exceptional (G^[99] s) (y ∘ T) ∧
    ∀ p, AlgOfSize s (y ∘ T) (y p)

def MvpolyPolyStruct124 : Prop := ∀ (s e n : ℕ) (F : Type) [Field F] [NumberField F] (t : Fin n → F), n < s → s ≤ e →
  ¬ Exceptional (G e) t → ∃ (X : CoreArithmeticNs2252 n) (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (z : ArtinGaloisDefsNs6 X.K E),
    IsGalois F E ∧ finrank F E ≤ G s ∧ X.Over z F (G s) ∧ X.ArtinGaloisNs1996 z e ∧ z.val ∘ X.τ = algebraMap F E ∘ t ∧
      X.ConvexMeasureNs16 id s ∧ X.ConvexMeasureNs16 z.val s

def IsMvpolyPolyDerivExistsPred8 : Prop := ∀ (s n : ℕ) (Q : System) (L : Type) [Field L] [CharZero L] (t : Fin n → L) (x : Fin Q.N → L),
  Q.PolynomialRingsNs10 s → Q.CoreArithmeticNs134 → n ≤ s → Q.IsWittSubspacePropPred52 x → (∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, Bounded2 s P ∧
    aeval (fun o : Option (Fin n) => o.elim (x p) t) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (x p) t) (pderiv none P) ≠ 0) →
    ∀ S b, Q.CoreArithmeticNs3540 x S b → ∀ l, AlgOfSize (G s) t (b l)

def IsNcardExistsPred34 : Prop := ∀ s : ℕ, ∃ s₁, s < s₁ ∧ s₁ ≤ G s ∧ ∀ (n : ℕ) (Q : System) (X : CoreArithmeticNs2252 n) (E : Type) [Field E]
  [CharZero E] (z : ArtinGaloisDefsNs6 X.K E) (x : Fin Q.N → X.K), Q.PolynomialRingsNs10 s → Q.CoreArithmeticNs134 → n ≤ s → X.ConvexMeasureNs1988 s x → X.ArtinGaloisNs1996 z (G s) →
  X.ConvexMeasureNs16 id s₁ → X.ConvexMeasureNs16 z.val s₁ → Q.IsWittSubspacePropPred52 (z.val ∘ x) → Q.IsWittSubspacePropPred52 x ∧ Q.CombinatoricsGraphNs2 x ∧ Q.CombinatoricsGraphNs2 (z.val ∘ x) ∧
    (Q.forms x).encard ≤ G s ∧ Q.forms (z.val ∘ x) = (fun w => (w.1, z.val ∘ w.2)) '' Q.forms x ∧
      ∀ w ∈ Q.forms x, X.ConvexMeasureNs1988 s₁ w.2 ∧ ∀ p ∈ Q.matrix_linear_eq_lem_10600, ∃ a, AlgOfSize s₁ X.τ a ∧ a ^ Q.wt p = w.2 p

def IsConvexMeasureExistsPred10 : Prop := ∀ (s e n : ℕ) (Q : System) (F : Type) [Field F] [NumberField F] (x : Fin Q.N → F)
  (p₀ : Fin Q.N) (T : Fin n → Fin Q.N), Q.PolynomialRingsNs10 s → Q.CoreArithmeticNs134 → Q.IsWittSubspacePropPred52 x → 0 < Q.wt p₀ → x p₀ ≠ 0 → n ≤ s → s ≤ e →
  (¬ Exceptional (G e) fun l => Q.pow x (T l) / Q.pow x p₀) →
  (∀ p, AlgOfSize s (fun l => Q.pow x (T l) / Q.pow x p₀) (Q.pow x p / Q.pow x p₀)) →
  ∃ (X : CoreArithmeticNs2252 n) (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (z : ArtinGaloisDefsNs6 X.K E) (x' : Fin Q.N → X.K),
    IsGalois F E ∧ finrank F E ≤ G s ∧ X.Over z F (G s) ∧ X.ArtinGaloisNs1996 z e ∧ Q.SchemesCurvesNs180 X (G s) x' ∧
      Q.IsFinPlaceGaloisExistsPred x (z.val ∘ x') ∧ Q.forms (z.val ∘ x') = (fun w => (w.1, z.val ∘ w.2)) '' Q.forms x'

def IsWittSubspaceExistsPred116 : Prop := ∀ (s n : ℕ) (Q : System) (X : CoreArithmeticNs2252 n) (x : Fin Q.N → X.K) (Γ : Type) [LinearOrder Γ]
  (v : X.K → Γ), Q.CoreArithmeticNs134 → Q.SchemesCurvesNs180 X s x → ∃ (a : X.K) (r : ℕ) (c : Fin r → X.K), a ≠ 0 ∧ AlgOfSize s X.τ a ∧
    X.ConvexMeasureNs1988 s c ∧ (X.ConvexMeasureNs1988 (G s) fun i => a / c i) ∧ (∀ i, c i ≠ 0 ∧ v a ≤ v (c i)) ∧
    (∀ O, (SchemesCurvesSchemeNs O fun i => a / c i) → Q.Below x O a) ∧ ∃ z ∈ Q.forms x, ∀ p ∈ Q.matrix_linear_eq_lem_10600, z.2 p = 0 ∨
      ∃ a', AlgOfSize s X.τ a' ∧ a' ^ Q.wt p = z.2 p ∧ v a' ≤ v a

def IsWittSubspaceExistsPred28 : Prop := ∀ (s n : ℕ) (Q : System) (X : CoreArithmeticNs2252 n) (x : Fin Q.N → X.K), Q.CoreArithmeticNs134 → Q.WittSubspaceWeightsNs4 → Q.SchemesCurvesNs180 X s x →
  ∃ (m j L : ℕ) (f : X.K), 0 < m ∧ 0 < j ∧ 0 < L ∧ m + j + L ≤ G s ∧ s * m ≤ (s + 1) * j ∧ f ≠ 0 ∧
    AlgOfSize (G s) X.τ f ∧ Q.AbelianHeightsNs520 X x s m j L f

def IsInfPlaceExistsPred2 : Prop := ∀ s : ℕ, ∃ s₁, s ≤ s₁ ∧ s₁ ≤ G s ∧ ∀ (s₂ n m j L : ℕ) (Q : System) (X : CoreArithmeticNs2252 n) (F E : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (z : ArtinGaloisDefsNs6 X.K E) (x : Fin Q.N → X.K) (f : X.K)
  (p : Fin Q.N), Q.CoreArithmeticNs134 → Q.SchemesCurvesNs180 X s x → Q.AbelianHeightsNs520 X x s₁ m j L f → s₁ + j + L ≤ s₂ → f ≠ 0 → AlgOfSize s₂ X.τ f →
  X.ArtinGaloisNs1996 z (G s₂) → Q.forms (z.val ∘ x) = (fun w => (w.1, z.val ∘ w.2)) '' Q.forms x → Q.pow x p ≠ 0 →
    (∀ v : InfinitePlace E, ∃ a, AlgOfSize s X.τ a ∧ Q.WittSubspaceWeightNs2 (z.val ∘ x) v.1 (z.val a) ∧
      X.ArtinGaloisNs1958 X.CoreArithmeticNs2582 z.val (.inl v) (G s₂) m (Q.pow x p ^ L * a ^ j * f)) ∧ ∀ v : FinitePlace E,
    (∃ a, AlgOfSize s X.τ a ∧ Q.WittSubspaceWeightNs2 (z.val ∘ x) v.1 (z.val a) ∧
      X.ArtinGaloisNs1958 X.CoreArithmeticNs2582 z.val (.inr v) (G s₂) m (Q.pow x p ^ L * a ^ j * f)) ∧ (Q.ArtinGaloisNs3078 F (z.val ∘ x) v →
    ∃ a, AlgOfSize s X.τ a ∧ Q.WittSubspaceWeightNs2 (z.val ∘ x) v.1 (z.val a) ∧ X.IsSubmoduleNeZeroPred4 z F v (G s₂) m (Q.pow x p ^ L * a ^ j * f))

def IsFinPlaceGaloisFinrankLePred : Prop := ∀ (s n : ℕ) (Q : System) (X : CoreArithmeticNs2252 n) (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E] [IsGalois F E] (z : ArtinGaloisDefsNs6 X.K E) (x : Fin Q.N → X.K) (S : Set (FinitePlace F)), Q.CoreArithmeticNs134 →
  Q.WittSubspaceWeightsNs4 → Q.SchemesCurvesNs180 X s x → X.Over z F s → finrank ℚ E ≤ s → X.ArtinGaloisNs1996 z (G s) → S.Finite →
  Q.forms (z.val ∘ x) = (fun w => (w.1, z.val ∘ w.2)) '' Q.forms x →
  (∀ v ∉ InjSurjStruct E S, v (Q.W : E) = 1 → Q.ArtinGaloisNs3078 F (z.val ∘ x) v) →
    Q.IsInfPlaceFinPlaceAbsExistsPred (z.val ∘ x) (finrank F E * ((1 + 1 / (s + 1)) * (primeSum S + log |(discr F : ℝ)|) + G s))

def IsWittSubspaceEqPred286 : Prop := FinPlaceInjStruct4 → PolynomialRingsStruct76 → CoreArithmeticNs102 → PolyFinPlaceDerivStruct → IsFinPlaceEqPred
def IsWittSubspaceEqPred550 : Prop := WittSubspaceNs188 → FinPlaceInjStruct4 → PolynomialRingsStruct76 → CoreArithmeticNs102 → IsFinrankExistsPred124
def IsWittSubspaceEqPred144 : Prop := ∀ G, CoreArithmeticNs3170 G → ArtinGaloisStruct378 G (jump G)
def IsWittSubspaceEqPred1354 : Prop := V.MatrixLinearNs2526.PolynomialRingsStruct130 → V.MatrixLinearNs2526.PolynomialRingsStruct226 → IsWittSubspaceExistsPred246 → ∀ G G', Lift G G' →
  PolynomialRingsNs10.CoreArithmeticNs134 G → NcardAbsStruct10 G → SchemesCurvesNs258 G → MvpolyPolyStruct124 G'
def IsWittSubspaceEqPred510 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsMvpolyPolyDerivExistsPred8 G'
def IsWittSubspaceEqPred828 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → NcardAbsStruct10 G → SchemesCurvesNs258 G → IsMvpolyPolyDerivExistsPred8 G → IsNcardExistsPred34 G'
def ArtinGaloisNs198 : Prop := PolynomialRingsStruct76 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → SchemesCurvesNs258 G → MvpolyPolyStruct124 G →
  IsNcardExistsPred34 G → IsConvexMeasureExistsPred10 G'
def IsWittSubspaceEqPred1284 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsWittSubspaceExistsPred116 G'
def IsWittSubspaceEqPred418 : Prop := IsPolynomialRingsIffPred32 → PolynomialRingsStruct76 → IsArtinGaloisExistsPred208 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsPolynomialRingsEqPred1676 G →
  IsWittSubspaceExistsPred116 G → IsPolynomialRingsExistsPred74 G → IsWittSubspaceExistsPred28 G'
def IsWittSubspaceEqPred394 : Prop := IsPolynomialRingsIffPred32 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → SchemesCurvesNs258 G → IsWittSubspaceExistsPred116 G → IsInfPlaceExistsPred2 G'
def IsWittSubspaceEqPred844 : Prop := WittSubspaceNs188 → FinPlaceInjStruct4 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → NcardAbsStruct10 G → SchemesCurvesNs258 G →
  IsWittSubspaceExistsPred28 G → IsInfPlaceExistsPred2 G → IsFinPlaceGaloisFinrankExistsPred G → IsFinPlaceGaloisFinrankLePred G'
def IsWittSubspaceEqPred1136 : Prop := FinPlaceInjStruct4 → IsFinPlaceEqPred → IsFinrankExistsPred124 → ∀ G G', CoreArithmeticNs3170 G → ArtinGaloisStruct378 G G' →
  IsConvexMeasureExistsPred10 G → IsFinPlaceGaloisFinrankLePred G → IsArtinGaloisEqPred2244 G'

end Arithmetic2.MilnorWood.Cone
