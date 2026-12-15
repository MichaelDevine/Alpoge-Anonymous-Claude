import Proofs.PolynomialRings.MatrixLinearNs1998InjTypeclass
import Proofs.ArtinGalois.EffectiveFormDerivCoeffAbs

noncomputable section

open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998

namespace SmoothHypersurfaces.EffectiveForm

def IsFinrankLePred56 : Prop := (∀ Γ P Q, PolynomialRingsNs1076 Γ P → PolynomialRingsNs1076 Γ Q → (PolynomialRingsNs1076 Γ fun a => P a ∨ Q a) ∧ PolynomialRingsNs1076 Γ fun a => P a → Q a) ∧
  (∀ Γ F G, WittSubspaceNs282 Γ F → WittSubspaceNs282 Γ G → (WittSubspaceNs282 Γ fun a => (F a)⁻¹) ∧ WittSubspaceNs282 Γ fun a => F a / G a) ∧
  (IsPolynomialRingsEqPred1400 fun Γ ι _ _ => (∀ P : ∀ a, ι a → Prop, (PolynomialRingsNs1076 (Γ.primeDef_258 ι) fun z => P z.1 z.2) → PolynomialRingsNs1076 Γ fun a => ∃ i, P a i) ∧
    ∀ P : ∀ a, (ι a → ℂ) → Prop, (PolynomialRingsNs1076 (Γ.polynomialRingsDef_562 ι) fun z => P z.1 z.2) → PolynomialRingsNs1076 Γ fun a => ∃ x, P a x) ∧
  ∀ (Γ : CoreArithmeticNs2664) (p : Γ.α → ℕ) (M : ∀ a, Fin (p a) × Fin (p a) → ℂ), PolynomialRingsNs1072 Γ p → IsPolynomialRingsEqPred490 Γ M →
    WittSubspaceNs282 Γ fun a => (Matrix.of fun i j => M a (i, j)).det

def IsPolynomialRingsEqPred574 : Prop := IsPolynomialRingsEqPred1400 fun Γ ι _ _ => ∀ (b : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (t : Γ.α → ℂ), PolynomialRingsNs1072 Γ b → IsPolynomialRingsEqPred490 Γ y → WittSubspaceNs282 Γ t →
  (PolynomialRingsNs1076 Γ fun a => Val (b a) (y a) (t a)) ∧ (PolynomialRingsNs1076 Γ fun a => IsArtinGaloisExistsPred460 (b a) (y a) (t a)) ∧ PolynomialRingsNs1076 Γ fun a => WittSubspaceNs1056 (b a) (y a) (t a)

def IsPolynomialRingsEqPred82 : Prop := IsPolynomialRingsEqPred1400 fun Γ ι _ _ => ∀ (b : Γ.α → ℕ) (y : ∀ a, ι a → ℂ), PolynomialRingsNs1072 Γ b → IsPolynomialRingsEqPred490 Γ y →
  (PolynomialRingsNs1076 Γ fun a => WittSubspaceNs64 (b a) (y a)) ∧ ∀ (t : Γ.α → ℂ) (v : ∀ a, ι a → ℂ), WittSubspaceNs282 Γ t → IsPolynomialRingsEqPred490 Γ v →
    PolynomialRingsNs1076 Γ fun a => ComplexAnalyticNs2 (b a) (y a) (t a) (v a)

def IsPolynomialRingsEqPred924 : Prop := IsPolynomialRingsEqPred1400 fun Γ ι _ _ => ∀ (κ : Γ.α → Type) [∀ a, InjTypeclass (κ a)] [∀ a, Fintype (κ a)] (b c : Γ.α → ℕ)
  (y : ∀ a, ι a → ℂ) (h h' : ∀ a, Fin (c a) → κ a → ℂ), SchemesCurvesNs588 Γ κ → PolynomialRingsNs1072 Γ b → PolynomialRingsNs1072 Γ c → IsPolynomialRingsEqPred490 Γ y →
  (IsPolynomialRingsEqPred490 Γ fun a (q : Fin (c a) × κ a) => h a q.1 q.2) → (IsPolynomialRingsEqPred490 Γ fun a (q : Fin (c a) × κ a) => h' a q.1 q.2) →
    PolynomialRingsNs1076 Γ fun a => CoreArithmeticNs1474 (b a) (y a) (h a) (h' a)

def IsPolynomialRingsEqPred1236 : Prop := IsPolynomialRingsEqPred1400 fun Γ ι _ _ => ∀ (E b p : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (τ : ∀ a, Fin (p a) → ℂ), PolynomialRingsNs1072 Γ E → PolynomialRingsNs1072 Γ b →
  PolynomialRingsNs1072 Γ p → IsPolynomialRingsEqPred490 Γ y → IsPolynomialRingsEqPred490 Γ τ → PolynomialRingsNs1076 Γ fun a => IsArtinGaloisExistsPred86 (E a) (b a) (y a) (τ a)

def IsPolynomialRingsEqPred1492 : Prop := ∀ (Γ : CoreArithmeticNs2664) (n d N : Γ.α → ℕ) (y : ∀ a, MatrixLinearNs1568 (n a) (d a) (N a) → ℂ), PolynomialRingsNs1072 Γ n → PolynomialRingsNs1072 Γ d → PolynomialRingsNs1072 Γ N → IsPolynomialRingsEqPred490 Γ y →
  (SchemesCurvesNs588 Γ fun a => MatrixLinearNs1568 (n a) (d a) (N a)) ∧ (CoreArithmeticNs1462 Γ fun a => mvpolyPolySumDef_66 (y a)) ∧ PolynomialRingsNs1076 Γ fun a => ArtinGaloisNs1422 (y a)

def IsMvpolyPolyEqPred90 : Prop := IsPolynomialRingsEqPred1400 fun Γ ι _ _ => ∀ (E b n : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (F : ∀ a, MvPolynomial (Fin (n a)) ℂ),
  PolynomialRingsNs1072 Γ E → PolynomialRingsNs1072 Γ b → PolynomialRingsNs1072 Γ n → IsPolynomialRingsEqPred490 Γ y → CoreArithmeticNs1462 Γ F → PolynomialRingsNs1076 Γ fun a => IsMatrixCoeffMvpolyExistsPred (E a) (b a) (F a) (y a)

structure CoreArithmeticStruct372 : Prop where
  CoreArithmeticNs3418 : ArtinGaloisNs206 → IsFinrankLePred56
  CoreArithmeticNs1878 : ArtinGaloisNs206 → IsFinrankLePred56 → IsPolynomialRingsEqPred574
  IsValProdExistsPred : ArtinGaloisNs206 → IsFinrankLePred56 → IsPolynomialRingsEqPred82
  CoreArithmeticNs3668 : ArtinGaloisNs206 → IsFinrankLePred56 → IsPolynomialRingsEqPred574 → IsPolynomialRingsEqPred924
  CoreArithmeticNs1234 : ArtinGaloisNs206 → IsFinrankLePred56 → IsPolynomialRingsEqPred574 → IsPolynomialRingsEqPred82 → IsPolynomialRingsEqPred924 → IsPolynomialRingsEqPred1236
  MatrixLinearNs2578 : ArtinGaloisNs206 → IsFinrankLePred56 → IsPolynomialRingsEqPred1492
  PolynomialRingsNs220 : ArtinGaloisNs206 → IsFinrankLePred56 → IsMvpolyPolyEqPred100 → IsPolynomialRingsEqPred574 → IsPolynomialRingsEqPred1236 → IsMvpolyPolyEqPred90
  ConvexMeasureNs988 : IsPolynomialRingsEqPred1598 → ArtinGaloisNs206 → IsComputableMonoExistsPred4 → IsFinrankLePred56 → IsPolynomialRingsEqPred1492 → IsMvpolyPolyEqPred90 → CompleteVarieties → ArtinGaloisNs50

theorem matrix_linear_prop_lem_2180 (matrixLinearDef_900 : IsPolynomialRingsEqPred1598) (k : ArtinGaloisNs206) (s : IsComputableMonoExistsPred4) (q : CoreArithmeticStruct372) (l : PolynomialRingsStruct118) (ce : ConvexMeasureNs20) (ch : IsLogHeightDiscrFinrankExistsPred8) (artin_galois_mem_lem_526 : PolynomialRingsNs368)
    (artin_galois_le_lem_2234 : IsMvpolyPolyEqPred100) (gi : IsMvpolyPolyCoeffIffPred12) (complexAnalyticDef_42 : IsPolynomialRingsEqPred1062) (absDef_184 : PrimeSpectrumIdealValStruct2) (sh : LogHeightFinrankLogStruct) (matrixDef_726 : IsMvpolyPolyCoeffLePred22) (mvpolyPolyIdealDef_142 : WittSubspaceNs276)
    (ta : NormAbsStruct2) : IsMvpolyPolyPrimeSpectrumExistsPred ∧ MatrixLinearNs1456 ∧ Szpiro ∧ Count2 :=
  have m := q.CoreArithmeticNs3418 k
  have v := q.CoreArithmeticNs1878 k m
  have sz := l.ArtinGaloisNs674 l.C1
  have polynomial_rings_eq_lem_2330 := q.ConvexMeasureNs988 matrixLinearDef_900 k s m (q.MatrixLinearNs2578 k m) (q.PolynomialRingsNs220 k m artin_galois_le_lem_2234 v (q.CoreArithmeticNs1234 k m v (q.IsValProdExistsPred k m) (q.CoreArithmeticNs3668 k m v)))
    (l.ArtinGaloisNs714 artin_galois_le_lem_2234 artin_galois_mem_lem_526 sz l.MatrixLinearNs1582 (l.PolynomialRingsNs2174 sz (l.PolynomialRingsNs2338 l.C1) ce) l.ArtinGaloisNs1898)
  have el := l.D2 l.C0 l.D1
  have ge := l.CoreArithmeticNs3312 l.C0 l.CoreArithmeticNs646 artin_galois_le_lem_2234 sh l.MatrixLinearNs1582 l.ArtinGaloisNs1898 polynomial_rings_eq_lem_2330 ch el (l.MatrixLinearNs238 artin_galois_le_lem_2234 gi l.ArtinGaloisNs1898) (l.PolynomialRingsNs1000 l.C0 l.CoreArithmeticNs646 l.C1)
  have matrix_linear_le_lem_2088 := l.PolynomialRingsNs1746 l.C0 l.CoreArithmeticNs646 el artin_galois_le_lem_2234 absDef_184
  have matrix_linear_eq_lem_12402 := l.PolynomialRingsNs148 l.C0 artin_galois_le_lem_2234
  have matrix_linear_prop_lem_1706 := l.ArtinGaloisNs1332
  have matrix_eq_lem_2602 := l.PolynomialRingsNs1100 l.C0 l.CoreArithmeticNs646 artin_galois_le_lem_2234 absDef_184 sh matrix_linear_le_lem_2088 matrixDef_726 matrix_linear_eq_lem_12402 (l.ArtinGaloisNs1950 l.C0 l.CoreArithmeticNs646 absDef_184 matrix_linear_prop_lem_1706 mvpolyPolyIdealDef_142 ta) ge
  have sp := l.AbelianHeightsNs376 l.C0 l.CoreArithmeticNs646 complexAnalyticDef_42 artin_galois_le_lem_2234 gi absDef_184 sh (l.val_fld_1580 l.C0 l.CoreArithmeticNs646) matrix_eq_lem_2602
  ⟨l.val_fld_6230 l.C0 l.CoreArithmeticNs646 artin_galois_le_lem_2234 absDef_184 sh matrix_eq_lem_2602, l.PolynomialRingsNs1610 l.C0 l.CoreArithmeticNs646 artin_galois_le_lem_2234 absDef_184 matrix_linear_le_lem_2088 matrixDef_726 matrix_linear_eq_lem_12402 matrix_linear_prop_lem_1706 matrix_eq_lem_2602, sp, l.PolynomialRingsNs440 l.C0 (l.CoreArithmeticNs1336 sh) sp⟩

end SmoothHypersurfaces.EffectiveForm
