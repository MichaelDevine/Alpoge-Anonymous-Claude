import Proofs.CoreArithmetic.EffectiveFormArtinGaloisNs2132
import Proofs.CoreArithmetic.ParshinCoreArithmeticNs190
import Proofs.WittSubspace.WittSubspaceNs958CoreArithmetic90
import Proofs.SchemesCurves.WittSubspaceLawsNs2PolynomialRingsStruct232
import Proofs.MatrixLinear.AbelianHeightsNs112MatrixLinearLe
import Proofs.ArtinGalois.Data2ArtinGalois50
import Proofs.WittSubspace.WittSubspaceNs2FinPlaceFinrankPart2
import Proofs.WittSubspace.WittSubspaceLawsNs2FinPlaceIdeal

noncomputable section

set_option linter.unusedVariables false

namespace Arithmetic2.Parshin

open EffectiveForm

section
open Module NumberField MvPolynomial

def IsMvpolyPolyFinrankExistsPred90 : Prop := ∃ c : ℕ × ℕ × ℕ × ArtinGaloisNs2132 → ℕ, ArtinGaloisNs2378 c ∧
  ∀ (ι : Type) [Fintype ι] (A : Finset (MvPolynomial ι ℤ)) (d : ℕ) (ε : ℝ), 0 < ε → ∀ a : ℕ, (∀ p ∈ A, linear_recurrence_exists_of_abs_lem p ≤ a) →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ n, ∀ p ∈ Z n, linear_recurrence_exists_of_abs_lem p ≤ c (Fintype.card ι, d, a, expDef_4 ε)) ∧ ∀ (E : Type) [Field E] [NumberField E] (x : ι → E),
    finrank ℚ E ≤ d → (∀ l, x l ≠ 0) → ∃ (s : ℕ) (u : Fin s → ι → E),
      (∀ a, ∀ p ∈ A, aeval x p = 0 → ∑ l, u a l * aeval x (pderiv l p) = 0) ∧
      (∀ n ≤ d, ∀ T : Fin n → ι, (∃ p ∈ Z n, aeval (x ∘ T) p = 0) ∨ LinearIndependent E fun t a => u a (T t)) ∧
      (∀ (φ : E →+* E) l l', φ (x l) = x l' → ∀ a, φ (u a l) = u a l') ∧
      (∀ (v : InfinitePlace E) a l, v (u a l / x l) ≤ Real.exp (ε * ∑ l, Height.logHeight₁ (x l))) ∧
      ∀ q : Nat.Primes, ∃ ρ : Fin s → ℚ, (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ w : FinitePlace E,
        w ((q : ℕ) : E) < 1 → ∀ l, ∃ c : E, w c ≤ 1 ∧ (w (x l) = 1 → w c < 1) ∧ ∀ a, w (u a l / x l - c * ρ a) ≤ 1

end

section
open Module NumberField SmoothCurve

def IsMvpolyPolyFinrankExistsPred86 : Prop := ∃ (c : ℕ × ℕ → ℕ) (c' : ℕ × ℕ → ℝ), ArtinGaloisNs2378 c ∧ ArtinGaloisNs2378 c' ∧ ∀ g d : ℕ, 2 ≤ g → ∃ (n : ℕ) (A : ℝ),
  n = c (g, d) ∧ A = c' (g, d) ∧ ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) S, finrank ℚ F ≤ d →
    C.genus = g → C.IsPolyPrimeSpectrumIdealMemPred S → ∃ z : Fin 2 → C.field, ∃ G : MvPolynomial (Fin 2) F,
      MatrixLinearNs1476 n z G ∧ logHeightSuppCoeffDef G ≤ bound S A A A

end

namespace WittSubspaceNs2
section
open Module NumberField DynamicalSetting MvPolynomial
open scoped Classical

def IsInfPlaceFinrankExpExistsPred : Prop := ∃ c : ℕ → ℝ, ArtinGaloisNs2378 c ∧
  ∀ d : ℕ, ∃ C : ℝ, C = c d ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∃ ω : Basis (Fin (finrank ℚ F)) ℚ F, ∀ i, IsIntegral ℤ (ω i) ∧
    ∀ v : InfinitePlace F, v (ω i) ≤ Real.exp (C * (IsSumLtPred F + 1))

def IsInfPlaceFinPlaceFinrankExistsPred8 : Prop := ∃ c : ℕ → ℝ, ArtinGaloisNs2378 c ∧
  ∀ d : ℕ, ∃ C : ℝ, C = c d ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (S : Finset (FinitePlace F)) (t : FinitePlace F → F) (Q : ℕ), Q ≠ 0 → (∀ l ∈ S, l (t l) ≤ 1) →
    ∃ z : F, (∀ l : FinitePlace F, l z ≤ 1) ∧ (∀ l ∈ S, l (z - t l) ≤ l Q) ∧
      ∀ v : InfinitePlace F, v z ≤ Q * Real.exp (C * (IsSumLtPred F + 1))

def IsFinPlaceFinrankExpExistsPred : Prop := ∃ c : ℕ → ℝ, ArtinGaloisNs2378 c ∧
  ∀ d : ℕ, ∃ C : ℝ, C = c d ∧ 0 ≤ C ∧ FinPlaceStruct2 fun F _ _ _ => finrank ℚ F ≤ d → ∀ (ι : Type) [Finite ι]
  (S : Finset (FinitePlace F)) (t : FinitePlace F → ι → F) (κ : FinitePlace F → ℝ),
  (∀ l ∈ S, 0 ≤ κ l ∧ ∀ i, l (t l i) ≤ Real.exp (κ l)) → ∃ z : ι → F,
    (∀ l ∈ S, ∀ i, l (z i - t l i) < Real.exp (-κ l)) ∧
      ht (fun i => up (z i)) ≤ C * (∑ l ∈ S, (κ l + val_iff_lem_8 l) + IsSumLtPred F + 1)

def IsFinrankExistsPred112 : Prop := ∃ c : ℕ × ℕ → ℕ, ArtinGaloisNs2378 c ∧
  ∀ d s : ℕ, ∃ D : ℕ, D = c (d, s) ∧ FinPlaceStruct2 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → ArtinGaloisStruct462, PointBounds F b →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E ArtinGaloisStruct462), finrank ℚ E ≤ D ∧ ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E ∧
    (∀ i, ArtinGaloisNs846 E (b i)) ∧ ∀ γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462, ∃ φ : E →+* E, ∀ a, up (φ a) = γ (up a)

def IsMvpolyPolyExistsPred120 : Prop := ∃ c : ℕ → ℕ, ArtinGaloisNs2378 c ∧
  ∀ (n : ℕ) (q : MvPolynomial (Fin n) ℤ), q ≠ 0 → ∃ Y : Finset (MvPolynomial (Fin n) ℤ),
  (∀ q' ∈ Y, linear_recurrence_exists_of_abs_lem q' ≤ c (linear_recurrence_exists_of_abs_lem q)) ∧
  ∀ b : Fin n → ArtinGaloisStruct462, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ deriv_sum_eq_lem_42 b q' ≠ 0

def IsFinPlaceFinrankSumExistsPred4 : Prop := ∃ c : ℕ × ℕ → ℝ, ArtinGaloisNs2378 c ∧
  ∀ d s : ℕ, ∃ C : ℝ, C = c (d, s) ∧ 0 ≤ C ∧ FinPlaceStruct2 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → ArtinGaloisStruct462,
  PointBounds F b → ∃ S : Finset (FinitePlace F), ∑ l ∈ S, val_iff_lem_8 l ≤ C * (ht b + 1) ∧
    ∀ l ∉ S, ∀ v, WittSubspaceWeightNs2 v l → IsMvpolyPolyNePred2 v b

def IsFinrankExistsPred150 : Prop := ∃ c : ℕ × ℕ → ℝ, ArtinGaloisNs2378 c ∧
  ∀ d s : ℕ, ∃ C : ℝ, C = c (d, s) ∧ 0 ≤ C ∧ FinPlaceStruct2 fun F _ _ _ => finrank ℚ F ≤ d →
  ∀ (b : Fin s → ArtinGaloisStruct462) (r : ℕ) (u : Fin r → Fin s → ArtinGaloisStruct462) (η : ℝ), 0 ≤ η → PointBounds F b → MatrixLinearNs2602 F b u η →
    ∀ a, ht (u a) ≤ η + C * (ht b + IsSumLtPred F + 1)

def IsMvpolyPolyFinrankExistsPred68 : Prop := ∃ c : ℕ × ℕ × ℕ × ArtinGaloisNs2132 → ℕ, ArtinGaloisNs2378 c ∧
  ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε → ∀ a : ℕ, (∀ p ∈ A, linear_recurrence_exists_of_abs_lem p ≤ a) →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ n, ∀ p ∈ Z n, linear_recurrence_exists_of_abs_lem p ≤ c (d, s, a, expDef_4 ε)) ∧ ∀ (E : Type) [Field E] [NumberField E] (b : Fin s → E),
    finrank ℚ E ≤ d → Function.Injective b → (∀ i, b i ≠ 0) → ∃ (r : ℕ) (u : Fin r → Fin s → E), ArtinGaloisNs1314 b u A Z ∧
      (∀ (φ : E →+* E) i j, φ (b i) = b j → ∀ a, φ (u a i) = u a j) ∧
      (∀ v : InfinitePlace E, ArtinGaloisNs60 v b u (ε * (∑ i, Height.logHeight₁ (b i) + 1))) ∧
      ∀ (w : FinitePlace E) (p : ℕ), p.Prime → w p < 1 → WittSubspaceNs8 w b u p

def IsMvpolyPolyFinrankExistsPred96 : Prop := ∃ c : ℕ × ℕ × ℕ × ArtinGaloisNs2132 → ℕ, ArtinGaloisNs2378 c ∧
  ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε → ∀ a : ℕ, (∀ p ∈ A, linear_recurrence_exists_of_abs_lem p ≤ a) →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ n, ∀ p ∈ Z n, linear_recurrence_exists_of_abs_lem p ≤ c (d, s, a, expDef_4 ε)) ∧ FinPlaceStruct2 fun F _ _ _ => finrank ℚ F ≤ d →
    ∀ b : Fin s → ArtinGaloisStruct462, PointBounds F b → ∃ (r : ℕ) (u : Fin r → Fin s → ArtinGaloisStruct462), ArtinGaloisNs1314 b u A Z ∧
      MatrixLinearNs2602 F b u (ε * (ht b + 1))

def IsMvpolyPolyFinrankExistsPred24 : Prop := ∃ c : ℕ × ℕ × ArtinGaloisNs2132 → ℕ, ArtinGaloisNs2378 c ∧
  ∀ (d s : ℕ) (ε : ℝ), 0 < ε → ∃ P : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ),
  (∀ p ∈ P, ∀ j, linear_recurrence_exists_of_abs_lem (p.2 j) ≤ c (d, s, expDef_4 ε)) ∧
  FinPlaceStruct2 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → ArtinGaloisStruct462, PointBounds F b →
    ∃ p ∈ P, ∃ (r : ℕ) (u : Fin r → Fin s → ArtinGaloisStruct462), CoreArithmeticNs2844 p.2 b u ∧ MatrixLinearNs2602 F b u (ε * (ht b + 1))

end

section
open Module CoreArithmeticNs3662 NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

def IsNatDegNormIntegralExistsPred2 : Prop := ∃ c' : ℕ × ℝ → ArtinGaloisNs2132, ArtinGaloisNs2378 c' ∧
  ∀ (N : ℕ) (α : ℝ), 0 ≤ α → ∃ A > (0 : ℝ), A = (c' (N, α)).val ∧ ∀ (p : ℂ[X]) (c : ℂ) (ρ : ℝ), p.natDegree ≤ N → 0 < ρ →
  ENNReal.ofReal (A * ‖p.eval c‖ ^ α * ρ ^ 2) ≤ ∫⁻ T in Metric.ball c ρ, ENNReal.ofReal (‖p.eval T‖ ^ α)

def IsExpNormExistsPred10 : Prop := ∃ c : ℕ × ℕ → ℝ, ArtinGaloisNs2378 c ∧
  ∀ N m : ℕ, 0 < m → ∃ A : ℝ, A = c (N, m) ∧ 0 ≤ A ∧ IsMatrixLinearPropPred22 fun _ K _ _ _ _ _ _ C => ∀ (X Y : Frame ArtinGaloisStruct462 K)
  (s : ℕ) (b : Fin s → ArtinGaloisStruct462) (σ : ArtinGaloisStruct462 →+* ℂ), MatrixLinearStruct222 C Y b N → ∀ φ ∈ X.R m 0, IsPolyNormIntegralLePred C X σ m φ →
    ∀ Q : Place ArtinGaloisStruct462 K, Q.suppSumProdDef 0 Y.x → ∀ ρ > (0 : ℝ), (∀ j, ρ ≤ ‖σ (Q.val Y.x - b j)‖) →
      ‖σ (Q.val (φ * Y.D X.x ^ m))‖ * ρ ^ m ≤ Real.exp A

def IsInfPlaceFinPlaceMatrixExistsPred6 : Prop := ∃ c : ℕ × ℕ × ℕ → ℝ, ArtinGaloisNs2378 c ∧
  ∀ N₀ m N : ℕ, 0 < m → ∃ A : ℝ, A = c (N₀, m, N) ∧ IsMatrixLinearPropPred22 fun _ K _ _ _ _ _ _ C => FinPlaceStruct2 fun E _ _ _ =>
  FinPlaceStruct2 fun E' _ _ _ => ∀ (T : Ext E') (X Y : Frame ArtinGaloisStruct462 K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462) (f : Fin N → K)
  (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E), Std T →
  ArtinGaloisNs846 E ≤ ArtinGaloisNs846 E' → MatrixLinearStruct222 C Y b N₀ → (∀ j, f j ∈ X.R m 0) → FinPlaceDetStruct C X m f γ γ' → ∃ l : AbsoluteValue ArtinGaloisStruct462 ℝ → ℝ,
    (Function.support fun v => l (T.fin v)).Finite ∧
    (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin N → Place ArtinGaloisStruct462 K, (∀ j, (Q j).suppSumProdDef 0 Y.x) →
      Real.exp (l v) * wittSubspaceDef_946 v Y b m (fun j => f j * Y.D X.x ^ m) Q ≤ 1) ∧
    finrank ℚ E' * (convex_measure_eq_lem_7024 γ γ' / finrank ℚ E - A) ≤ T.matrix_linear_eq_lem_60 l

def IsFinPlaceFinrankExistsPred14 : Prop := ∃ c' : ℕ × ℕ → ℝ, ArtinGaloisNs2378 c' ∧
  ∀ d J : ℕ, ∃ A : ℝ, A = c' (d, J) ∧ 0 ≤ A ∧ IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : WittSubspaceNs14 F) (X : Frame ArtinGaloisStruct462 K) (s r N g n₀ n₁ : ℕ) (b : Fin s → ArtinGaloisStruct462) (u : Fin r → Fin s → ArtinGaloisStruct462) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (S : Finset (FinitePlace F)) (κ : FinitePlace F → WittSubspaceNs18 g J), MatrixLinearStruct222 C X b N →
  MatrixLinearNs2602 F b u η → genus ArtinGaloisStruct462 K = g → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, ∀ j, C.WittSubspaceNs42 F (e w j)) →
  CoreArithmeticNs236 F X b (convex_measure_le_of_zmod_lem n₀ n₁) e N B → (∀ l ∈ S, l N.factorial = 1 ∧ IsWittSubspaceExistsPred110 C X g l (κ l).ν (κ l).m) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    CoreArithmeticNs1004 g n₀ n₁ c q (A * (B + ∑ l ∈ S, val_iff_lem_8 l + IsSumLtPred F + 1)) ∧ ∀ l ∈ S, l q = l (P.π l) ∧ ∀ v, WittSubspaceWeightNs2 v l → ∀ k,
      CoreArithmeticNs156 v X b n₀ n₁ (matrix_linear_eq_lem_120 e (c k)) (up q) (κ l).ν u 0 (Real.log (v (up (P.π l / P.p l)))) ∧
        MatrixLinearReductionNs v X n₀ n₁ (matrix_linear_eq_lem_120 e (c k)) (up q) (κ l).ν (κ l).m 0

def IsFinPlaceFinrankExistsPred12 : Prop := ∃ c' : ℕ × ℕ × ℕ → ℝ, ArtinGaloisNs2378 c' ∧
  ∀ d N₀ J : ℕ, ∃ A : ℝ, A = c' (d, N₀, J) ∧ 0 ≤ A ∧ IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : WittSubspaceNs14 F) (X : Frame ArtinGaloisStruct462 K) (s r g n₀ n₁ : ℕ) (b : Fin s → ArtinGaloisStruct462) (u : Fin r → Fin s → ArtinGaloisStruct462) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F → ℝ), MatrixLinearStruct222 C X b N₀ → MatrixLinearNs2602 F b u η → genus ArtinGaloisStruct462 K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, ∀ j, C.WittSubspaceNs42 F (e w j)) →
  CoreArithmeticNs236 F X b (convex_measure_le_of_zmod_lem n₀ n₁) e N₀ B → (∀ l, CoreArithmeticNs928 C X g l J (R l)) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    CoreArithmeticNs1004 g n₀ n₁ c q (A * (B + ht b + IsSumLtPred F + 1)) ∧ ∀ (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (l : FinitePlace F) (t : ℝ),
      IsNonarchimedean v → 0 < t → (∀ a : F, v (up a) = l a ^ t) →
        (2 * g - 2) * artin_galois_exists_lem_16 v b u r ≤ t * (R l * val_iff_lem_8 l + (2 * g - 2) * (P.matrix_linear_ne_zero_lem_412 l - Real.log (l N₀.factorial))) ∨
        v (N₀.factorial : ArtinGaloisStruct462) = 1 ∧ ∃ k, IsWittSubspaceExistsPred22 v X b n₀ n₁ (matrix_linear_eq_lem_120 e (c k)) (up q) J u
          (t * (R l * val_iff_lem_8 l + (2 * g - 2) * (P.matrix_linear_ne_zero_lem_412 l - Real.log (l N₀.factorial))))

def IsInfPlaceFinPlaceMatrixExistsPred8 : Prop := ∃ (c : ℕ × ℕ × ℕ × ℕ → ℝ) (c' : ℕ × ℕ × ℕ × ℕ × ℕ → ℝ), ArtinGaloisNs2378 c ∧ ArtinGaloisNs2378 c' ∧
  ∀ g d N₀ J : ℕ, 2 ≤ g → ∃ A : ℝ, A = c (g, d, N₀, J) ∧ 0 ≤ A ∧ ∀ m ≥ 2, ∃ A' : ℝ, A' = c' (g, d, N₀, J, m) ∧
   IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C =>
  FinPlaceStruct2 fun E _ _ _ => ∀ (Y : Frame ArtinGaloisStruct462 K) (n₀ n₁ s r : ℕ) (b : Fin s → ArtinGaloisStruct462) (u : Fin r → Fin s → ArtinGaloisStruct462)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F →₀ ℝ) (f : Fin (dim g m) → K)
  (γ : InfinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E)
  (γ' : FinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E) (A₀ η ε B : ℝ), ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E → finrank ℚ F ≤ d →
  genus ArtinGaloisStruct462 K = g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → r ≤ s → 0 ≤ η → ConvexMeasurePermNs C g n₀ n₁ N₀ Y b e A₀ →
  MatrixLinearNs2602 F b u η → IsWittSubspacePropPred58 g n₀ n₁ N₀ J m Y b e u ε B → (∀ l, CoreArithmeticNs928 C Y g l J (R l)) →
  Submodule.span ArtinGaloisStruct462 (.range f) = Y.R m 0 → FinPlaceDetStruct C Y m f γ γ' → convex_measure_eq_lem_7024 γ γ' / finrank ℚ E ≤
    m * (m - 1) / 2 * ((R.sum (fun l k => k * val_iff_lem_8 l) + (2 * g - 2) * IsSumLtPred F) / finrank ℚ F + A * η) + A' + B +
      ε * (η + A * (A₀ * (C.H + 1) + IsSumLtPred F + 1))

end
end WittSubspaceNs2

section
open Module CoreArithmeticNs3662 NumberField DynamicalSetting WittSubspaceNs2 IsDedekindDomain
open scoped Classical

def IsWittSubspaceExistsPred200 : Prop := ∃ (c : ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ → ℝ) (c' : ℕ × ℕ × ℕ × ℕ × ℕ × ArtinGaloisNs2132 → ℝ), ArtinGaloisNs2378 c ∧ ArtinGaloisNs2378 c₀ ∧ ArtinGaloisNs2378 c' ∧
  ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), N₀ = c (g, n) ∧ A₀ = c₀ (g, n) ∧ 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K] (C : Plane F K n), genus ArtinGaloisStruct462 K = g →
    ∃ (X : Frame ArtinGaloisStruct462 K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462) (e : ∀ w, Fin (dim g w) → K) (V : ℝ),
      ConvexMeasurePermNs C g n₀ n₁ N₀ X b e A₀ ∧ WittSubspaceLawsNs2 X b g ((N₀ + 1) ^ 2) V ∧
      ∀ J, ∀ m ≥ 2, ∀ (r n' a : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (u : Fin r → Fin s → ArtinGaloisStruct462), (∀ j, linear_recurrence_exists_of_abs_lem (p j) ≤ a) →
        CoreArithmeticNs2844 p b u → ∀ ε > 0,
        IsWittSubspacePropPred58 g n₀ n₁ N₀ J m X b e u ε (V + ε * (C.H + 1) + c' (g, n, J, m, a, expDef_4 ε))

def IsFinrankExistsPred104 : Prop := ∃ (c : ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ → ℝ) (c' : ℕ × ℕ × ℕ × ℕ × ℕ × ArtinGaloisNs2132 → ℝ), ArtinGaloisNs2378 c ∧ ArtinGaloisNs2378 c₀ ∧ ArtinGaloisNs2378 c' ∧
  ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), N₀ = c (g, n) ∧ A₀ = c₀ (g, n) ∧ ∀ (J d m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → 
  ∃ A : ℝ, A = c' (g, n, J, d, m, expDef_4 ε) ∧
  ∀ (F K : Type) [Field F] [NumberField F] [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K]
    (C : Plane F K n), finrank ℚ F ≤ d → genus ArtinGaloisStruct462 K = g → ∃ (Y : Frame ArtinGaloisStruct462 K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462) (V : ℝ),
      MatrixLinearStruct222 C Y b N₀ ∧ ht b ≤ A₀ * (C.H + 1) ∧ WittSubspaceLawsNs2 Y b g ((N₀ + 1) ^ 2) V ∧ FinPlaceStruct2 fun E _ _ _ =>
        ∀ (R : FinitePlace F →₀ ℝ) (N : ℕ) (f : Fin N → K)
          (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
          ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E → (∀ l, CoreArithmeticNs928 C Y g l J (R l)) →
          LinearIndependent ArtinGaloisStruct462 f → Submodule.span ArtinGaloisStruct462 (.range f) = Y.R m 0 → FinPlaceDetStruct C Y m f γ γ' →
            convex_measure_eq_lem_7024 γ γ' ≤ finrank ℚ E * (V + m * (m - 1) / 2 *
              ((R.sum (fun l k => k * val_iff_lem_8 l) + (2 * g - 2 + ε) * IsSumLtPred F) / finrank ℚ F + ε * C.H) + A)

def IsPrimeSpectrumFinrankValExistsPred4 : Prop := ∃ c : ℕ × ℕ × ℕ × ArtinGaloisNs2132 → ℝ, ArtinGaloisNs2378 c ∧
  ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε → ∃ A : ℝ, A = c (g, d, m, expDef_4 ε) ∧ ∀ (F : Type) [Field F]
  [NumberField F] (C : SmoothCurve F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.genus = g → C.IsPolyPrimeSpectrumIdealMemPred S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, IsSumSchemeExistsPred C (l.valuation F).valuationSubring s ∧ combinatorics_graph_le_lem_538 g s ≤ r l) →
    degree_2 C m - degree_2 C 1 ≤ m * (m - 1) / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A

def IsPrimeSpectrumIdealNormIdealExistsPred52 (p : ℕ → ∀ (F : Type) [Field F] [NumberField F], SmoothCurve F → ℝ → ℝ → Prop) : Prop :=
  ∃ c : ℕ × ℕ × ArtinGaloisNs2132 → ℝ, ArtinGaloisNs2378 c ∧ ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, A = c (g, d, expDef_4 ε) ∧
    ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (N : ℝ), finrank ℚ F ≤ d → C.genus = g → C.IsPolyPrimeSpectrumIdealMemPred S →
    N = ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| → p g F C N (ε * N + A)

def CoreArithmeticNs956 : Prop := IsPrimeSpectrumIdealNormIdealExistsPred52 fun g _ _ _ C _ e =>
  PrimeSpectrumIdealNormIdealStruct6 C ((2 * g + 1) / (g - 1) * (degree_2 C 2 - degree_2 C 1) + e) ∧
    4 * (g - 1) * degree_2 C 1 ≤ g * (degree_2 C 2 - degree_2 C 1) + e

def IsPolyExistsPred26 : Prop := ∃ c : ℕ → ℕ, ArtinGaloisNs2378 c ∧ ∀ g, Data2.ArtinGaloisNs1314.IsArtinGaloisLePred116 g 7 17 (c g)

end

namespace WittSubspaceLawsNs2
open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

def IsWittSubspaceExistsPred80 : Prop := ∃ c : ℕ × ℕ × ℕ → ℝ, ArtinGaloisNs2378 c ∧
  ∀ N₀ N w, ∃ A : ℝ, A = c (N₀, N, w) ∧ IsWittSubspacePropPred44 N₀ N w fun _ _ _ X _ b => ∀ (v : AbsoluteValue ArtinGaloisStruct462 ℝ), ∀ φ ∈ X.R w 0,
  ArtinGaloisNs1088 v X b N w φ → ∀ i, 0 < i → i ≤ N₀ →
    (IsNonarchimedean v → MatrixLinearNs44 v b (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ i)) (w * i) (v N.factorial ^ N) 1) ∧
      ((∀ j : ℕ, v j = j) → MatrixLinearNs44 v b (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ i)) (w * i) 1 A)

def IsNormExistsPred90 : Prop := ∃ c : ℕ × ℕ × ℕ → ℝ, ArtinGaloisNs2378 c ∧
  ∀ N₀ N w, ∃ A : ℝ, A = c (N₀, N, w) ∧ IsWittSubspacePropPred44 N₀ N w fun K _ _ X _ b => ∀ (χ : K →+* ℂ) (r R : ℝ), ∀ φ ∈ X.R w 0,
  ArtinGaloisNs1088 (fun a => ‖χ (algebraMap ArtinGaloisStruct462 K a)‖) X b N w φ → CoreArithmeticNs1634 (fun a => ‖χ (algebraMap ArtinGaloisStruct462 K a)‖) b r R →
    ∃ i, ∀ ρ, ρ = ‖χ (X.x - algebraMap ArtinGaloisStruct462 K (b i))‖ →
      0 < ρ ∧ ‖χ φ‖ * ρ ^ w ≤ A * min 1 (min (ρ / r) (R / ρ)) ^ (1 / N₀ : ℝ)

def IsNormIntegralExistsPred4 : Prop := ∃ c' : ArtinGaloisNs2132 → ℝ, ArtinGaloisNs2378 c' ∧
  ∀ δ > (0 : ℝ), ∃ A : ℝ, A = c' (expDef_4 δ) ∧ ∀ (c : ℂ) (r R : ℝ), 0 < r → r ≤ R →
  ∫⁻ T : ℂ, ENNReal.ofReal (min (‖T - c‖ / r) (R / ‖T - c‖) ^ δ / ‖T - c‖ ^ 2) ≤ ENNReal.ofReal (A * (R / r) ^ δ)

def IsNormAbsExistsPred16 : Prop := ∃ c : ℕ × ℕ × ℕ × ArtinGaloisNs2132 → ℝ, ArtinGaloisNs2378 c ∧
  ∀ N₀ N w, ∀ δ > (0 : ℝ), ∃ A : ℝ, A = c (N₀, N, w, expDef_4 δ) ∧ IsWittSubspacePropPred44 N₀ N w fun K _ _ X _ b => ∀ (σ : ArtinGaloisStruct462 →+* ℂ) (r R : ℝ),
  ∀ φ ∈ X.R w 0, ArtinGaloisNs1088 (fun a => ‖σ a‖) X b N w φ → CoreArithmeticNs1634 (fun a => ‖σ a‖) b r R → ∀ q : ℚ,
    |(q : ℝ)| * (A * (R / r) ^ δ) ≤ 1 → IsNormSumIntegralEqPred σ w ((q : ArtinGaloisStruct462) • φ) X.x ≤ 1

def IsInfPlaceFinrankLogExistsPred : Prop := ∃ c : ℕ → ℝ, ArtinGaloisNs2378 c ∧
  ∀ N₀ : ℕ, ∃ A : ℝ, A = c N₀ ∧ FinPlaceStruct2 fun E _ _ _ => ∀ s ≤ N₀, ∀ b : Fin s → E, Function.Injective b →
  ∃ r R : InfinitePlace E → ℝ, (∀ v, r v ≤ R v ∧ CoreArithmeticNs1634 v b (r v) (R v)) ∧
    ∑ v, v.mult * Real.log (R v / r v) ≤ finrank ℚ E * (A * (ht (fun i => up (b i)) + 1))

def IsLinIndepSubmoduleExistsPred2 : Prop := ∃ c : ℕ × ℕ × ℕ × ℕ × ArtinGaloisNs2132 → ℝ, ArtinGaloisNs2378 c ∧
  ∀ N₀ N w r : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → ∃ A : ℝ, A = c (N₀, N, w, r, expDef_4 ε) ∧
  IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C => ∀ (X : Frame ArtinGaloisStruct462 K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462) (f : Fin r → K),
  MatrixLinearStruct222 C X b N₀ → LinearIndependent ArtinGaloisStruct462 f → Submodule.span ArtinGaloisStruct462 (.range f) = X.R w 0 → ∃ Z : Finset ArtinGaloisStruct462,
    FinPlaceStruct2 fun E _ _ _ => ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E → (∀ a ∈ Z, ArtinGaloisNs846 E a) → ∀ T : Ext E,
      ∃ (γ : InfinitePlace E → Matrix (Fin r) (Fin r) E) (γ' : _), InfPlaceFinPlaceStruct2 {y | C.WittSubspaceNs42 E y} X w f γ γ' ∧
        T.matrix_linear_eq_lem_60 (fun v => -Real.log (IsWittSubspaceEqPred1374 v X b N w f)) ≤ convex_measure_eq_lem_7024 γ γ' + finrank ℚ E * (ε * ht b + A)

def IsFinrankIffPred6 : Prop := ∃ c : ℕ × ℕ × ArtinGaloisNs2132 → ℝ, ArtinGaloisNs2378 c ∧
  ∀ N₀ g : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, A = c (N₀, g, expDef_4 ε) ∧ IsWittSubspacePropPred34 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : Plane F K n)
  (X : Frame ArtinGaloisStruct462 K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462) (V : ℝ), (∀ y, P.WittSubspaceNs42 F y ↔ y ∈ Set.range j) → MatrixLinearStruct222 P X b N₀ →
    Parshin.WittSubspaceLawsNs2 X b g ((N₀ + 1) ^ 2) V → ∀ h ∈ polynomial_rings_prop_of_finrank_lem C 1, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

end WittSubspaceLawsNs2

namespace AbelianHeightsNs112
open Module CoreArithmeticNs3662 NumberField DynamicalSetting WittSubspaceNs2

def ArtinGaloisNs482 : Prop := ∃ (c : ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ → ℝ) (c' : ℕ × ℕ × ArtinGaloisNs2132 → ℝ), ArtinGaloisNs2378 c ∧ ArtinGaloisNs2378 c₀ ∧ ArtinGaloisNs2378 c' ∧
  ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), N₀ = c (g, n) ∧ A₀ = c₀ (g, n) ∧ ∀ ε > (0 : ℝ), ∃ A : ℝ, A = c' (g, n, expDef_4 ε) ∧
   ∀ (F K : Type) [Field F]
  [NumberField F] [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K] (C : Plane F K n), genus ArtinGaloisStruct462 K = g →
  ∃ (X : Frame ArtinGaloisStruct462 K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462) (V₁ V₂ : ℝ) (Z : Finset ArtinGaloisStruct462), MatrixLinearStruct222 C X b N₀ ∧
    ht b ≤ A₀ * (C.H + 1) ∧ CoreArithmeticNs2422 X b (33 * N₀ ^ 2) 1 V₁ ∧ CoreArithmeticNs2422 X b (33 * N₀ ^ 2) 2 V₂ ∧
    4 * (g - 1) * V₁ ≤ g * (V₂ - V₁) + ε * C.H + A ∧ FinPlaceStruct2 fun E _ _ _ => ∀ (T : Ext E) (S : Finset (FinitePlace E))
      (y : FinitePlace E → ℝ), (∀ a ∈ Z, ArtinGaloisNs846 E a) → (∀ v ∈ S, CoreArithmeticNs198 g (T.fin v) X b (33 * N₀ ^ 2) (y v)) →
        (g - 1) * ∑ v ∈ S, y v ≤ finrank ℚ E * ((2 * g + 1) * (V₂ - V₁) + ε * C.H + A)

def IsLogExistsPred32 : Prop := ∃ c : ℕ × ℕ → ℕ, ArtinGaloisNs2378 c ∧
  ∀ g N₀ : ℕ, ∃ M : ℕ, M = c (g, N₀) ∧ M ≠ 0 ∧ IsMatrixLinearPropPred22 fun _ K _ _ _ _ _ _ C => ∀ (X : Frame ArtinGaloisStruct462 K) (s : ℕ)
  (b : Fin s → ArtinGaloisStruct462) (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (y : ℝ), MatrixLinearStruct222 C X b N₀ → IsNonarchimedean v → IsMatrixDetExpExistsPred g v X y →
    CoreArithmeticNs198 g v X b (33 * N₀ ^ 2) (y + Real.log (v M))

def IsFinrankIffPred8 : Prop := ∃ c : ℕ × ℕ × ℕ × ℕ × ArtinGaloisNs2132 → ℝ, ArtinGaloisNs2378 c ∧
  ∀ N₀ N w g : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → 2 ≤ g → ∃ A : ℝ, A = c (N₀, N, w, g, expDef_4 ε) ∧
  WittSubspaceLawsNs2.IsWittSubspacePropPred34 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : Plane F K n) (X : Frame ArtinGaloisStruct462 K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462)
    (V : ℝ), genus ArtinGaloisStruct462 K = g → (∀ y, P.WittSubspaceNs42 F y ↔ y ∈ Set.range j) → MatrixLinearStruct222 P X b N₀ → CoreArithmeticNs2422 X b N w V →
      finrank ℚ F * (V + A) ∈ polynomial_rings_prop_of_finrank_lem C w ∧ ∀ h ∈ polynomial_rings_prop_of_finrank_lem C w, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

end AbelianHeightsNs112

namespace Data2
open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

def ArtinGaloisNs370 : Prop := ∃ (c : ℕ × ℕ × ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ × ℕ × ℕ → ℝ), ArtinGaloisNs2378 c ∧ ArtinGaloisNs2378 c₀ ∧
  ∀ g n n₀ n₁ : ℕ, 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → ∃ (N : ℕ) (A : ℝ), N = c (g, n, n₀, n₁) ∧ A = c₀ (g, n, n₀, n₁) ∧ 0 ≤ A ∧
  IsMatrixLinearPropPred22 n fun F K _ _ _ _ _ C => genus ArtinGaloisStruct462 K = g → ∃ (L : ℕ) (X : Frame ArtinGaloisStruct462 K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462)
    (e : ∀ w, Fin (dim g w) → K), ArtinGaloisNs22 g n₀ n₁ N L C.z X b e ∧ ConvexMeasurePermNs C g n₀ n₁ N X b e A

namespace ArtinGaloisNs1314

def ArtinGaloisNs2430 : Prop := ∃ c : ℕ × ℝ × ArtinGaloisNs2132 → ℝ, ArtinGaloisNs2378 c ∧
  ∀ (g n n₀ n₁ A N L₁ J m s n' : ℕ) (A₀ ε : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ), 0 ≤ A₀ →
  IsArtinGaloisLePred116 g n₀ n₁ A → 2 ≤ m → 0 < ε → ∀ a : ℕ, (∀ j, linear_recurrence_exists_of_abs_lem (p j) ≤ a) →
  ∃ A₂ : ℝ, A₂ = c (g + n + n₀ + n₁ + A + N + L₁ + J + m + a, A₀, expDef_4 ε) ∧ IsMatrixLinearPropPred22 n fun F K _ _ _ _ _ C => ∀ (L : ℕ) (X : Frame ArtinGaloisStruct462 K)
    (b : Fin s → ArtinGaloisStruct462) (e : ∀ w, Fin (dim g w) → K) (r : ℕ) (u : Fin r → Fin s → ArtinGaloisStruct462) (f₁ : Fin g → K) Z V,
      ArtinGaloisNs22 g n₀ n₁ N L C.z X b e → (N + 1) ^ 2 ≤ L₁ → IsArtinGaloisPropPred78 X b L₁ f₁ Z V → ht b ≤ A₀ * (C.H + 1) → CoreArithmeticNs2844 p b u →
        IsWittSubspacePropPred58 g n₀ n₁ N J m X b e u ε (V + ε * (C.H + 1) + A₂)

end ArtinGaloisNs1314
end Data2

end Arithmetic2.Parshin

namespace Arithmetic2.EffectiveForm
open Parshin WittSubspaceNs2 CoreArithmeticNs3662

def WittSubspaceNs1130 : Prop := WittSubspaceNs188 → IsFinPlaceFinrankExpExistsPred
def IsWittSubspaceEqPred628 : Prop := WittSubspaceNs188 → IsFinrankExistsPred112
def PolynomialRingsNs646 : Prop := IsMvpolyPolyExistsPred120
def IsWittSubspaceEqPred1122 : Prop := WittSubspaceNs188 → IsFinrankExistsPred112 → IsFinPlaceFinrankSumExistsPred4
def IsWittSubspaceEqPred150 : Prop := WittSubspaceNs188 → WittSubspaceStruct314 → IsFinPlaceFinrankSumExistsPred4 → IsFinrankExistsPred150
def IsComputableEqPred34 : Prop := ∀ G : ℕ → ℕ, Computable G → WittSubspaceNs958.coreArithmeticDef_90 G → IsMvpolyPolyFinrankExistsPred90
def IsWittSubspaceEqPred604 : Prop := IsMvpolyPolyFinrankExistsPred90 → IsMvpolyPolyFinrankExistsPred68
def IsWittSubspaceEqPred1228 : Prop := WittSubspaceNs188 → IsFinrankExistsPred112 → IsMvpolyPolyFinrankExistsPred68 → IsMvpolyPolyFinrankExistsPred96
def MatrixLinearNs564 : Prop := IsMvpolyPolyFinrankExistsPred96 → IsMvpolyPolyExistsPred120 → WittSubspaceNs2.ConvexMeasureNs240 → IsMvpolyPolyFinrankExistsPred24
def ConvexMeasureNs204 : Prop := Val.CoreArithmeticNs134 → WittSubspaceNs2.IsContMatrixAbsExistsPred2 → IsSumProdExistsPred10 → IsExpNormExistsPred10
def IsWittSubspaceEqPred460 : Prop := WittSubspaceNs188 → MatrixLinearStruct278 → IsMatrixDetSumLePred → IsExpNormExistsPred10 → IsInfPlaceFinPlaceMatrixExistsPred6
def IsWittSubspaceEqPred1410 : Prop := WittSubspaceNs188 → Val.CoreArithmeticNs134 → WittSubspaceNs2.IsContMatrixAbsExistsPred2 → IsFinPlaceLogNeZeroPred → IsFinPlaceLePred4 → IsFinPlaceLePred → IsFinPlaceFinrankExpExistsPred → IsFinPlaceFinrankExistsPred14
def IsWittSubspaceEqPred662 : Prop := WittSubspaceNs188 → WittSubspaceStruct314 → IsFinPlaceFinrankSumExistsPred4 → IsFinPlaceFinrankExistsPred14 → IsFinPlaceFinrankExistsPred12
def IsWittSubspaceEqPred236 : Prop := WittSubspaceNs188 → WittSubspaceStruct314 → WittSubspaceNs2.IsContMatrixAbsExistsPred2 → IsFinrankEqPred10 → IsFinPlaceFinrankLogExistsPred → IsFinrankExistsPred150 → IsInfPlaceFinPlaceMatrixExistsPred6 →
  IsFinPlaceFinrankExistsPred12 → IsInfPlaceFinPlaceMatrixExistsPred8
def IsWittSubspaceEqPred826 : Prop := WittSubspaceNs188 → WittSubspaceNs2.IsContMatrixAbsExistsPred2 → IsMvpolyPolyFinrankExistsPred24 → IsInfPlaceFinPlaceMatrixExistsPred8 → IsWittSubspaceExistsPred200 → IsFinrankExistsPred104
def IsWittSubspaceEqPred230 : Prop := WittSubspaceLawsNs2.PolynomialRingsStruct232 → WittSubspaceLawsNs2.IsNormAbsExistsPred16
def IsWittSubspaceEqPred1220 : Prop := WittSubspaceLawsNs2.PolynomialRingsStruct232 → WittSubspaceLawsNs2.IsNormAbsExistsPred16 → WittSubspaceLawsNs2.IsLinIndepSubmoduleExistsPred2
def IsWittSubspaceEqPred950 : Prop := WittSubspaceLawsNs2.PolynomialRingsStruct232 → WittSubspaceLawsNs2.IsLinIndepSubmoduleExistsPred2 → WittSubspaceLawsNs2.IsFinrankIffPred6
def IsWittSubspaceEqPred1504 : Prop := WittSubspaceLawsNs2.PolynomialRingsStruct232 → WittSubspaceLawsNs2.IsFinPlaceIdealValIffPred2 → AbelianHeightsStruct180 → WittSubspaceLawsNs2.IsFinrankIffPred6 → IsMvpolyPolyFinrankExistsPred86 →
  IsFinrankExistsPred104 → IsPrimeSpectrumFinrankValExistsPred4
def IsWittSubspaceEqPred1184 : Prop := WittSubspaceLawsNs2.PolynomialRingsStruct232 → AbelianHeightsNs112.IsLogExistsPred32
def IsWittSubspaceEqPred82 : Prop := WittSubspaceLawsNs2.PolynomialRingsStruct232 → CoreArithmeticNs48.CoreArithmeticNs134 → IsExpNormExistsPred10 → WittSubspaceLawsNs2.IsLinIndepSubmoduleExistsPred2 → AbelianHeightsNs112.IsFinrankIffPred8
def IsWittSubspaceEqPred442 : Prop := WittSubspaceLawsNs2.PolynomialRingsStruct232 → AbelianHeightsStruct180 → AbelianHeightsNs112.IsFinPlaceIdealLogNeZeroPred → IsMvpolyPolyFinrankExistsPred86 → AbelianHeightsNs112.ArtinGaloisNs482 → AbelianHeightsNs112.IsLogExistsPred32 → AbelianHeightsNs112.IsFinrankIffPred8 →
  CoreArithmeticNs956
def IsWittSubspaceEqPred1288 : Prop := Loc.PolynomialRingsNs54 → IsPolyExistsPred26
def IsWittSubspaceEqPred980 : Prop := IsPolyExistsPred26 → Data2.CoreArithmeticNs172 → Data2.ArtinGaloisNs370 → Data2.ArtinGaloisNs1314.ArtinGaloisNs2430 → IsWittSubspaceExistsPred200
def IsWittSubspaceEqPred408 : Prop := ValAbsStruct2 → SchemesCurvesStruct284 → IsPrimeSpectrumFinrankValExistsPred4 → CoreArithmeticNs956 → PolynomialRingsNs966 ∧ IsIdealNormIdealDiscrExistsPred2 ∧ IsIdealNormIdealDiscrExistsPred4

end Arithmetic2.EffectiveForm
