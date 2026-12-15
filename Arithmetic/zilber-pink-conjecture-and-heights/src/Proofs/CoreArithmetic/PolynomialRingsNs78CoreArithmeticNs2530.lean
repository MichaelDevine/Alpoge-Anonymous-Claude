import Proofs.CoreArithmetic.MatrixLinearNs2236CoreArithmetic1788
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLePart2
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearEq
import Proofs.MatrixLinear.CombinatoricsGraphNs948MvpolyPoly1138
import Proofs.MatrixLinear.MatrixLinearNs1450PolynomialRings2
import Proofs.ArtinGalois.PolynomialRingsNs1402PolynomialRingsNs402

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs78
open PureShimura ArtinGaloisNs2270 MatrixLinearNs2236 Matrix
open PureShimura.Top (ArtinGaloisNs1640)
open CoreArithmeticNs3740 (ArtinGaloisNs72)
abbrev CoreArithmeticNs2530 (R : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ R, P c
variable (S : WittSubspaceNs1120) (D D' : PolynomialRingsNs280) (U₀ : MatrixLinearNs1520 D.n) (h_step_hyp_51246 : MatrixLinearNs1520 D'.n) (n s a R : ℕ)

def coreArithmeticDef_662 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.IsMvpolyPolyExistsPred278 => h n
def coreArithmeticDef_718 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.IsMvpolyPolyExpExistsPred4 => h n
def coreArithmeticDef_834 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.IsMatrixLinearLePred112 => h n
def coreArithmeticDef_1156 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.IsFinrankMatrixLogExistsPred2 => h n
def coreArithmeticDef_1648 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.IsInjSumExistsPred10 => h n s
def coreArithmeticDef_1852 := IsMvpolyPolyCardExistsPred10 fun _ : True => MatrixLinearNs806.MatrixLinearNs1450.card_eq_lem_12 n
def coreArithmeticDef_1822 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.artinGaloisDef_426 => h D
def coreArithmeticDef_692 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.IsCoreArithmeticEqPred358 => h D
def coreArithmeticDef_2332 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.IsMatrixLinearExistsPred306 => h D
def coreArithmeticDef_988 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.IsCoreArithmeticEqPred242 S => h D
def coreArithmeticDef_1268 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.IsCompactNcardNormExistsPred S => h D
def coreArithmeticDef_2750 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.IsCoreArithmeticEqPred860 ∧ ArtinGaloisNs72 D => h.1 D h.2
def coreArithmeticDef_1044 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.artinGaloisDef_446 ∧ ArtinGaloisNs72 D => h.1 D h.2
def coreArithmeticDef_2650 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.IsLogExistsPred14 S ∧ ArtinGaloisNs72 D => h.1 D h.2
def coreArithmeticDef_186 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.IsCardExistsPred134 S ∧ ArtinGaloisNs72 D => h.1 D h.2
def coreArithmeticDef_2454 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.IsAbsExistsPred96 S ∧ ArtinGaloisNs72 D => h.1 D h.2
def artinGaloisDef_1224 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.CardStruct2 S ∧ ArtinGaloisNs72 D => h.1 D h.2
def coreArithmeticDef_2836 := IsMvpolyPolyCardExistsPred10 fun h : CoreArithmeticNs2568.IsPolyLogSuppNeZeroPred ∧ W.IsPolynomialRingsNeZeroPred D => h.1 D h.2
def coreArithmeticDef_2000 := IsMvpolyPolyCardExistsPred10 fun h : CoreArithmeticNs2568.IsDiscrFinrankExistsPred2 ∧ W.IsPolynomialRingsNeZeroPred D => h.1 D h.2 n
def coreArithmeticDef_280 := norm_le_of_abs_lem_20 fun h : PolynomialRingsNs606.IsMatrixLinearIffPred98 ∧ W.IsPolynomialRingsNeZeroPred D => h.1 D h.2
def coreArithmeticDef_2652 := IsMvpolyPolyCardExistsPred10 fun h : CoreArithmeticNs3740.CoreArithmeticNs938 => h n
def coreArithmeticDef_1670 := IsMvpolyPolyCardExistsPred10 fun h : CoreArithmeticNs3740.IsPolynomialRingsNeZeroPred40 => h n
def coreArithmeticDef_1286 := IsMvpolyPolyCardExistsPred10 fun h : CoreArithmeticNs3740.artinGaloisDef_846 => h n
def coreArithmeticDef_488 := IsMvpolyPolyCardExistsPred10 fun h : W.CoreArithmeticNs1856 => h n
def coreArithmeticDef_878 := IsMvpolyPolyCardExistsPred10 fun h : CombinatoricsGraphNs948.IsMvpolyPolyLogHeightExistsPred6 S => h n
def coreArithmeticDef_2258 := IsMvpolyPolyCardExistsPred10 fun h : CombinatoricsGraphNs948.CoreArithmeticNs1250 S ∧ ArtinGaloisNs72 D ∧ MatrixLinearNs1772.WittSubspaceNs1056 (S.C D) => h.1 D h.2.1 h.2.2 n
def coreArithmeticDef_670 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.IsCoprimeAbsExistsPred6 S ∧ ArtinGaloisNs72 D => h.1 D h.2 n
def coreArithmeticDef_2380 (j : ℕ) := IsMvpolyPolyCardExistsPred10 fun h : IsMvpolyPolyCardExistsPred10 (fun h : PolynomialRingsNs606.IsPolynomialRingsLePred174 ∧ ArtinGaloisNs72 D => h.1 D D' h.2) n => h j
def coreArithmeticDef_2890 := IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs606.MatrixLinearNs922 S ∧ ArtinGaloisNs1640 D U₀ ∧ ArtinGaloisNs72 D ∧ ArtinGaloisNs1640 D' h_step_hyp_51246 => h.1 D U₀ D' h_step_hyp_51246 h.2.1 h.2.2.1 h.2.2.2
def coreArithmeticDef_158 (α : PolynomialRingsNs606.MatrixLinearNs898 D D') := IsMvpolyPolyCardExistsPred10 fun h : E.IsFinrankExistsPred122 S ∧ D.Hom D' α => h.1 D D' α h.2
def coreArithmeticDef_1390 := IsMvpolyPolyCardExistsPred10 fun h : E.artinGaloisDef_1054 S => h D
def coreArithmeticDef_252 := coreArithmeticDef_1788 fun h : CoreArithmeticNs3740.IsLogCardExistsPred10 S ∧ ArtinGaloisNs72 D => h.1 D h.2 n
def coreArithmeticDef_1976 := coreArithmeticDef_1788 fun h : PolynomialRingsNs1568.IsLogCardExistsPred10 S ∧ ArtinGaloisNs72 D => h.1 D h.2 n

structure CombinatoricsGraphNs140 : Prop where
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ContainsSpecialLinear R
  sz : ArtinGaloisNs2270.MatrixLinearNs466 D R
  red : IsCardExistsPred38 D R
  matrix_linear_le_lem_2338 : CoreArithmeticNs2530 R (coreArithmeticDef_2344 D)
  abs_exists_lem_410 : CoreArithmeticNs2530 R (coreArithmeticDef_692 D)
  linear_recurrence_eq_lem_798 : CoreArithmeticNs2530 R (coreArithmeticDef_1822 D)
def IsPolyCardExistsPred : Prop := (S.C D).r 3 ≤ R ∧ ∃ k ≤ R, AbelianHeightsNs16.ConvexMeasureNs1494 D 3 ((S.C D).θ 3) k
def IsDetExistsPred2 : Prop := ∃ c ≤ R, ∃ r z, coreArithmeticDef_252 S D n c r z
abbrev det_le_lem_16 : ℕ := (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs
def CoreArithmeticNs3754 : Prop := ∃ c ≤ R, ∃ r z, coreArithmeticDef_1976 S D n c r z ∧ ∀ Q : ℕ, ∃ Ξ, W.CoreArithmeticNs1166 D 3 Q Ξ ∧ ∀ y ∈ Ξ,
  W.IsMultiplicativeSpectrumPoint D ((det_le_lem_16 D + Q + 5) ^ c) y ∧ W.CoreArithmeticNs86 ((det_le_lem_16 D + Q + 5) ^ c : ℕ) (z D 3 y)
def IsCoreArithmeticExistsPred276 {r : ℕ} (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) : Prop := ∀ w, W.CoreArithmeticNs40 D 3 w z a →
  ∃ ρ d : ℂ, ∃ k ≤ R, ρ ≠ 0 ∧ d ≠ 0 ∧ W.CombinatoricsGraphNs186 R d ∧ 0 < k ∧ W.CoreArithmeticNs6 D.X R d k w (fun x => ρ • z x) ((S.C D).θ 3)
def IsDisjointCardExistsPred : Prop := ∃ c ≤ R, ∃ r z, coreArithmeticDef_1976 S D n c r z ∧ IsCoreArithmeticExistsPred276 S D ((det_le_lem_16 D + 5) ^ c) R (z D 3)
def IsLogExistsPred48 (c : ℕ) : Prop := ∃ e w w' : ℕ, 0 < e ∧ 0 < w ∧ 0 < w' ∧ e + w + w' ≤ c ∧ ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧
  W.CombinatoricsGraphNs186 ((Real.log N + 2) ^ c) d ∧ ∀ α, W.IsMatrixPrimeNormExistsPred4 D D α N (det_le_lem_16 D + 3) → (∀ i k, (α i k).den ∣ N) → ∃ j, D.ComplexAnalyticNs154 j ∧
    W.CoreArithmeticNs6 D.X ((Real.log N + 2) ^ c) d w w' (fun y i => j y * (S.C D).θ 3 (W.coreArithmeticDef_224 α y) i ^ e) ((S.C D).θ 3)

def ConvexMeasureStruct12 : Prop := ∀ e, coreArithmeticDef_662 e (e.factorial + 3 * e + 4) ∧ coreArithmeticDef_718 e (2 * e + 3) ∧ coreArithmeticDef_834 e (e + 4) ∧ coreArithmeticDef_1156 e (e + 2) ∧
  ∀ s, coreArithmeticDef_1648 e s (e * e * s + e + (e.factorial + 2 * e + (1 + e ^ 2 + 3 * e ^ 2)))
def IsFinrankLePred12 : Prop := ∀ n R, ContainsSpecialLinear R → n ≤ R → CoreArithmeticNs2530 (A 20 R) (coreArithmeticDef_1852 n)
def artinGaloisDef_426 : Prop := ∀ D R, ContainsSpecialLinear R → ArtinGaloisNs2270.MatrixLinearNs466 D R → CoreArithmeticNs2530 R (coreArithmeticDef_2108 (1 + D.n + D.n)) → CoreArithmeticNs2530 (A 30 R) (coreArithmeticDef_1822 D)
def IsCoreArithmeticEqPred358 : Prop := IsFinrankLePred12 → ∀ D R, ContainsSpecialLinear R → ArtinGaloisNs2270.MatrixLinearNs466 D R → IsAbsExistsPred154 D R → CoreArithmeticNs2530 (A 60 R) (coreArithmeticDef_692 D)
def IsMatrixLinearExistsPred306 : Prop := IsCoreArithmeticEqPred1726 → ∀ D R, CombinatoricsGraphNs140 D R → CoreArithmeticNs2530 R (coreArithmeticDef_2108 (1 + D.n + D.n)) → CoreArithmeticNs2530 (A 40 R) (coreArithmeticDef_2332 D)
def IsCoreArithmeticEqPred860 : Prop := ConvexMeasureStruct12 → ∀ D R, ArtinGaloisNs72 D → CombinatoricsGraphNs140 D R → IsDetExistsPred2 S D D.n R → CoreArithmeticNs2530 (A 40 R) (coreArithmeticDef_2750 D)
def IsCardExistsPred134 : Prop := ConvexMeasureStruct12 → ∀ D R, ContainsSpecialLinear R → D.n ≤ R → IsPolyCardExistsPred S D R → CoreArithmeticNs2530 R (coreArithmeticDef_1268 S D) → CoreArithmeticNs2530 R (coreArithmeticDef_2650 S D) → CoreArithmeticNs2530 (A 60 R) (coreArithmeticDef_186 S D)
def IsCoreArithmeticEqPred242 : Prop := ∀ D R, CombinatoricsGraphNs140 D R → CoreArithmeticNs2530 (A 40 R) (coreArithmeticDef_988 S D)
def IsAbsExistsPred96 : Prop := ConvexMeasureStruct12 → ∀ D R, CombinatoricsGraphNs140 D R → IsPolyCardExistsPred S D R → CoreArithmeticNs2530 R (coreArithmeticDef_2750 D) → CoreArithmeticNs2530 R (coreArithmeticDef_186 S D) → CoreArithmeticNs2530 R (coreArithmeticDef_988 S D) → CoreArithmeticNs2530 (A 40 R) (coreArithmeticDef_2454 S D)
def CardStruct2 : Prop := IsFinrankLePred12 → ∀ D R, CombinatoricsGraphNs140 D R → CoreArithmeticNs2530 R (coreArithmeticDef_2454 S D) →
  (∃ y k, (S.C D).ArtinGaloisNs846 k y ∧ (S.C D).PolynomialRingsNs56 k y R ∧ Module.finrank ℚ k ≤ R) → CoreArithmeticNs2530 (A 60 R) (artinGaloisDef_1224 S D)
def IsMatrixLinearIffPred98 : Prop := IsCoreArithmeticEqPred1166 → ∀ D R R', W.IsPolynomialRingsNeZeroPred D → ContainsSpecialLinear R → D.n ≤ R → R ≤ R' → CoreArithmeticNs2530 R' (coreArithmeticDef_2332 D) → CoreArithmeticNs2530 R' (coreArithmeticDef_2836 D) →
  (∀ f ≤ A 9 R, CoreArithmeticNs2530 R' (coreArithmeticDef_1010 f) ∧ CoreArithmeticNs2530 R' (coreArithmeticDef_2000 D f)) → ∃ n ≤ R', CoreArithmeticNs2530 (A 20 R') (coreArithmeticDef_280 D n)
def artinGaloisDef_446 : Prop := ∀ D n R, ArtinGaloisNs72 D → ContainsSpecialLinear R → ArtinGaloisNs2270.MatrixLinearNs466 D R → n ≤ R → CoreArithmeticNs2530 R (coreArithmeticDef_280 D n) → IsDetExistsPred2 S D (n + D.n) R → CoreArithmeticNs2530 (A 30 R) (coreArithmeticDef_1044 D)
def IsMvpolyPolyLogHeightExistsPred6 : Prop := ∀ n R, ContainsSpecialLinear R → n ≤ R → CoreArithmeticNs2530 R (coreArithmeticDef_2652 n) → CoreArithmeticNs2530 R (coreArithmeticDef_1670 n) → CoreArithmeticNs2530 R (coreArithmeticDef_1286 n) → CoreArithmeticNs2530 (A 60 R) (coreArithmeticDef_878 S n)
def IsCoprimeAbsExistsPred6 : Prop := ∀ D n R, ArtinGaloisNs72 D → ContainsSpecialLinear R → D.n ≤ R → CoreArithmeticNs2530 R (coreArithmeticDef_2258 S D n) → CoreArithmeticNs2530 R (coreArithmeticDef_878 S n) → CoreArithmeticNs2530 R (coreArithmeticDef_2650 S D) → CoreArithmeticNs2530 (A 40 R) (coreArithmeticDef_670 S D n)
def ValStruct44 : Prop := ∀ F, PolynomialRingsNs712 F → ExplicitInequalities F S → ∀ D R y, ArtinGaloisNs818 D R → PolynomialRingsNs1402.CoreArithmeticNs782 D R y → PolynomialRingsNs1402.PolynomialRingsNs402 (IsCombinatoricsGraphLePred60 F R) ((S.C D).θ 3 y)
def CardCoeffStruct2 : Prop := ∀ D n R R', ContainsSpecialLinear R → ArtinGaloisNs2270.MatrixLinearNs466 D R → IsPolyCardExistsPred S D R → CoreArithmeticNs2530 R (coreArithmeticDef_488 D.n) → CoreArithmeticNs3754 S D n R → A 20 R ≤ R' →
  (∀ y, W.IsMultiplicativeSpectrumPoint D (A 20 R) y → W.CoreArithmeticNs86 R' ((S.C D).θ 3 y)) → IsDisjointCardExistsPred S D n (A 9 R')
def CoreArithmeticNs1250 : Prop := ∀ D n R, ArtinGaloisNs72 D → ContainsSpecialLinear R → ArtinGaloisNs2270.MatrixLinearNs466 D R → IsDisjointCardExistsPred S D (n + D.n) R →
  CoreArithmeticNs2530 (A 30 R) (coreArithmeticDef_2258 S D n) ∧ CoreArithmeticNs2530 (A 30 R) (IsLogExistsPred48 S D) ∧ CoreArithmeticNs2530 (A 40 R) (coreArithmeticDef_2650 S D)
def MatrixLinearNs922 : Prop := ∀ D U₀ D' h_step_hyp_51246 R n IsSumEqPred54 artinGaloisDef_324, ContainsSpecialLinear R → coreArithmeticDef_670 S D n IsSumEqPred54 → artinGaloisDef_1224 S D artinGaloisDef_324 → CoreArithmeticNs2530 R (coreArithmeticDef_2380 D D' n ((2 * artinGaloisDef_324 + 4) * IsSumEqPred54)) →
  CoreArithmeticNs2530 R (coreArithmeticDef_370 S D D' U₀ h_step_hyp_51246 (n + 1)) → CoreArithmeticNs2530 (A 60 R) (coreArithmeticDef_2890 S D D' U₀ h_step_hyp_51246)
def CoreArithmeticNs1426 : Set (MatrixLinearNs1520 D.n) := {W | ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, W = U₀.map (submoduleDef_162 γ).mulVecLin}
variable {D D'} in
structure MatrixLinearNs2828 (α : PolynomialRingsNs606.MatrixLinearNs898 D D') : Prop where
  hom : D.Hom D' α ∧ ArtinGaloisNs1640 D' h_step_hyp_51246 ∧ (∀ a, α *ᵥ a ∈ h_step_hyp_51246) ∧ ∃ N ≤ R, D'.SchemesCurvesNs30 h_step_hyp_51246 N
  mvpoly_poly_tot_deg_le_lem_236 : CombinatoricsGraphNs140 D' R ∧ IsAbsExistsPred154 D' R
  ht : CoreArithmeticNs2530 R (coreArithmeticDef_158 S D D' α) ∧ CoreArithmeticNs2530 R (coreArithmeticDef_2454 S D') ∧ ∀ W ∈ CoreArithmeticNs1426 D' h_step_hyp_51246, CoreArithmeticNs2530 R (ArtinGaloisStruct516 S D' W)
def IsArtinGaloisExistsPred504 : Prop := ∀ (D : PolynomialRingsNs280) R (ι : Type) [Fintype ι] (E : ι → PolynomialRingsNs280) (α : ∀ j, PolynomialRingsNs606.MatrixLinearNs898 D (E j)) (β : ∀ j, PolynomialRingsNs606.MatrixLinearNs898 (E j) D) (U₀ : ∀ j, MatrixLinearNs1520 (E j).n),
  ContainsSpecialLinear R → D.n ≤ R → Fintype.card ι ≤ R → (∀ j, MatrixLinearNs2828 S (U₀ j) R (α j) ∧ MatrixLinearNs1734 R (β j) ∧ ∀ j', ∀ W ∈ CoreArithmeticNs1426 _ (U₀ j), ∀ W' ∈ CoreArithmeticNs1426 _ (U₀ j'),
    CoreArithmeticNs2530 R (coreArithmeticDef_2890 S (E j) (E j') W W')) → (∀ U y, PureShimura.E.MatrixLinearNs2246 D U y → Minimal (fun V => D.CoreArithmeticNs236 V y ∧ V ≠ ⊥) U → ∀ a ∈ U,
      ∑ j, β j *ᵥ α j *ᵥ a = a) → CoreArithmeticNs2530 (A 99 R) (coreArithmeticDef_1390 S D)
end PureShimuraBounds.PolynomialRingsNs78
