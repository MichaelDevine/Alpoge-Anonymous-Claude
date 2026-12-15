import Proofs.WittSubspace.FixedDegreeDefsWittMvpoly2Part2
import Proofs.WittSubspace.FixedDegreeDefsIndexPart2
import Proofs.WittSubspace.FixedDegreeDefsCoreArithmetic724Part2

namespace Arithmetic2.FixedDegree

theorem core_arithmetic_prop_of_deg_lem_2 (chain : SubmoduleStruct22) (mono : MatrixLinearNs1548) (witt_matrix_sum_eq_lem : IsPrimeEqPred118)
    (change : MatrixLinearNs532) (weight : PolynomialRingsNs1490) (degree : CoreArithmeticNs1162)
    (convexMeasureDef_208 : IsPrimeLePred114)
    (witt_subspace_exists_lem_72 : WittSubspaceNs1110) (h_step_hyp_45584 : MatrixLinearNs2252) (top : WittSubspaceNs326) (matrixDef_68 : WittSubspaceNs978)
    (defect : WittSubspaceNs110) (wittSubspaceDef_534 : WittSubspaceNs1042) (inverse : IsWittSubspaceEqPred568)
    (core_arithmetic_eq_lem_18102 : WittSubspaceNs1146)
    (shift : MatrixLinearNs560) (step : WittSubspaceNs852) (core_arithmetic_prop_lem_1624 : WittSubspaceNs458) (tac_step_30 : WittSubspaceSpacesNs) :
    IsWittSubspaceEqPred206 := by
  intro span linear mvpolyPolyDef_1390 normal artin_galois_eq_lem_7100 IsPolynomialRingsLePred192 G hG
  have inv := inverse span
  exact tac_step_30 chain span weight witt_subspace_exists_lem_72 h_step_hyp_45584 degree
    (step span mvpolyPolyDef_1390 weight (top span normal mono weight h_step_hyp_45584)
      (wittSubspaceDef_534 span linear mvpolyPolyDef_1390 IsPolynomialRingsLePred192 weight (matrixDef_68 span artin_galois_eq_lem_7100 convexMeasureDef_208 weight)
        (defect span linear change))
      (core_arithmetic_eq_lem_18102 span linear change inv))
    (shift span linear witt_matrix_sum_eq_lem weight inv) G (core_arithmetic_prop_lem_1624 span degree G hG)

end Arithmetic2.FixedDegree

namespace Arithmetic2.FixedDegree
open NumberField Matrix

theorem matrix_linear_prop_lem_1484 (hD : WittSubspaceNs328) (hF : WittSubspaceNs126)
    (hE : MatrixLinearNs1308) (hI : WittSubspaceNs758) (hM : FinPlaceMatrixMonoStruct)
    (hA : WittSubspaceNs998) (hP : WittSubspaceNs832) : IsWittSubspaceEqPred1572 := by
  intro hB F ι _ _ _ _ s V Φ S hV hΦ
  have hst : CoreArithmeticNs1966 V Φ S := ⟨hV, hΦ⟩
  obtain ⟨C, hC⟩ := hE (hF hD) F ι s V Φ S hst
  have hpos : ∀ k, 0 < infPlaceFinPlaceMatrixDef V (fun i => C i k) := fun k =>
    (hI F ι s V _).2 hV fun h => hC.1 (Matrix.det_eq_zero_of_column_eq_zero k fun i =>
      congrFun h i)
  refine ⟨C, fun k => Real.log (infPlaceFinPlaceMatrixDef V (fun i => C i k)), hC.1, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Real.log_le_log (hpos a) (hM F ι s V Φ C hC hab)
  · intro l k
    refine ⟨fun w => ?_, fun w => ?_⟩
    · have h := (hC.2 k).1 w l
      rw [← Matrix.mul_assoc]
      exact h
    · rw [Real.exp_log (hpos k)]
      exact (hI F ι s V (fun i => C i k)).1 w l
  · intro k
    rw [Real.log_le_iff_le_exp (hpos k)]
    exact hA hB F ι s V Φ S hst C hC k
  · intro j T o o' h₁ h₂
    exact hP F ι s V Φ S hst C hC j T o o' h₁ h₂

end Arithmetic2.FixedDegree

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial NumberField Module PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.EffectiveForm WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612 Arithmetic2.RelativeForm
open Arithmetic2.One (lead MatrixStruct32)
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open AbcStatement (ht)
open Fintype (card)

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]

def matrixMatrixDef_194 {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) : Matrix ι (Fin s) F :=
  fun l a => V a l / x l

def finPlaceMatrixDef_2 (κ : WittSubspaceNs8 ι) (u : F) : Matrix ι ι F :=
  if κ.kind = 1 then (Matrix.updateCol (1 : Matrix ι ι F) κ.i₀ fun l => (κ.e l : F) / u)⁻¹
  else 1

def IsFinPlaceMatrixPropPred2 (x : ι → F) (Φ : FinitePlace F → Matrix ι ι F) (S : Finset (FinitePlace F)) :
    Prop :=
  ∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1) ∧
    ∀ v : ι → F, (∀ l, w ((Φ w).mulVec (fun l => v l / x l) l) ≤ 1) → IsIdealNormIdealMatrixExistsPred w x v

def IsFinPlaceMatrixPropPred6 {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) (Φ : FinitePlace F → Matrix ι ι F)
    (ν : Matrix ι (Fin s) F) (L : Fin s → ℝ) : Prop :=
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ ν = matrixMatrixDef_194 x V * C) ∧ Monotone L ∧
  (∀ l a, (∀ w : FinitePlace F, w ((Φ w * ν) l a) ≤ 1) ∧
    ∀ w : InfinitePlace F, w (ν l a) ≤ Real.exp (L a)) ∧
  (∀ a, L a ≤ ∑ l, ∑ b, ht (matrixMatrixDef_194 x V l b) + 2 * finrankLogDef_14 F) ∧
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ), (∀ w ∈ T, ∀ τ, w (lead (Φ w * ν) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead ν τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, L k ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * finrankLogDef_14 F)

def IsInfPlaceFinPlacePropPred (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (inf_place_fld_8 : InfinitePlace F → WittSubspaceNs8 ι)
    (κ₁ : FinitePlace F → WittSubspaceNs8 ι) (S : Finset (FinitePlace F)) : Prop :=
  (∀ a, u a ≠ 0 ∧ ht (u a) ≤ (6 * K + 1) * J) ∧
  (∀ w, (inf_place_fld_8 w).IsLinearRecurrenceEqZeroPred W ∧ (inf_place_fld_8 w).real = true ∧ (inf_place_fld_8 w).kind = 2 ∧ w (u true) ≤ 1 ∧
    ∀ l, w (x l * u true ^ (-(inf_place_fld_8 w).e l)) ≤ 1 ∧ w (u true ^ ((inf_place_fld_8 w).e l + 1) / x l) ≤ 1) ∧
  (∀ w, (κ₁ w).IsLinearRecurrenceEqZeroPred W ∧ (κ₁ w).real = false ∧ (w ∉ S → (κ₁ w).kind = 0) ∧
    w (u false) ≤ 1 ∧
    (∀ l, w (x l * u false ^ (-(κ₁ w).e l)) ≤ 1 ∧
      w (u false ^ ((κ₁ w).e l + if (κ₁ w).kind = 2 then 1 else 0) / x l) ≤ 1) ∧
    ((κ₁ w).kind = 1 → order w (u false) = 1 ∧ w ((κ₁ w).e (κ₁ w).i₀) = 1)) ∧
  -(∑ w : InfinitePlace F, w.mult * (inf_place_fld_8 w).artin_galois_exists_lem_16 D W * Real.log (w (u true)) +
    ∑ w ∈ S, (κ₁ w).artin_galois_exists_lem_16 D W * Real.log (w (u false))) ≤
    (D + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) +
      finrank ℚ F * (10 * (K + 1) ^ 2 * J)
end Defs

def MatrixLinearNs1008 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r g : ℕ)
  (𝓛 : PolynomialRingsNs116 (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A, 𝓛.PolynomialRingsNs10 g → s + r ≤ g →
  ArtinGaloisNs1958 𝓛 c x V A → ∀ a l, QuotOfSize ((g + 1) ^ 3) (Sum.elim c x) (V a l)

def WittSubspaceNs910 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (inf_place_fld_8 : InfinitePlace F → WittSubspaceNs8 ι)
  (κ₁ : FinitePlace F → WittSubspaceNs8 ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  IsInfPlaceFinPlacePropPred K D W x J u inf_place_fld_8 κ₁ S → IsFinPlaceMatrixPropPred2 x (fun w => finPlaceMatrixDef_2 (κ₁ w) (u false)) S

def FinPlaceMatrixStruct2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (k s r : ℕ)
  (x : Fin s ⊕ Fin r → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
  (Φ : FinitePlace F → Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) (S : Finset (FinitePlace F))
  (J : ℝ), 0 < k → (∀ l, x l ≠ 0) → (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  IsFinPlaceMatrixPropPred2 x Φ S → ¬ IsInfPlaceMatrixExpExistsPred x V (J / k) →
  ∃ ν L, IsFinPlaceMatrixPropPred6 x V Φ ν L ∧ ∀ a, J / k < L a

def CoreArithmeticNs3280 : Prop := ∀ s r K W : ℕ, 0 < s → s + r ≤ K → (K + 1) ^ K ≤ W →
  ∃ (φ : Type) (_ : Fintype φ) (κ : φ → WittSubspaceNs8 (Fin s ⊕ Fin r))
    (τ : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)),
    card φ ≤ (W + 2) ^ (4 * K) ∧ (∀ f, (κ f).IsLinearRecurrenceEqZeroPred W) ∧
      ∀ κ' : WittSubspaceNs8 (Fin s ⊕ Fin r), κ'.IsLinearRecurrenceEqZeroPred W → ∀ τ', ∃ f, κ f = κ' ∧ τ f = τ'

def WittSubspaceStruct300 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K W g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), K ≤ W → W ≤ g →
  (artinGaloisDef_40 0 2 g : ℝ) * (height_2 c + finrankLogDef_14 F) ≤ J →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * finrankLogDef_14 F ≤ J

def InfPlaceFinPlaceMatrixStruct2 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (K k s r D W T θ y g : ℕ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A
  (J : ℝ) (u : Bool → F) (inf_place_fld_8 : InfinitePlace F → WittSubspaceNs8 (Fin s ⊕ Fin r))
  (κ₁ : FinitePlace F → WittSubspaceNs8 (Fin s ⊕ Fin r)) (S : Finset (FinitePlace F))
  (ν : Matrix (Fin s ⊕ Fin r) (Fin s) F) (L : Fin s → ℝ),
  0 < k → 0 < s → s + r ≤ K → D + 1 ≤ T → T ≤ W → (K + 1) ^ K ≤ W → r * T + 3 ≤ θ + y →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  𝓛.PolynomialRingsNs10 g → ArtinGaloisNs1958 𝓛 c x V A → G g * (height_2 c + finrankLogDef_14 F) ≤ J → ∑ l, ht (x l) ≤ K * J →
  ¬ IsInfPlaceMatrixExpExistsPred x V (J / k) → (∀ a l, QuotOfSize ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
  IsInfPlaceFinPlacePropPred K D W x J u inf_place_fld_8 κ₁ S → IsFinPlaceMatrixPropPred6 x V (fun w => finPlaceMatrixDef_2 (κ₁ w) (u false)) ν L →
  (∀ a, J / k < L a) →
  ∃ (φ : Type) (_ : Fintype φ) (P : WittSubspaceNs422 s r φ), card φ ≤ (W + 2) ^ (4 * K) ∧
    P.CoreArithmeticNs2644 W T θ (G g) ∧ ∀ e : ℕ, ∃ (z : CoreArithmeticNs64 s r φ F) (a : InfinitePlace F → φ)
      (b : FinitePlace F → φ), z.x = x ∧ P.MatrixLinearNs364 z D W T e (G g) ∧ P.WittSubspaceNs36 z (· ≠ 0) ∧
      P.IsWittSubspaceEqPred6 z (ht · ≤ G g * J) ∧ (∀ i, primePrimeDef (fun i => subst c (𝓛.ρ i)) z i = 0) ∧
      (∀ j (w : InfinitePlace F) i, w (P.wittSubspaceDef_20 z j (a w) i) ≤ 1) ∧
      (∀ j (w : FinitePlace F) i, w (P.wittSubspaceDef_20 z j (b w) i) ≤ 1) ∧
      ∀ j, (∀ j' : Fin (s + 1), j = some j' → P.j₁ ≤ j'.val) →
        finrank ℚ F * J ≤ infPlaceFinPlaceDef_2 (z.β j) a b

def MatrixLinearNs336 : Prop := InfPlaceFinPlaceMatrixStruct6 → FinPlaceMatrixStruct2
def IsWittSubspaceEqPred864 : Prop := IsCoreArithmeticLePred296 → WittSubspaceStruct300
def IsWittSubspaceEqPred580 : Prop := IsCoreArithmeticLePred296 → CombinatoricsGraphNs518 → IsSumLePred28 (artinGaloisDef_40 0 1) → MatrixStruct32 →
  ArtinGaloisNs58 → CoreArithmeticNs3280 → InfPlaceFinPlaceMatrixStruct2 (artinGaloisDef_40 0 2)

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.RelativeForm
open Arithmetic2.One (MatrixStruct32)
open AbcStatement (ht)
open Fintype (card)

def MatrixStruct24 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (x : Fin s ⊕ Fin 0 → F)
  (V : Matrix (Fin s) (Fin s ⊕ Fin 0) F) (X : ℝ), 0 < s → 0 ≤ X → (∀ l, x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) → IsInfPlaceMatrixExpExistsPred x V X

def WittSubspaceNs1190 : Prop := IsCoreArithmeticLePred296 → WittSubspaceNs136 → IsSumLePred28 (artinGaloisDef_40 0 1) →
  ∀ (F : Type) [Field F] [NumberField F] (k s r g : ℕ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (c : 𝓛.γ → F)
    (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → k ≤ g → s + r ≤ g → ArtinGaloisNs1958 𝓛 c x V A →
    (∀ a l, QuotOfSize ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
    (artinGaloisDef_40 0 2 g : ℝ) * (height_2 c + finrankLogDef_14 F) ≤ J → ¬ IsInfPlaceMatrixExpExistsPred x V (J / k) →
    ∃ l, J ≤ artinGaloisDef_40 0 2 g * ht (x l)

def InfPlaceFinPlaceFinrankStruct : Prop := ∀ (F ι φ : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (inf_place_fld_8 : InfinitePlace F → WittSubspaceNs8 ι)
  (κ₁ : FinitePlace F → WittSubspaceNs8 ι) (S : Finset (FinitePlace F)) (sh : φ → WittSubspaceNs8 ι)
  (a : InfinitePlace F → φ) (b : FinitePlace F → φ) (l₁ : ι) (e t : ℕ), (∀ l, x l ≠ 0) →
  IsInfPlaceFinPlacePropPred K D W x J u inf_place_fld_8 κ₁ S → (∀ w, sh (a w) = inf_place_fld_8 w) → (∀ w, sh (b w) = κ₁ w) →
  finrank ℚ F * t * ht (x l₁) ≤
    infPlaceFinPlaceDef_2 (fun f => x l₁ ^ (if 0 ≤ (sh f).e l₁ then e + t else e)) a b

def WittSubspaceNs464 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (inf_place_fld_8 : InfinitePlace F → WittSubspaceNs8 ι)
  (κ₁ : FinitePlace F → WittSubspaceNs8 ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  IsInfPlaceFinPlacePropPred K D W x J u inf_place_fld_8 κ₁ S →
  -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) ≤ 2 * finrank ℚ F * ∑ l, ht (x l)

def IsWittSubspaceEqPred102 : Prop := IsCoreArithmeticLePred296 → CombinatoricsGraphNs518 → WittSubspaceNs136 →
  IsSumLePred28 (artinGaloisDef_40 0 1) → MatrixStruct32 → ArtinGaloisNs58 → CoreArithmeticNs3280 → InfPlaceFinPlaceMatrixStruct2 (artinGaloisDef_40 0 2)

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Arithmetic2.V.WittSubspaceNs66 Arithmetic2.RelativeForm
open Arithmetic2.One (MatrixStruct32)

theorem core_arithmetic_prop_lem_2288 (hq : MatrixLinearNs1008) (hf : WittSubspaceNs910)
    (hm : MatrixLinearNs336) (hc : CoreArithmeticNs3280) (hs : IsWittSubspaceEqPred864) (hp : IsWittSubspaceEqPred102) :
    WittSubspaceSignNs := by
  intro hF hB hBD hQ hP hLK hM hD F _ _ K k s r D W T θ y g 𝓛 c x V A J hk hs0 hK h_step_hyp_27566 h_eq_hyp_5894 hKW
    hθ hT h_nat_deg_le_hyp_114 hL h_le_hyp_8720 matrix_eq_zero_lem_168 hx artin_galois_eq_lem_4258
  have hx0 := h_le_hyp_8720.ne_zero
  have : Nonempty (Fin s ⊕ Fin r) := ⟨.inl ⟨0, hs0⟩⟩
  have h_le_hyp_7972 : K ≤ W := le_trans (Nat.lt_pow_self (by omega : 1 < K + 1)).le hKW
  obtain ⟨u, inf_place_fld_8, κ₁, S, hk'⟩ := hLK F (Fin s ⊕ Fin r) K D W x J (by simpa using hK) (by omega)
    (by omega) hx0 (hs hF F K W g 𝓛.γ c J h_le_hyp_7972 h_nat_deg_le_hyp_114 matrix_eq_zero_lem_168) hx
  have hΦ := hf F _ K D W x J u inf_place_fld_8 κ₁ S hx0 hk'
  obtain ⟨ν, L, hν, hL'⟩ := hm hM F k s r x V _ S J hk hx0 h_le_hyp_8720.dual hΦ artin_galois_eq_lem_4258
  exact hp hF hB hBD hQ hP hD hc F K k s r D W T θ y g 𝓛 c x V A J u inf_place_fld_8 κ₁ S ν L hk hs0 hK h_step_hyp_27566
    h_eq_hyp_5894 hKW hθ hT h_nat_deg_le_hyp_114 hL h_le_hyp_8720 matrix_eq_zero_lem_168 hx artin_galois_eq_lem_4258 (hq F s r g 𝓛 c x V A hL (by omega) h_le_hyp_8720) hk' hν hL'

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.RelativeForm
open Arithmetic2.One (lead mvpolyPolyMvpolyDef)
open AbcStatement (ht)
open Fintype (card)

structure WittSubspaceFactorsNs (F : Type) [Field F] [NumberField F] (s r : ℕ) where
  K : ℕ
  D : ℕ
  W : ℕ
  T : ℕ
  y : ℕ
  t : ℕ
  J : ℝ
  x : Fin s ⊕ Fin r → F
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) F
  L : Fin s → ℝ
  u : Bool → F
  inf_place_fld_8 : InfinitePlace F → WittSubspaceNs8 (Fin s ⊕ Fin r)
  κ₁ : FinitePlace F → WittSubspaceNs8 (Fin s ⊕ Fin r)

structure WittSubspaceStruct172 (s r : ℕ) (φ : Type) where
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  l₁ : Fin s ⊕ Fin r
  shape : φ → WittSubspaceNs8 (Fin s ⊕ Fin r)
  order : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)
  cls : WittSubspaceNs8 (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ

namespace WittSubspaceFactorsNs
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : WittSubspaceFactorsNs F s r)

def tensorLiouvilleDef_6 : ℕ := ⌈Real.exp (d.J / (10 * d.K * d.T))⌉₊

def logDef_26 : ℝ := Real.log d.tensorLiouvilleDef_6

def size (j : ℕ) (k : Fin (s + r)) : ℕ :=
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then
    ⌈(max (d.L ⟨k, h.2⟩) 0 + ((s + r) ^ 2 : ℕ) * Real.log 2) / d.logDef_26⌉₊
  else ⌈((s + r) ^ 2 : ℕ) * Real.log 2 / d.logDef_26⌉₊

def defect (j : ℕ) : ℕ :=
  if s ≤ j then d.y else
    defect (j + 1) + (2 * defect (j + 1) + 1) * (j + 2) + 1 + 11 * (d.K + 1)
termination_by s - j

def first : ℕ := max 1 (Finset.univ.filter fun k : Fin s => d.L k < 2 * d.K * d.J).card

def IsWittSubspaceLtPred22 (j : ℕ) : ℕ := if h : 0 < s + r then d.size j ⟨0, h⟩ else 0

def IsWittSubspaceLtPred52 (j : ℕ) : ℕ := if h : j - 1 < s + r then d.size j ⟨j - 1, h⟩ else 0

def power_2 (j : ℕ) : ℕ :=
  if j = d.first then
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + (d.defect j + 3) * d.IsWittSubspaceLtPred22 j -
      d.T * d.IsWittSubspaceLtPred22 j
  else
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + d.defect j * d.IsWittSubspaceLtPred52 j -
      d.defect (j - 1) * d.IsWittSubspaceLtPred52 j

end WittSubspaceFactorsNs

namespace WittSubspaceFactorsNs
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : WittSubspaceFactorsNs F s r) {φ : Type}

def matrixDef_10 (π : Fin (s + r) → Fin s ⊕ Fin r) (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  fun l k => if h : (k : ℕ) < j ∧ (k : ℕ) < s then d.ν l ⟨k, h.2⟩ else if l = π k then 1 else 0

def computableDef_40 (b : Bool) : F := if b then ((d.tensorLiouvilleDef_6 : ℕ) : F)⁻¹ else 1

def matrixDef_386 (ch : WittSubspaceStruct172 s r φ) (κ : WittSubspaceNs8 (Fin s ⊕ Fin r)) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  finPlaceMatrixDef_2 κ (d.u κ.real) * d.matrixDef_10 (ch.π j) j *
    Matrix.diagonal fun k => d.computableDef_40 κ.real ^ d.size j k
end WittSubspaceFactorsNs

section Factors
variable {F ι : Type} [Field F] {n : ℕ}

def PolynomialRingsNs46 (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (Y : Matrix ι (Fin n) F)
    (B : Matrix (Fin n) (Fin n) F) : Prop :=
  M = Y * B ∧ (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, QuotOfSize ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, QuotOfSize ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue F ℝ, (∀ i l, w (One.mvpolyPolyMvpolyDef M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧
      ∀ τ' j, w (lead M τ' j) ≤ c * w (lead M τ j)

open Classical in
def MatrixCardStruct (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) :
    Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F :=
  if ∀ i, lead M τ i ≠ 0 then Classical.epsilon fun p => PolynomialRingsNs46 M τ p.1 p.2 else (M, 1)

def matrixDef_434 {s r : ℕ} (w : AbsoluteValue F ℝ) (M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F) :
    Fin (s + r) ≃ Fin s ⊕ Fin r :=
  @Classical.epsilon _ ⟨finSumFinEquiv.symm⟩ fun τ =>
    (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.mvpolyPolyMvpolyDef M τ i l) ≤ w (lead M τ i.succ)
end Factors

namespace WittSubspaceFactorsNs
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : WittSubspaceFactorsNs F s r) {φ : Type}

def matrixDef_744 (ch : WittSubspaceStruct172 s r φ) (f : φ) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F × Matrix (Fin (s + r)) (Fin (s + r)) F :=
  MatrixCardStruct (d.matrixDef_386 ch (ch.shape f) j) (ch.order f (Fin.ofNat _ j))

def sum_exists_of_abs_lem (ch : WittSubspaceStruct172 s r φ) : WittSubspaceNs422 s r φ :=
  ⟨d.first, ch.π, d.size, d.defect, d.power_2, ch.shape, ch.l₁⟩

def mvpolyPolyCoeffDef (ch : WittSubspaceStruct172 s r φ) (e : ℕ) : CoreArithmeticNs64 s r φ F where
  x := d.x
  ν := d.ν
  u := d.u
  v := d.computableDef_40
  u' f l := d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l)
  t f l := d.u (ch.shape f).real ^ (if (ch.shape f).kind = 2 then 1 else 0) /
    (d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l))
  y j f q := match q.1 with
    | some l => if (ch.shape f).kind = 1 ∧ l = (ch.shape f).i₀ then 0
        else (d.matrixDef_744 ch f j).1 l q.2
    | none => if (ch.shape f).kind = 1 then (d.matrixDef_744 ch f j).1 (ch.shape f).i₀ q.2 else 0
  b j f q := (d.matrixDef_744 ch f j).2 q.1 q.2
  β o f := match o with
    | none => d.x ch.l₁ ^ (if 0 ≤ (ch.shape f).e ch.l₁ then e + d.t else e)
    | some j => (∏ l, d.x l) ^ d.D *
        (∏ i : Fin (s + r) with j.val ≤ i.val, (d.matrixDef_744 ch f j).2 i i) ^
          (d.T - 2 * d.defect j - 1) /
        (d.u (ch.shape f).real ^ (ch.shape f).artin_galois_exists_lem_16 d.D d.W *
          d.computableDef_40 (ch.shape f).real ^ d.power_2 j)

def finPlaceInfPlaceDef (ch : WittSubspaceStruct172 s r φ) (w : InfinitePlace F) : φ :=
  ch.cls (d.inf_place_fld_8 w) fun j => matrixDef_434 w.1 (d.matrixDef_386 ch (d.inf_place_fld_8 w) j)

def finPlaceDef_4 (ch : WittSubspaceStruct172 s r φ) (w : FinitePlace F) : φ :=
  ch.cls (d.κ₁ w) fun j => matrixDef_434 w.1 (d.matrixDef_386 ch (d.κ₁ w) j)
end WittSubspaceFactorsNs
end Arithmetic2.FixedDegree

end
