import Proofs.CoreArithmetic.CoreArithmeticNs3662MatrixLinearStruct290

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

def IsSchemesCurvesEqPred78 : Prop := IsCoreArithmeticPropPred48 fun _ _ F _ _ _ _ _ _ _ _ S M => ∀ (β γ : S.CoreArithmeticNs3758) (Z : Finset S.CoreArithmeticNs3758), γ ≠ β →
  γ ≠ S.matrix_linear_eq_lem_3368 β → ∃ a : F, (∀ i, M.v i a ≤ 1) ∧ (∀ δ, δ ∈ S.convexMeasureDef_14 ∨ δ ∈ Z ∨ δ = β ∨ δ = γ → a ∈ M.CoreArithmeticNs16 δ) ∧
    β.2.val (M.red β.1 a) = 0 ∧ γ.2.val (M.red γ.1 a) = 1

def IsArtinGaloisExistsPred300 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (S' : MatrixLinearNs2202 L) (M' : ComplexAnalyticNs64 Ω F S'), CoreArithmeticNs2878 b M' →
  ∀ π : S.ι ≃ S'.ι, (∀ i, M'.v (π i) = M.v i) → ∃ I : S.MatrixLinearNs62 S', I.π = π ∧
    (∀ i f, M.v i f ≤ 1 → M'.red (I.π i) f = I.φ i (M.red i f)) ∧ ∃ e : S.CoreArithmeticNs3758 ≃ S'.CoreArithmeticNs3758, ⇑e = I.matrix_linear_le_of_matrix_lem_2 ∧ M.ComplexAnalyticAnalysisNs M' e

def CoreArithmeticNs1798 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ _ b _ M => ∀ (S' : MatrixLinearNs2202 L) (M' : ComplexAnalyticNs64 Ω F S'), CoreArithmeticNs2878 b M' →
  ∀ e, M.ComplexAnalyticAnalysisNs M' e → ∀ x, ∃ γ, M.Over x γ ∧ M'.Over x (e γ)

def ArtinGaloisNs68 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (S' : MatrixLinearNs2202 L) (M' : ComplexAnalyticNs64 Ω F S'), CoreArithmeticNs2878 b M' →
  ∀ e, M.ComplexAnalyticAnalysisNs M' e → ∀ β, (∀ x, M'.Over x (e β) ↔ M.Over x β) ∧ e (S.matrix_linear_eq_lem_3368 β) = S'.matrix_linear_eq_lem_3368 (e β) ∧ M'.mvpolyPolySuppDef (e β) = M.mvpolyPolySuppDef β

def CoreArithmeticNs12 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [MatrixLinearNs232 L K] (T : K),
  IntermediateField.adjoin L {T} = ⊤ → ∃ pt : Option L → Place L K, MatrixLinearStruct290 T pt

def IsArtinGaloisNeZeroPred12 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β c m, c ≠ 0 → M.CoreArithmeticNs2922 b β c → M.IsCoreArithmeticLePred340 b β c m →
  (∀ a ∈ M.CoreArithmeticNs16 β, m (a - algebraMap Ω F (algebraMap L Ω (β.2.val (M.red β.1 a)))) < 1) ∧ (∀ i, m ≠ M.v i) ∧
  (∀ γ c', c' ≠ 0 → M.CoreArithmeticNs2922 b γ c' → M.IsCoreArithmeticLePred340 b γ c' m → γ = β ∨ γ = S.matrix_linear_eq_lem_3368 β) ∧
  (β ∈ S.convexMeasureDef_14 → matrixLinearDef_900 (m (M.par (S.matrix_linear_eq_lem_3368 β))) = M.mvpolyPolySuppDef β - matrixLinearDef_900 (b c))

def IsArtinGaloisExistsPred556 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.convexMeasureDef_14, ∀ c, M.CoreArithmeticNs2922 b β c →
  ∃ C : CutOutInWeight L Ω F, ConvexMeasureNs98 b M β c C

def IsSumMemPred4 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.convexMeasureDef_14, ∀ c (C : CutOutInWeight L Ω F),
  ConvexMeasureNs98 b M β c C → ∀ l a (e e₁ e₂ : Ω), C.m (e • a) = 1 → M.v β.1 (e₁ • a) = 1 → M.v (S.matrix_linear_eq_lem_3368 β).1 (e₂ • a) = 1 →
    ∑ᶠ (x) (_ : M.Over x β ∧ C.τ x = l), x.nat_deg_exists_lem a = (C.pt l).nat_deg_exists_lem (C.red (e • a)) +
      (if l = none then β.2.nat_deg_exists_lem (M.red β.1 (e₁ • a)) else 0) +
      if l = some 0 then (S.matrix_linear_eq_lem_3368 β).2.nat_deg_exists_lem (M.red (S.matrix_linear_eq_lem_3368 β).1 (e₂ • a)) else 0

def IsArtinGaloisExistsPred60 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.convexMeasureDef_14, ∀ c (C : CutOutInWeight L Ω F),
  ConvexMeasureNs98 b M β c C → ∀ w : Valuation F ℝ≥0, (∀ e, w (algebraMap Ω F e) = b e) → (∀ a ∈ M.CoreArithmeticNs16 β, w a ≤ 1) →
    ∃ l, ∀ a, (∀ x, M.Over x β → C.τ x = l → x.suppSumProdDef 0 a) → C.m a ≤ 1 → (l = none → M.v β.1 a ≤ 1) →
      (l = some 0 → M.v (S.matrix_linear_eq_lem_3368 β).1 a ≤ 1) → w a ≤ 1

def IsArtinGaloisLePred42 : Prop := IsCoreArithmeticPropPred48 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.convexMeasureDef_14, ∀ c m, M.CoreArithmeticNs2922 b β c → M.IsCoreArithmeticLePred340 b β c m →
  ∀ w : Valuation F ℝ≥0, (∀ e, w (algebraMap Ω F e) = b e) → (∀ a ∈ M.CoreArithmeticNs16 β, w a ≤ 1) → b c < w (M.par β) →
    ∀ a, (∀ x, M.Over x β → b c < b (x.val (M.par β)) → x.suppSumProdDef 0 a) → m a ≤ 1 → M.v β.1 a ≤ 1 → w a ≤ 1

def ArtinGaloisStruct240 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S : MatrixLinearNs2202 L)
  (E : Finset S.CoreArithmeticNs3758) (C : E → CutOutInWeight L Ω F), S.IsAbsMemPred20 E → Nonempty (S.CoreArithmeticNs1380 C)

def ArtinGaloisStruct532 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (S : MatrixLinearNs2202 L)
  (E : Finset S.CoreArithmeticNs3758) (C : E → CutOutInWeight L Ω F), S.IsAbsMemPred20 E → ∀ (I : S.CoreArithmeticNs1380 C) (M : ComplexAnalyticNs64 Ω F S), ∃ sp p, CoreArithmeticStruct254 M I sp p

def IsArtinGaloisPropPred138 (r : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
    (_ : Valuation Ω ℝ≥0) (S : MatrixLinearNs2202 L), ComplexAnalyticNs64 Ω F S → Prop) : Prop :=
  IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (E : Finset S.CoreArithmeticNs3758) (c : S.CoreArithmeticNs3758 → Ω) (C : E → CutOutInWeight L Ω F) (I : S.CoreArithmeticNs1380 C) sp p,
    S.IsAbsMemPred20 E → (∀ e : E, ConvexMeasureNs98 b M e.1 (c e.1) (C e)) → CoreArithmeticStruct254 M I sp p → r L Ω F b I.coreArithmeticDef_86 (M.matrix_linear_eq_lem_220 I sp p)

def IsArtinGaloisEqPred1562 : Prop := IsArtinGaloisPropPred138 fun _ _ _ _ _ _ _ _ b _ M => CoreArithmeticNs1792 b M.toCoreArithmeticNs3360 ∧ M.CoreArithmeticNs2600 b
def IsArtinGaloisEqPred364 : Prop := IsArtinGaloisPropPred138 fun _ _ _ _ _ _ _ _ _ _ M => M.WittSubspaceWeightsNs
def IsArtinGaloisEqPred1114 : Prop := IsArtinGaloisPropPred138 fun _ _ _ _ _ _ _ _ b _ M => M.ConvexMeasureNs1122 b

def IsArtinGaloisExistsPred14 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (E : Finset S.CoreArithmeticNs3758) (c : S.CoreArithmeticNs3758 → Ω), S.IsAbsMemPred20 E →
  (∀ β ∈ E, M.CoreArithmeticNs2922 b β (c β)) → ∃ (S' : MatrixLinearNs2202 L) (M' : ComplexAnalyticNs64 Ω F S') (e : M.CoreArithmeticNs40 M') (new : S.CoreArithmeticNs3758 → S'.ι),
    CoreArithmeticNs2878 b M' ∧ CoreArithmeticStruct244 e E new ∧ ∀ β ∈ E, M.IsCoreArithmeticLePred340 b β (c β) (M'.v (new β))

def CardStruct80 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S S' : MatrixLinearNs2202 L)
  (M : ComplexAnalyticNs64 Ω F S) (M' : ComplexAnalyticNs64 Ω F S') (e : M.CoreArithmeticNs40 M') E new, S.IsAbsMemPred20 E → CoreArithmeticStruct244 e E new →
    (∀ i, S'.d (e.ι i) = S.d i) ∧ S'.n = S.n + E.card ∧ ∀ β ∈ E, S'.d (new β) = 0 ∧
      ∀ γ ∈ S'.convexMeasureDef_14, γ.1 = new β ↔ γ = S'.matrix_linear_eq_lem_3368 (e.up β) ∨ γ = S'.matrix_linear_eq_lem_3368 (e.up (S.matrix_linear_eq_lem_3368 β))

def IsSumNePred2 : Prop := IsCoreArithmeticPropPred48 fun _ Ω _ _ _ _ _ _ _ _ _ S M => ∀ β ∈ S.convexMeasureDef_14, S.val (S.matrix_linear_eq_lem_3368 β).1 ≤ 2 →
  ∀ a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.log_eventually_lem_8 β).1 (c' • a) = 1 →
    ∑ᶠ (x) (_ : M.CoreArithmeticNs212 (S.matrix_linear_eq_lem_3368 β).1 x), x.nat_deg_exists_lem a = β.2.nat_deg_exists_lem (M.red β.1 (c • a)) +
      if S.log_eventually_lem_8 β ≠ β then (S.log_eventually_lem_8 β).2.nat_deg_exists_lem (M.red (S.log_eventually_lem_8 β).1 (c' • a)) else 0

def IsArtinGaloisLePred148 : Prop := IsCoreArithmeticPropPred48 fun _ _ _ _ _ _ _ _ _ _ _ S M => ∀ β ∈ S.convexMeasureDef_14, S.val (S.matrix_linear_eq_lem_3368 β).1 ≤ 2 → ∀ a,
  (∀ x, M.CoreArithmeticNs212 (S.matrix_linear_eq_lem_3368 β).1 x → x.suppSumProdDef 0 a) → M.v β.1 a ≤ 1 → M.v (S.log_eventually_lem_8 β).1 a ≤ 1 →
    ∀ γ : S.CoreArithmeticNs3758, γ.1 = (S.matrix_linear_eq_lem_3368 β).1 → a ∈ M.CoreArithmeticNs16 γ

def IsArtinGaloisExistsPred228 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.convexMeasureDef_14,
  (genus L (S.K (S.matrix_linear_eq_lem_3368 β).1) = 0 → ∃ p, M.CoreArithmeticNs2844 β p) ∧
    ∀ s s' : Ω, s ≠ 0 → s' ≠ 0 → ∃ G : F, M.v β.1 G = b s ∧ M.v (S.matrix_linear_eq_lem_3368 β).1 G = b s'

def IsArtinGaloisExistsPred80 : Prop := IsCoreArithmeticPropPred48 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.convexMeasureDef_14, S.val (S.matrix_linear_eq_lem_3368 β).1 = 2 →
  (S.log_eventually_lem_8 β).1 ≠ β.1 → ∃ (s : S.ι → Ω) (G : S.CoreArithmeticNs3758 → F), (∀ i, s i ≠ 0) ∧ s β.1 = 1 ∧
    matrixLinearDef_900 (b (s (S.log_eventually_lem_8 β).1)) = -M.log_card_sum_le_lem β ∧ (∀ γ ∈ S.convexMeasureDef_14, G (S.matrix_linear_eq_lem_3368 γ) = G γ ∧ M.v γ.1 (G γ) = b (s γ.1)) ∧
    (∀ x, (M.Over x β → x.nat_deg_exists_lem (G β) = 0) ∧ (M.Over x (S.log_eventually_lem_8 β) → x.nat_deg_exists_lem (G (S.log_eventually_lem_8 β)) = 0)) ∧
    β.2.nat_deg_exists_lem (M.IsPolynomialRingsExistsPred102 s G β) = -1 ∧ (S.matrix_linear_eq_lem_3368 β).2.nat_deg_exists_lem (M.IsPolynomialRingsExistsPred102 s G (S.matrix_linear_eq_lem_3368 β)) = 1 ∧
    (S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β)).2.nat_deg_exists_lem (M.IsPolynomialRingsExistsPred102 s G (S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β))) = -1 ∧ (S.log_eventually_lem_8 β).2.nat_deg_exists_lem (M.IsPolynomialRingsExistsPred102 s G (S.log_eventually_lem_8 β)) = 1

def IsArtinGaloisExistsPred346 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.convexMeasureDef_14, S.val (S.matrix_linear_eq_lem_3368 β).1 = 2 →
  genus L (S.K (S.matrix_linear_eq_lem_3368 β).1) = 0 → (S.log_eventually_lem_8 β).1 ≠ β.1 → ∃ (p p' : F) (c : Ω), M.CoreArithmeticNs2844 β p ∧ M.CoreArithmeticNs2844 (S.log_eventually_lem_8 β) p' ∧
    c ≠ 0 ∧ matrixLinearDef_900 (b c) = M.log_card_sum_le_lem β ∧ p * p' = algebraMap Ω F c

def IsArtinGaloisExistsPred158 : Prop := IsCoreArithmeticPropPred48 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ T, S.CoreArithmeticStruct336 T → ∃ p : S.CoreArithmeticNs3758 → F,
  ∀ β ∈ S.convexMeasureDef_14, (S.matrix_linear_eq_lem_3368 β).1 ∈ T → M.CoreArithmeticNs2844 β (p β) ∧ (S.log_eventually_lem_8 β ≠ β → ∃ c, c ≠ 0 ∧ b c < 1 ∧ matrixLinearDef_900 (b c) = M.log_card_sum_le_lem β ∧
    p β * p (S.log_eventually_lem_8 β) = algebraMap Ω F c)

def ArtinGaloisStruct576 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S : MatrixLinearNs2202 L) (T : Set S.ι),
  S.CoreArithmeticStruct336 T → ∃ D : S.CoreArithmeticNs2686 T, (∀ i ∈ T, ∃ β, (S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β)).1 = i) ∧ ∀ M : ComplexAnalyticNs64 Ω F S, ∃ sp, ∀ p β x,
    (M.derivDef_8 D sp p).Over x β ↔
      if (S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β)).1 ∈ T then M.CoreArithmeticNs212 (S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β)).1 x else M.Over x (S.coreArithmeticDef_1080 T β)

def IsArtinGaloisIffPred12 : Prop := IsCoreArithmeticPropPred48 fun _ _ _ _ _ _ _ _ _ _ b S M => ∀ T (D : S.CoreArithmeticNs2686 T) sp p, S.CoreArithmeticStruct336 T →
  (∀ i ∈ T, ∃ β, (S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β)).1 = i) → (∀ β x, (M.derivDef_8 D sp p).Over x β ↔
    if (S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β)).1 ∈ T then M.CoreArithmeticNs212 (S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β)).1 x else M.Over x (S.coreArithmeticDef_1080 T β)) →
      (M.derivDef_8 D sp p).WittSubspaceWeightsNs ∧ (M.derivDef_8 D sp p).CoreArithmeticNs2600 b

def CoreArithmeticNs162 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ T, S.CoreArithmeticStruct336 T →
  ∃ (S' : MatrixLinearNs2202 L) (M' : ComplexAnalyticNs64 Ω F S') (e : M'.CoreArithmeticNs40 M), CoreArithmeticNs2878 b M' ∧ (∀ i, i ∉ T ↔ ∃ i', e.ι i' = i) ∧
    S'.n + T.ncard = S.n ∧ (∀ β, e.up (S'.matrix_linear_eq_lem_3368 β) = S.next T (e.up β)) ∧
    ∀ β ∈ S'.convexMeasureDef_14, M'.mvpolyPolySuppDef β = if (S.matrix_linear_eq_lem_3368 (e.up β)).1 ∈ T then M.log_card_sum_le_lem (e.up β) else M.mvpolyPolySuppDef (e.up β)

def MatrixLinearNs2836 : Prop := IsCoreArithmeticPropPred48 fun _ _ _ _ _ _ _ _ _ _ b S M => ∀ β ∈ S.convexMeasureDef_14,
  (∃ c, c ≠ 0 ∧ 2 * matrixLinearDef_900 (b c) = M.mvpolyPolySuppDef β) ∧ (∀ c, c ≠ 0 → 2 * matrixLinearDef_900 (b c) = M.mvpolyPolySuppDef β → M.CoreArithmeticNs2922 b β c) ∧
  (∀ m m', M.IsCoreArithmeticExistsPred338 b β m → M.IsCoreArithmeticExistsPred338 b β m' → m = m') ∧ ∀ m, M.IsCoreArithmeticExistsPred338 b β m → M.IsCoreArithmeticExistsPred338 b (S.matrix_linear_eq_lem_3368 β) m

def IsCoreArithmeticExistsPred16 : Prop := IsCoreArithmeticPropPred48 fun L _ _ _ _ _ _ _ _ _ b S M => ∀ j, ConvexMeasureNs1540 L b j → M.MatrixLinearNs92 j →
  ∃ (π : Equiv.Perm S.ι) (ρ : Equiv.Perm S.CoreArithmeticNs3758), (∀ i, S.d (π i) = S.d i ∧ ∀ f, M.v (π i) (j.σ f) = M.v i f) ∧
    ∀ β, (ρ β).1 = π β.1 ∧ ρ (S.matrix_linear_eq_lem_3368 β) = S.matrix_linear_eq_lem_3368 (ρ β) ∧
      (β ∈ S.convexMeasureDef_14 → ∀ m m', M.IsCoreArithmeticExistsPred338 b β m → M.IsCoreArithmeticExistsPred338 b (ρ β) m' → ∀ f, m' (j.σ f) = m f)

def IsArtinGaloisIffPred114 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ q : ℤ → Prop,
  ∃ (E : Finset S.CoreArithmeticNs3758) (S' : MatrixLinearNs2202 L) (M' : ComplexAnalyticNs64 Ω F S') (e : M.CoreArithmeticNs40 M') (new : S.CoreArithmeticNs3758 → S'.ι), S.IsAbsMemPred20 E ∧
    (∀ β ∈ S.convexMeasureDef_14, β ∈ E ∨ S.matrix_linear_eq_lem_3368 β ∈ E ↔ q (S.d β.1) ∧ q (S.d (S.matrix_linear_eq_lem_3368 β).1)) ∧ CoreArithmeticNs2878 b M' ∧ CoreArithmeticStruct244 e E new ∧
      ∀ j, ConvexMeasureNs1540 L b j → M.MatrixLinearNs92 j → M'.MatrixLinearNs92 j

def Count2 : Prop := ∀ (L : Type) [Field L] (S : MatrixLinearNs2202 L) (E : Finset S.CoreArithmeticNs3758), S.ComplexAnalyticNs122 → S.IsCoreArithmeticEqZeroPred4 → 0 < ∑ i, S.d i →
  S.IsAbsMemPred20 E → E.Nonempty → (∀ β ∈ E, S.d β.1 = 0 ∧ S.d (S.matrix_linear_eq_lem_3368 β).1 = 0) →
    E.card < {i | ∃ β : S.CoreArithmeticNs3758, β.1 = i ∧ (β ∈ E ∨ S.matrix_linear_eq_lem_3368 β ∈ E)}.ncard

def PolynomialRingsNs84 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S S' : MatrixLinearNs2202 L)
  (M : ComplexAnalyticNs64 Ω F S) (M' : ComplexAnalyticNs64 Ω F S') (e : M.CoreArithmeticNs40 M') E new, S.IsAbsMemPred20 E → CoreArithmeticStruct244 e E new → S.IsCoreArithmeticEqZeroPred4 →
    (∀ β ∈ S.convexMeasureDef_14, β ∈ E ∨ S.matrix_linear_eq_lem_3368 β ∈ E ↔ S.d β.1 = 0 ∧ S.d (S.matrix_linear_eq_lem_3368 β).1 = 0) →
      S'.CoreArithmeticStruct336 (e.ι '' {i | ∃ β : S.CoreArithmeticNs3758, β.1 = i ∧ (β ∈ E ∨ S.matrix_linear_eq_lem_3368 β ∈ E)})

def IsArtinGaloisExistsPred386 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ _ b S M => ¬S.IsCoreArithmeticEqZeroPred4 →
  ∃ (S' : MatrixLinearNs2202 L) (M' : ComplexAnalyticNs64 Ω F S'), CoreArithmeticNs2878 b M' ∧ S'.n < S.n ∧ ∀ j, ConvexMeasureNs1540 L b j → M.MatrixLinearNs92 j → M'.MatrixLinearNs92 j

def IsArtinGaloisExistsPred376 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ _ b S M => S.IsCoreArithmeticEqZeroPred4 →
  (∃ β ∈ S.convexMeasureDef_14, S.d β.1 = 0 ∧ S.d (S.matrix_linear_eq_lem_3368 β).1 = 0) →
  ∃ (S' : MatrixLinearNs2202 L) (M' : ComplexAnalyticNs64 Ω F S'), CoreArithmeticNs2878 b M' ∧ S'.n < S.n ∧ ∀ j, ConvexMeasureNs1540 L b j → M.MatrixLinearNs92 j → M'.MatrixLinearNs92 j

def PolynomialRingsNs1778 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ _ b S M => S.IsMatrixLinearIffPred42 → ∀ β ∈ S.coreArithmeticDef_324, ∀ η > 0,
  ∃ (S' : MatrixLinearNs2202 L) (M' : ComplexAnalyticNs64 Ω F S'), CoreArithmeticNs2878 b M' ∧ ∃ β' ∈ S'.convexMeasureDef_14, M'.v β'.1 = M.v β.1 ∧
    (∀ a, β'.2.nat_deg_exists_lem (M'.red β'.1 a) = β.2.nat_deg_exists_lem (M.red β.1 a)) ∧ M.log_card_sum_le_lem β - η ≤ M'.mvpolyPolySuppDef β' ∧ M'.mvpolyPolySuppDef β' ≤ M.log_card_sum_le_lem β

def PolynomialRingsBoundsNs4 : Prop := Ground → CoreArithmeticNs2030 → IsContMatrixAbsExistsPred2 → IsSchemesCurvesEqPred78
def IsArtinGaloisEqPred422 : Prop := Ground → CoreArithmeticNs2030 → IsArtinGaloisExistsPred300
def IsArtinGaloisEqPred2170 : Prop := Ground → CoreArithmeticNs2030 → IsContMatrixAbsExistsPred2 → CoreArithmeticNs1798
def IsCoreArithmeticEqPred48 : Prop := Ground → CoreArithmeticNs2030 → IsSchemesCurvesEqPred78 → CoreArithmeticNs1798 → ArtinGaloisNs68
def IsPolynomialRingsEqPred1366 : Prop := Ground → CoreArithmeticNs2030 → IsArtinGaloisExistsPred300 → ArtinGaloisNs68 → PolynomialRingsStruct6
def CoreArithmeticNs1992 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs12
def IsArtinGaloisEqPred1680 : Prop := Ground → CoreArithmeticNs2030 → IsSchemesCurvesEqPred78 → IsArtinGaloisNeZeroPred12
def IsArtinGaloisEqPred1696 : Prop := Ground → CoreArithmeticNs2030 → CoreArithmeticNs12 → IsArtinGaloisNeZeroPred12 → IsArtinGaloisExistsPred556
def IsArtinGaloisEqPred1250 : Prop := Ground → CoreArithmeticNs2030 → IsArtinGaloisNeZeroPred12 → IsSumMemPred4
def IsArtinGaloisEqPred1076 : Prop := Ground → CoreArithmeticNs2030 → IsArtinGaloisLePred42
def IsArtinGaloisEqPred736 : Prop := Ground → CoreArithmeticNs2030 → IsArtinGaloisLePred42 → IsArtinGaloisExistsPred60
def IsArtinGaloisEqPred1102 : Prop := ArtinGaloisStruct240
def IsArtinGaloisEqPred512 : Prop := ArtinGaloisStruct532
def IsArtinGaloisEqPred1818 : Prop := Ground → CoreArithmeticNs2030 → IsArtinGaloisNeZeroPred12 → IsArtinGaloisExistsPred60 → IsArtinGaloisEqPred1562
def IsArtinGaloisEqPred2114 : Prop := Ground → CoreArithmeticNs2030 → IsSumMemPred4 → IsArtinGaloisEqPred364
def IsArtinGaloisEqPred260 : Prop := Ground → CoreArithmeticNs2030 → IsArtinGaloisEqPred1114
def IsArtinGaloisEqPred1414 : Prop := IsArtinGaloisExistsPred556 → ArtinGaloisStruct240 → ArtinGaloisStruct532 → IsArtinGaloisEqPred1562 → IsArtinGaloisEqPred364 → IsArtinGaloisEqPred1114 → IsArtinGaloisExistsPred14
def IsArtinGaloisEqPred1478 : Prop := CoreArithmeticStruct422 → CardStruct80
def IsArtinGaloisEqPred356 : Prop := Ground → CoreArithmeticNs2030 → IsSumNePred2
def IsArtinGaloisEqPred1430 : Prop := Ground → CoreArithmeticNs2030 → IsArtinGaloisLePred148
def IsArtinGaloisEqPred584 : Prop := Ground → CoreArithmeticNs2030 → IsContMatrixAbsExistsPred2 → IsArtinGaloisExistsPred228
def IsArtinGaloisEqPred372 : Prop := Ground → CoreArithmeticNs2030 → IsArtinGaloisExistsPred228 → IsArtinGaloisExistsPred80
def IsArtinGaloisEqPred1908 : Prop := Ground → CoreArithmeticNs2030 → IsContMatrixAbsExistsPred2 → IsSumNePred2 → IsArtinGaloisExistsPred80 → IsArtinGaloisExistsPred346
def IsArtinGaloisEqPred1756 : Prop := Ground → CoreArithmeticNs2030 → IsArtinGaloisExistsPred228 → IsArtinGaloisExistsPred346 → IsArtinGaloisExistsPred158
def IsArtinGaloisEqPred268 : Prop := CoreArithmeticStruct422 → ArtinGaloisStruct576
def IsArtinGaloisEqPred2080 : Prop := Ground → CoreArithmeticNs2030 → IsSumNePred2 → IsArtinGaloisLePred148 → IsArtinGaloisIffPred12
def IsMatrixLinearEqPred1930 : Prop := Ground → CoreArithmeticNs2030 → IsArtinGaloisExistsPred158 → ArtinGaloisStruct576 → IsArtinGaloisIffPred12 → CoreArithmeticNs162
def IsArtinGaloisEqPred832 : Prop := Ground → CoreArithmeticNs2030 → MatrixLinearNs2836
def IsArtinGaloisEqPred1316 : Prop := Ground → CoreArithmeticNs2030 → PolynomialRingsStruct6 → IsArtinGaloisNeZeroPred12 → MatrixLinearNs2836 → IsCoreArithmeticExistsPred16
def IsArtinGaloisEqPred434 : Prop := IsArtinGaloisExistsPred14 → MatrixLinearNs2836 → IsCoreArithmeticExistsPred16 → IsArtinGaloisIffPred114
def IsArtinGaloisEqPred1396 : Prop := CoreArithmeticStruct422 → Count2
def IsArtinGaloisEqPred318 : Prop := CoreArithmeticStruct422 → PolynomialRingsNs84
def IsArtinGaloisEqPred1780 : Prop := CoreArithmeticNs2030 → IsMvpolyPolyAbsNeZeroPred → CoreArithmeticNs162 → IsCoreArithmeticExistsPred16 → IsArtinGaloisExistsPred386
def IsArtinGaloisEqPred1006 : Prop := CoreArithmeticNs2030 → IsMvpolyPolyAbsNeZeroPred → CardStruct80 → CoreArithmeticNs162 → IsCoreArithmeticExistsPred16 → IsArtinGaloisIffPred114 → Count2 → PolynomialRingsNs84 → IsArtinGaloisExistsPred376
def PolynomialRingsNs2064 : Prop := CoreArithmeticNs2030 → IsMatrixLinearExistsPred186 → CardStruct80 → IsArtinGaloisIffPred114 → IsArtinGaloisExistsPred386 → IsArtinGaloisExistsPred376 → IsMatrixLinearExistsPred14
def IsArtinGaloisEqPred1966 : Prop := Ground → CoreArithmeticNs2030 → IsArtinGaloisNeZeroPred12 → IsArtinGaloisExistsPred14 → CardStruct80 → CoreArithmeticNs162 → PolynomialRingsNs1778
def IsArtinGaloisEqPred560 : Prop := Ground → CoreArithmeticNs2030 → IsContMatrixAbsExistsPred2 → PolynomialRingsNs1778 → IsMatrixLinearExistsPred354

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
