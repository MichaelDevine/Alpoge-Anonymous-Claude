import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearPred70

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open Module
open scoped NNReal Classical

def IsCoreArithmeticPropPred44 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0), Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] (t : Ω),
    CoreArithmeticValuesNs L t → ∀ (X : Frame Ω F) (b : ArtinGaloisDefsNs6 L t), p L Ω F X b.1

structure MatrixLinearNs2202.MatrixLinearNs62 {L : Type} [Field L] (S S' : MatrixLinearNs2202 L) where
  π : S.ι ≃ S'.ι
  φ : ∀ i, S.K i ≃ₐ[L] S'.K (π i)

def MatrixLinearNs2202.MatrixLinearNs62.matrix_linear_le_of_matrix_lem_2 {L : Type} [Field L] {S S' : MatrixLinearNs2202 L} (I : S.MatrixLinearNs62 S') (β : S.CoreArithmeticNs3758) : S'.CoreArithmeticNs3758 :=
  ⟨I.π β.1, β.2.convex_measure_le_lem_14 ⟨(I.φ β.1).toRingEquiv, .refl L, (I.φ β.1).commutes⟩⟩

def MatrixLinearNs2202.val {L : Type} [Field L] (S : MatrixLinearNs2202 L) (i : S.ι) : ℕ := (S.convexMeasureDef_14.filter fun β => β.1 = i).card

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

namespace ComplexAnalyticNs64
variable {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (b : Valuation Ω ℝ≥0)

def CoreArithmeticNs2922 (β : S.CoreArithmeticNs3758) (ξ : Ω) : Prop := b ξ < 1 ∧ (β ∈ S.convexMeasureDef_14 → M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β) < b ξ)

def One (β : S.CoreArithmeticNs3758) (u : F) : Prop := (∀ x, M.Over x β → x.nat_deg_exists_lem u = 0 ∧ b (x.val u - 1) < 1) ∧
  ∀ β' ∈ ({β, S.matrix_linear_eq_lem_3368 β} : Set S.CoreArithmeticNs3758), M.v β'.1 u = 1 ∧ β'.2.suppSumProdDef 1 (M.red β'.1 u - 1)

def IsCoreArithmeticLePred340 (β : S.CoreArithmeticNs3758) (c : Ω) (m : Valuation F ℝ≥0) : Prop :=
  ArtinGaloisNs1820 b m (M.par β / algebraMap Ω F c) ∧ ∀ a ∈ M.CoreArithmeticNs16 β, m a ≤ 1

def move {F' : Type} [Field F'] [Algebra Ω F'] (j : CoreArithmeticValuesNs2 Ω F' F) : ComplexAnalyticNs64 Ω F' S where
  v i := (M.v i).comap j.σ.toRingHom
  red i f := M.red i (j.σ f)
  z i := j.σ.symm (M.z i)
  sp x := M.sp (x.convex_measure_le_lem_14 j)
  par β := j.σ.symm (M.par β)

end ComplexAnalyticNs64

structure CoreArithmeticNs2878 (b : Valuation Ω ℝ≥0) {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) : Prop extends CoreArithmeticNs1792 b M.toCoreArithmeticNs3360 where
  slope : ∀ β a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.matrix_linear_eq_lem_3368 β).1 (c' • a) = 1 →
    ∑ᶠ (x) (_ : M.Over x β), x.nat_deg_exists_lem a = β.2.nat_deg_exists_lem (M.red β.1 (c • a)) +
      if β ∈ S.convexMeasureDef_14 then (S.matrix_linear_eq_lem_3368 β).2.nat_deg_exists_lem (M.red (S.matrix_linear_eq_lem_3368 β).1 (c' • a)) else 0
  par : ∀ β, M.par β ∈ M.CoreArithmeticNs16 β ∧ β.2.nat_deg_exists_lem (M.red β.1 (M.par β)) = 1 ∧
    (β ∈ S.convexMeasureDef_14 → ∃ c, c ≠ 0 ∧ b c < 1 ∧ M.par β * M.par (S.matrix_linear_eq_lem_3368 β) = algebraMap Ω F c)
  centre : ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → ∃ β, ∀ a ∈ M.CoreArithmeticNs16 β, w a ≤ 1

theorem IsModel.pre {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} (h : IsModel X b M) :
    CoreArithmeticNs2878 b M :=
  ⟨h.toCoreArithmeticNs1792, h.slope, h.par, h.centre⟩

def IsCoreArithmeticPropPred48 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0) (S : MatrixLinearNs2202 L), ComplexAnalyticNs64 Ω F S → Prop) : Prop :=
  IsCoreArithmeticPropPred44 fun L Ω F _ _ _ _ _ _ X b => ∀ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S), CoreArithmeticNs2878 b M → p L Ω F X b S M

def CoreArithmeticStruct422 : Prop := ∀ (L : Type) [Field L] (S : MatrixLinearNs2202 L),
  (∀ i, S.d i = 2 * genus L (S.K i) - 2 + S.val i) ∧ (∀ i P, S.matrixLinearDef_696 i P = if ⟨i, P⟩ ∈ S.convexMeasureDef_14 then 1 else 0) ∧
  (∀ β, S.gen β ≠ 0 ∧ β.2.nat_deg_exists_lem (S.gen β) = (S.X β.1).K β.2 + S.matrixLinearDef_696 β.1 β.2) ∧
  (∀ β ∈ S.convexMeasureDef_14, S.val (S.matrix_linear_eq_lem_3368 β).1 = 2 → S.log_eventually_lem_8 β ∈ S.convexMeasureDef_14 ∧ S.log_eventually_lem_8 β ≠ β ∧ S.log_eventually_lem_8 (S.log_eventually_lem_8 β) = β ∧
    ∀ γ ∈ S.convexMeasureDef_14, γ.1 = (S.matrix_linear_eq_lem_3368 β).1 ↔ γ = S.matrix_linear_eq_lem_3368 β ∨ γ = S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β)) ∧
  (S.IsMatrixLinearIffPred42 → ∀ β ∈ S.convexMeasureDef_14, (β ∈ S.coreArithmeticDef_324 ↔ S.matrix_linear_eq_lem_3368 β ∉ S.coreArithmeticDef_324) ∧
    (β ∈ S.coreArithmeticDef_324 → S.val (S.matrix_linear_eq_lem_3368 β).1 = 2 ∧ S.log_eventually_lem_8 β ∈ S.coreArithmeticDef_324)) ∧
  (∀ n E q, (∀ β ∈ S.convexMeasureDef_14, E β.1 β.2 = 0) → (q ∈ S.CoreArithmeticStepNs2 n E ↔
    (∀ i, q i ∈ (S.X i).R n (n • S.matrixLinearDef_696 i + E i)) ∧ ∀ β ∈ S.convexMeasureDef_14,
      β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.matrix_linear_eq_lem_3368 β).2.val (q (S.matrix_linear_eq_lem_3368 β).1 * S.gen (S.matrix_linear_eq_lem_3368 β) ^ n))) ∧
  ∀ (S' : MatrixLinearNs2202 L) (I : S.MatrixLinearNs62 S'), Function.Bijective I.matrix_linear_le_of_matrix_lem_2 ∧ ((∀ β, I.matrix_linear_le_of_matrix_lem_2 (S.matrix_linear_eq_lem_3368 β) = S'.matrix_linear_eq_lem_3368 (I.matrix_linear_le_of_matrix_lem_2 β)) →
    (∀ β, I.matrix_linear_le_of_matrix_lem_2 β ∈ S'.convexMeasureDef_14 ↔ β ∈ S.convexMeasureDef_14) ∧ ∀ i, S'.d (I.π i) = S.d i ∧ S'.val (I.π i) = S.val i ∧
      genus L (S'.K (I.π i)) = genus L (S.K i))

def IsSumMemPred : Prop := IsCoreArithmeticPropPred44 fun _ Ω F _ _ _ _ _ _ _ b => ∀ (w : Valuation F ℝ≥0) (z : F), ArtinGaloisNs1820 b w z →
  ∀ (s : Finset ℤ) (c : ℤ → Ω), w (∑ k ∈ s, c k • z ^ k) = s.sup fun k => b (c k)

def CoreArithmeticStruct4 : Prop := IsCoreArithmeticPropPred48 fun L _ _ _ _ _ _ _ _ X b S M => ∀ i,
  (∀ f, M.v i f ≤ 1 → (∀ c, M.red i f ≠ algebraMap L (S.K i) c) →
    ArtinGaloisNs1820 b (M.v i) f ∧ M.v i (X.D f) = M.v i (X.D (M.z i))) ∧ ArtinGaloisNs1820 b (M.v i) (M.z i) ∧ X.D (M.z i) ≠ 0

def SchemesCurvesNs6 : Prop := IsCoreArithmeticPropPred48 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β,
  (∀ x, M.Over x β → M.CoreArithmeticNs2922 b β (x.val (M.par β)) ∧ x.nat_deg_exists_lem (M.par β - algebraMap Ω F (x.val (M.par β))) = 1) ∧
  (∀ ξ, M.CoreArithmeticNs2922 b β ξ → ∃! x, M.Over x β ∧ x.val (M.par β) = ξ) ∧ M.v β.1 (M.par β) = 1 ∧
  (β ∈ S.convexMeasureDef_14 → 0 < M.mvpolyPolySuppDef β ∧ M.mvpolyPolySuppDef (S.matrix_linear_eq_lem_3368 β) = M.mvpolyPolySuppDef β)

def IsSumExistsPred46 : Prop := IsCoreArithmeticPropPred48 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β a, a ≠ 0 →
  ∃ (e : Ω) (k : ℤ) (m : Ω →₀ ℤ) (u : F), e ≠ 0 ∧ (β ∉ S.convexMeasureDef_14 → k = 0) ∧ (∀ ξ ∈ m.support, M.CoreArithmeticNs2922 b β ξ) ∧
    M.One b β u ∧ a = e • (M.par β ^ k * m.prod (fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) * u) ∧
      ∀ x, M.Over x β → x.nat_deg_exists_lem a = m (x.val (M.par β))

def MatrixLinearNs30 : Prop := IsCoreArithmeticPropPred48 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β, (∃ A : Subring F, (A : Set F) = M.CoreArithmeticNs16 β) ∧
  ∀ a ∈ M.CoreArithmeticNs16 β, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ M.CoreArithmeticNs16 β, ∃ a'' ∈ M.CoreArithmeticNs16 β,
    a = algebraMap Ω F e + M.par β * a' + M.par (S.matrix_linear_eq_lem_3368 β) * a''

def MatrixLinearNs1024 : Prop := IsCoreArithmeticPropPred48 fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β (w : Valuation F ℝ≥0),
  (∀ c, w (algebraMap Ω F c) = b c) → (∀ a ∈ M.CoreArithmeticNs16 β, w a ≤ 1) →
    w = M.v β.1 ∨ w = M.v (S.matrix_linear_eq_lem_3368 β).1 ∨ (w (M.par β) < 1 ∧ w (M.par (S.matrix_linear_eq_lem_3368 β)) < 1)

def IsPrimeSpectrumIdealNormIdealExistsPred32 : Prop := IsCoreArithmeticPropPred48 fun _ _ _ _ _ _ _ _ _ _ b _ M => ∀ β c, c ≠ 0 → M.CoreArithmeticNs2922 b β c →
  ∃ m, M.IsCoreArithmeticLePred340 b β c m ∧ ∀ c' m', b c' = b c → M.IsCoreArithmeticLePred340 b β c' m' → m' = m

def IsCoreArithmeticLePred82 : Prop := IsCoreArithmeticPropPred48 fun _ _ _ _ _ _ _ _ _ _ b S M => ∀ β ∈ S.convexMeasureDef_14, ∀ a, (∀ x, M.Over x β → x.suppSumProdDef 0 a) →
  M.v β.1 a = 1 → matrixLinearDef_900 (M.v (S.matrix_linear_eq_lem_3368 β).1 a) ≤ β.2.nat_deg_exists_lem (M.red β.1 a) * M.mvpolyPolySuppDef β ∧
    ∀ c m, M.CoreArithmeticNs2922 b β c → M.IsCoreArithmeticLePred340 b β c m → matrixLinearDef_900 (m a) ≤ β.2.nat_deg_exists_lem (M.red β.1 a) * matrixLinearDef_900 (b c)

def ConvexMeasureNs62 : Prop := IsCoreArithmeticPropPred48 fun _ Ω F _ _ _ _ _ _ _ _ S _ => ∑ i, S.d i = 2 * genus Ω F - 2

def IsCoreArithmeticEqPred14 : Prop := IsCoreArithmeticPropPred48 fun _ _ _ _ _ _ _ _ _ X b _ M => IsModel X b M

def CombinatoricsGraphNs704 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ _ b _ M => ∀ (F' : Type) [Field F'] [Algebra Ω F'] [MatrixLinearNs232 Ω F']
  (j : CoreArithmeticValuesNs2 Ω F' F), (∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c) → CoreArithmeticNs2878 (b.comap j.τ.toRingHom) (M.move j)

def PolynomialRingsStruct6 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (S' : MatrixLinearNs2202 L) (M' : ComplexAnalyticNs64 Ω F S'), CoreArithmeticNs2878 b M' →
  ∀ (j : CoreArithmeticValuesNs2 Ω F F), (∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c) → (∀ c, b (j.τ c) = b c) →
  ∀ π : S.ι ≃ S'.ι, (∀ i f, M'.v (π i) (j.σ f) = M.v i f) → ∃ I : S.MatrixLinearNs62 S', I.π = π ∧
    (∀ i f, M.v i f ≤ 1 → M'.red (I.π i) (j.σ f) = I.φ i (M.red i f)) ∧ (∀ β, I.matrix_linear_le_of_matrix_lem_2 (S.matrix_linear_eq_lem_3368 β) = S'.matrix_linear_eq_lem_3368 (I.matrix_linear_le_of_matrix_lem_2 β)) ∧
    (∀ x β, M'.Over (x.convex_measure_le_lem_14 j) (I.matrix_linear_le_of_matrix_lem_2 β) ↔ M.Over x β) ∧ (∀ β, M'.mvpolyPolySuppDef (I.matrix_linear_le_of_matrix_lem_2 β) = M.mvpolyPolySuppDef β) ∧
    Function.Bijective I.matrix_linear_le_of_matrix_lem_2 ∧
    ∀ β f, M.v β.1 f ≤ 1 → (I.matrix_linear_le_of_matrix_lem_2 β).2.nat_deg_exists_lem (M'.red (I.matrix_linear_le_of_matrix_lem_2 β).1 (j.σ f)) = β.2.nat_deg_exists_lem (M.red β.1 f)

def IsCoreArithmeticMemPred18 : Prop := IsCoreArithmeticPropPred48 fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β ∈ S.convexMeasureDef_14, M.gen X (S.matrix_linear_eq_lem_3368 β) = -M.gen X β ∧
  β.2.suppSumProdDef 1 (M.norm_le_lem_972 X (-1) (M.gen X β) β.1 / S.gen β - 1)

def CoreArithmeticEvalNs : Prop := IsMatrixLinearPropPred62 fun _ _ _ _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ n ≥ (2 : ℤ), ∀ y ∈ S.CoreArithmeticStepNs2 n 0,
  ∃ q ∈ X.R n 0, IsAbsExistsPred188 X n b q ≤ 1 ∧ M.norm_le_lem_972 X n q = y

def CoreArithmeticNs2426 : Prop := IsMatrixLinearPropPred62 fun L _ _ _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ β ∈ S.coreArithmeticDef_324, 0 < M.log_card_sum_le_lem β ∧
  ∀ n ≥ (1 : ℤ), ∀ q ∈ X.R n 0, M.val_le_lem_110 X n β.1 q = 1 →
    (∀ P : Place L (S.K β.1), ⟨β.1, P⟩ ∉ S.convexMeasureDef_14 → P.suppSumProdDef (-(n * (S.X β.1).K P)) (M.norm_le_lem_972 X n q β.1)) ∧
    matrixLinearDef_900 (M.val_le_lem_110 X n (S.log_eventually_lem_8 β).1 q) ≤ β.2.nat_deg_exists_lem (M.norm_le_lem_972 X n q β.1 * S.gen β ^ n) * M.log_card_sum_le_lem β ∧
    matrixLinearDef_900 (IsAbsExistsPred188 X n b q) ≤ β.2.nat_deg_exists_lem (M.norm_le_lem_972 X n q β.1 * S.gen β ^ n) * M.log_card_sum_le_lem β

structure CoreArithmeticNs3288 : Prop where
  skel : CoreArithmeticStruct422
  gaussSum : IsSumMemPred
  vertex : CoreArithmeticStruct4
  coord : SchemesCurvesNs6
  factor : IsSumExistsPred46
  split : MatrixLinearNs30
  inside : MatrixLinearNs1024
  middle : IsPrimeSpectrumIdealNormIdealExistsPred32
  val_fld_226 : IsCoreArithmeticLePred82
  degree : ConvexMeasureNs62
  fill : IsCoreArithmeticEqPred14
  move : CombinatoricsGraphNs704
  action : PolynomialRingsStruct6
  val_fld_974 : IsCoreArithmeticMemPred18
  combinatorics_graph_eq_lem_462 : CoreArithmeticEvalNs
  chains : CoreArithmeticNs2426

end Arithmetic2.CoreArithmeticNs3662
