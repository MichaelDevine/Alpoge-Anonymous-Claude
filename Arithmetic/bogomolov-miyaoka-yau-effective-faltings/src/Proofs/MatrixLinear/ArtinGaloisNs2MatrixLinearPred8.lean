import Proofs.MatrixLinear.ArtinGaloisNs2BaseMultiplicativeSpectrumPoint

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

def IsMatrixLinearPropPred8 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] (_ : Ω)
    (ρ r : ℕ), Ext Ω F ρ r → (Fin ρ → F) → (Fin r → F →ₗ[Ω] Ω) → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] (t : Ω), CoreArithmeticValuesNs L t →
    2 ≤ genus Ω F → ∀ (ρ r : ℕ) (E : Ext Ω F ρ r) η ξ, E.Is L t η ξ → p L Ω F t ρ r E η ξ

def IsMatrixLinearPropPred74 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0) (S : MatrixLinearNs2202 L), ComplexAnalyticNs64 Ω F S → Finset S.CoreArithmeticNs3758 → Prop) : Prop :=
  IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => ∀ P, CoreArithmeticStruct400 X b M P → p L Ω F X b S M P

def IsMatrixLinearPropPred50 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] (_ : Ω)
    (ρ r : ℕ) (_ : Ext Ω F ρ r) (_ : Fin r → F →ₗ[Ω] Ω) (_ : Valuation Ω ℝ≥0) (S : MatrixLinearNs2202 L), ComplexAnalyticNs64 Ω F S →
      Finset S.CoreArithmeticNs3758 → (S.CoreArithmeticNs3758 → Fin ρ) → Prop) : Prop :=
  IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : ArtinGaloisDefsNs6 L t) (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S) P w io,
    CoreArithmeticStruct400 E.X b.1 M P → CombinatoricsGraphNs42 E.X b.1 M P η w io → p L Ω F t ρ r E ξ b.1 S M P io

def ConvexMeasureNs : Prop := IsMatrixLinearPropPred74 fun L Ω F _ _ _ _ _ _ X b S M P => (∀ i, 0 ≤ S.d i) ∧
  (∃ n₀, ∀ n ≥ n₀, ∃ G, ContainsSpecialLinear X M n G) ∧ (S.convexMeasureDef_14 = ∅ → ∀ n ≥ 3, ∃ G, ContainsSpecialLinear X M n G)

def ArtinGaloisNs68 : Prop := IsMatrixLinearPropPred74 fun L Ω F _ _ _ _ _ _ X b S M P => ∀ f : F,
  (∀ β, ∃ f', M.v β.1 (f' / M.gen X β) ≤ 1 ∧ M.v (S.matrix_linear_eq_lem_3368 β).1 (f' / M.gen X β) ≤ 1 ∧
    ∀ y, M.Over y β → y.suppSumProdDef 0 ((f - f') / M.gen X β)) → ∀ β : S.CoreArithmeticNs3758, M.v β.1 (f / M.gen X β) ≤ 1

def ArtinGaloisNs974 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] (t : Ω),
  CoreArithmeticValuesNs L t → 2 ≤ genus Ω F → ∀ (X : Frame Ω F) l k, SchemesCurvesNs732 L t X l k → ∀ (b : ArtinGaloisDefsNs6 L t) (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S)
    P, CoreArithmeticStruct400 X b.1 M P → ∀ β (V : ValuationSubring F), (∀ a ∈ M.CoreArithmeticNs16 β, a ∈ V) →
      l.sup V.valuation * V.valuation (M.gen X β) ^ 3 = max 1 (V.valuation (algebraMap Ω F t)) ^ k

def ArtinGaloisNs2264 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β ∈ S.convexMeasureDef_14, ∀ c : Ω,
  M.par β * M.par (S.matrix_linear_eq_lem_3368 β) = algebraMap Ω F c → ∃ y y' : Place Ω F, y ≠ y' ∧ M.Over y β ∧ M.Over y' β ∧
    (∀ y'', M.Over y'' β → y''.nat_deg_exists_lem (M.par β - M.par (S.matrix_linear_eq_lem_3368 β)) = if y'' = y ∨ y'' = y' then 1 else 0) ∧
    (∀ a ∈ M.CoreArithmeticNs16 β, (∃ a' ∈ M.CoreArithmeticNs16 β, ∃ a'' ∈ M.CoreArithmeticNs16 β, a = M.par β * a' + M.par (S.matrix_linear_eq_lem_3368 β) * a'') ↔
      b (y.val a + y'.val a) ≤ b c) ∧
    ∀ y'' ∈ ({y, y'} : Set _), ∀ a, y''.suppSumProdDef 0 a →
      2 * c * X.tensor_liouville_le_lem_2 y'' (a / (M.gen X β * M.par β * (M.par β - M.par (S.matrix_linear_eq_lem_3368 β)))) = y''.val a

def MatrixLinearMatrixNs : Prop := IsMatrixLinearPropPred74 fun L Ω F _ _ _ _ _ _ X b S M P => ∀ (ρ : ℕ) (η : Fin ρ → F),
  Submodule.span Ω (Set.range η) = X.R 2 0 → LinearIndependent Ω η →
    ∃ (m : Matrix (Fin ρ) (Fin ρ) Ω) (w : _) (io : _), m.det ≠ 0 ∧ CombinatoricsGraphNs42 X b M P (fun i => ∑ j, m i j • η j) w io

def PointBounds : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => ∃ D : Finset (Place Ω F),
  (∀ y ∈ D, M.sp y ∉ S.convexMeasureDef_14) ∧ Set.InjOn M.sp D ∧ ∀ ψ : X.R 2 0 →ₗ[Ω] Ω, (∀ q, b (ψ q) ≤ IsAbsExistsPred188 X 2 b q.1) →
    ∃ c : Place Ω F → Ω, (∀ y, b (c y) ≤ 1) ∧ ∀ q, ψ q = ∑ y ∈ D, c y * y.val (q.1 * M.gen X (M.sp y) ^ 2)

def ArtinGaloisNs1622 : Prop := IsMatrixLinearPropPred50 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∃ f lam, Frames2 E M P io f lam

def ArtinGaloisNs2458 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), ConvexMeasureNs256 d a →
  (∀ c, b (d c) ≤ b c) → (∃ f, ∀ β, M.v β.1 ((a (M.par β) / X.D (M.par β) - f) / M.gen X β) ≤ 1 ∧
    M.v (S.matrix_linear_eq_lem_3368 β).1 ((a (M.par β) / X.D (M.par β) - f) / M.gen X β) ≤ 1) ∧ ∀ β,
    (∀ y, M.Over y β → y.suppSumProdDef 0 ((a y.polynomial_rings_exists_lem_18 / X.D y.polynomial_rings_exists_lem_18 - a (M.par β) / X.D (M.par β)) / M.gen X β)) ∧
    ∀ o ∈ M.CoreArithmeticNs16 β, a o - a (M.par β) / X.D (M.par β) * X.D o ∈ M.CoreArithmeticNs16 β ∧ M.gen X β * X.D o ∈ M.CoreArithmeticNs16 β

def ArtinGaloisNs2658 : Prop := IsMatrixLinearPropPred50 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam, Frames2 E M P io f lam →
  ∃ c : L, IsMatrixNormSumLePred E b M (t - algebraMap L Ω c) lam

def Span : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, AbsStruct16 M G → (∀ i, S.d i + 2 < artinGaloisDef_464 M G i) →
  ∃ s : Finset F, (∀ a ∈ s, a ∈ IsAbsMemPred10 M G) ∧ ∀ β, ∃ a ∈ s, a ≠ 0 ∧ G β / a ∈ M.CoreArithmeticNs16 β ∧ (β ∉ S.convexMeasureDef_14 → ∃ a' ∈ s,
    X.D (a' / a) ≠ 0 ∧ M.gen X β * X.D (a' / a) ∈ M.CoreArithmeticNs16 β ∧ (M.gen X β * X.D (a' / a))⁻¹ ∈ M.CoreArithmeticNs16 β)

def ArtinGaloisNs6 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ P ⊆ S.convexMeasureDef_14, ∀ ω : F, ω = 1 ∨ ω = -1 → ∀ q : S.CoreArithmeticNs3758 → F,
  (∀ β, q β = if β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P then M.par β + ω * M.par (S.matrix_linear_eq_lem_3368 β) else 1) →
    AbsStruct16 M q ∧ ∀ i, -(S.val i : ℤ) ≤ artinGaloisDef_464 M q i

def ArtinGaloisNs1196 : Prop := IsMatrixLinearPropPred50 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam, Frames2 E M P io f lam →
  ∀ n G, ContainsSpecialLinear E.X M n G → ∀ (σ : F) (a a' : S.CoreArithmeticNs3758 → F), (∀ β, a β ∈ M.CoreArithmeticNs16 β ∧ a' β ∈ M.CoreArithmeticNs16 β ∧
    σ = G β * (a β * (matrixDef_400 M P β / M.gen E.X β) + a' β * (matrixDef_400 M P (S.matrix_linear_eq_lem_3368 β) / M.gen E.X (S.matrix_linear_eq_lem_3368 β)))) →
      ∃ w, ∀ β, CoreArithmeticNs230 E.X M P lam G β (w, σ) (a β) (a' β)

def ArtinGaloisNs302 : Prop := IsMatrixLinearPropPred50 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam, Frames2 E M P io f lam →
  ∀ n G, ContainsSpecialLinear E.X M n G → ∀ τ, ∃ d, CombinatoricsGraphNs1102 E.X M P τ lam G d

def IsMatrixLinearPropPred78 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] (_ : Ω)
    (ρ r : ℕ) (_ : Ext Ω F ρ r) (_ : Fin r → F →ₗ[Ω] Ω) (_ : Valuation Ω ℝ≥0) (S : MatrixLinearNs2202 L), ComplexAnalyticNs64 Ω F S →
      Finset S.CoreArithmeticNs3758 → ℕ → Finset (MatrixLinearBaseNs Ω F ρ) → Prop) : Prop :=
  IsMatrixLinearPropPred50 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam n G (c : L) d, Frames2 E M P io f lam → ContainsSpecialLinear E.X M n G →
    IsMatrixNormSumLePred E b M (t - algebraMap L Ω c) lam → CombinatoricsGraphNs1102 E.X M P (t - algebraMap L Ω c) lam G d →
      p L Ω F t ρ r E ξ b S M P n d

def ArtinGaloisNs3212 : Prop := IsMatrixLinearPropPred78 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d => ConvexMeasureNs1540 E n d

def ArtinGaloisNs860 : Prop := IsMatrixLinearPropPred78 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d => ∀ V, MatrixLinearNs622 b V → ConvexMeasureNs1206 t E b d V

def ArtinGaloisNs944 : Prop := IsMatrixLinearPropPred78 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d => ∀ V, MatrixLinearNs622 b V → IsSubmoduleAbsExistsPred42 E d V

def MatrixLinearNormsNs : Prop := IsMatrixLinearPropPred78 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d =>
  (∃ c : L, ∀ v ∈ core_arithmetic_mem_lem_4 b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1) ∧
    ∀ y, sumDef_256 E.X b M P ξ ≤ y → IsSubmoduleMatrixDetExistsPred4 E b d (∑ β ∈ P, M.mvpolyPolySuppDef β) y

def ArtinGaloisNs1540 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ P ⊆ S.convexMeasureDef_14, ∀ (n : ℤ) (k : ℕ) (q : F) (G : S.CoreArithmeticNs3758 → F),
  q ∈ X.R n 0 → q ≠ 0 → (∀ β, β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P → G β ≠ 0 ∧ G (S.matrix_linear_eq_lem_3368 β) / G β ∈ M.CoreArithmeticNs16 β ∧
    (∀ y, M.Over y β → y.nat_deg_exists_lem (G β) = -(n * X.K y)) ∧
    (IsArtinGaloisIffPred16 M β).valuation q = (IsArtinGaloisIffPred16 M β).valuation (G β * M.par β ^ k)) →
      matrixLinearDef_392 X (fun y => ∑ β ∈ P with M.Over y β, M.mvpolyPolySuppDef β / 2) n q ≤ k * ∑ β ∈ P, M.mvpolyPolySuppDef β

def ArtinGaloisNs1198 : Prop := IsMatrixLinearPropPred78 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d =>
  ∃ μ 𝒱, Count2 t E n b d μ 𝒱 (∑ β ∈ P, M.mvpolyPolySuppDef β)

def ArtinGaloisNs2744 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ m : Matrix (Fin ρ) (Fin ρ) Ω, m.det ≠ 0 →
  (E.complex_analytic_eq_lem_4 m).Is L t (fun i => ∑ j, m i j • η j) ξ

def CoreArithmeticNs194 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ m : Matrix (Fin ρ) (Fin ρ) Ω, m.det ≠ 0 →
  ∀ n (b : ArtinGaloisDefsNs6 L t) d y, CoreArithmeticNs3170 L t (E.complex_analytic_eq_lem_4 m) n b.1 d y → CoreArithmeticNs3170 L t E n b.1 (d.image (MatrixLinearBaseNs.complex_analytic_eq_lem_4 m)) y

def IsWittSubspaceLePred48 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : ArtinGaloisDefsNs6 L t) (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S) P n G
  y, CoreArithmeticStruct400 E.X b.1 M P → ContainsSpecialLinear E.X M n G → sumDef_256 E.X b.1 M P ξ ≤ y → ∃ d, CoreArithmeticNs3170 L t E n b.1 d y

def IsArtinGaloisEqPred478 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ConvexMeasureNs
def IsCoreArithmeticEqPred48 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ConvexMeasureNs → ArtinGaloisNs68
def IsMatrixLinearEqPred944 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ArtinGaloisNs974
def IsMatrixLinearEqPred1066 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ArtinGaloisNs2264
def IsMatrixLinearEqPred880 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ArtinGaloisNs2264 → MatrixLinearMatrixNs
def IsMatrixLinearEqPred1636 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → PointBounds
def IsMatrixLinearEqPred742 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ArtinGaloisNs2264 → PointBounds → ArtinGaloisNs1622
def IsMatrixLinearEqPred1326 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ArtinGaloisNs2458
def IsMatrixLinearEqPred1136 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ArtinGaloisNs68 → ArtinGaloisNs2458 → ArtinGaloisNs2658
def IsPolynomialRingsEqPred952 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ArtinGaloisNs2458 → Span
def IsMatrixLinearEqPred256 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ArtinGaloisNs6
def IsMatrixLinearEqPred1810 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ArtinGaloisNs1196
def IsMatrixLinearEqPred810 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ConvexMeasureNs → Span → ArtinGaloisNs6 → ArtinGaloisNs1196 → ArtinGaloisNs302
def IsMatrixLinearEqPred1210 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ArtinGaloisNs974 → ArtinGaloisNs3212
def IsMatrixLinearEqPred268 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ArtinGaloisNs974 → ArtinGaloisNs860
def IsMatrixLinearEqPred2010 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ArtinGaloisNs944
def IsMatrixLinearEqPred1312 : Prop := ArtinGaloisNs206 → MatrixLinearNormsNs
def IsMatrixLinearEqPred1534 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ArtinGaloisNs1540
def IsMatrixLinearEqPred124 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ArtinGaloisNs974 → ArtinGaloisNs1540 → ArtinGaloisNs1198
def IsMatrixLinearEqPred1742 : Prop := ArtinGaloisNs206 → ArtinGaloisNs2744
def IsMatrixLinearEqPred1400 : Prop := ArtinGaloisNs206 → CoreArithmeticNs194

theorem matrix_linear_prop_lem_2592 (h1 : MatrixLinearMatrixNs) (h2 : ArtinGaloisNs1622) (h3 : ArtinGaloisNs2658) (h4 : ArtinGaloisNs302) (h5 : ArtinGaloisNs3212)
    (core_arithmetic_eq_lem_23628 : ArtinGaloisNs860) (h7 : ArtinGaloisNs944) (h_dvd_hyp_98 : MatrixLinearNormsNs) (h_eq_hyp_32 : ArtinGaloisNs1198) (h_step_hyp_48100 : ArtinGaloisNs2744) (h_step_hyp_13094 : CoreArithmeticNs194) :
    IsWittSubspaceLePred48 := by
  intro L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P n G y hP hG hy
  obtain ⟨m, w, io, hm, hA⟩ := h1 L Ω F t hB hg E.X b S M hP.model P hP ρ η hE.span hE.ind
  have h_exp_le_hyp_114 := h_step_hyp_48100 L Ω F t hB hg ρ r E η ξ hE m hm
  obtain ⟨f, lam, hF⟩ := h2 L Ω F t hB hg ρ r _ _ ξ h_exp_le_hyp_114 b S M P w io hP hA
  obtain ⟨c, hc⟩ := h3 L Ω F t hB hg ρ r _ _ ξ h_exp_le_hyp_114 b S M P w io hP hA f lam hF
  obtain ⟨d, hd⟩ := h4 L Ω F t hB hg ρ r _ _ ξ h_exp_le_hyp_114 b S M P w io hP hA f lam hF n G hG (t - algebraMap L Ω c)
  have k : ∀ {p}, IsMatrixLinearPropPred78 p → p L Ω F t ρ r (E.complex_analytic_eq_lem_4 m) ξ b.1 S M P n d :=
    fun h => h L Ω F t hB hg ρ r _ _ ξ h_exp_le_hyp_114 b S M P w io hP hA f lam n G c d hF hG hc hd
  obtain ⟨μ, 𝒱, hμ⟩ := k h_eq_hyp_32
  exact ⟨_, h_step_hyp_13094 L Ω F t hB hg ρ r E η ξ hE m hm n b d y
    ⟨⟨k h5, k core_arithmetic_eq_lem_23628, k h7, (k h_dvd_hyp_98).1⟩, _, μ, 𝒱, (k h_dvd_hyp_98).2 y hy, hμ⟩⟩

end Arithmetic2.Parshin.ArtinGaloisNs2
