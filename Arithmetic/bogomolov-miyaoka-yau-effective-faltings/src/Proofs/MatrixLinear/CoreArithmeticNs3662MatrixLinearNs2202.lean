import Proofs.ArtinGalois.CoreArithmeticNs3662ExtMatrixLinearNs232
import Proofs.ArtinGalois.CoreArithmeticNs3662LocalMatrixLinear900

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open Module
open scoped NNReal Classical

structure MatrixLinearNs2202 (L : Type) [Field L] where
  ι : Type
  [fint : Fintype ι]
  K : ι → Type
  [field : ∀ i, Field (K i)]
  [alg : ∀ i, Algebra L (K i)]
  [polynomial_rings_mem_of_has_deriv_deriv_lem : ∀ i, MatrixLinearNs232 L (K i)]
  X : ∀ i, Frame L (K i)
  matrix_linear_eq_lem_3368 : (Σ i, Place L (K i)) → Σ i, Place L (K i)
  pos : Nonempty ι
  prop_fld_1118 : ∀ β, matrix_linear_eq_lem_3368 (matrix_linear_eq_lem_3368 β) = β
  fin : {β | matrix_linear_eq_lem_3368 β ≠ β}.Finite
  other : ∀ β, matrix_linear_eq_lem_3368 β ≠ β → (matrix_linear_eq_lem_3368 β).1 ≠ β.1

attribute [instance] MatrixLinearNs2202.fint MatrixLinearNs2202.field MatrixLinearNs2202.alg MatrixLinearNs2202.polynomial_rings_mem_of_has_deriv_deriv_lem

namespace MatrixLinearNs2202
variable {L : Type} [Field L] (S : MatrixLinearNs2202 L)

abbrev n : ℕ := Fintype.card S.ι

def ComplexAnalyticNs122 : Prop := ∀ s : Set S.ι, s.Nonempty → (∀ β : Σ i, Place L (S.K i), β.1 ∈ s → (S.matrix_linear_eq_lem_3368 β).1 ∈ s) → s = Set.univ

abbrev CoreArithmeticNs3758 : Type := Σ i, Place L (S.K i)

def convexMeasureDef_14 : Finset S.CoreArithmeticNs3758 := S.fin.toFinset

def matrixLinearDef_696 (i : S.ι) : SchemesCurvesNs8 L (S.K i) := .wittCoeffWittDef fun P => if ⟨i, P⟩ ∈ S.convexMeasureDef_14 then 1 else 0

def d (i : S.ι) : ℤ := ((S.X i).K + S.matrixLinearDef_696 i).deg_ne_lem

def gen (β : S.CoreArithmeticNs3758) : S.K β.1 := (if β ∈ S.convexMeasureDef_14 then β.2.polynomial_rings_exists_lem_18 else 1) / (S.X β.1).D β.2.polynomial_rings_exists_lem_18

def CoreArithmeticStepNs2 (n : ℤ) (E : ∀ i, SchemesCurvesNs8 L (S.K i)) : Submodule L (∀ i, S.K i) :=
  .span L {q | (∀ i, q i ∈ (S.X i).R n (n • S.matrixLinearDef_696 i + E i)) ∧ ∀ β ∈ S.convexMeasureDef_14,
    β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.matrix_linear_eq_lem_3368 β).2.val (q (S.matrix_linear_eq_lem_3368 β).1 * S.gen (S.matrix_linear_eq_lem_3368 β) ^ n)}

def IsMatrixLinearIffPred42 : Prop := (∀ i, 0 ≤ S.d i ∧ (S.d i = 0 → genus L (S.K i) = 0)) ∧
  ∀ β ∈ S.convexMeasureDef_14, S.d β.1 = 0 ↔ 0 < S.d (S.matrix_linear_eq_lem_3368 β).1

def coreArithmeticDef_324 : Finset S.CoreArithmeticNs3758 := S.convexMeasureDef_14.filter fun β => 0 < S.d β.1

def log_eventually_lem_8 (β : S.CoreArithmeticNs3758) : S.CoreArithmeticNs3758 :=
  if h : ∃ β' ∈ S.convexMeasureDef_14, β' ≠ β ∧ (S.matrix_linear_eq_lem_3368 β').1 = (S.matrix_linear_eq_lem_3368 β).1 then h.choose else β

end MatrixLinearNs2202

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

variable (F) in
structure CoreArithmeticNs3360 (S : MatrixLinearNs2202 L) where
  v : S.ι → Valuation F ℝ≥0
  red : ∀ i, F → S.K i
  z : S.ι → F

variable (Ω F) in
structure ComplexAnalyticNs64 (S : MatrixLinearNs2202 L) extends CoreArithmeticNs3360 F S where
  sp : Place Ω F → S.CoreArithmeticNs3758
  par : S.CoreArithmeticNs3758 → F

namespace ComplexAnalyticNs64
variable {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (X : Frame Ω F)

def Over (x : Place Ω F) (β : S.CoreArithmeticNs3758) : Prop := M.sp x = β ∨ M.sp x = S.matrix_linear_eq_lem_3368 β

def CoreArithmeticNs16 (β : S.CoreArithmeticNs3758) : Set F := {a | (∀ x, M.Over x β → x.suppSumProdDef 0 a) ∧ M.v β.1 a ≤ 1 ∧ M.v (S.matrix_linear_eq_lem_3368 β).1 a ≤ 1}

def mvpolyPolySuppDef (β : S.CoreArithmeticNs3758) : ℝ := matrixLinearDef_900 (M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β))

def log_card_sum_le_lem (β : S.CoreArithmeticNs3758) : ℝ := M.mvpolyPolySuppDef β + M.mvpolyPolySuppDef (S.log_eventually_lem_8 β)

def matrix_linear_eq_lem_60 : ℝ := (∑ β ∈ S.convexMeasureDef_14, M.mvpolyPolySuppDef β) / 2

def gen (β : S.CoreArithmeticNs3758) : F := (if β ∈ S.convexMeasureDef_14 then M.par β else 1) / X.D (M.par β)

def val_le_lem_110 (n : ℤ) (i : S.ι) (q : F) : ℝ≥0 := M.v i (q / X.D (M.z i) ^ n)

def norm_le_lem_972 (n : ℤ) (q : F) (i : S.ι) : S.K i := M.red i (q / X.D (M.z i) ^ n)

def push (E : SchemesCurvesNs8 Ω F) (i : S.ι) : SchemesCurvesNs8 L (S.K i) :=
  .wittCoeffWittDef fun P => E.sum fun x k => if M.sp x = ⟨i, P⟩ then k else 0

end ComplexAnalyticNs64

structure CoreArithmeticNs1792 (b : Valuation Ω ℝ≥0) {S : MatrixLinearNs2202 L} (M : CoreArithmeticNs3360 F S) : Prop where
  ext : ∀ i c, M.v i (algebraMap Ω F c) = b c
  inj : Function.Injective M.v
  zmod_le_lem_42 : ∀ i f f', M.v i f ≤ 1 → M.v i f' ≤ 1 → M.red i (f + f') = M.red i f + M.red i f'
  zmod_le_lem_74 : ∀ i f f', M.v i f ≤ 1 → M.v i f' ≤ 1 → M.red i (f * f') = M.red i f * M.red i f'
  val_iff_lem_208 : ∀ i c, M.red i (algebraMap Ω F (algebraMap L Ω c)) = algebraMap L (S.K i) c
  core_arithmetic_eq_zero_lem_196 : ∀ i f, M.v i f ≤ 1 → (M.red i f = 0 ↔ M.v i f < 1)
  prop_fld_1048 : ∀ i y, ∃ f, M.v i f ≤ 1 ∧ M.red i f = y
  frame : ∀ i, M.v i (M.z i) ≤ 1 ∧ M.red i (M.z i) = (S.X i).x

structure IsModel (X : Frame Ω F) (b : Valuation Ω ℝ≥0) {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) : Prop
    extends CoreArithmeticNs1792 b M.toCoreArithmeticNs3360 where
  group : ∀ i f, ∃ c, M.v i f = b c
  deriv_sum_eq_of_coeff_lem : ∀ i (a : Derivation ℤ F F), (∀ c, M.v i (a (algebraMap Ω F c)) ≤ b c) → M.v i (a (M.z i)) ≤ 1 →
    ∀ f, M.v i (a f) ≤ M.v i f
  core_arithmetic_le_of_exp_norm_lem : ∀ β, ∃ x, M.Over x β
  value : ∀ β, ∀ a ∈ M.CoreArithmeticNs16 β, β.2.suppSumProdDef 0 (M.red β.1 a) ∧
    ∀ x, M.Over x β → b (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) < 1
  lift : ∀ (β : S.CoreArithmeticNs3758) y, β.2.suppSumProdDef 0 y → ∃ a ∈ M.CoreArithmeticNs16 β, M.red β.1 a = y ∧
    (β ∈ S.convexMeasureDef_14 → M.red (S.matrix_linear_eq_lem_3368 β).1 a = algebraMap L _ (β.2.val y))
  slope : ∀ β a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.matrix_linear_eq_lem_3368 β).1 (c' • a) = 1 →
    ∑ᶠ (x) (_ : M.Over x β), x.nat_deg_exists_lem a = β.2.nat_deg_exists_lem (M.red β.1 (c • a)) +
      if β ∈ S.convexMeasureDef_14 then (S.matrix_linear_eq_lem_3368 β).2.nat_deg_exists_lem (M.red (S.matrix_linear_eq_lem_3368 β).1 (c' • a)) else 0
  par : ∀ β, M.par β ∈ M.CoreArithmeticNs16 β ∧ β.2.nat_deg_exists_lem (M.red β.1 (M.par β)) = 1 ∧
    (β ∈ S.convexMeasureDef_14 → ∃ c, c ≠ 0 ∧ b c < 1 ∧ M.par β * M.par (S.matrix_linear_eq_lem_3368 β) = algebraMap Ω F c)
  centre : ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → ∃ β, ∀ a ∈ M.CoreArithmeticNs16 β, w a ≤ 1
  count : 2 * (genus Ω F + S.n) = 2 * ∑ i, genus L (S.K i) + S.convexMeasureDef_14.card + 2
  dim : ∀ (s : S.ι → F) (W : Submodule Ω F), s ≠ 0 → Module.Finite Ω W →
    AbelianHeightsNs22 b (fun q => Finset.univ.sup fun i => M.v i (q * s i)) W

def ArtinGaloisNs1820 (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (z : F) : Prop :=
  ∀ c, w (algebraMap Ω F c) = b c ∧ w (z - algebraMap Ω F c) = max 1 (b c)

def IsAbsExistsPred188 (X : Frame Ω F) (n : ℤ) (b : Valuation Ω ℝ≥0) (q : F) : ℝ≥0 :=
  sSup {s | ∃ w z, ArtinGaloisNs1820 b w z ∧ s = w (q / X.D z ^ n)}

variable (L) in
def delta (X : Frame Ω F) (b : Valuation Ω ℝ≥0) : ℝ :=
  sInf {s | ∃ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S), IsModel X b M ∧ S.IsMatrixLinearIffPred42 ∧ s = M.matrix_linear_eq_lem_60}

structure MatrixLinearStruct352 (X : Frame Ω F) (b : Valuation Ω ℝ≥0) {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (β : S.CoreArithmeticNs3758) (η : ℝ)
    (m : Valuation F ℝ≥0) (x y : F) (c : Ω) (A : Subring F) : Prop where
  size : c ≠ 0 ∧ b c < 1 ∧ M.log_card_sum_le_lem β - η ≤ 2 * matrixLinearDef_900 (b c) ∧ 2 * matrixLinearDef_900 (b c) ≤ M.log_card_sum_le_lem β
  mul : x * y = algebraMap Ω F (c ^ 2)
  matrix_linear_dvd_of_ideal_prime_lem : ArtinGaloisNs1820 b m (x / algebraMap Ω F c)
  le : ∀ a ∈ A, m a ≤ 1
  split : ∀ a ∈ A, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ A, ∃ a'' ∈ A, a = algebraMap Ω F e + x * a' + y * a''
  deriv_sum_eq_of_coeff_lem : ∀ f, m (x * X.D f / X.D x) ≤ m f
  polynomial_rings_ne_zero_of_matrix_abs_lem : ∀ W : Submodule Ω F, Module.Finite Ω W → AbelianHeightsNs22 b m W
  form : ∀ n ≥ (2 : ℤ), ∀ q ∈ X.R n 0, IsAbsExistsPred188 X n b q ≤ 1 → q * (x / X.D x) ^ n ∈ A ∧
    (M.norm_le_lem_972 X n q β.1 ≠ 0 →
      matrixLinearDef_900 (m (q * (x / X.D x) ^ n)) ≤ β.2.nat_deg_exists_lem (M.norm_le_lem_972 X n q β.1 * S.gen β ^ n) * ((M.log_card_sum_le_lem β + η) / 2))

variable (L F) in
structure AbelianHeightsStateNs (t : Ω) where
  N : CoreArithmeticNs172 L t
  X : Frame Ω F
  ρ : (Ω ≃ₐ[N.1] Ω) →* (F ≃+* F)
  mvpoly_poly_eq_lem_416 : ∀ γ c, ρ γ (algebraMap Ω F c) = algebraMap Ω F (γ c)
  fix : ∀ γ, ρ γ X.x = X.x
  cont : ∀ f, ∃ N' : CoreArithmeticNs172 L t, ∀ γ, (∀ a ∈ N'.1, γ a = a) → ρ γ f = f

namespace AbelianHeightsStateNs
variable {t : Ω} (C : AbelianHeightsStateNs L F t)

def ν (n : ℤ) (b : ArtinGaloisDefsNs6 L t) : F → ℝ≥0 := IsAbsExistsPred188 C.X n b.1

def WittSubspacePointsNs4 (b : ArtinGaloisDefsNs6 L t) {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) : Prop :=
  ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.ConvexMeasureNs1152 γ b → ∀ i, ∃ j, ∀ f, M.v j (C.ρ γ f) = M.v i f

def CoreArithmeticNs3170 (b : ArtinGaloisDefsNs6 L t) : Prop := ∃ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S), IsModel C.X b.1 M ∧ S.convexMeasureDef_14 = ∅ ∧
  ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.ConvexMeasureNs1152 γ b → ∀ i f, M.v i f ≤ 1 → M.v i (C.ρ γ f - f) < 1

def hat (n : ℤ) (b : ArtinGaloisDefsNs6 L t) : F → ℝ≥0 := expDef_2 b.1 {q | q ∈ C.X.R n 0 ∧ (∀ γ, C.ρ γ q = q) ∧ C.ν n b q ≤ 1}

def deriv_eq_zero_lem : ℝ := integrable_integral_eq_of_tendsto_lem fun b : ArtinGaloisDefsNs6 L t => delta L C.X b.1

def la : ℝ := (submoduleDef_78 (C.ν 2) (C.X.R 2 0) + C.deriv_eq_zero_lem) / 13

def matrixLinearDef_800 : ℝ := 12 * C.la - C.deriv_eq_zero_lem

end AbelianHeightsStateNs

def sumDef_80 (X : Frame Ω F) (a : Derivation ℤ F F) (q : F) : Ω := ∑ᶠ P : Place Ω F, X.tensor_liouville_le_lem_2 P (q * a P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18)

def ConvexMeasureNs256 (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F) : Prop := ∀ c, a (algebraMap Ω F c) = algebraMap Ω F (d c)

def IsMatrixLinearEqZeroPred32 (X : Frame Ω F) : Prop :=
  ∀ q ∈ X.R 2 0, (∀ (d : Derivation ℤ Ω Ω) a, ConvexMeasureNs256 d a → sumDef_80 X a q = 0) → q = 0

end Arithmetic2.CoreArithmeticNs3662
