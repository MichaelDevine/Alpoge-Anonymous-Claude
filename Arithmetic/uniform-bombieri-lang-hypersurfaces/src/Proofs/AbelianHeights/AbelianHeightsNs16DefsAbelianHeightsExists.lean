import Proofs.AbelianHeights.MatrixLinearNs184NumberFieldAbelianHeightsNs180
import Proofs.WittSubspace.AbelianHeightsNs16ArtinGaloisNs46

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace MatrixLinearNs184.AbelianHeightsNs16
open Polynomial NumberField Height Module Filter Topology
open scoped Classical

section Defs
variable {K : Type} [Field K] {de : ℕ}

def IsAbelianHeightsExistsPred68 (v : Fin 2 → K) : Option K := if v 1 = 0 then none else some (v 0 / v 1)

def IsAbsExistsPred156 (f : AbelianHeightsNs180 K de) (x : Option K) : Option K := IsAbelianHeightsExistsPred68 (f.arithmeticAction (mvpolyPolyMatrixDef_112 x))

def mvpolyPolyIdealDef_66 (F : MvPolynomial (Fin 2) K) : K[X] := MvPolynomial.aeval ![X, 1] F

variable [NumberField K]

def core_arithmetic_eq_lem_15176 (f : AbelianHeightsNs180 K de) (v : Fin 2 → K) : ℝ :=
  limUnder atTop fun n : ℕ => logHeight (f.arithmeticAction^[n] v) / (de : ℝ) ^ n

def matrix_linear_le_lem_4 (f : AbelianHeightsNs180 K de) : ℝ := finrank ℚ K + logHeightMvpolyPolyDef de ![f.F, f.G]

theorem abelian_heights_eq_lem_1628 (f : AbelianHeightsNs180 K de) (x : Option K) : logHeightDef_4 f x = core_arithmetic_eq_lem_15176 f (mvpolyPolyMatrixDef_112 x) := rfl

end Defs

def MatrixLinearNs14 : Prop := ∀ (K : Type) [Field K] (de : ℕ) (f : AbelianHeightsNs180 K de),
  (mvpolyPolyIdealDef_66 f.F).natDegree ≤ de ∧ (mvpolyPolyIdealDef_66 f.G).natDegree ≤ de ∧ IsCoprime (mvpolyPolyIdealDef_66 f.F) (mvpolyPolyIdealDef_66 f.G) ∧
  ((mvpolyPolyIdealDef_66 f.F).coeff de ≠ 0 ∨ (mvpolyPolyIdealDef_66 f.G).coeff de ≠ 0) ∧
  (∀ k : Fin (de + 1), mvpolyPolyDef_92 de ![f.F, f.G] (0, k) = (mvpolyPolyIdealDef_66 f.F).coeff k ∧
    mvpolyPolyDef_92 de ![f.F, f.G] (1, k) = (mvpolyPolyIdealDef_66 f.G).coeff k) ∧
  (∀ v i, f.arithmeticAction v i = ∑ k : Fin (de + 1), mvpolyPolyDef_92 de ![f.F, f.G] (i, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) ∧
  (∀ x, f.arithmeticAction ![x, 1] = ![(mvpolyPolyIdealDef_66 f.F).eval x, (mvpolyPolyIdealDef_66 f.G).eval x]) ∧
  (∀ v, v ≠ 0 → f.arithmeticAction v ≠ 0) ∧ ∀ (c : K) v, f.arithmeticAction (c • v) = c ^ de • f.arithmeticAction v

def MatrixLinearNs328 : Prop := ∀ (K L ι : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Fintype ι] (s : K →+* L)
  (x : ι → K), finrank ℚ K * logHeight (fun i => s (x i)) = finrank ℚ L * logHeight x

def CoreArithmeticNs180 : Prop := ∀ de, 1 ≤ de → ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (f : AbelianHeightsNs180 K de) (v : Fin 2 → K),
  v ≠ 0 → |logHeight (f.arithmeticAction v) - de * logHeight v| ≤ C * matrix_linear_le_lem_4 f

def LinearRecurrenceNs110 : Prop := ∀ de, 2 ≤ de → ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (f : AbelianHeightsNs180 K de)
  (v : Fin 2 → K), v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.arithmeticAction^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (core_arithmetic_eq_lem_15176 f v)) ∧
    0 ≤ core_arithmetic_eq_lem_15176 f v ∧ |core_arithmetic_eq_lem_15176 f v - logHeight v| ≤ C * matrix_linear_le_lem_4 f ∧ core_arithmetic_eq_lem_15176 f (f.arithmeticAction v) = de * core_arithmetic_eq_lem_15176 f v ∧
    (∀ c : K, c ≠ 0 → core_arithmetic_eq_lem_15176 f (c • v) = core_arithmetic_eq_lem_15176 f v) ∧ core_arithmetic_eq_lem_15176 f (mvpolyPolyMatrixDef_112 (IsAbelianHeightsExistsPred68 v)) = core_arithmetic_eq_lem_15176 f v

def MatrixLinearNs2616 : Prop := ∀ de, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : AbelianHeightsNs180 K de) (u : GL (Fin 2) K),
  ∃ g : AbelianHeightsNs180 K de, matrix_linear_le_lem_4 g = finrank ℚ K + logHeightMvpolyPolyDef de (mvpolyPolyMvpolyDef_282 u f.F f.G) ∧ size g = size f ∧
    ∀ v, g.arithmeticAction (u.1.mulVec v) = u.1.mulVec (f.arithmeticAction v) ∧ (v ≠ 0 → core_arithmetic_eq_lem_15176 g (u.1.mulVec v) = core_arithmetic_eq_lem_15176 f v)

def MatrixLinearNs228 : Prop := ∀ (K : Type) [Field K] (de n : ℕ) (f : AbelianHeightsNs180 K de),
  ∃ g : AbelianHeightsNs180 K (de ^ n), ∀ v, g.arithmeticAction v = f.arithmeticAction^[n] v

def MatrixLinearNs1010 : Prop := ∀ (L : Type) [Field L] [NumberField L] (n : ℕ) (g : AbelianHeightsNs180 L n) (U : ℝ) (A : Set L), 1 ≤ n →
  (∀ x ∈ A, logHeight₁ x + logHeight (g.arithmeticAction ![x, 1]) ≤ 2 * U) → ConvexMeasureNs1754 U n A

def ConvexMeasureNs256 {K L : Type} [Field K] [Field L] {de : ℕ} (s : K →+* L) (f : AbelianHeightsNs180 K de) (g : AbelianHeightsNs180 L de) : Prop :=
  ∃ c : L, c ≠ 0 ∧ g.F = MvPolynomial.C c * f.F.map s ∧ g.G = MvPolynomial.C c * f.G.map s

def AbelianHeightsStruct132 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (s : K →+* L) (de : ℕ)
  (f : AbelianHeightsNs180 K de), ∃ g : AbelianHeightsNs180 L de, ConvexMeasureNs256 s f g

def IsFinrankExistsPred158 : Prop := ∀ de, 2 ≤ de → ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (s : K →+* L)
  (f : AbelianHeightsNs180 K de) (g : AbelianHeightsNs180 L de), ConvexMeasureNs256 s f g →
    finrank ℚ K * matrix_linear_le_lem_4 g = finrank ℚ L * matrix_linear_le_lem_4 f ∧ finrank ℚ K * size g ≤ finrank ℚ L * size f ∧
    ∀ v : Fin 2 → K, v ≠ 0 → finrank ℚ K * core_arithmetic_eq_lem_15176 g (fun i => s (v i)) = finrank ℚ L * core_arithmetic_eq_lem_15176 f v ∧
      ∀ n, ∃ c : L, c ≠ 0 ∧ g.arithmeticAction^[n] (fun i => s (v i)) = c • fun i => s (f.arithmeticAction^[n] v i)

def ConvexMeasureNs848 (de : ℕ) (C : ℝ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : AbelianHeightsNs180 K de) (U : ℝ),
  C * matrix_linear_le_lem_4 f ≤ U * finrank ℚ K →
  (∀ i : ℕ, 1 ≤ i → ConvexMeasureNs1754 (U * finrank ℚ K) (de ^ i) {x : K | (de ^ i : ℕ) * core_arithmetic_eq_lem_15176 f ![x, 1] ≤ U * finrank ℚ K}) ∧
  ∀ (P : ConvexMeasureNs1122) (i₀ i₁ J : ℕ) (X : Finset K), P.s₀ = de ^ i₀ → P.s₁ = de ^ i₁ → P.E = de ^ J →
    (∀ x ∈ X, f.arithmeticAction^[J] ![x, 1] 1 ≠ 0 ∧ P.E * P.s₀ * core_arithmetic_eq_lem_15176 f ![x, 1] ≤ U * finrank ℚ K) →
    ∀ (L : Type) [Field L] [NumberField L] (s : K →+* L), ∃ A : SchemesCurvesNs40 L P (U * finrank ℚ L),
      A.MatrixLinearNs364 s X fun x => f.arithmeticAction^[J] ![x, 1] 0 / f.arithmeticAction^[J] ![x, 1] 1

def SchemesCurvesNs582 : Prop := ∀ de, 2 ≤ de → ∃ C : ℝ, 1 ≤ C ∧ ConvexMeasureNs848 de C

def CardStruct136 : Prop := ∀ (K' K : Type) [Field K'] [NumberField K'] [Field K] [NumberField K] (s : K' →+* K) (de : ℕ)
  (g : AbelianHeightsNs180 K de) (T : Finset (Option K')), 2 * de < T.card →
  (∀ x ∈ T, ∃ y : Option K', IsAbsExistsPred156 g (x.map s) = y.map s) → ∃ f : AbelianHeightsNs180 K' de, ConvexMeasureNs256 s f g

def CardStruct70 : Prop := ∀ (K : Type) [Field K] (de : ℕ) (f : AbelianHeightsNs180 K de) (y : Option K) (T : Finset (Option K)), 1 ≤ de →
  (∀ x ∈ T, IsAbsExistsPred156 f x = y) → T.card ≤ de

def PolynomialRingsNs1186 : Prop := ∀ (K L : Type) [Field K] [Field L] (σ σ' : K →+* L) (a b c e : L) (X : Finset K), 3 ≤ X.card →
  ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0) → (∀ x ∈ X, a * σ x * σ' x + b * σ x + c * σ' x + e = 0) →
  ∃ u : GL (Fin 2) K, ∀ x ∈ X, ∀ t, IsAbelianHeightsExistsPred68 (u.1.mulVec ![x, 1]) = some t → σ t = σ' t

def MatrixLinearNs1124 : Prop := ∀ W : ℕ, 1024 ≤ W → ∃ P : ConvexMeasureNs1122, P.D = W ^ 2 ∧ P.Q = W ^ 5 ∧ P.s₀ = W ^ 9 ∧ P.s₁ = W ^ 247 ∧
  P.E = W ^ 413 ∧ P.p₀ = W ^ 513 ∧ 2 * P.m * P.N ≤ W ^ 670

def IsFinrankCardExistsPred : Prop := ∀ (de : ℕ) (C : ℝ), 2 ≤ de → 1 ≤ C → ConvexMeasureNs848 de C → ContainsSpecialLinear de → ∃ c₀ : ℕ,
  ∀ (K : Type) [Field K] [NumberField K] (f : AbelianHeightsNs180 K de) (T : Finset (Option K)) (i W : ℕ), W = de ^ i →
    c₀ * finrank ℚ K ≤ W → matrix_linear_le_lem_4 f ≤ 2 * size f → (∀ x ∈ T, logHeightDef_4 f x ≤ size f / W ^ 1000) →
    (∀ σ σ' : K →+* AlgebraicNumbers, σ ≠ σ' → ¬ MatrixLinearReductionNs σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5)) → T.card ≤ W ^ 1041

def IsFinrankCardExistsPred2 : Prop := ∀ (de : ℕ) (C : ℝ), 2 ≤ de → 1 ≤ C → ConvexMeasureNs848 de C →
  ∀ (K : Type) [Field K] [NumberField K] (f : AbelianHeightsNs180 K de) (T : Finset (Option K)) (i W : ℕ) (σ σ' : K →+* AlgebraicNumbers),
    W = de ^ i → 1024 * finrank ℚ K ≤ W → matrix_linear_le_lem_4 f ≤ 2 * size f → (∀ x ∈ T, logHeightDef_4 f x ≤ size f / W ^ 1000) →
    σ ≠ σ' → MatrixLinearReductionNs σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5) →
    T.card ≤ W ^ 673 ∨ ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (f' : AbelianHeightsNs180 K' de) (T' : Finset (Option K')),
      2 * finrank ℚ K' ≤ finrank ℚ K ∧ T.card ≤ T'.card + W ^ 672 ∧
      ∀ η : ℝ, 0 ≤ η → (∀ x ∈ T, logHeightDef_4 f x ≤ η * size f) → ∀ x ∈ T', logHeightDef_4 f' x ≤ η * size f'

def IsFinrankCardExistsPred22 : Prop := ∀ de, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : AbelianHeightsNs180 K de) (T : Finset (Option K)),
  (finrank ℚ K : ℝ) ≤ size f ∧ ∃ (g : AbelianHeightsNs180 K de) (T' : Finset (Option K)), size g = size f ∧ matrix_linear_le_lem_4 g ≤ 2 * size g ∧
    T'.card = T.card ∧ ∀ x' ∈ T', ∃ x ∈ T, logHeightDef_4 g x' = logHeightDef_4 f x

structure AbelianHeightsStruct84 : Prop where
  m0 : MatrixLinearNs14
  m1 : MatrixLinearNs328
  log_sum_prod_exists_lem : PolynomialRingsNs1868 → MatrixLinearNs14 → CoreArithmeticNs180
  abelian_heights_eq_lem_2914 : MatrixLinearNs14 → CoreArithmeticNs180 → LinearRecurrenceNs110
  val_fld_1812 : MatrixLinearNs14 → LinearRecurrenceNs110 → MatrixLinearNs2616
  val_fld_5106 : MatrixLinearNs228
  val_fld_2816 : MatrixLinearNs14 → MatrixLinearNs1010
  val_fld_4224 : AbelianHeightsStruct132
  val_fld_4850 : MatrixLinearNs14 → MatrixLinearNs328 → LinearRecurrenceNs110 → IsFinrankExistsPred158
  val_fld_5732 : MatrixLinearNs14 → LinearRecurrenceNs110 → MatrixLinearNs228 → MatrixLinearNs1010 → AbelianHeightsStruct132 → IsFinrankExistsPred158 → SchemesCurvesNs582
  val_fld_3294 : MatrixLinearNs14 → CardStruct136
  val_fld_5118 : MatrixLinearNs14 → CardStruct70
  f1 : PolynomialRingsNs1186
  f2 : MatrixLinearNs1124
  finrank_lt_lem_40 : DiscrFinrankLogStruct46 → MatrixLinearNs1934 → IsFinrankCardExistsPred22 → IsFinrankCardExistsPred
  core_arithmetic_eq_lem_23218 : SchemesCurvesNs38 → MatrixLinearNs14 → LinearRecurrenceNs110 → MatrixLinearNs2616 → MatrixLinearNs228 → IsFinrankExistsPred158 → CardStruct136 → CardStruct70 → PolynomialRingsNs1186 → MatrixLinearNs1124 → IsFinrankCardExistsPred22 → IsFinrankCardExistsPred2
  abelian_heights_eq_lem_1660 : LinearRecurrenceNs110 → MatrixLinearNs2616 → IsFinrankCardExistsPred22
  linear_recurrence_eq_lem_228 : SchemesCurvesNs582 → IsFinrankCardExistsPred → IsFinrankCardExistsPred2 → IsFinrankCardExistsPred22 → ∀ de, MatrixLinearNs1690 de

theorem abelian_heights_eq_lem_896 (h : WittSubspaceNs1158) (t : AbelianHeightsStruct84) (de : ℕ) : MatrixLinearNs1690 de := by
  obtain ⟨core_arithmetic_le_lem_5828, witt_subspace_le_lem_560, key⟩ := h.witt_subspace_eq_lem_1532
  have abelian_heights_eq_lem_2914 := t.abelian_heights_eq_lem_2914 t.m0 (t.log_sum_prod_exists_lem h.combinatoricsGraphDef_634 t.m0)
  have val_fld_1812 := t.val_fld_1812 t.m0 abelian_heights_eq_lem_2914
  have val_fld_4138 := t.val_fld_4850 t.m0 t.m1 abelian_heights_eq_lem_2914
  have c := t.abelian_heights_eq_lem_1660 abelian_heights_eq_lem_2914 val_fld_1812
  exact t.linear_recurrence_eq_lem_228 (t.val_fld_5732 t.m0 abelian_heights_eq_lem_2914 t.val_fld_5106 (t.val_fld_2816 t.m0) t.val_fld_4224 val_fld_4138) (t.finrank_lt_lem_40 core_arithmetic_le_lem_5828 witt_subspace_le_lem_560 c)
    (t.core_arithmetic_eq_lem_23218 key t.m0 abelian_heights_eq_lem_2914 val_fld_1812 t.val_fld_5106 val_fld_4138 (t.val_fld_3294 t.m0) (t.val_fld_5118 t.m0) t.f1 t.f2 c) c de

end MatrixLinearNs184.AbelianHeightsNs16
