import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearNs2202
import Proofs.ArtinGalois.CoreArithmeticNs3662ContCompactNorm
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open Module Polynomial
open scoped NNReal Classical

structure CoreArithmeticCountNs (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0) : Prop where
  char : CharZero L
  val_fld_5836 : IsAlgClosed L
  closed : IsAlgClosed Ω
  const : ∀ a : L, a ≠ 0 → b (algebraMap L Ω a) = 1
  residue : ∀ a, b a ≤ 1 → ∃ c : L, b (a - algebraMap L Ω c) < 1
  small : ∃ c, c ≠ 0 ∧ b c < 1

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def mvpolyPolySuppDef_90 (b : Valuation Ω ℝ≥0) (p : Polynomial Ω) : ℝ≥0 := p.support.sup fun k => b (p.coeff k)

def IsPrimeExistsPred196 (b : Valuation Ω ℝ≥0) (p : Polynomial Ω) (p' : Polynomial L) : Prop :=
  ∀ k, b (p.coeff k - algebraMap L Ω (p'.coeff k)) < 1

variable (L) in
structure CoeffStruct8 (b : Valuation Ω ℝ≥0) : Prop where
  coeff : ∀ p k, b (p.coeff k) ≤ mvpolyPolySuppDef_90 b p
  core_arithmetic_le_of_exp_norm_lem : ∀ p, ∃ k, mvpolyPolySuppDef_90 b p = b (p.coeff k)
  zero : ∀ p, mvpolyPolySuppDef_90 b p = 0 ↔ p = 0
  add : ∀ p q, mvpolyPolySuppDef_90 b (p + q) ≤ max (mvpolyPolySuppDef_90 b p) (mvpolyPolySuppDef_90 b q)
  mul : ∀ p q, mvpolyPolySuppDef_90 b (p * q) = mvpolyPolySuppDef_90 b p * mvpolyPolySuppDef_90 b q
  const : ∀ c, mvpolyPolySuppDef_90 b (C c) = b c
  lin : ∀ c, mvpolyPolySuppDef_90 b (X - C c) = max 1 (b c)
  eval : ∀ p c, b c ≤ 1 → b (p.eval c) ≤ mvpolyPolySuppDef_90 b p
  red : ∀ p, mvpolyPolySuppDef_90 b p ≤ 1 → ∃ p' : Polynomial L, IsPrimeExistsPred196 b p p'
  uniq : ∀ p (p' p'' : Polynomial L), IsPrimeExistsPred196 b p p' → IsPrimeExistsPred196 b p p'' → p' = p''
  size : ∀ p (p' : Polynomial L), IsPrimeExistsPred196 b p p' → mvpolyPolySuppDef_90 b p ≤ 1 ∧ (p' = 0 ↔ mvpolyPolySuppDef_90 b p < 1)
  lift : ∀ p' : Polynomial L, IsPrimeExistsPred196 b (p'.map (algebraMap L Ω)) p'
  zmod_le_lem_42 : ∀ p q (p' q' : Polynomial L), IsPrimeExistsPred196 b p p' → IsPrimeExistsPred196 b q q' → IsPrimeExistsPred196 b (p + q) (p' + q')
  zmod_le_lem_74 : ∀ p q (p' q' : Polynomial L), IsPrimeExistsPred196 b p p' → IsPrimeExistsPred196 b q q' → IsPrimeExistsPred196 b (p * q) (p' * q')
  det_zmod_eq_lem : ∀ (d : ℕ) (m : Matrix (Fin d) (Fin d) (Polynomial Ω)) (m' : Matrix (Fin d) (Fin d) (Polynomial L)),
    (∀ i j, IsPrimeExistsPred196 b (m i j) (m' i j)) → IsPrimeExistsPred196 b m.det m'.det
  between : ∀ c c' : Ω, b c < b c' → ∃ e, b c < b e ∧ b e < b c'
  polynomial_rings_exists_lem_300 : ∀ s : ℝ≥0, 0 < s → ∃ c, c ≠ 0 ∧ b c < s

def IsMatrixIffPred (b : Valuation Ω ℝ≥0) {ι : Type} (v : ι → Valuation F ℝ≥0) (z : F) : Prop :=
  ∀ w, ArtinGaloisNs1820 b w z ↔ ∃ i, v i = w

def coreArithmeticDef_744 {ι : Type} [Fintype ι] (v : ι → Valuation F ℝ≥0) (a : F) : ℝ≥0 := Finset.univ.sup fun i => v i a

def SchemesCurvesNs66 (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) : Prop :=
  (∀ c, w (algebraMap Ω F c) = b c) ∧ ∀ f, ∃ c, w f = b c

variable (Ω) in
abbrev IsAbelianHeightsLePred24 (c : L) : F := algebraMap Ω F (algebraMap L Ω c)

def matrix_linear_eq_lem_10600 (x : F) (a a' : Ω) : F := (x - algebraMap Ω F a) / algebraMap Ω F (a' - a)

structure CoreArithmeticStruct260 (b : Valuation Ω ℝ≥0) (B : Finset Ω) (p : Ω × Ω → Ω) : Prop where
  ArtinGaloisNs2444 : ∀ π ∈ B.offDiag, b (p π - π.1) = b (π.2 - π.1)
  off : ∀ π ∈ B.offDiag, ∀ a ∈ B, b (π.2 - π.1) ≤ b (p π - a)
  log_eventually_lem_8 : ∀ π ∈ B.offDiag, ∀ π' ∈ B.offDiag, π ≠ π' → b (π.2 - π.1) ≤ b (p π - p π')

def coreArithmeticDef_40 (x : F) (p : Ω × Ω → Ω) (π : Ω × Ω) : F := algebraMap Ω F (π.2 - π.1) / (x - algebraMap Ω F (p π))

def MatrixLinearNs2202.coreArithmeticDef_352 (S : MatrixLinearNs2202 L) (β : S.CoreArithmeticNs3758) : ℤ := (S.X β.1).K β.2

namespace CoreArithmeticNs3360
variable {S : MatrixLinearNs2202 L} (V : CoreArithmeticNs3360 F S) (b : Valuation Ω ℝ≥0)

variable (Ω) in
def A (f : F) : Set F := {a | (∀ x : Place Ω F, x.suppSumProdDef 0 f → x.suppSumProdDef 0 a) ∧ ∀ i, V.v i a ≤ 1}

def ev (β : S.CoreArithmeticNs3758) (a : F) : L := β.2.val (V.red β.1 a)

def MatrixLinearNs2330 (f : F) (β : S.CoreArithmeticNs3758) : Prop := β.2.suppSumProdDef 0 (V.red β.1 f)

def PolynomialRingsNs2168 (β : S.CoreArithmeticNs3758) (a : F) : Prop := V.v β.1 a ≤ 1 ∧ β.2.suppSumProdDef 1 (V.red β.1 a)

variable (Ω) in
def CoreArithmeticNs3992 (f : F) (β β' : S.CoreArithmeticNs3758) : Prop := V.MatrixLinearNs2330 f β ∧ V.MatrixLinearNs2330 f β' ∧ ∀ a ∈ V.A Ω f, V.ev β a = V.ev β' a

def ConvexMeasureGenNs (f : F) (β : S.CoreArithmeticNs3758) (x : Place Ω F) : Prop :=
  V.MatrixLinearNs2330 f β ∧ x.suppSumProdDef 0 f ∧ ∀ a ∈ V.A Ω f, b (x.val a - algebraMap L Ω (V.ev β a)) < 1

variable (Ω) in
def idealIdealDef (β : S.CoreArithmeticNs3758) (a : F) : ℤ := β.2.nat_deg_exists_lem (V.red β.1 ((Classical.epsilon fun c : Ω => V.v β.1 (c • a) = 1) • a))

def Loc (β : S.CoreArithmeticNs3758) (C : Place Ω F → Prop) : Set F :=
  {a | (∀ x, C x → x.suppSumProdDef 0 a) ∧ V.v β.1 a ≤ 1 ∧ V.v (S.matrix_linear_eq_lem_3368 β).1 a ≤ 1}

structure ArtinGaloisNs206 : Prop where
  prop_fld_744 : ∀ i, SchemesCurvesNs66 b (V.v i)
  smul : ∀ i (c : Ω) a, V.v i (c • a) = b c * V.v i a
  scale : ∀ i a, a ≠ 0 → ∃ c : Ω, V.v i (c • a) = 1
  zero : ∀ i, V.red i 0 = 0
  one : ∀ i, V.red i 1 = 1
  neg : ∀ i a, V.v i a ≤ 1 → V.red i (-a) = -V.red i a
  sub : ∀ i a a', V.v i a ≤ 1 → V.v i a' ≤ 1 → V.red i (a - a') = V.red i a - V.red i a'
  pow : ∀ i a (n : ℕ), V.v i a ≤ 1 → V.red i (a ^ n) = V.red i a ^ n
  inv : ∀ i a, V.v i a = 1 → V.red i a⁻¹ = (V.red i a)⁻¹
  sum : ∀ i (J : Type) (s : Finset J) (a : J → F), (∀ j ∈ s, V.v i (a j) ≤ 1) →
    V.red i (∑ j ∈ s, a j) = ∑ j ∈ s, V.red i (a j)
  prod : ∀ i (J : Type) (s : Finset J) (a : J → F), (∀ j ∈ s, V.v i (a j) ≤ 1) →
    V.red i (∏ j ∈ s, a j) = ∏ j ∈ s, V.red i (a j)
  const : ∀ i (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 → V.red i (algebraMap Ω F c) = algebraMap L (S.K i) l
  matrix_linear_eq_lem_886 : ∀ i (c : Ω) (l : L) a, b (c - algebraMap L Ω l) < 1 → V.v i a ≤ 1 → V.red i (c • a) = l • V.red i a
  poly : ∀ i f (p : Polynomial Ω) (p' : Polynomial L), V.v i f ≤ 1 → IsPrimeExistsPred196 b p p' →
    V.red i (aeval f p) = aeval (V.red i f) p'
  matrix_linear_dvd_of_ideal_prime_lem : ∀ i f, ArtinGaloisNs1820 b (V.v i) f ↔ V.v i f ≤ 1 ∧ ∀ l : L, V.red i f ≠ algebraMap L (S.K i) l
  prop_fld_1822 : ∀ i, ArtinGaloisNs1820 b (V.v i) (V.z i)
  matrix_linear_eq_of_ideal_lem_72 : ∀ (β : S.CoreArithmeticNs3758) a (c : Ω), V.v β.1 (c • a) = 1 → V.idealIdealDef Ω β a = β.2.nat_deg_exists_lem (V.red β.1 (c • a))
  matrix_eq_lem_2122 : ∀ β a a', a ≠ 0 → a' ≠ 0 → V.idealIdealDef Ω β (a * a') = V.idealIdealDef Ω β a + V.idealIdealDef Ω β a'
  combinatorics_graph_lt_lem_382 : ∀ β (c : Ω), c ≠ 0 → V.idealIdealDef Ω β (algebraMap Ω F c) = 0

structure CoreArithmeticStruct294 (f : F) : Prop where
  matrix_linear_dvd_of_ideal_prime_lem : ∀ i, ArtinGaloisNs1820 b (V.v i) f
  matrix_linear_ne_lem_12 : ∀ c : Ω, f ≠ algebraMap Ω F c
  ring : ∃ R : Subring F, (R : Set F) = V.A Ω f
  self : f ∈ V.A Ω f
  const : ∀ c : Ω, b c ≤ 1 → algebraMap Ω F c ∈ V.A Ω f
  reg : ∀ a ∈ V.A Ω f, ∀ β, V.MatrixLinearNs2330 f β → V.MatrixLinearNs2330 a β
  point : ∀ a ∈ V.A Ω f, ∀ x : Place Ω F, x.suppSumProdDef 0 f → b (x.val f) ≤ 1 → b (x.val a) ≤ 1
  val : ∀ a ∈ V.A Ω f, ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → w f ≤ 1 →
    w a ≤ 1 ∧ ∀ l : L, w (f - IsAbelianHeightsLePred24 Ω l) < 1 → ∃ l' : L, w (a - IsAbelianHeightsLePred24 Ω l') < 1
  matrix_linear_eq_lem_3936 : ∀ β, V.MatrixLinearNs2330 f β → ∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, V.ev β (a + a') = V.ev β a + V.ev β a'
  matrix_linear_prop_lem_644 : ∀ β, V.MatrixLinearNs2330 f β → ∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, V.ev β (a * a') = V.ev β a * V.ev β a'
  artin_galois_eventually_lem_20 : ∀ β (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 → V.ev β (algebraMap Ω F c) = l
  fibre : ∀ l : L, {β : S.CoreArithmeticNs3758 | V.MatrixLinearNs2330 f β ∧ V.ev β f = l}.Finite ∧
    ∀ i, ∃ P : Place L (S.K i), V.MatrixLinearNs2330 f ⟨i, P⟩ ∧ V.ev ⟨i, P⟩ f = l
  fin : ∀ β, {β' | V.CoreArithmeticNs3992 Ω f β β'}.Finite
  linear_recurrence_iff_lem_94 : ∀ β β' x, V.ConvexMeasureGenNs b f β x → (V.ConvexMeasureGenNs b f β' x ↔ V.CoreArithmeticNs3992 Ω f β β')
  clear : ∀ a : F, ∃ p : Polynomial Ω, mvpolyPolySuppDef_90 b p = 1 ∧ (∀ x : Place Ω F, x.suppSumProdDef 0 f → x.suppSumProdDef 0 (aeval f p * a)) ∧
    ∀ c, p.IsRoot c → ∃ x : Place Ω F, x.suppSumProdDef 0 f ∧ x.val f = c ∧ ¬x.suppSumProdDef 0 a

structure ArtinGaloisNs3152 (f : F) : Prop where
  full : IsMatrixIffPred b V.v f
  glue : ∀ β ∈ S.convexMeasureDef_14, V.CoreArithmeticNs3992 Ω f β (S.matrix_linear_eq_lem_3368 β)
  count : 2 * (genus Ω F + S.n) ≤ 2 * ∑ i, genus L (S.K i) + S.convexMeasureDef_14.card + 2

structure Germ (β : S.CoreArithmeticNs3758) (C : Place Ω F → Prop) : Prop where
  core_arithmetic_le_of_exp_norm_lem : ∃ x, C x
  value : ∀ a ∈ V.Loc β C, V.MatrixLinearNs2330 a β ∧ ∀ x, C x → b (x.val a - algebraMap L Ω (V.ev β a)) < 1
  lift : ∀ y, β.2.suppSumProdDef 0 y → ∃ a ∈ V.Loc β C, V.red β.1 a = y ∧
    (β ∈ S.convexMeasureDef_14 → V.red (S.matrix_linear_eq_lem_3368 β).1 a = algebraMap L _ (β.2.val y))
  slope : ∀ a, a ≠ 0 → ∑ᶠ (x) (_ : C x), x.nat_deg_exists_lem a = V.idealIdealDef Ω β a + if β ∈ S.convexMeasureDef_14 then V.idealIdealDef Ω (S.matrix_linear_eq_lem_3368 β) a else 0

def MatrixLinearReductionNs (β β' : S.CoreArithmeticNs3758) (C : Place Ω F → Prop) (t : F) : Prop := (∀ x, C x → x.nat_deg_exists_lem t = 0) ∧ V.v β.1 t ≠ V.v β'.1 t

structure WittSubspaceNs32 (X : Frame Ω F) (B : Finset Ω) (f : F) : Prop where
  full : IsMatrixIffPred b V.v f
  matrix_linear_ne_zero_lem_412 : ∀ y : Place Ω F, y.suppSumProdDef 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B
  vert : ∀ i, ∃ π ∈ B.offDiag, V.z i = matrix_linear_eq_lem_10600 X.x π.1 π.2
  pole : ∃ p, CoreArithmeticStruct260 b B p ∧ ∀ π ∈ B.offDiag, coreArithmeticDef_40 X.x p π ∈ V.A Ω f
  sum_ne_zero_of_abs_lem : ∀ y : Place Ω F, (y.suppSumProdDef 0 X.x → y.val X.x ∈ B) → y.suppSumProdDef 0 f ∧ b (y.val f) ≤ 1
  inf : ∀ β : S.CoreArithmeticNs3758, ¬β.2.suppSumProdDef 0 (S.X β.1).x → V.MatrixLinearNs2330 f β

variable (Ω) in
def absDef (f : F) (β : S.CoreArithmeticNs3758) : ℕ := {β' | V.CoreArithmeticNs3992 Ω f β β'}.ncard

def up (X : Frame Ω F) (f : F) (β : S.CoreArithmeticNs3758) : ℤ := ∑ᶠ (x) (_ : V.ConvexMeasureGenNs b f β x), X.K x

variable (Ω) in
def ideal_prime_eq_zero_lem (f : F) (β : S.CoreArithmeticNs3758) : ℤ := ∑ᶠ (β') (_ : V.CoreArithmeticNs3992 Ω f β β'), S.coreArithmeticDef_352 β'

def ArtinGaloisNs2378 (X : Frame Ω F) (f : F) (β : S.CoreArithmeticNs3758) : Prop := (∀ β', V.CoreArithmeticNs3992 Ω f β β' → β' = β) ∨
  ∃ β', β' ≠ β ∧ (∀ γ, V.CoreArithmeticNs3992 Ω f β γ ↔ γ = β ∨ γ = β') ∧ (S.coreArithmeticDef_352 β ≠ 0 ∨ S.coreArithmeticDef_352 β' ≠ 0) ∧
    ∃ a : Ω, V.MatrixLinearReductionNs β β' (V.ConvexMeasureGenNs b f β) (X.x - algebraMap Ω F a)

variable (Ω) in
def CoreArithmeticNs1634 (f : F) (R : Finset S.CoreArithmeticNs3758) : Prop :=
  (∀ β ∈ R, V.MatrixLinearNs2330 f β) ∧ ∀ β ∈ R, ∀ β' ∈ R, V.CoreArithmeticNs3992 Ω f β β' → β = β'

end CoreArithmeticNs3360

def IsCoreArithmeticPropPred76 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F],
    Valuation Ω ℝ≥0 → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (b : Valuation Ω ℝ≥0),
    CoreArithmeticCountNs L b → p L Ω F b

def IsCoreArithmeticPropPred66 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
    (_ : Valuation Ω ℝ≥0) (S : MatrixLinearNs2202 L), CoreArithmeticNs3360 F S → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] (b : Valuation Ω ℝ≥0)
    (S : MatrixLinearNs2202 L) (V : CoreArithmeticNs3360 F S), CoreArithmeticCountNs L b → CoreArithmeticNs1792 b V → p L Ω F b S V

def IsCoreArithmeticEqPred1124 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F], Ω → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] (t : Ω),
    CoreArithmeticValuesNs L t → p L Ω F t

end Arithmetic2.CoreArithmeticNs3662
