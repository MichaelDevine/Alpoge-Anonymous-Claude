module
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIffPart2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

structure CoreArithmeticNs3528 (b : Module.Basis D ℤ (𝓞 L)) (c : ℝ) where
  q₀ : Nat.Primes
  e : ℕ
  n : ℕ
  N : ℕ
  B₀ : ℕ
  R' : ℕ
  [val_fld_890 : NeZero B₀]
  [val_fld_6126 : NeZero R']
  π : ℕ → 𝓞 L
  val_fld_1494 : ℝ
  law : MatrixLinearBoxNs b c
  abs_le_lem_1178 : 1 ≤ e
  prop_fld_2388 : 1 ≤ val_fld_1494
  inf_place_exp_le_lem_6 : ∀ k, NumberField.house (π k : L) ≤ val_fld_1494
  le_u : c ^ 4 * val_fld_1494 ≤ (((q₀ : ℕ) ^ e : ℕ) : ℝ)
  prop_fld_1816 : c ^ 4 * val_fld_1494 * (((q₀ : ℕ) ^ (2 * e * n) * R' : ℕ) : ℝ) ≤ (B₀ : ℝ)
  val_fld_4676 : (q₀ : ℕ) ^ e ∣ B₀
  X : (k : ℕ) → towerBound → convexMeasureDef_696 D ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀)
  Z : towerBound → convexMeasureDef_696 D B₀
  R : towerBound → convexMeasureDef_696 D ((q₀ : ℕ) ^ (2 * e * n) * R')
  CoreArithmeticNs286 : ℕ → towerBound → convexMeasureDef_696 D ((q₀ : ℕ) ^ (2 * e * n) * R')
  MatrixLinearNs332 : ℕ → towerBound → convexMeasureDef_696 D B₀
  deriv_norm_eventually_lem : MatrixLinearNs1134 fun ω => ((fun k : Fin n => X k ω), Z ω, R ω, fun j : Fin N => (CoreArithmeticNs286 j ω, MatrixLinearNs332 j ω))

namespace CoreArithmeticNs3528
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)

attribute [instance] CoreArithmeticNs3528.val_fld_890 CoreArithmeticNs3528.val_fld_6126

abbrev u : ℕ := (G.q₀ : ℕ) ^ G.e
abbrev s : ℕ := (G.q₀ : ℕ) ^ (2 * G.e)
abbrev S : ℕ := (G.q₀ : ℕ) ^ (2 * G.e * G.n)
abbrev M (k : ℕ) : ℕ := (G.q₀ : ℕ) ^ (2 * G.e * (G.n - k)) * G.B₀
abbrev CoreArithmeticNs3984 (k : ℕ) : ℕ := (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀
abbrev PolynomialRingsNs134 : ℕ := (G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R'

instance val_fld_6640 (k : ℕ) : NeZero (G.M k) := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩
instance val_fld_3210 (k : ℕ) : NeZero (G.CoreArithmeticNs3984 k) := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩
instance val_fld_5416 : NeZero G.PolynomialRingsNs134 := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩

theorem core_arithmetic_lt_lem_826 : 0 < G.B₀ := Nat.pos_of_ne_zero (NeZero.ne _)

def prodDef_2 (k : ℕ) : 𝓞 L := ∏ j ∈ Finset.Ico k G.n, G.π j

def artinGaloisDef_44 : 𝓞 L := ∑ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * G.prodDef_2 k

def absDef_414 : ℕ → towerBound → 𝓞 L
  | 0 => fun ω => core_arithmetic_iff_lem_206 b (G.Z ω)
  | j + 1 => fun ω => core_arithmetic_iff_lem_206 b (zmodDef_370 b (G.M (G.n - (j + 1)))
      (core_arithmetic_iff_lem_206 b (G.X (G.n - (j + 1)) ω) + (G.s : 𝓞 L) * absDef_414 j ω))

def matrix_linear_mem_of_mvpoly_poly_lem_134 (k : ℕ) : towerBound → 𝓞 L := G.absDef_414 (G.n - k)

def absDef_412 (top : towerBound → 𝓞 L) : ℕ → towerBound → 𝓞 L
  | 0 => top
  | j + 1 => fun ω => core_arithmetic_iff_lem_206 b (zmodDef_370 b (G.CoreArithmeticNs3984 (G.n - (j + 1)))
      (core_arithmetic_iff_lem_206 b (G.X (G.n - (j + 1)) ω) + G.π (G.n - (j + 1)) * absDef_412 top j ω))

def small (top : towerBound → 𝓞 L) (k : ℕ) : towerBound → 𝓞 L := G.absDef_412 top (G.n - k)

def IsCoreArithmeticLtPred26 (k j : ℕ) : towerBound → 𝓞 L := if j < k then fun ω => core_arithmetic_iff_lem_206 b (G.X j ω) else G.matrix_linear_mem_of_mvpoly_poly_lem_134 j

def coreArithmeticDef_1846 (c₀ : ℤ) : towerBound → 𝓞 L := fun ω => (c₀ : 𝓞 L) * core_arithmetic_iff_lem_206 b (G.R ω)

def IsCoreArithmeticLtPred8 (c₀ : ℤ) (k j : ℕ) : towerBound → 𝓞 L :=
  if j < k then fun ω => core_arithmetic_iff_lem_206 b (G.X j ω) else if j = G.n then fun ω => core_arithmetic_iff_lem_206 b (G.R ω) else G.small (G.coreArithmeticDef_1846 c₀) j

end CoreArithmeticNs3528
end AnalyticZeroFree.Field
