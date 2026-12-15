module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisNs692
public import Proofs.ArtinGalois.ArtinDedekindLSeriesBlockLogLt
public import Proofs.CoreArithmetic.ArtinDedekindLSeriesCoreArithmeticExp

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B} {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ}

namespace ArtinGaloisNs692

variable (ArtinGaloisNs846)

def a₀ : ℝ := ArtinGaloisNs846.h * ArtinGaloisNs846.x

def CoreArithmeticNs2796 (b : Fin ArtinGaloisNs846.I) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := artinGaloisDef_1222 L ArtinGaloisNs846.η ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ArtinGaloisNs846.start ArtinGaloisNs846.ψ b

def mvpolyPolyMvpolyDef_106 : ℕ := ⌈ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2⌉₊

def matrix_linear_mem_lem_514 : ℝ := 2 * ArtinGaloisNs846.x ^ 2 * ArtinGaloisNs846.a₀

def card_le_lem_296 (p : CoreArithmeticNs226 L) : ℝ := ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * ArtinGaloisNs846.a₀ / (p.1.P : ℕ)

end ArtinGaloisNs692

def SchemesCurvesNs564.IsArtinGaloisExistsPred552 (E : SchemesCurvesNs564 L) (m : ℕ) (s : ℝ) (v : SchemesCurvesNs564.ConvexMeasureNs1294 L) : Prop :=
  (∀ τ j d, v τ j d ≤ 1) ∧ (∀ τ j d, m ≤ d → v τ j d = 0) ∧ (∀ τ j d, (E.A : ℝ) * v τ j d ≤ s) ∧
    ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.convex_measure_ne_zero_lem_166 v) ∧
    ∃ f : SchemesCurvesNs564.ArtinGaloisNs950 L, (∀ τ j, f τ j ≤ m) ∧ (∀ τ k μ, E.convex_measure_ne_zero_lem_166 v τ k μ ≤ E.IsSubmoduleIffPred f τ k μ) ∧
      ∀ V, E.sumDef_312 f V ≤ m / 2


namespace ArtinGaloisNs1672

variable (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant)

def schemeSchemeDef_22 : ℝ := Real.log R.q₀

def poly_coeff_mem_of_mvpoly_lem : ℕ := convexMeasureDef_162 R.coreArithmeticDef_826 R.schemeSchemeDef_22

abbrev ArtinGaloisNs1844 : Type := Fin ArtinGaloisNs846.N ⊕ (Fin ArtinGaloisNs846.I × Fin R.poly_coeff_mem_of_mvpoly_lem)

def absDef_362 : R.ArtinGaloisNs1844 → Fin ArtinGaloisNs846.I
  | .inl ν => ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν
  | .inr bi => bi.1

def S : R.ArtinGaloisNs1844 → (L ≃ₐ[ℚ] L) → ℝ → ℝ
  | .inl ν => fun τ u => coreArithmeticDef_2130 ArtinGaloisNs846.η (fun j => (ArtinGaloisNs846.ψ ν τ j : ℝ)) (ArtinGaloisNs846.start ν) u
  | .inr bi => IsConvexMeasureLePred58 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 bi.1) bi.2

def artinGaloisDef_890 (b : Fin ArtinGaloisNs846.I) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := ArtinGaloisNs846.CoreArithmeticNs2796 b + IsWittSubspaceLtPred2 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 b)

def IsZmodZmodExistsPred8 (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) : ArtinGaloisNs846.w.W.M.F :=
  haveI := ArtinGaloisNs846.val_fld_724
  core_arithmetic_prop_lem_1546 Finset.univ fun k => R.ℛ.matrix_linear_exists_lem_470 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k)) ArtinGaloisNs846.q (X k)

def q' : ℕ := Q ^ R.r' * R.q₀ ^ ArtinGaloisNs846.sc.n

def artinGaloisDef_902 (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q') :
    R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q :=
  fun k => ArtinGaloisNs846.w.zmodDef_188 1 (X k) fun o => -ArtinGaloisNs846.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 (R.absDef_362 k)) o

def CoreArithmeticNs1604 (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q') : ArtinGaloisNs846.w.W.M.F :=
  IsMvpolyPolyIdealEqZeroPred12 ArtinGaloisNs846.w.W fun o => fun k => R.artinGaloisDef_902 X artinGaloisDef_1172 k o

def logCardDef : ℝ := Fintype.card R.ArtinGaloisNs1844 * Fintype.card ArtinGaloisNs846.w.D * Real.log ArtinGaloisNs846.q

def MatrixLinearNs1124 (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q') : ArtinGaloisNs846.w.W.M.F :=
  IsMvpolyPolyIdealEqZeroPred12 ArtinGaloisNs846.w.W fun o => ((fun b => zmodDef_370 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Q ^ R.r') (ArtinGaloisNs846.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b) o)), fun k => R.artinGaloisDef_902 X artinGaloisDef_1172 k o)

end ArtinGaloisNs1672

namespace ArtinGaloisNs1672

variable (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant)

instance h_step_hyp_51966 : NeZero R.q' := ⟨by
  unfold q'; exact mul_ne_zero (pow_ne_zero _ R.prime_fld.ne_zero) (pow_ne_zero _ R.prime_fld_4.ne_zero)⟩


def combinatorics_graph_prop_lem_72 : Finset (CoreArithmeticNs226 L) := R.supp.filter fun p => K₀ < (p.1.P : ℕ)

def artinGaloisDef_1540 : Finset (CoreArithmeticNs226 L) := R.supp.filter fun p => (p.1.P : ℕ) = Q



def convexMeasureDef_140 (p : CoreArithmeticNs226 L) (hp : p ∈ R.supp) (v : Fin ArtinGaloisNs846.I → SchemesCurvesNs564.ConvexMeasureNs1294 L) (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q)
    (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q') : ArtinGaloisNs846.w.W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ (fun b => (R.core_arithmetic_eq_lem_236 p hp).A • R.ℛ.matrix_linear_exists_lem_470 ((R.core_arithmetic_eq_lem_236 p hp).convex_measure_ne_zero_lem_166 (v b)) R.q' (artinGaloisDef_1172 b)) ⊞₂
    (ArtinGaloisNs846.card_le_lem_296 p).toNNReal • R.CoreArithmeticNs1604 X artinGaloisDef_1172

def artinGaloisDef_656 (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q') : ArtinGaloisNs846.w.W.M.F :=
  ArtinGaloisNs846.matrix_linear_mem_lem_514.toNNReal • R.MatrixLinearNs1124 X artinGaloisDef_1172

def sumDef_126 (p : CoreArithmeticNs226 L) (hp : p ∈ R.supp) (b : Fin ArtinGaloisNs846.I) : SchemesCurvesNs564.ArtinGaloisNs950 L := fun τ j =>
  ∑ k ∈ Finset.univ.filter (fun k => R.absDef_362 k = b), (R.core_arithmetic_eq_lem_236 p hp).flat ArtinGaloisNs846.a₀ (R.S k) τ j

def IsArtinGaloisEqPred2044 (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q') : Prop :=
  haveI := ArtinGaloisNs846.val_fld_724
  MatrixLinearNs1134 fun o => ((fun k => X k o), fun b => artinGaloisDef_1172 b o)

end ArtinGaloisNs1672

namespace ArtinGaloisNs1672

variable (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant)

def card_le_of_mvpoly_poly_lem_20 : Finset R.supp := R.supp.attach.filter fun p => K₀ < (p.1.1.P : ℕ)

def artinGaloisDef_78 : Finset R.supp := R.supp.attach.filter fun p => (p.1.1.P : ℕ) = Q

abbrev L' (p : R.supp) : SchemesCurvesNs564 L := R.core_arithmetic_eq_lem_236 p.1 p.2

end ArtinGaloisNs1672

end ArtinDedekindLSeries
