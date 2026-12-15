module
public import Proofs.MatrixLinear.MatrixLinearNs760HelpersMatrixLinearNe
public import Proofs.CoreArithmetic.MatrixLinearNs760CoreArithmeticLe
import Proofs.MatrixLinear.PlacedTensorLiouvilleHomMatrixLinearEqPart3
import Proofs.CoreArithmetic.PolynomialRingsNs1494CoreArithmeticEqPart2

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.MatrixLinearNs760
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026 PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

section Curves

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)}

abbrev zmodZmodDef_90 (f : (ZMod p)[X]) : (AlgClosureLoc6 p)[X] := f.map (algebraMap (ZMod p) (AlgClosureLoc6 p))

def zmodZmodDef_8 (f g : (ZMod p)[X]) (s : OnePoint (AlgClosureLoc6 p)) : OnePoint (AlgClosureLoc6 p) := coeffDef_78 (zmodZmodDef_90 f) (zmodZmodDef_90 g) s

def IsZmodExistsPred14 (f g : (ZMod p)[X]) (s : OnePoint (AlgClosureLoc6 p)) : ℕ :=
  valPrimeSpectrumDef_6 s (natDegDef_16 f g) (convexMeasureDef_430 (zmodZmodDef_8 f g s) (zmodZmodDef_90 f) (zmodZmodDef_90 g))

namespace CoreArithmeticNs3802

theorem core_arithmetic_eq_lem_18470 {K : Type} [Field K] (σ : K ≃+* K) (n : ℕ) :
    ∃ τ : K →+* K, ⇑τ = (⇑σ)^[n] := by
  induction n with
  | zero => exact ⟨RingHom.id K, rfl⟩
  | succ n ih =>
    obtain ⟨τ, hτ⟩ := ih
    exact ⟨σ.toRingHom.comp τ, by rw [Function.iterate_succ', ← hτ]; rfl⟩

theorem poly_coprime_zmod_eq_lem (τ : AlgClosureLoc6 p →+* AlgClosureLoc6 p) (f : (ZMod p)[X]) : (zmodZmodDef_90 f).map τ = zmodZmodDef_90 f := by
  simp only [zmodZmodDef_90, Polynomial.map_map]
  congr 1
  exact RingHom.ext_zmod _ _

theorem poly_coprime_zmod_eq_lem_2 {f g : (ZMod p)[X]} (hfg : IsCoprime f g) : IsCoprime (zmodZmodDef_90 f) (zmodZmodDef_90 g) :=
  hfg.map (Polynomial.mapRingHom (algebraMap (ZMod p) (AlgClosureLoc6 p)))

theorem zmod_eq_lem_742 (f g : (ZMod p)[X]) : natDegDef_16 (zmodZmodDef_90 f) (zmodZmodDef_90 g) = natDegDef_16 f g :=
  PolynomialRingsNs1494.core_arithmetic_eq_lem_12996 _ f g

variable (Λ : ConvexMeasureNs412 (AlgClosureLoc6 p)) (f g : (ZMod p)[X])

theorem core_arithmetic_eq_lem_19098 (n : ℕ) (s : OnePoint (AlgClosureLoc6 p)) :
    Λ.matrix_linear_exists_of_poly_lem n (zmodZmodDef_8 f g s) = coeffDef_78 (zmodZmodDef_90 f) (zmodZmodDef_90 g) (Λ.matrix_linear_exists_of_poly_lem n s) := by
  obtain ⟨τ, hτ⟩ := core_arithmetic_eq_lem_18470 Λ.φ.symm n
  have h := PolynomialRingsNs1494.core_arithmetic_eq_lem_14900 τ (zmodZmodDef_90 f) (zmodZmodDef_90 g) s
  rw [poly_coprime_zmod_eq_lem, poly_coprime_zmod_eq_lem] at h
  show OnePoint.map _ (coeffDef_78 (zmodZmodDef_90 f) (zmodZmodDef_90 g) s) = _
  rw [ConvexMeasureNs412.matrix_linear_exists_of_poly_lem, ← hτ, h]

theorem core_arithmetic_eq_lem_7682 (n : ℕ) (s : OnePoint (AlgClosureLoc6 p)) : IsZmodExistsPred14 f g (Λ.matrix_linear_exists_of_poly_lem n s) = IsZmodExistsPred14 f g s := by
  obtain ⟨τ, hτ⟩ := core_arithmetic_eq_lem_18470 Λ.φ.symm n
  have h := PolynomialRingsNs1494.core_arithmetic_lt_lem_136 τ (zmodZmodDef_8 f g s) (zmodZmodDef_90 f) (zmodZmodDef_90 g)
  rw [poly_coprime_zmod_eq_lem, poly_coprime_zmod_eq_lem] at h
  have hr := core_arithmetic_eq_lem_19098 Λ f g n s
  unfold IsZmodExistsPred14
  change valPrimeSpectrumDef_6 (Λ.matrix_linear_exists_of_poly_lem n s) (natDegDef_16 f g) (convexMeasureDef_430 (coeffDef_78 (zmodZmodDef_90 f) (zmodZmodDef_90 g) (Λ.matrix_linear_exists_of_poly_lem n s)) (zmodZmodDef_90 f) (zmodZmodDef_90 g)) = _
  rw [← hr]
  rw [ConvexMeasureNs412.matrix_linear_exists_of_poly_lem, ← hτ, h, PolynomialRingsNs1494.core_arithmetic_eq_lem_4582]

theorem core_arithmetic_eq_lem_16172 (t : OnePoint (AlgClosureLoc6 p)) :
    valPrimeSpectrumDef_6 t (natDegDef_16 (zmodZmodDef_90 f) (zmodZmodDef_90 g)) (convexMeasureDef_430 (coeffDef_78 (zmodZmodDef_90 f) (zmodZmodDef_90 g) t) (zmodZmodDef_90 f) (zmodZmodDef_90 g)) =
      IsZmodExistsPred14 f g t := by
  rw [zmod_eq_lem_742]
  rfl

theorem core_arithmetic_eq_of_coprime_lem_18 (hfg : IsCoprime f g) (hδ : 1 ≤ natDegDef_16 f g) {𝔟 : MatrixLinearNs1896 M} (h_eq_hyp_258 : 𝔟.ConvexMeasureNs128) (n : ℕ)
    (s : OnePoint (AlgClosureLoc6 p)) :
    (coreArithmeticDef_1158 (zmodZmodDef_90 f) (zmodZmodDef_90 g) (natDegDef_16 (zmodZmodDef_90 f) (zmodZmodDef_90 g)) 𝔟).at Λ n s = 𝔟.at Λ n (zmodZmodDef_8 f g s) := by
  have prop_fld_1140 : 1 ≤ natDegDef_16 (zmodZmodDef_90 f) (zmodZmodDef_90 g) := by rw [zmod_eq_lem_742]; exact hδ
  unfold MatrixLinearNs1896.at
  rw [matrix_linear_eq_of_coprime_lem_4 (poly_coprime_zmod_eq_lem_2 hfg) prop_fld_1140 h_eq_hyp_258, core_arithmetic_eq_lem_19098]

theorem core_arithmetic_eq_of_coprime_lem_20 (hfg : IsCoprime f g) (hδ : 1 ≤ natDegDef_16 f g) {x : OnePoint (AlgClosureLoc6 p) → M.Sub Unit} {n : ℕ}
    {𝔟 : MatrixLinearNs1896 M} {ε : ℝ} (h : ConvexMeasureNs2026.MatrixLinearExpansionNs Λ x n 𝔟 ε) :
    ConvexMeasureNs2026.MatrixLinearExpansionNs Λ (fun s => x (zmodZmodDef_8 f g s)) n (coreArithmeticDef_1158 (zmodZmodDef_90 f) (zmodZmodDef_90 g) (natDegDef_16 (zmodZmodDef_90 f) (zmodZmodDef_90 g)) 𝔟) ε := by
  have prop_fld_1140 : 1 ≤ natDegDef_16 (zmodZmodDef_90 f) (zmodZmodDef_90 g) := by rw [zmod_eq_lem_742]; exact hδ
  refine ⟨matrix_linear_prop_of_coprime_lem_4 (poly_coprime_zmod_eq_lem_2 hfg) prop_fld_1140 h.1, fun s => ?_⟩
  rw [core_arithmetic_eq_of_coprime_lem_18 Λ f g hfg hδ h.1]
  exact h.2 (zmodZmodDef_8 f g s)

end CoreArithmeticNs3802

variable (f g : (ZMod p)[X])

theorem core_arithmetic_eq_of_coprime_lem_8 (hfg : IsCoprime f g) (hδ : 1 ≤ natDegDef_16 f g) (x : ConvexMeasureNs1758 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) M) :
    IsConvexMeasureExistsPred124 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) fun s => x.1 (zmodZmodDef_8 f g s) := by
  intro ε hε
  obtain ⟨n, 𝔟, h⟩ := x.2 ε hε
  exact ⟨n, _, CoreArithmeticNs3802.core_arithmetic_eq_of_coprime_lem_20 _ f g hfg hδ h⟩

def coprimeDef (hfg : IsCoprime f g) (hδ : 1 ≤ natDegDef_16 f g) (x : ConvexMeasureNs1758 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) M) :
    ConvexMeasureNs1758 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) M :=
  ⟨_, core_arithmetic_eq_of_coprime_lem_8 f g hfg hδ x⟩

theorem mono_prop_of_coprime_lem (hfg : IsCoprime f g) (hδ : 1 ≤ natDegDef_16 f g) :
    Monotone (coprimeDef (M := M) f g hfg hδ) :=
  fun _ _ h s => h (zmodZmodDef_8 f g s)

theorem core_arithmetic_eq_of_coprime_lem_30 (hfg : IsCoprime f g) (hδ : 1 ≤ natDegDef_16 f g) (x : ConvexMeasureNs1758 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) M) :
    val (coprimeDef f g hfg hδ x) = val x := by
  rw [← ConvexMeasureNs1758.core_arithmetic_eq_lem_11058 OnePoint.infty (coprimeDef f g hfg hδ x), ← ConvexMeasureNs1758.core_arithmetic_eq_lem_11058 (zmodZmodDef_8 f g OnePoint.infty) x]
  rfl

theorem core_arithmetic_prop_of_coprime_lem_18 (hfg : IsCoprime f g) (hδ : 1 ≤ natDegDef_16 f g) :
    coprimeDef (M := M) f g hfg hδ ⊤ = ⊤ :=
  ConvexMeasureNs1758.ext fun s => (ConvexMeasureNs1758.convex_measure_eq_lem_468 (zmodZmodDef_8 f g s)).trans (ConvexMeasureNs1758.convex_measure_eq_lem_468 s).symm

theorem core_arithmetic_le_of_coprime_lem_8 (hfg : IsCoprime f g) (hδ : 1 ≤ natDegDef_16 f g) (x : ConvexMeasureNs1758 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) M) :
    (coprimeDef f g hfg hδ x).matrix_linear_le_lem_12 ≤ (natDegDef_16 f g : ℝ≥0∞) * x.matrix_linear_le_lem_12 := by
  have prop_fld_1140 : 1 ≤ natDegDef_16 (zmodZmodDef_90 f) (zmodZmodDef_90 g) := by rw [CoreArithmeticNs3802.zmod_eq_lem_742]; exact hδ
  have h := MatrixLinearHomNs.matrix_linear_le_lem_2414 (x := x) (y := coprimeDef f g hfg hδ x) (a := 1) (b := natDegDef_16 f g) one_ne_zero
    (by omega) (fun ε n 𝔟 hn => ⟨n, _, CoreArithmeticNs3802.core_arithmetic_eq_of_coprime_lem_20 _ f g hfg hδ hn, by
      have hd := matrix_linear_le_of_coprime_lem_8 (CoreArithmeticNs3802.poly_coprime_zmod_eq_lem_2 hfg) prop_fld_1140 hn.1
      rw [show ((natDegDef_16 (zmodZmodDef_90 f) (zmodZmodDef_90 g) : ℕ) : ℝ) = (natDegDef_16 f g : ℝ) by rw [CoreArithmeticNs3802.zmod_eq_lem_742]] at hd
      rw [Nat.cast_one, one_mul, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hd (NNReal.coe_nonneg _)⟩)
  simpa using h

theorem core_arithmetic_eq_of_coprime_lem_12 (hfg : IsCoprime f g) (hδ : 1 ≤ natDegDef_16 f g) (n : ℕ) {𝔟 : MatrixLinearNs1896 M} (h_eq_hyp_258 : 𝔟.ConvexMeasureNs128) :
    coprimeDef f g hfg hδ (ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) n 𝔟 h_eq_hyp_258) =
      ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) n (coreArithmeticDef_1158 (zmodZmodDef_90 f) (zmodZmodDef_90 g) (natDegDef_16 (zmodZmodDef_90 f) (zmodZmodDef_90 g)) 𝔟)
        (matrix_linear_prop_of_coprime_lem_4 (CoreArithmeticNs3802.poly_coprime_zmod_eq_lem_2 hfg) (by rw [CoreArithmeticNs3802.zmod_eq_lem_742]; exact hδ) h_eq_hyp_258) :=
  ConvexMeasureNs1758.ext fun s => (CoreArithmeticNs3802.core_arithmetic_eq_of_coprime_lem_18 _ f g hfg hδ h_eq_hyp_258 n s).symm

theorem core_arithmetic_le_of_coprime_lem_10 (hfg : IsCoprime f g) (hδ : 1 ≤ natDegDef_16 f g) (x y : ConvexMeasureNs1758 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) M) :
    ConvexMeasureNs2062.convexMeasureDef_34 (coprimeDef f g hfg hδ x) (coprimeDef f g hfg hδ y) ≤ ConvexMeasureNs2062.convexMeasureDef_34 x y :=
  (ConvexMeasureNs1758.convex_measure_iff_lem_326 _ _ _).2 fun s => (ConvexMeasureNs1758.convex_measure_iff_lem_326 x y _).1 le_rfl (zmodZmodDef_8 f g s)

theorem core_arithmetic_le_of_coprime_lem_2 (hfg : IsCoprime f g) (hδ : 1 ≤ natDegDef_16 f g) (x : ConvexMeasureNs1758 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) M)
    (s : OnePoint (AlgClosureLoc6 p)) (z : M.F) :
    (IsZmodExistsPred14 f g s : ℝ) * ConvexMeasureNs1758.convex_measure_le_lem_46 (zmodZmodDef_8 f g s) z x ≤ ConvexMeasureNs1758.convex_measure_le_lem_46 s ((IsZmodExistsPred14 f g s : ℝ≥0) • z) (coprimeDef f g hfg hδ x) := by
  have prop_fld_1140 : 1 ≤ natDegDef_16 (zmodZmodDef_90 f) (zmodZmodDef_90 g) := by rw [CoreArithmeticNs3802.zmod_eq_lem_742]; exact hδ
  refine MatrixLinearHomNs.convex_measure_le_of_cont_lem_8 (c := fun x => (IsZmodExistsPred14 f g s : ℝ) * ConvexMeasureNs1758.convex_measure_le_lem_46 (zmodZmodDef_8 f g s) z x)
    (c' := fun x => ConvexMeasureNs1758.convex_measure_le_lem_46 s ((IsZmodExistsPred14 f g s : ℝ≥0) • z) (coprimeDef f g hfg hδ x))
    (A := IsZmodExistsPred14 f g s * norm_integral_eq_of_measurable_lem z) (A' := norm_integral_eq_of_measurable_lem ((IsZmodExistsPred14 f g s : ℝ≥0) • z))
    (mul_nonneg (Nat.cast_nonneg _) dist_nonneg) dist_nonneg ?_ ?_ ?_ x
  · intro x y
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ConvexMeasureNs1758.matrix_linear_le_lem_660 _ _ _ _) (Nat.cast_nonneg _)
  · intro x y
    exact (ConvexMeasureNs1758.matrix_linear_le_lem_660 _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (core_arithmetic_le_of_coprime_lem_10 f g hfg hδ x y)) dist_nonneg)
  · intro n 𝔟 h
    rw [core_arithmetic_eq_of_coprime_lem_12 f g hfg hδ n h, ConvexMeasureNs1758.convex_measure_eq_lem_1518, ConvexMeasureNs1758.convex_measure_eq_lem_1518]
    simp only [MatrixLinearNs1896.convexMeasureDef_384]
    have hc := core_arithmetic_le_of_coprime_lem (CoreArithmeticNs3802.poly_coprime_zmod_eq_lem_2 hfg) prop_fld_1140 h ((ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p).matrix_linear_exists_of_poly_lem n s)
      ((ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p).Q n • z)
    rw [CoreArithmeticNs3802.core_arithmetic_eq_lem_16172, CoreArithmeticNs3802.core_arithmetic_eq_lem_7682] at hc
    have hs : (IsZmodExistsPred14 f g s : ℝ≥0) • ((ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p).Q n • z) =
        (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p).Q n • ((IsZmodExistsPred14 f g s : ℝ≥0) • z) := by
      rw [smul_smul, smul_smul, mul_comm]
    rw [hs] at hc
    rw [CoreArithmeticNs3802.core_arithmetic_eq_lem_19098, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hc (NNReal.coe_nonneg _)

def coprimeDef_4 (hfg : IsCoprime f g) (hδ : 1 ≤ natDegDef_16 f g) (ξ : CurveReduction p M) : CurveReduction p M :=
  FilteredRingGrading.convex_measure_prop_lem_10 ⟨coprimeDef f g hfg hδ, mono_prop_of_coprime_lem f g hfg hδ⟩ (core_arithmetic_eq_of_coprime_lem_30 f g hfg hδ) (core_arithmetic_prop_of_coprime_lem_18 f g hfg hδ) ξ

end Curves

end ArtinDedekindLSeries.MatrixLinearNs760
