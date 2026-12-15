module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart18
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134 (core_arithmetic_ne_zero_lem_424)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_7620 sum_le_lem_898)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

section MatrixLinearNs1846
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p] {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def convexMeasureDef_14 (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)
open Classical in
private def IsConvexMeasureExistsPred58 (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0
private theorem convex_measure_eq_lem_5652 (z : Fin k → M.F) (s : ℤ) :
    IsConvexMeasureExistsPred82 p c z s = convexMeasureDef_844 p (convexMeasureDef_14 K c) (IsConvexMeasureExistsPred58 c z) ((s : K) : OnePoint K) := rfl

omit [Infinite K] in
private theorem inj_iff_lem_34 {v : OnePoint K} :
    v ∈ convexMeasureDef_14 K c ↔ ∃ i, ((c i : K) : OnePoint K) = v := by simp [convexMeasureDef_14]
variable (hc : Function.Injective fun i => (c i : K))
include hc
omit [Infinite K] in
private theorem convex_measure_exists_lem_516 (z : Fin k → M.F) (i : Fin k) :
    IsConvexMeasureExistsPred58 c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [IsConvexMeasureExistsPred58, dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg z (hc (OnePoint.coe_injective h.choose_spec))
omit [Infinite K] in
open Classical in
private theorem sum_mem_lem_1212 {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ convexMeasureDef_14 K c, f v = ∑ i, f ((c i : K) : OnePoint K) :=
  Finset.sum_image fun _ _ _ _ h => hc (OnePoint.coe_injective h)
private theorem convex_measure_eq_lem_6184 {z : Fin k → M.F} {w : OnePoint K → M.F}
    (h : ∀ i, w ((c i : K) : OnePoint K) = z i) (s : ℤ) :
    IsConvexMeasureExistsPred82 p c z s = convexMeasureDef_844 p (convexMeasureDef_14 K c) w ((s : K) : OnePoint K) :=
  (convex_measure_eq_lem_5652 p z s).trans <| convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨i, rfl⟩ := inj_iff_lem_34.1 core_arithmetic_eq_lem_15176
    rw [convex_measure_exists_lem_516 hc, h]

theorem sum_le_lem_792 (z z' : Fin k → M.F) (s : ℤ) :
    dist (IsConvexMeasureExistsPred82 p c z s) (IsConvexMeasureExistsPred82 p c z' s) ≤ ∑ v, dist (z v) (z' v) := by
  rw [convex_measure_eq_lem_5652 p z s, convex_measure_eq_lem_5652 p z' s]
  exact (sum_eq_zero_lem_60 p _ _ _ _).trans_eq (by simp only [sum_mem_lem_1212 hc, convex_measure_exists_lem_516 hc])

theorem sum_le_lem_174 (z : Fin k → M.F) (s : ℤ) : norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred82 p c z s) ≤ ∑ v, norm_integral_eq_of_measurable_lem (z v) := by
  rw [convex_measure_eq_lem_5652 p z s]
  exact (sum_le_lem_898 p _ _ _).trans_eq (by simp only [sum_mem_lem_1212 hc, convex_measure_exists_lem_516 hc])

theorem convex_measure_prop_lem_618 {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ S : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit S) = ConvexMeasureNs826.matrixLinearDef_900 S) (z : Fin k → M.F)
    (s : ℤ) : IsConvexMeasureExistsPred82 p c (fun v => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z v)) s = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (IsConvexMeasureExistsPred82 p c z s) := by
  rw [convex_measure_eq_lem_5652 p z s, ← convex_measure_prop_lem_1358]
  exact convex_measure_eq_lem_6184 p hc (fun i => congrArg (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ) (convex_measure_exists_lem_516 hc z i)) s

theorem convex_measure_eq_lem_7674 (hM : M.mass_2 = 1) (D : ConvexMeasureNs2026.Data2 M k)
    (hg : ∀ v, D.g v = ConvexMeasureNs2026.matrixDef_26 ((c v : K) : OnePoint K)) (s : ℤ) :
    IsConvexMeasureExistsPred82 p c D.z s = (D.h hM).convex_measure_eq_lem_120 ((s : K), 1) :=
  convex_measure_eq_lem_7620 p _ _ _ D (fun i => ((c i : K) : OnePoint K)) (fun _ => inj_iff_lem_34)
    (fun v => by simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, hg v, ConvexMeasureNs2026.matrixDef_26, ConvexMeasureNs2026.IsConvexMeasureExistsPred2]) fun v => (convex_measure_exists_lem_516 hc _ v).symm

theorem convex_measure_eq_lem_6284 {a a' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs a a') {y : Fin k → M.F} (hy : ∀ v, FilteredRingGrading.WittSubspacePointsNs4 a a' (y v))
    (α : ℝ≥0) (s : ℤ) :
    IsConvexMeasureExistsPred82 p c (fun v => y v ⊞₂ α • a) s = IsConvexMeasureExistsPred82 p c y s ⊞₂ ((k : ℝ≥0) * α) • a := by
  have hk : ∀ v ∈ convexMeasureDef_14 K c, FilteredRingGrading.WittSubspacePointsNs4 a a' (IsConvexMeasureExistsPred58 c y v) := fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨i, rfl⟩ := inj_iff_lem_34.1 core_arithmetic_eq_lem_15176
    rw [convex_measure_exists_lem_516 hc]; exact hy i
  refine (convex_measure_eq_lem_6184 p hc (w := fun v => IsConvexMeasureExistsPred58 c y v ⊞₂ α • a) (fun i => by rw [convex_measure_exists_lem_516 hc])
    s).trans ((sum_mem_lem_820 p _ _ _ h hk fun _ => α).trans ?_)
  rw [sum_mem_lem_1212 hc, ← convex_measure_eq_lem_5652]; simp

end MatrixLinearNs1846

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {Γ Δ : Type}
theorem convex_measure_eq_of_inj_zmod_lem_10 {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) (g : convexMeasureDef_312)
    (z : Fin k → W.M.F) (s : ℤ) : g • IsConvexMeasureExistsPred82 p c z s = IsConvexMeasureExistsPred82 p c (fun v => g • z v) s :=
  (convex_measure_prop_lem_618 p hc (W.act.hom g) (W.prop_fld_1460 g Unit) z s).symm

theorem convex_measure_prop_of_inj_zmod_lem {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) {Z : towerBound → Γ}
    {z : Fin k → W.M.F} (hz : ∀ v, ConvexMeasureConeNs2 Z (z v)) (s : ℤ) : ConvexMeasureConeNs2 Z (IsConvexMeasureExistsPred82 p c z s) :=
  fun g hg => (convex_measure_eq_of_inj_zmod_lem_10 hc g z s).trans (congrArg (IsConvexMeasureExistsPred82 p c · s) (funext fun v => hz v g hg))

theorem inj_zmod_mem_lem (hp : 7 ≤ p) :
    Function.Injective fun i => ((convexMeasureDef_106 i : ℤ) : AlgebraicClosure (ZMod p)) := by
  intro i j h
  have hd := Int.natAbs_dvd_natAbs.2 ((CharP.intCast_eq_intCast _ p).1 h).dvd
  fin_cases i <;> fin_cases j <;> simp [convexMeasureDef_106] at hd ⊢ <;>
    (try have := Nat.le_of_dvd (by omega) hd) <;> omega

variable [W.IsDense]
theorem convex_measure_eq_of_inj_zmod_lem_14 [Fintype Γ] {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) {E : towerBound → Γ} {Z : towerBound → Δ}
    (hE : MatrixLinearNs1134 E) (hi : Indep E Z) {y : Fin k → W.M.F} (hy : ∀ v, ConvexMeasureConeNs2 Z (y v)) (α : ℝ≥0) (s : ℤ) :
    IsConvexMeasureExistsPred82 p c (fun v => α • IsMvpolyPolyIdealEqZeroPred12 W E ⊞₂ y v) s = ((k : ℝ≥0) * α) • IsMvpolyPolyIdealEqZeroPred12 W E ⊞₂ IsConvexMeasureExistsPred82 p c y s := by
  obtain ⟨B, hB, h_step_hyp_11636⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 hE hi
  have hk : ∀ v, FilteredRingGrading.WittSubspacePointsNs4 (B.top W) (B.mvpoly_poly_eq_lem_14 W) (y v) := fun v => WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 ((hy v).IsTensorLiouvilleLtPred h_step_hyp_11636)
  have hswap : (fun v => α • IsMvpolyPolyIdealEqZeroPred12 W E ⊞₂ y v) = fun v => y v ⊞₂ α • B.top W :=
    funext fun v => by rw [hB.top, convex_measure_eq_lem_5090]
  rw [hswap, convex_measure_eq_lem_5090 _ (IsConvexMeasureExistsPred82 p c y s), ← hB.top]; exact convex_measure_eq_lem_6284 p hc B.matrix_linear_eq_lem_3368 hk α s

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
