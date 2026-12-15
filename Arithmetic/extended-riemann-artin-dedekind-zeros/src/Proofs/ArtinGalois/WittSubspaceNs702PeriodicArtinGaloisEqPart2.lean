module

public import Proofs.CoreArithmetic.WittSubspaceNs702WittSubspaceWittPart3
public import Proofs.ConvexMeasure.MatrixLinearNs1650SuppAbsLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureNs2114Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticNs3666
public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureCellPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650ArtinGalois1432Part2
public import Proofs.ConvexMeasure.MatrixLinearNs1650LatticeMatrixLinearExpansionPart2

@[expose] public section

open Filter
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open ArtinDedekindLSeries.WittSubspaceNs408 PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs850
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42)

variable {p : ℕ} [Fact p.Prime]

private theorem artin_galois_eq_lem_5544 (D e : ℕ) (t : AlgClosureLoc6 p) : wittSubspaceDef_1002 (D + e) t ^ p ^ e = wittSubspaceDef_1002 D t := by
  apply (iterateFrobeniusEquiv (AlgClosureLoc6 p) p D).injective
  conv_rhs => rw [wittSubspaceDef_1002, RingEquiv.apply_symm_apply,
    ← (iterateFrobeniusEquiv (AlgClosureLoc6 p) p (D + e)).apply_symm_apply t]
  simp only [wittSubspaceDef_1002, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← pow_mul, ← pow_add, add_comm e D]

private theorem artin_galois_eq_lem_10582 (D e : ℕ) (a : ℝ) :
    convexMeasureDef_80 p (D + e) (a + 1 / (p : ℝ) ^ D) = convexMeasureDef_80 p (D + e) a + ((p ^ e : ℕ) : ℤ) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  unfold convexMeasureDef_80
  rw [← Int.floor_add_natCast]
  congr 1
  rw [pow_add]
  push_cast
  field_simp

private def ArtinGaloisPeriodicNs {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (N : ConvexMeasureCellNs8 M) (p D : ℕ) (u : (TensorLiouvilleTellNs M)ˣ) : Prop :=
  ∃ φ : ℝ → Kˣ, ConvexMeasureCellNs φ ∧ ConvexMeasureNs2114 p D φ ∧ u.1 = N.polynomial_rings_eq_lem_74 fun a => (φ a : K)

section Periodic
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {N : ConvexMeasureCellNs8 M} {D : ℕ}

omit [Fact p.Prime] in
private theorem ArtinGaloisPeriodicNs.core_arithmetic_eq_lem_90 {u : (TensorLiouvilleTellNs M)ˣ} (h : ArtinGaloisPeriodicNs N p D u) : ArtinGaloisPeriodicNs N p D u⁻¹ := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  refine ⟨fun a => (φ a)⁻¹, hs.map _, fun a => by simp only [hper a], Units.inv_eq_of_mul_eq_one_right ?_⟩
  beta_reduce
  rw [hu, ConvexMeasureCellNs8.polynomial_rings_eq_lem_74, ConvexMeasureCellNs8.polynomial_rings_eq_lem_74, ← convex_measure_eq_lem_3192 (hs.map Units.val) (hs.map fun x : Kˣ => ((x⁻¹ : Kˣ) : K)),
    ← convex_measure_eq_lem_1424 (C := N.card_le_lem_4)]
  congr 1
  funext a
  simp

omit [Fact p.Prime] in
private theorem ArtinGaloisPeriodicNs.sum_ne_zero_of_abs_lem {u : (TensorLiouvilleTellNs M)ˣ} (h : ArtinGaloisPeriodicNs N p D u) {c : ℝ} {y : M.F} (hy : N.WittSubspaceNs26 p D c y) :
    MatrixLinearExpansionNs (convexMeasureDef_274 u • y) y (c / (p : ℝ) ^ D) := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  obtain ⟨ψ, hs', h_step_hyp_14604, hu'⟩ := ArtinGaloisPeriodicNs.core_arithmetic_eq_lem_90 ⟨φ, hs, hper, hu⟩
  refine convex_measure_iff_lem_54.2 ⟨?_, ?_⟩
  · rw [hu]
    exact hy _ (hs.map _) fun a => by simp only [hper a]
  · rw [hu']
    exact hy _ (hs'.map _) fun a => by simp only [h_step_hyp_14604 a]
end Periodic

section CMFieldProperties
variable {m : ℕ} {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ)

private theorem artin_galois_prop_lem_2232 (D e : ℕ) (s : (AlgClosureLoc6 p)ˣ) :
    ArtinGaloisPeriodicNs (X.matrixLinearDef_216 0) p D (((X.matrixLinearDef_216 0).tor p D (s ^ p ^ e))⁻¹ * (X.matrixLinearDef_216 0).tor p (D + e) s) := by
  refine ⟨fun a => s ^ (convexMeasureDef_80 p (D + e) a - ((p ^ e : ℕ) : ℤ) * convexMeasureDef_80 p D a),
    ((ConvexMeasureCellNs.measurable_eq_lem_4 (measurable_id.mul_const _).floor).map₂ (ConvexMeasureCellNs.measurable_eq_lem_4 (measurable_id.mul_const _).floor)
      fun k k' : ℤ => s ^ (k - ((p ^ e : ℕ) : ℤ) * k')), fun a => ?_, ?_⟩
  · have h0 := artin_galois_eq_lem_10582 (p := p) D 0 a
    rw [add_zero, pow_zero, Nat.cast_one] at h0
    simp only
    rw [artin_galois_eq_lem_10582, h0]
    congr 1
    ring
  · rw [Units.val_mul, ← map_inv, ConvexMeasureCellNs8.convex_measure_eq_lem_6262, ConvexMeasureCellNs8.convex_measure_eq_lem_6262, ConvexMeasureCellNs8.polynomial_rings_eq_lem_74, ConvexMeasureCellNs8.polynomial_rings_eq_lem_74, ← convex_measure_eq_lem_3192]
    · congr 1
      funext a
      simp only [Pi.mul_apply]
      rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul]
      congr 1
      rw [inv_zpow', ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    · exact (ConvexMeasureCellNs.measurable_eq_lem_4 (measurable_id.mul_const _).floor).map _
    · exact (ConvexMeasureCellNs.measurable_eq_lem_4 (measurable_id.mul_const _).floor).map _

private theorem artin_galois_eq_lem_1416 (D e : ℕ) (w : IsSubmoduleIffPred42 p m) (t : AlgClosureLoc6 p) : ∃ u : (TensorLiouvilleTellNs Ω)ˣ, ArtinGaloisPeriodicNs (X.matrixLinearDef_216 0) p D u ∧
    X.artinGaloisDef_1432 0 w (D + e) (wittSubspaceDef_1002 (D + e) t) = convexMeasureDef_274 u⁻¹ * X.artinGaloisDef_1432 0 w D (wittSubspaceDef_1002 D t) * convexMeasureDef_274 u := by
  by_cases ht : wittSubspaceDef_1002 (D + e) t = 0
  · have ht' : wittSubspaceDef_1002 D t = 0 := by rw [← artin_galois_eq_lem_5544 D e, ht, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    refine ⟨1, ⟨fun _ => 1, ConvexMeasureCellNs.const _, fun _ => rfl, ?_⟩, ?_⟩
    · simp only [Units.val_one]
      exact (convex_measure_eq_lem_1424 (C := (X.matrixLinearDef_216 0).card_le_lem_4)).symm
    · rw [ht, ht', convex_measure_eq_lem_7370, convex_measure_eq_lem_7370, inv_one, map_one, one_mul, one_mul]
  · set s := Units.mk0 _ ht
    have hr : wittSubspaceDef_1002 D t ≠ 0 := by
      rw [← artin_galois_eq_lem_5544 D e]
      exact pow_ne_zero _ ht
    have hrs : Units.mk0 _ hr = s ^ p ^ e := Units.ext (by simp [s, artin_galois_eq_lem_5544])
    refine ⟨_, artin_galois_prop_lem_2232 X D e s, ?_⟩
    simp only [MatrixLinearNs850.artinGaloisDef_1432, ht, hr, ↓reduceDIte, hrs, map_mul, map_inv]
    group
    rfl

private theorem artin_galois_eq_lem_9810 (D : ℕ) (l : IsSubmoduleIffPred42 p m × AlgClosureLoc6 p) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    X.tensorPower D (wittSubspaceDef_346 D (l :: u)) = X.artinGaloisDef_1432 0 l.1 D (wittSubspaceDef_1002 D l.2) • X.tensorPower D (wittSubspaceDef_346 D u) := by
  simp only [tensorPower, convexMeasureDef_860, wittSubspaceDef_346, List.map_cons, List.prod_cons, mul_smul]

private theorem artin_galois_eventually_lem_98 (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, (X.matrixLinearDef_216 0).WittSubspaceNs26 p D c (X.tensorPower D (wittSubspaceDef_346 D u)) := by
  obtain ⟨c, hc⟩ := X.convex_measure_eq_lem_4288 (u.map fun l => (l.1, fun k : ℕ => wittSubspaceDef_1002 k l.2))
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have e : X.IsPolynomialRingsExistsPred10 (u.map fun l => (l.1, fun k : ℕ => wittSubspaceDef_1002 k l.2)) D D = X.tensorPower D (wittSubspaceDef_346 D u) := by
    simp only [IsPolynomialRingsExistsPred10, ConvexMeasureNs874.at, wittSubspaceDef_346, List.map_map]
    rfl
  exact e ▸ hD D

private theorem abs_eq_lem_872 : IsWittSubspaceEventuallyPred6 X := by
  intro u
  induction u with
  | nil =>
    refine ⟨0, Eventually.of_forall fun D D' _ => ?_⟩
    rw [zero_div]
    exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ le_rfl
  | cons l u ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨c₁, h₁⟩ := artin_galois_eventually_lem_98 X u
    obtain ⟨c₂, h₂⟩ := artin_galois_eventually_lem_98 X (l :: u)
    refine ⟨c₂ + 3 * (c₁ + 3 * C), ?_⟩
    filter_upwards [hC, h₁, h₂] with D hC h₁ h₂ D' hD'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hD'
    obtain ⟨v, core_arithmetic_eq_lem_15176, hg⟩ := artin_galois_eq_lem_1416 X D e l.1 l.2
    rw [artin_galois_eq_lem_9810] at h₂ ⊢
    rw [artin_galois_eq_lem_9810, hg, mul_smul, mul_smul]
    have hxy := hC (D + e) hD'
    have n₁ := (core_arithmetic_eq_lem_15176.sum_ne_zero_of_abs_lem (h₁.sum_ne_zero_of_abs_lem hxy)).trans hxy.symm
    have n₃ : MatrixLinearExpansionNs (X.artinGaloisDef_1432 0 l.1 D (wittSubspaceDef_1002 D l.2) • convexMeasureDef_274 v • X.tensorPower (D + e) (wittSubspaceDef_346 (D + e) u))
        (X.artinGaloisDef_1432 0 l.1 D (wittSubspaceDef_1002 D l.2) • X.tensorPower D (wittSubspaceDef_346 D u)) ((c₁ + 3 * C) / (p : ℝ) ^ D) :=
      (n₁.smul _).mono (le_of_eq (by ring))
    have n₄ := core_arithmetic_eq_lem_15176.core_arithmetic_eq_lem_90.sum_ne_zero_of_abs_lem (h₂.sum_ne_zero_of_abs_lem n₃.symm)
    exact (n₃.symm.trans n₄.symm).mono (le_of_eq (by ring))
end CMFieldProperties

theorem artin_galois_eq_lem_2780 : IsCoreArithmeticEqPred1246 := fun _ _ _ _ _ X _ => abs_eq_lem_872 X

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
