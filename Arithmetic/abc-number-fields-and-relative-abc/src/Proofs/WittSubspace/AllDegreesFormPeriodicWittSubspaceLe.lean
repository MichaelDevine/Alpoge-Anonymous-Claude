import Proofs.WittSubspace.AllDegreesFormAbstractWittSubspace1002Part2
import Proofs.CoreArithmetic.WittSubspaceNs702WittSubspaceWittPart2
import Proofs.ConvexMeasure.MatrixLinearNs1650SuppAbsLe
import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureNs2114
import Mathlib.RingTheory.WittVector.TeichmullerSeries

section

open Filter Topology
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650

namespace CoreArithmeticNs2248
variable {L : Type} [CoreArithmeticExtendNs4 L]

theorem witt_subspace_le_lem_242 {x y : FilteredRingGrading L} {δ : ℝ} (hδ : 0 ≤ δ) (h : MatrixLinearExpansionNs x y δ) : dist x y ≤
    δ * √(mass_2 L) :=
  FilteredRingGrading.convex_measure_le_lem_1622 hδ (fun a => h.1 a) fun a => h.2 a

theorem closed_abs_le_lem_4 (x : FilteredRingGrading L) (δ : ℝ) : IsClosed {z : FilteredRingGrading L | MatrixLinearExpansionNs x z δ} := by
  have eq : {z : FilteredRingGrading L | MatrixLinearExpansionNs x z δ} = {z | x.convex_measure_eq_lem_126 (-δ) ≤ z} ∩ {z | z ≤ x.convex_measure_eq_lem_126 δ} := by
    ext z
    refine ⟨fun h => ⟨fun a => ?_, fun a => h.2 a⟩, fun h => ⟨fun a => ?_, fun a => h.2 a⟩⟩
    · simpa only [FilteredRingGrading.convex_measure_eq_zero_lem_412, sub_neg_eq_add, add_sub_cancel_right] using h.1 (a + δ)
    · simpa only [FilteredRingGrading.convex_measure_eq_zero_lem_412, sub_neg_eq_add, sub_add_cancel] using h.1 (a - δ)
  rw [eq]
  exact (FilteredRingGrading.closed_abs_eq_zero_lem.preimage (continuous_const.prodMk continuous_id)).inter
    (FilteredRingGrading.closed_abs_eq_zero_lem.preimage (continuous_id.prodMk continuous_const))

theorem tendsto_prime_eq_lem_8 (p : ℕ) [Fact p.Prime] (C : ℝ) :
    Tendsto (fun D : ℕ => C / (p : ℝ) ^ D) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
      (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem core_arithmetic_le_lem_3692 (p : ℕ) [Fact p.Prime] {y y' : FilteredRingGrading L} {c : ℝ}
    (h : ∀ᶠ D in atTop, MatrixLinearExpansionNs y y' (c / (p : ℝ) ^ D)) : y = y' := by
  have lim := (tendsto_prime_eq_lem_8 p |c|).mul_const √(mass_2 L)
  rw [zero_mul] at lim
  refine dist_le_zero.1 (ge_of_tendsto lim ?_)
  filter_upwards [h] with D hD
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
  exact witt_subspace_le_lem_242 (div_nonneg (abs_nonneg c) pos.le)
    (hD.mono (div_le_div_of_nonneg_right (le_abs_self c) pos.le))

end CoreArithmeticNs2248

open CoreArithmeticNs2248 in
theorem core_arithmetic_lt_lem_322 : CoreArithmeticNs2248 := by
  intro p _ M x
  refine ⟨fun ⟨c, hc⟩ => ?_, fun y y' ⟨c, hy⟩ ⟨c', hy'⟩ => ?_, fun y y' c hm hc h => ?_⟩
  · have pos : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D :=
        fun D => pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have matrix_linear_le_lem_666 : CauchySeq x := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨D, hD, small⟩ := (hc.and ((tendsto_prime_eq_lem_8 p |c|).mul_const √(mass_2 (M.Sub Unit))
        |>.eventually (gt_mem_nhds (by rwa [zero_mul])))).exists
      refine ⟨D, fun D' hD' => ?_⟩
      rw [dist_comm]
      exact (witt_subspace_le_lem_242 (div_nonneg (abs_nonneg c) (pos D).le)
        ((hD D' hD').mono (div_le_div_of_nonneg_right (le_abs_self c) (pos D).le))).trans_lt small
    have := FilteredRingGrading.matrix_exists_of_lin_indep_lem (L := M.Sub Unit)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete matrix_linear_le_lem_666
    refine ⟨y, c, ?_⟩
    filter_upwards [hc] with D hD
    exact (closed_abs_le_lem_4 (x D) _).mem_of_tendsto hy ((eventually_ge_atTop D).mono hD)
  · refine core_arithmetic_le_lem_3692 p (c := c + c') ?_
    filter_upwards [hy, hy'] with D hD hD'
    simpa only [add_div] using hD.symm.trans hD'
  · have bound := witt_subspace_le_lem_242 hc h
    rwa [show mass_2 (M.Sub Unit) = 1 from hm, Real.sqrt_one, mul_one] at bound

end Arithmetic2.AllDegreesForm

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm
namespace WittSubspaceNs544

open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

variable {p : ℕ} [Fact p.Prime]

theorem lin_indep_coeff_exists_of_matrix_lem {A σ : Type} [Fintype A] (w : Matrix σ A (WittSubspaceNs46 p)) (hw : IsFrame w) :
    ∃ (i : σ ↪ A) (v : A → A → AlgClosureLoc6 p), LinearIndependent (AlgClosureLoc6 p) v ∧ ∀ α l, v (i α) l =
        (w α l).coeff 0 := by
  let r : σ → A → AlgClosureLoc6 p := fun α l => (w α l).coeff 0
  have hr : LinearIndependent (AlgClosureLoc6 p) r := hw
  have hs : LinearIndepOn (AlgClosureLoc6 p) id (Set.range r) :=
      (linearIndepOn_id_range_iff hr.injective).mpr hr
  let B := Module.Basis.extend hs
  let e := B.indexEquiv (Pi.basisFun (AlgClosureLoc6 p) A)
  let j : σ ↪ hs.extend (Set.subset_univ _) :=
    ⟨fun α => ⟨r α, hs.subset_extend _ (Set.mem_range_self α)⟩, fun a b h =>
        hr.injective (congrArg Subtype.val h)⟩
  refine ⟨j.trans e.toEmbedding, fun a => (e.symm a : A → AlgClosureLoc6 p), ?_, fun α l => ?_⟩
  · have hB := B.linearIndependent.comp e.symm e.symm.injective
    rwa [Module.Basis.coe_extend] at hB
  · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    rfl

theorem det_prop_of_lin_indep_matrix_lem {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (WittSubspaceNs46 p))
    (v : A → A → AlgClosureLoc6 p)
    (core_arithmetic_eq_lem_15176 : LinearIndependent (AlgClosureLoc6 p) v) (hh : ∀ a l, (h a l).coeff 0 = v a l) : IsUnit h.det := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have mvpoly_poly_coeff_eq_lem_106 : (WittVector.constantCoeff : WittSubspaceNs46 p →+* AlgClosureLoc6 p).mapMatrix h = Matrix.of v := by
    ext a l
    simp [WittVector.constantCoeff_apply, hh]
  have diff_det_eq_of_matrix_lem_6 : h.det.coeff 0 = (Matrix.of v).det := by
    rw [← mvpoly_poly_coeff_eq_lem_106, ← RingHom.map_det, WittVector.constantCoeff_apply]
  rw [diff_det_eq_of_matrix_lem_6]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp core_arithmetic_eq_lem_15176)).ne_zero

theorem matrix_det_eq_lem_178 {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (WittSubspaceNs46 p))
    (hu : IsUnit h.det) :
    Matrix.det (fun x y : Option A => Option.elim x (Option.elim y (↑hu.unit⁻¹ : WittSubspaceNs46 p) fun _ => 0)
      fun a => Option.elim y 0 (h a)) = 1 := by
  set g : Matrix (Option A) (Option A) (WittSubspaceNs46 p) := fun x y =>
    Option.elim x (Option.elim y (↑hu.unit⁻¹ : WittSubspaceNs46 p) fun _ => 0) fun a => Option.elim y 0 (h a)
  let e := Equiv.optionEquivSumPUnit.{0} A
  have hb : Matrix.reindex e e g = Matrix.fromBlocks h 0 0
      (Matrix.of fun _ _ => (↑hu.unit⁻¹ : WittSubspaceNs46 p)) := by
    refine Matrix.ext fun x y => ?_
    rcases x with a | _ <;> rcases y with l | _ <;> rfl
  rw [← Matrix.det_reindex_self e, hb, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique (Matrix.of fun _ _ => (↑hu.unit⁻¹ : WittSubspaceNs46 p))]
  exact hu.mul_val_inv

end WittSubspaceNs544

open WittSubspaceNs544 in
theorem witt_subspace_eq_lem_2222 : WittSubspaceNs544 := by
  intro p _ A σ _ _ _ w hw
  classical
  obtain ⟨i, v, core_arithmetic_eq_lem_15176, hvw⟩ := lin_indep_coeff_exists_of_matrix_lem w hw
  let h : Matrix A A (WittSubspaceNs46 p) := fun a l =>
    if hx : ∃ α, i α = a then w hx.choose l else WittVector.teichmuller p (v a l)
  have artin_galois_le_lem_3434 : ∀ α l, h (i α) l = w α l := by
    intro α l
    simp only [h]
    split_ifs with hx
    · rw [i.injective hx.choose_spec]
    · exact absurd ⟨α, rfl⟩ hx
  have hres : ∀ a l, (h a l).coeff 0 = v a l := by
    intro a l
    by_cases hx : ∃ α, i α = a
    · obtain ⟨α, rfl⟩ := hx
      rw [artin_galois_le_lem_3434, hvw]
    · simp [h, hx]
  have hu := det_prop_of_lin_indep_matrix_lem h v core_arithmetic_eq_lem_15176 hres
  exact ⟨i, _, matrix_det_eq_lem_178 h hu, fun α => ⟨rfl, fun l => artin_galois_le_lem_3434 α l⟩⟩

end Arithmetic2.AllDegreesForm

end

section

open Filter
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open Arithmetic2.AllDegreesForm PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs850
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42)

variable {p : ℕ} [Fact p.Prime]

private theorem artin_galois_eq_lem_5544 (D e : ℕ) (t : AlgClosureLoc6 p) : wittSubspaceDef_1002 (D + e) t ^ p ^ e =
    wittSubspaceDef_1002 D t := by
  apply (iterateFrobeniusEquiv (AlgClosureLoc6 p) p D).injective
  conv_rhs => rw [wittSubspaceDef_1002, RingEquiv.apply_symm_apply,
    ← (iterateFrobeniusEquiv (AlgClosureLoc6 p) p (D + e)).apply_symm_apply t]
  simp only [wittSubspaceDef_1002, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← pow_mul, ← pow_add,
      add_comm e D]

private theorem artin_galois_eq_lem_10582 (D e : ℕ) (a : ℝ) :
    convexMeasureDef_80 p (D + e) (a + 1 / (p : ℝ) ^ D) = convexMeasureDef_80 p (D + e) a + ((p ^ e : ℕ) : ℤ) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  unfold convexMeasureDef_80
  rw [← Int.floor_add_natCast]
  congr 1
  rw [pow_add]
  push_cast
  field_simp

private def ArtinGaloisPeriodicNs {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (N : ConvexMeasureCellNs8 M) (p D : ℕ)
    (u : (TensorLiouvilleTellNs M)ˣ) : Prop :=
  ∃ φ : ℝ → Kˣ, ConvexMeasureCellNs φ ∧ ConvexMeasureNs2114 p D φ ∧ u.1 = N.polynomial_rings_eq_lem_74 fun a => (φ a : K)

section Periodic
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {N : ConvexMeasureCellNs8 M} {D : ℕ}

omit [Fact p.Prime] in
private theorem ArtinGaloisPeriodicNs.core_arithmetic_eq_lem_90 {u : (TensorLiouvilleTellNs M)ˣ} (h : ArtinGaloisPeriodicNs N p D u) :
    ArtinGaloisPeriodicNs N p D u⁻¹ := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  refine ⟨fun a => (φ a)⁻¹, hs.map _, fun a => by simp only [hper a],
      Units.inv_eq_of_mul_eq_one_right ?_⟩
  beta_reduce
  rw [hu, ConvexMeasureCellNs8.polynomial_rings_eq_lem_74, ConvexMeasureCellNs8.polynomial_rings_eq_lem_74, ← convex_measure_eq_lem_3192 (hs.map Units.val) (hs.map fun x : Kˣ => ((x⁻¹ : Kˣ) : K)),
    ← convex_measure_eq_lem_1424 (C := N.card_le_lem_4)]
  congr 1
  funext a
  simp

omit [Fact p.Prime] in
private theorem ArtinGaloisPeriodicNs.sum_ne_zero_of_abs_lem {u : (TensorLiouvilleTellNs M)ˣ} (h : ArtinGaloisPeriodicNs N p D u) {c : ℝ} {y : M.F}
    (hy : N.WittSubspaceNs26 p D c y) :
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
    ((ConvexMeasureCellNs.measurable_eq_lem_4 (measurable_id.mul_const _).floor).map₂
        (ConvexMeasureCellNs.measurable_eq_lem_4 (measurable_id.mul_const _).floor)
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

private theorem artin_galois_eq_lem_1416 (D e : ℕ) (w : IsSubmoduleIffPred42 p m) (t : AlgClosureLoc6 p) : ∃ u : (TensorLiouvilleTellNs Ω)ˣ,
    ArtinGaloisPeriodicNs (X.matrixLinearDef_216 0) p D u ∧
    X.artinGaloisDef_1432 0 w (D + e) (wittSubspaceDef_1002 (D + e) t) =
        convexMeasureDef_274 u⁻¹ * X.artinGaloisDef_1432 0 w D (wittSubspaceDef_1002 D t) * convexMeasureDef_274 u := by
  by_cases ht : wittSubspaceDef_1002 (D + e) t = 0
  · have ht' : wittSubspaceDef_1002 D t = 0 := by rw [← artin_galois_eq_lem_5544 D e, ht,
                                                       zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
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
  have e : X.IsPolynomialRingsExistsPred10 (u.map fun l => (l.1, fun k : ℕ => wittSubspaceDef_1002 k l.2)) D D =
      X.tensorPower D (wittSubspaceDef_346 D u) := by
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

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

def IsWittTeichmullerPrimeExistsPred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : WittSubspaceNs46 p), ∃ t : ℕ → AlgClosureLoc6 p,
  (p : WittSubspaceNs46 p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p (t c)

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

theorem abs_eq_lem_532 : IsWittTeichmullerPrimeExistsPred2 := by
  intro p _ n x
  cases n with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n =>
    have h := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n
    refine ⟨fun i => ((_root_.frobeniusEquiv _ p).symm ^ i) (x.coeff i), ?_⟩
    convert h using 3
    · ext; simp
    · exact mul_comm _ _

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end
