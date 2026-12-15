module

public import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasure860Part2
public import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasure636Part2
import Proofs.MatrixLinear.MatrixLinearNs1650LowPart2
import Proofs.MatrixLinear.MatrixLinearNs1650SuppIff14Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ}

theorem witt_subspace_lt_lem_26 [Fact p.Prime] (a : ℕ) (u : IsSubmoduleIffPred42 p m) : matrix_linear_eq_lem_120 (convexMeasureDef_476 a u) (hyp 1 a) = hyp 1 a :=
  submodule_eq_lem_230 fun v => by simp [zmod_iff_lem_72, matrix_linear_eq_lem_12624]

theorem zmod_eq_lem_1186 (a : ℕ) (u : IsSubmoduleIffPred42 p m) : convexMeasureDef_476 a (u.erase a) = convexMeasureDef_476 a u :=
  Subtype.ext (LinearEquiv.ext fun v => by simp [matrix_linear_eq_lem_12624])

structure MatrixLinearNs1538 (π : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m) : Prop where
  idem : ∀ v, π (π v) = π v
  log_eventually_lem_8 : ∀ᶠ l in atTop, π (convexMeasureDef_40 l) = convexMeasureDef_40 l
  centre : π (convexMeasureDef_40 0) = convexMeasureDef_40 0
  coord : ∀ v, π v 0 = v 0

namespace MatrixLinearNs1538
variable {π : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m} (h : MatrixLinearNs1538 π)
include h

theorem matrix_linear_mem_lem_10 (v : IsSubmoduleIffPred42 p m) : v - π v ∈ LinearMap.ker π := by
  rw [LinearMap.mem_ker, map_sub, h.idem, sub_self]

theorem convex_measure_prop_lem_14 : IsCompl (LinearMap.ker π) (LinearMap.range π) :=
  (LinearMap.IsIdempotentElem.isCompl (LinearMap.ext h.idem)).symm

theorem matrix_linear_eq_lem_8738 : MatrixLinearNs1254 (LinearMap.range π) := h.log_eventually_lem_8.mono fun _ hl => ⟨_, hl⟩

theorem matrix_linear_eq_lem_84 : (LinearMap.ker π).FG := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 h.log_eventually_lem_8
  rw [LinearMap.IsIdempotentElem.ker_eq_range_one_sub (LinearMap.ext h.idem),
    LinearMap.range_eq_map,
    ← Finsupp.basisSingleOne.span_eq, Submodule.map_span, ← Set.range_comp]
  refine Submodule.fg_span ((((Set.finite_Iio d).image fun l => (1 - π) (convexMeasureDef_40 l)).insert 0).subset ?_)
  rintro _ ⟨l, rfl⟩
  rcases lt_or_ge l d with hl | hl
  · exact Or.inr ⟨l, hl, rfl⟩
  · exact Or.inl (show convexMeasureDef_40 l - π (convexMeasureDef_40 l) = 0 from sub_eq_zero.2 (hd l hl).symm)

theorem matrix_linear_eq_zero_lem_1326 {v : IsSubmoduleIffPred42 p m} (core_arithmetic_eq_lem_15176 : v ∈ LinearMap.ker π) : v 0 = 0 := by
  rw [← h.coord, LinearMap.mem_ker.1 core_arithmetic_eq_lem_15176, Finsupp.zero_apply]

private theorem matrix_linear_le_lem_402 : LinearMap.ker π ≤ hyp 1 0 := fun _ core_arithmetic_eq_lem_15176 => zmod_iff_lem_72.2 (h.matrix_linear_eq_zero_lem_1326 core_arithmetic_eq_lem_15176)

theorem matrix_linear_eq_lem_12962 (v : IsSubmoduleIffPred42 p m) : π (convexMeasureDef_40 0 + v.erase 0) = convexMeasureDef_40 0 + (π v).erase 0 := by
  have e (w : IsSubmoduleIffPred42 p m) : w.erase 0 = w - w 0 • convexMeasureDef_40 0 := by
    rw [Finsupp.smul_single_one]
    exact eq_sub_of_add_eq' (Finsupp.single_add_erase 0 w)
  rw [e, e, map_add, map_sub, map_smul, h.centre, h.coord]

theorem submodule_disjoint_lt_lem (x : IsSubmoduleIffPred42 p m) : coreArithmeticDef_62 x ⊔ LinearMap.ker π = coreArithmeticDef_62 (π x) ⊔ LinearMap.ker π := by
  have k := h.matrix_linear_mem_lem_10 x
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [Submodule.span_singleton_le_iff_mem]
  · simpa using Submodule.add_mem_sup (Submodule.mem_span_singleton_self (π x)) k
  · simpa using Submodule.sub_mem_sup (Submodule.mem_span_singleton_self x) k

theorem submodule_disjoint_eq_lem {x : IsSubmoduleIffPred42 p m} (hx : x 0 = 1) : Disjoint (coreArithmeticDef_62 x) (LinearMap.ker π) := by
  rw [Submodule.disjoint_def]
  rintro _ hy hk
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have := h.matrix_linear_eq_zero_lem_1326 hk
  simp_all
end MatrixLinearNs1538

theorem matrix_linear_ne_zero_of_zmod_lem_14 {β : Type} (𝔴 : List (IsSubmoduleIffPred42 p m × β)) :
    ∃ π : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m, MatrixLinearNs1538 π ∧ ∃ z : List ((IsSubmoduleIffPred42 p m × β) × ℕ),
      z.map Prod.fst = 𝔴 ∧ (z.map Prod.snd).Nodup ∧
        ∀ q ∈ z, q.2 ≠ 0 ∧ π (convexMeasureDef_40 q.2) = q.1.1.erase 0 := by
  obtain ⟨d, d0, lt⟩ : ∃ d, 0 < d ∧ ∀ q ∈ 𝔴, ∀ j ∈ q.1.support, j < d :=
    ⟨(𝔴.map fun q => q.1.support.sup id).sum + 1, Nat.succ_pos _, fun q hq j hj => Nat.lt_succ_of_le
      ((Finset.le_sup (f := id) hj).trans (List.le_sum_of_mem (List.mem_map_of_mem hq)))⟩
  let f : ℕ → IsSubmoduleIffPred42 p m := fun k =>
    if h : d ≤ k ∧ k - d < 𝔴.length then (𝔴[k - d]'h.2).1.erase 0 else convexMeasureDef_40 k
  let π := Finsupp.linearCombination (ZMod (p ^ (m + 1))) f
  have h_step_hyp_18916 (k : ℕ) : π (convexMeasureDef_40 k) = f k := by simp [π]
  have fix (v : IsSubmoduleIffPred42 p m) (core_arithmetic_eq_lem_15176 : ∀ j ∈ v.support, j < d) : π v = v := by
    conv_rhs => rw [← v.sum_single]
    exact Finsupp.sum_congr fun j hj => by simp [f, (core_arithmetic_eq_lem_15176 j hj).not_ge]
  have cases (k : ℕ) (c : d ≤ k ∧ k - d < 𝔴.length) : f k = (𝔴[k - d]'c.2).1.erase 0 :=
    dite_eq_left c
  have idem (k : ℕ) : π (π (convexMeasureDef_40 k)) = π (convexMeasureDef_40 k) := by
    rw [h_step_hyp_18916]
    by_cases c : d ≤ k ∧ k - d < 𝔴.length
    · rw [cases k c]
      refine fix _ fun j hj => lt _ (List.getElem_mem c.2) j ?_
      rw [Finsupp.support_erase] at hj
      exact Finset.mem_of_mem_erase hj
    · rw [show f k = convexMeasureDef_40 k from dite_eq_right c, h_step_hyp_18916, show f k = convexMeasureDef_40 k from dite_eq_right c]
  have coord (k : ℕ) : π (convexMeasureDef_40 k) 0 = convexMeasureDef_40 k 0 := by
    rw [h_step_hyp_18916]
    by_cases c : d ≤ k ∧ k - d < 𝔴.length
    · rw [cases k c, Finsupp.erase_same, Finsupp.single_eq_of_ne (by omega)]
    · rw [show f k = convexMeasureDef_40 k from dite_eq_right c]
  have convex_measure_eq_lem_4422 : π ∘ₗ π = π := Finsupp.lhom_ext' fun k => LinearMap.ext_ring (idem k)
  have coord' : Finsupp.lapply 0 ∘ₗ π = Finsupp.lapply 0 :=
    Finsupp.lhom_ext' fun k => LinearMap.ext_ring (coord k)
  refine ⟨π, ⟨LinearMap.congr_fun convex_measure_eq_lem_4422,
    eventually_atTop.2 ⟨d + 𝔴.length, fun l hl => (h_step_hyp_18916 l).trans (dite_eq_right (by omega))⟩,
    (h_step_hyp_18916 0).trans (dite_eq_right (by omega)), LinearMap.congr_fun coord'⟩,
    𝔴.zipIdx d, List.zipIdx_map_fst .., ?_, fun q hq => ?_⟩
  · rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  · obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx hq
    exact ⟨by omega, (h_step_hyp_18916 _).trans ((cases _ ⟨h1, by omega⟩).trans (by rw [h3]))⟩

theorem matrix_linear_exists_lem_992 {α β : Type*} (f : α → β) {l l' : List β} (h : l.Perm l') :
    ∀ z : List α, z.map f = l → ∃ z', z.Perm z' ∧ z'.map f = l' := by
  rintro z rfl
  obtain ⟨z', e, hz⟩ := (congrFun₂ (List.eq_map_comp_perm f) l' z).mpr h.symm
  exact ⟨z', hz.symm, e.symm⟩

namespace ConvexMeasureCellNs8
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {n : ConvexMeasureCellNs8 M} {u u₀ v v₀ : (TensorLiouvilleTellNs M)ˣ}
def MatrixLinearNs2028 (n : ConvexMeasureCellNs8 M) (u u₀ : (TensorLiouvilleTellNs M)ˣ) : Prop := n.ConvexMeasureNs76 u.1 u₀.1 ∧ n.ConvexMeasureNs76 u⁻¹.1 u₀⁻¹.1
theorem MatrixLinearNs2028.mvpoly_poly_eq_lem : n.MatrixLinearNs2028 1 1 := ⟨.mvpoly_poly_eq_lem, .mvpoly_poly_eq_lem⟩
theorem MatrixLinearNs2028.core_arithmetic_eq_lem_90 (h : n.MatrixLinearNs2028 u u₀) : n.MatrixLinearNs2028 u⁻¹ u₀⁻¹ := ⟨h.2, by simpa only [inv_inv] using h.1⟩
theorem MatrixLinearNs2028.mul (h : n.MatrixLinearNs2028 u u₀) (h' : n.MatrixLinearNs2028 v v₀) : n.MatrixLinearNs2028 (u * v) (u₀ * v₀) :=
  ⟨h.1.mul h'.1, h'.2.mul h.2⟩
end ConvexMeasureCellNs8

namespace MatrixLinearNs850
variable [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ)

theorem matrix_linear_eq_lem_14046 (v : IsSubmoduleIffPred42 p m) : X.coreArithmeticDef_2050 (convexMeasureDef_476 0 v) (X.matrixLinearDef_216 0) = X.convex_measure_le_lem_54 v := by
  rw [← matrix_linear_eq_lem_8248, X.matrix_linear_eq_lem_6670 (witt_subspace_lt_lem_26 0 v) (matrix_linear_eq_zero_lem_1020 0 v), Finsupp.erase_zero, map_zero,
    add_zero]

theorem submodule_eq_lem_426 (v : IsSubmoduleIffPred42 p m) : X.a (convexMeasureDef_476 0 v) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) = (X.convex_measure_le_lem_54 v).up := by
  rw [X.matrix_linear_eq_lem_3236 _ (.inl (Submodule.fg_span_singleton _)), submodule_eq_lem_302, matrix_linear_eq_zero_lem_1020]
  rfl

theorem zmod_eq_lem_182 (D : ℕ) (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    X.tensorPower D (𝔴.map fun l => (l.1.erase 0, l.2)) = X.tensorPower D 𝔴 := by
  simp [tensorPower, convexMeasureDef_860, artinGaloisDef_1432, zmod_eq_lem_1186, Function.comp_def]

variable {π : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m} (h : MatrixLinearNs1538 π)
def matrixLinearDef_1102 : ConvexMeasureCellNs8 Ω := X.prod_mem_of_submodule_lem_12 h.matrix_linear_eq_lem_84 h.matrix_linear_eq_lem_8738 h.convex_measure_prop_lem_14

theorem matrix_linear_eq_lem_12526 (v : IsSubmoduleIffPred42 p m) : (X.matrixLinearDef_1102 h).ConvexMeasureNs1876 (X.convex_measure_le_lem_54 v).up (X.convex_measure_le_lem_54 (π v)).up := by
  have one (w : IsSubmoduleIffPred42 p m) : (convexMeasureDef_40 0 + w.erase 0 : IsSubmoduleIffPred42 p m) 0 = 1 := by simp
  have ad (w : IsSubmoduleIffPred42 p m) : MatrixLinearNs1468 (coreArithmeticDef_62 w) := .inl (Submodule.fg_span_singleton w)
  have e := h.matrix_linear_eq_lem_12962 v
  refine .convex_measure_eq_lem_4642 (X.matrix_linear_prop_lem_1602 _ _ _ (ad _) ?_)
    ((X.abs_eq_lem_1526 (one v)).trans (X.abs_eq_lem_1526 (one _)).symm) ?_
  · have hN : coreArithmeticDef_62 (convexMeasureDef_40 0 + (π v).erase 0) ≤ LinearMap.range π :=
      (Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, e⟩
    rw [inf_eq_left.2 hN, sup_eq_right.2 inf_le_left]
  · change X.ζ (coreArithmeticDef_62 _) ⊞₂ X.ζ (LinearMap.ker π) = X.ζ (coreArithmeticDef_62 _) ⊞₂ X.ζ (LinearMap.ker π)
    rw [← X.witt_subspace_eq_lem_1744 (ad _) (.inl h.matrix_linear_eq_lem_84) (h.submodule_disjoint_eq_lem (one v)),
      ← X.witt_subspace_eq_lem_1744 (ad _) (.inl h.matrix_linear_eq_lem_84) (h.submodule_disjoint_eq_lem (one _)), h.submodule_disjoint_lt_lem, e]

theorem matrix_linear_le_lem_2352 (v : IsSubmoduleIffPred42 p m) : (X.matrixLinearDef_1102 h).ConvexMeasureNs1876 (X.convex_measure_le_lem_54 v).deriv_norm_integral_le_lem_2 (X.convex_measure_le_lem_54 (π v)).deriv_norm_integral_le_lem_2 := by
  refine .convex_measure_le_lem_2492 (X.matrix_linear_prop_lem_1602 _ _ _ (.inr ((eventually_gt_atTop 0).mono fun _ hl =>
    zmod_iff_lem_72.2 (Finsupp.single_eq_of_ne (by omega)))) ?_)
  rw [inf_eq_right.2 h.matrix_linear_le_lem_402, inf_comm, ← sup_inf_assoc_of_le _ h.matrix_linear_le_lem_402,
    h.convex_measure_prop_lem_14.sup_eq_top, top_inf_eq]

theorem matrix_linear_eq_lem_470 (v : IsSubmoduleIffPred42 p m) (f : ℝ → AlgClosureLoc6 p) : (X.matrixLinearDef_1102 h).ConvexMeasureNs76 ((X.convex_measure_le_lem_54 v).polynomial_rings_eq_lem_74 f) ((X.convex_measure_le_lem_54 (π v)).polynomial_rings_eq_lem_74 f) :=
by
  have k : (X.convex_measure_le_lem_54 v).WittSubspacePointsNs4 (X.matrixLinearDef_1102 h).up := X.submodule_eq_lem_84 v (.inl h.matrix_linear_eq_lem_84) h.matrix_linear_le_lem_402
  exact ConvexMeasureCellNs8.ConvexMeasureNs76.polynomial_rings_eq_lem_74 k (X.matrix_linear_eq_lem_12526 h v) (X.matrix_linear_le_lem_2352 h v) f

theorem matrix_linear_prop_lem_1230 (v : IsSubmoduleIffPred42 p m) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) :
    (X.matrixLinearDef_1102 h).MatrixLinearNs2028 ((X.convex_measure_le_lem_54 v).tor p D t) ((X.convex_measure_le_lem_54 (π v)).tor p D t) := by
  rw [ConvexMeasureCellNs8.MatrixLinearNs2028, ← map_inv, ← map_inv, ConvexMeasureCellNs8.convex_measure_eq_lem_6262, ConvexMeasureCellNs8.convex_measure_eq_lem_6262, ConvexMeasureCellNs8.convex_measure_eq_lem_6262, ConvexMeasureCellNs8.convex_measure_eq_lem_6262]
  exact ⟨X.matrix_linear_eq_lem_470 h v _, X.matrix_linear_eq_lem_470 h v _⟩
end MatrixLinearNs850

end PlacedTensorLiouville.MatrixLinearNs1650
