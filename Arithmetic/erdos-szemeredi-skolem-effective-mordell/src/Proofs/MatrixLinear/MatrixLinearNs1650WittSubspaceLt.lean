module

public import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasure860
public import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasure636
import Proofs.MatrixLinear.MatrixLinearNs1650Low

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ}

theorem witt_subspace_lt_lem_26 [Fact p.Prime] (a : ℕ) (u : IsSubmoduleIffPred42 p m) : matrix_linear_eq_lem_120 (convexMeasureDef_476 a u) (hyp 1 a) = hyp 1 a := by
  have fix : ∀ v ∈ hyp (1 : MatrixLinearNs806 p m) a, (convexMeasureDef_476 a u).1 v = v := fun v core_arithmetic_eq_lem_15176 => by
    rw [matrix_linear_eq_lem_12624, zmod_iff_lem_72.1 core_arithmetic_eq_lem_15176, zero_smul, add_zero]
  refine le_antisymm ?_ fun v core_arithmetic_eq_lem_15176 => ⟨v, core_arithmetic_eq_lem_15176, fix v core_arithmetic_eq_lem_15176⟩
  rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
  exact (fix v core_arithmetic_eq_lem_15176).symm ▸ core_arithmetic_eq_lem_15176

theorem matrix_linear_eq_lem_10502 (a : ℕ) (u : IsSubmoduleIffPred42 p m) : (convexMeasureDef_476 a u).1 (convexMeasureDef_40 a) = convexMeasureDef_40 a + u.erase a := by
  rw [matrix_linear_eq_lem_12624, Finsupp.single_eq_same, one_smul]

theorem zmod_eq_lem_1186 (a : ℕ) (u : IsSubmoduleIffPred42 p m) : convexMeasureDef_476 a (u.erase a) = convexMeasureDef_476 a u := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [matrix_linear_eq_lem_12624, matrix_linear_eq_lem_12624, Finsupp.erase_idem]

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

theorem convex_measure_prop_lem_14 : IsCompl (LinearMap.ker π) (LinearMap.range π) := by
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rintro _ core_arithmetic_eq_lem_15176 ⟨w, rfl⟩
    rw [← h.idem w]; exact core_arithmetic_eq_lem_15176
  · exact Submodule.mem_sup.2 ⟨_, h.matrix_linear_mem_lem_10 v, _, ⟨v, rfl⟩, sub_add_cancel _ _⟩

theorem matrix_linear_eq_lem_8738 : MatrixLinearNs1254 (LinearMap.range π) := h.log_eventually_lem_8.mono fun _ hl => ⟨_, hl⟩

theorem matrix_linear_eq_lem_84 : (LinearMap.ker π).FG := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 h.log_eventually_lem_8
  refine Submodule.fg_def.2 ⟨(fun l => convexMeasureDef_40 l - π (convexMeasureDef_40 l)) '' Set.Iio d, (Set.finite_Iio d).image _, ?_⟩
  refine le_antisymm (Submodule.span_le.2 ?_) fun v core_arithmetic_eq_lem_15176 => ?_
  · rintro _ ⟨l, -, rfl⟩
    exact h.matrix_linear_mem_lem_10 _
  have key : ∀ v, v - π v ∈ Submodule.span (ZMod (p ^ (m + 1))) ((fun l => convexMeasureDef_40 l - π (convexMeasureDef_40 l)) '' Set.Iio d) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w core_arithmetic_eq_lem_15176 hw => rw [map_add, add_sub_add_comm]; exact add_mem core_arithmetic_eq_lem_15176 hw
    | single l c =>
      rw [← Finsupp.smul_single_one, π.map_smul, ← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      rcases lt_or_ge l d with hl | hl
      · exact Submodule.subset_span ⟨l, hl, rfl⟩
      · rw [hd l hl, sub_self]; exact zero_mem _
  simpa [LinearMap.mem_ker.1 core_arithmetic_eq_lem_15176] using key v

theorem matrix_linear_eq_zero_lem_1326 {v : IsSubmoduleIffPred42 p m} (core_arithmetic_eq_lem_15176 : v ∈ LinearMap.ker π) : v 0 = 0 := by
  rw [← h.coord v, LinearMap.mem_ker.1 core_arithmetic_eq_lem_15176, Finsupp.zero_apply]

theorem matrix_linear_eq_lem_12962 (v : IsSubmoduleIffPred42 p m) : π (convexMeasureDef_40 0 + v.erase 0) = convexMeasureDef_40 0 + (π v).erase 0 := by
  have e : ∀ w : IsSubmoduleIffPred42 p m, w.erase 0 = w - w 0 • convexMeasureDef_40 0 := fun w => by
    rw [Finsupp.smul_single_one, eq_sub_iff_add_eq, Finsupp.erase_add_single]
  rw [e, e, map_add, map_sub, π.map_smul, h.centre, h.coord]

theorem submodule_disjoint_lt_lem (x : IsSubmoduleIffPred42 p m) : coreArithmeticDef_62 x ⊔ LinearMap.ker π = coreArithmeticDef_62 (π x) ⊔ LinearMap.ker π := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rw [Submodule.span_singleton_le_iff_mem]
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, h.matrix_linear_mem_lem_10 x, add_sub_cancel _ _⟩
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, neg_mem (h.matrix_linear_mem_lem_10 x), by abel⟩

theorem submodule_disjoint_eq_lem {x : IsSubmoduleIffPred42 p m} (hx : x 0 = 1) : Disjoint (coreArithmeticDef_62 x) (LinearMap.ker π) := by
  refine Submodule.disjoint_def.2 fun v core_arithmetic_eq_lem_15176 hv' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 core_arithmetic_eq_lem_15176
  have hc : c = 0 := by simpa [hx] using h.matrix_linear_eq_zero_lem_1326 hv'
  rw [hc, zero_smul]
end MatrixLinearNs1538

theorem matrix_linear_ne_zero_of_zmod_lem_14 {β : Type} (𝔴 : List (IsSubmoduleIffPred42 p m × β)) :
    ∃ π : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m, MatrixLinearNs1538 π ∧ ∃ z : List ((IsSubmoduleIffPred42 p m × β) × ℕ),
      z.map Prod.fst = 𝔴 ∧ (z.map Prod.snd).Nodup ∧ ∀ q ∈ z, q.2 ≠ 0 ∧ π (convexMeasureDef_40 q.2) = q.1.1.erase 0 := by
  classical
  obtain ⟨d, d0, hd⟩ : ∃ d, 0 < d ∧ ∀ l ∈ 𝔴, ∀ n, d ≤ n → l.1 n = 0 := by
    refine ⟨((𝔴.map Prod.fst).toFinset.biUnion Finsupp.support).sup id + 1, Nat.succ_pos _, fun l hl n hn => ?_⟩
    by_contra coeff_ne_zero_of_val_lem
    have : n ∈ (𝔴.map Prod.fst).toFinset.biUnion Finsupp.support :=
      Finset.mem_biUnion.2 ⟨l.1, List.mem_toFinset.2 (List.mem_map_of_mem hl), Finsupp.mem_support_iff.2 coeff_ne_zero_of_val_lem⟩
    exact absurd (Finset.le_sup (f := id) this) (not_le.2 hn)
  let f : ℕ → IsSubmoduleIffPred42 p m := fun n => if h : d ≤ n ∧ n - d < 𝔴.length then (𝔴[n - d]'h.2).1.erase 0 else convexMeasureDef_40 n
  let π : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m := Finsupp.linearCombination _ f
  have h_step_hyp_18916 : ∀ n, π (convexMeasureDef_40 n) = f n := fun n => by simp [π]
  have low : ∀ v : IsSubmoduleIffPred42 p m, (∀ n, d ≤ n → v n = 0) → π v = v := fun v core_arithmetic_eq_lem_15176 => by
    conv_rhs => rw [← v.sum_single]
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun n hn => ?_
    have : ¬ d ≤ n := fun e => Finsupp.mem_support_iff.1 hn (core_arithmetic_eq_lem_15176 n e)
    simp [f, this]
  refine ⟨π, ⟨fun v => ?_, ?_, ?_, fun v => ?_⟩, 𝔴.zipIdx d, List.zipIdx_map_fst _ _, ?_, fun q hq => ?_⟩
  · refine LinearMap.congr_fun (f := π ∘ₗ π) (g := π) (Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_) v
    change π (π (convexMeasureDef_40 n)) = π (convexMeasureDef_40 n)
    by_cases hn : d ≤ n ∧ n - d < 𝔴.length
    · refine low _ fun k hk => ?_
      rw [h_step_hyp_18916]
      simp only [f, dite_eq_left hn]
      rw [Finsupp.erase_ne (d0.trans_le hk).ne']
      exact hd _ (List.getElem_mem _) k hk
    · have : π (convexMeasureDef_40 n) = convexMeasureDef_40 n := by rw [h_step_hyp_18916]; exact dite_eq_right hn
      rw [this, this]
  · refine (eventually_ge_atTop (d + 𝔴.length)).mono fun n hn => ?_
    rw [h_step_hyp_18916]; exact dite_eq_right (by omega)
  · rw [h_step_hyp_18916]; exact dite_eq_right (by omega)
  · refine LinearMap.congr_fun (f := Finsupp.lapply 0 ∘ₗ π) (g := Finsupp.lapply 0)
      (Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_) v
    change π (convexMeasureDef_40 n) 0 = convexMeasureDef_40 n 0
    rw [h_step_hyp_18916]
    by_cases hn : d ≤ n ∧ n - d < 𝔴.length
    · simp only [f, dite_eq_left hn]
      rw [Finsupp.erase_same, Finsupp.single_eq_of_ne (by omega)]
    · simp only [f, dite_eq_right hn]
  · rw [List.zipIdx_map_snd]; exact List.nodup_range'
  · obtain ⟨h₁, h₂, h₃⟩ := List.mem_zipIdx (x := q.1) (i := q.2) hq
    refine ⟨by omega, ?_⟩
    rw [h_step_hyp_18916, h₃]; exact dite_eq_left ⟨h₁, by omega⟩

theorem matrix_linear_exists_lem_992 {α β : Type*} (f : α → β) {l l' : List β} (h : l.Perm l') :
    ∀ z : List α, z.map f = l → ∃ z', z.Perm z' ∧ z'.map f = l' := by
  induction h with
  | nil => exact fun z e => ⟨z, .refl _, e⟩
  | cons x _ ih =>
    intro z e
    obtain ⟨a, z, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨z', hz, rfl⟩ := ih z e₁
    exact ⟨a :: z', hz.cons a, rfl⟩
  | swap x y l =>
    intro z e
    obtain ⟨a, z, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨b, z, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e₁
    exact ⟨b :: a :: z, .swap _ _ _, rfl⟩
  | trans _ _ ih ih' =>
    intro z e
    obtain ⟨z', hz, e'⟩ := ih z e
    obtain ⟨h_step_hyp_54474, hz', e''⟩ := ih' z' e'
    exact ⟨h_step_hyp_54474, hz.trans hz', e''⟩

namespace ConvexMeasureCellNs8
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {n : ConvexMeasureCellNs8 M} {u u₀ v v₀ : (TensorLiouvilleTellNs M)ˣ}
def MatrixLinearNs2028 (n : ConvexMeasureCellNs8 M) (u u₀ : (TensorLiouvilleTellNs M)ˣ) : Prop := n.ConvexMeasureNs76 u.1 u₀.1 ∧ n.ConvexMeasureNs76 u⁻¹.1 u₀⁻¹.1
theorem MatrixLinearNs2028.mvpoly_poly_eq_lem : n.MatrixLinearNs2028 1 1 := ⟨ConvexMeasureNs76.mvpoly_poly_eq_lem, ConvexMeasureNs76.mvpoly_poly_eq_lem⟩
theorem MatrixLinearNs2028.core_arithmetic_eq_lem_90 (h : n.MatrixLinearNs2028 u u₀) : n.MatrixLinearNs2028 u⁻¹ u₀⁻¹ := ⟨h.2, h.1⟩
theorem MatrixLinearNs2028.mul (h : n.MatrixLinearNs2028 u u₀) (h' : n.MatrixLinearNs2028 v v₀) : n.MatrixLinearNs2028 (u * v) (u₀ * v₀) :=
  ⟨h.1.mul h'.1, by rw [mul_inv_rev, mul_inv_rev]; exact h'.2.mul h.2⟩
end ConvexMeasureCellNs8

namespace MatrixLinearNs850
variable [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ)

theorem matrix_linear_eq_lem_14046 (v : IsSubmoduleIffPred42 p m) : X.coreArithmeticDef_2050 (convexMeasureDef_476 0 v) (X.matrixLinearDef_216 0) = X.convex_measure_le_lem_54 v := by
  rw [← X.matrix_linear_eq_lem_8248, X.matrix_linear_eq_lem_6670 (witt_subspace_lt_lem_26 0 v) (matrix_linear_eq_lem_10502 0 v), Finsupp.erase_zero, map_zero, add_zero]

theorem submodule_eq_lem_426 (v : IsSubmoduleIffPred42 p m) : X.a (convexMeasureDef_476 0 v) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) = (X.convex_measure_le_lem_54 v).up := by
  rw [X.matrix_linear_eq_lem_3236 _ (.inl (Submodule.fg_span_singleton _)), submodule_eq_lem_10, Set.image_singleton, matrix_linear_eq_lem_10502]; rfl

theorem matrix_linear_eq_lem_1880 (a : ℕ) (u : IsSubmoduleIffPred42 p m) (D : ℕ) (t : AlgClosureLoc6 p) : X.artinGaloisDef_1432 a (u.erase a) D t = X.artinGaloisDef_1432 a u D t := by
  rw [artinGaloisDef_1432, artinGaloisDef_1432, zmod_eq_lem_1186]

theorem zmod_eq_lem_182 (D : ℕ) (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) : X.tensorPower D (𝔴.map fun l => (l.1.erase 0, l.2)) = X.tensorPower D 𝔴 := by
  simp only [tensorPower, convexMeasureDef_860, List.map_map, Function.comp_def, matrix_linear_eq_lem_1880]

variable {π : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m} (h : MatrixLinearNs1538 π)
def matrixLinearDef_1102 : ConvexMeasureCellNs8 Ω := X.prod_mem_of_submodule_lem_12 h.matrix_linear_eq_lem_84 h.matrix_linear_eq_lem_8738 h.convex_measure_prop_lem_14

theorem matrix_linear_eq_lem_12526 (v : IsSubmoduleIffPred42 p m) : (X.matrixLinearDef_1102 h).ConvexMeasureNs1876 (X.convex_measure_le_lem_54 v).up (X.convex_measure_le_lem_54 (π v)).up := by
  have one : ∀ w : IsSubmoduleIffPred42 p m, (convexMeasureDef_40 0 + w.erase 0 : IsSubmoduleIffPred42 p m) 0 = 1 := fun w => by simp
  have fg : ∀ x : IsSubmoduleIffPred42 p m, MatrixLinearNs1468 (coreArithmeticDef_62 x) := fun x => .inl (Submodule.fg_span_singleton _)
  change (X.matrixLinearDef_1102 h).ConvexMeasureNs1876 (X.ζ (coreArithmeticDef_62 _)) (X.ζ (coreArithmeticDef_62 _))
  refine .convex_measure_eq_lem_4642 (X.matrix_linear_prop_lem_1602 _ _ _ (fg _) ?_) ((X.abs_eq_lem_1526 (one _)).trans (X.abs_eq_lem_1526 (one _)).symm) ?_
  · refine le_antisymm (le_sup_of_le_right (le_inf le_rfl ?_)) (sup_le inf_le_left inf_le_left)
    exact (Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, h.matrix_linear_eq_lem_12962 v⟩
  · change _ ⊞₂ X.ζ (LinearMap.ker π) = _ ⊞₂ X.ζ (LinearMap.ker π)
    rw [← X.witt_subspace_eq_lem_1744 (fg _) (.inl h.matrix_linear_eq_lem_84) (h.submodule_disjoint_eq_lem (one _)),
      ← X.witt_subspace_eq_lem_1744 (fg _) (.inl h.matrix_linear_eq_lem_84) (h.submodule_disjoint_eq_lem (one _)), h.submodule_disjoint_lt_lem, h.matrix_linear_eq_lem_12962]

theorem matrix_linear_le_lem_2352 (v : IsSubmoduleIffPred42 p m) : (X.matrixLinearDef_1102 h).ConvexMeasureNs1876 (X.convex_measure_le_lem_54 v).deriv_norm_integral_le_lem_2 (X.convex_measure_le_lem_54 (π v)).deriv_norm_integral_le_lem_2 := by
  have le : LinearMap.ker π ≤ hyp 1 0 := fun w hw => zmod_iff_lem_72.2 (h.matrix_linear_eq_zero_lem_1326 hw)
  refine .convex_measure_le_lem_2492 (x := X.ζ (hyp 1 0)) (X.matrix_linear_prop_lem_1602 _ _ _ (.inr (submodule_eq_lem_464 1 0)) ?_)
  rw [inf_eq_right.2 le, inf_comm, ← sup_inf_assoc_of_le _ le, h.convex_measure_prop_lem_14.sup_eq_top, top_inf_eq]

theorem matrix_linear_eq_lem_470 (v : IsSubmoduleIffPred42 p m) (f : ℝ → AlgClosureLoc6 p) : (X.matrixLinearDef_1102 h).ConvexMeasureNs76 ((X.convex_measure_le_lem_54 v).polynomial_rings_eq_lem_74 f) ((X.convex_measure_le_lem_54 (π v)).polynomial_rings_eq_lem_74 f) := by
  have polynomial_rings_prop_lem_2038 : (X.convex_measure_le_lem_54 v).WittSubspacePointsNs4 (X.ζ (LinearMap.ker π)) :=
    X.submodule_eq_lem_84 v (.inl h.matrix_linear_eq_lem_84) fun _ hw => zmod_iff_lem_72.2 (h.matrix_linear_eq_zero_lem_1326 hw)
  exact ConvexMeasureCellNs8.ConvexMeasureNs76.polynomial_rings_eq_lem_74 (m := X.matrixLinearDef_1102 h) polynomial_rings_prop_lem_2038 (X.matrix_linear_eq_lem_12526 h v) (X.matrix_linear_le_lem_2352 h v) f

theorem matrix_linear_prop_lem_1230 (v : IsSubmoduleIffPred42 p m) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) :
    (X.matrixLinearDef_1102 h).MatrixLinearNs2028 ((X.convex_measure_le_lem_54 v).tor p D t) ((X.convex_measure_le_lem_54 (π v)).tor p D t) :=
  ⟨X.matrix_linear_eq_lem_470 h v _, by rw [← map_inv, ← map_inv]; exact X.matrix_linear_eq_lem_470 h v _⟩
end MatrixLinearNs850

end PlacedTensorLiouville.MatrixLinearNs1650
