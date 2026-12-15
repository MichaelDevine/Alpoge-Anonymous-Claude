import Proofs.WittSubspace.AllDegreesFormAbstractWittSubspace1002Part2

open Filter
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

namespace WittSubspaceActionNs
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem witt_subspace_dvd_of_zmod_lem {N : ℕ} {x : ZMod (p ^ (m + 1))} (h : (N : ZMod (p ^ (m + 1))) = x) :
    (p : WittSubspaceNs46 p) ^ (m + 1) ∣ (x.val : WittSubspaceNs46 p) - N := by
  have e : x.val ≡ N [MOD p ^ (m + 1)] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, h]
  have d := map_dvd (Int.castRingHom (WittSubspaceNs46 p)) e.symm.dvd
  simpa using d

theorem witt_subspace_eq_zero_of_coeff_lem_4 (z : WittSubspaceNs46 p) (h : z.coeff 0 = 0) : (p : WittSubspaceNs46 p) ∣ z := by
  by_cases hz : z = 0
  · exact hz ▸ dvd_zero _
  obtain ⟨n, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
  cases n with
  | zero => exact absurd (by simpa using h) hb
  | succ n => exact ⟨(p : WittSubspaceNs46 p) ^ n * b, by ring⟩

theorem convex_measure_eq_lem_3700 (x : WittSubspaceNs46 p) (n : ℕ) : ∃ L : List (ℕ × AlgClosureLoc6 p),
    (p : WittSubspaceNs46 p) ^ n ∣ x - (L.map fun d =>
        (p : WittSubspaceNs46 p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨L, z, hz⟩ := ih
    obtain ⟨y, hy⟩ := witt_subspace_eq_zero_of_coeff_lem_4 (z - WittVector.teichmuller p (z.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
          WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self])
    refine ⟨L ++ [(n, z.coeff 0)], y, ?_⟩
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    linear_combination hz + (p : WittSubspaceNs46 p) ^ n * hy

theorem witt_subspace_eq_lem_3302 (v : WittSubspaceAbstractNs p) : v.IsAbsEqPred2 (m + 1) v := fun l => by simp

theorem witt_subspace_eq_lem_34 {v v' : WittSubspaceAbstractNs p} (h : v.IsAbsEqPred2 (m + 1) v') : v'.IsAbsEqPred2 (m + 1) v := fun l => by
  rw [← neg_sub]
  exact dvd_neg.2 (h l)

theorem core_arithmetic_prop_of_prime_lem_2 {v v' v'' : WittSubspaceAbstractNs p} (h : v.IsAbsEqPred2 (m + 1) v') (h' : v'.IsAbsEqPred2 (m + 1) v'') :
    v.IsAbsEqPred2 (m + 1) v'' := fun l => by
  rw [← sub_add_sub_cancel _ (v' l)]
  exact dvd_add (h l) (h' l)

theorem witt_subspace_prop_lem_96 {v v' w w' : WittSubspaceAbstractNs p} (h : v.IsAbsEqPred2 (m + 1) v') (h' : w.IsAbsEqPred2 (m + 1) w') :
    (v + w).IsAbsEqPred2 (m + 1) (v' + w') := fun l => by
  rw [Finsupp.add_apply, Finsupp.add_apply, add_sub_add_comm]
  exact dvd_add (h l) (h' l)

theorem witt_subspace_eq_lem_1050 (c : WittSubspaceNs46 p) {v v' : WittSubspaceAbstractNs p} (h : v.IsAbsEqPred2 (m + 1) v') :
    (c • v).IsAbsEqPred2 (m + 1) (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right (h l) c

theorem zmod_eq_lem_1102 (a : IsSubmoduleIffPred42 p m) (l : ℕ) : mvpolyPolyMvpolyDef_18 a l = ((a l).val : WittSubspaceNs46 p) := rfl

theorem witt_teichmuller_eq_zero_lem : wittTeichmullerDef_2 ([] : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) = 0 := rfl

theorem witt_teichmuller_eq_lem_50 (x : IsSubmoduleIffPred42 p m × AlgClosureLoc6 p) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    wittTeichmullerDef_2 (x :: u) = WittVector.teichmuller p x.2 • mvpolyPolyMvpolyDef_18 x.1 + wittTeichmullerDef_2 u := by
  simp [wittTeichmullerDef_2]

theorem witt_subspace_eq_lem_3328 (u u' : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) : wittTeichmullerDef_2 (u ++ u') =
    wittTeichmullerDef_2 u + wittTeichmullerDef_2 u' := by
  simp [wittTeichmullerDef_2]

def IsZmodLePred4 (l : ℕ) (L : List (ℕ × AlgClosureLoc6 p)) : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p) :=
  L.map fun d => ((p : ZMod (p ^ (m + 1))) ^ d.1 • convexMeasureDef_40 l, d.2)

theorem witt_subspace_prop_lem_716 (l : ℕ) (L : List (ℕ × AlgClosureLoc6 p)) : wittTeichmullerDef_2 (IsZmodLePred4 (m := m) l L) =
    Finsupp.single l (L.map fun d =>
      WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittSubspaceNs46 p)).sum := by
  induction L with
  | nil => simp [IsZmodLePred4, witt_teichmuller_eq_zero_lem]
  | cons d L ih =>
    rw [IsZmodLePred4, List.map_cons, witt_teichmuller_eq_lem_50, ← IsZmodLePred4, ih, List.map_cons, List.sum_cons,
        Finsupp.single_add]
    congr 1
    simp only [mvpolyPolyMvpolyDef_18, Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem witt_subspace_eq_zero_lem_232 {l : ℕ} (hl : l ≠ 0) (L : List (ℕ × AlgClosureLoc6 p)) : ∀ y ∈ IsZmodLePred4 (m := m) l L,
    y.1 0 = 0 := by
  intro y hy
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
  simp [hl]

theorem witt_teichmuller_zmod_dvd_lem (L : List (ℕ × AlgClosureLoc6 p)) : (p : WittSubspaceNs46 p) ^ (m + 1) ∣
    (L.map fun d => WittVector.teichmuller p d.2 *
        (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittSubspaceNs46 p)).sum -
      (L.map fun d => (p : WittSubspaceNs46 p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := witt_subspace_dvd_of_zmod_lem (m := m) (N := p ^ d.1) (x := (p : ZMod (p ^ (m + 1))) ^ d.1)
        (by push_cast; rfl)
    push_cast at h
    have e : ∀ a b c e : WittSubspaceNs46 p, a + b - (c + e) = (a - c) + (b - e) := fun _ _ _ _ => by ring
    rw [e]
    refine dvd_add ?_ ih
    have e' : WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittSubspaceNs46 p) -
        (p : WittSubspaceNs46 p) ^ d.1 * WittVector.teichmuller p d.2 =
        WittVector.teichmuller p d.2 * ((((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittSubspaceNs46 p) - (p :
            WittSubspaceNs46 p) ^ d.1) := by
      ring
    rw [e']
    exact dvd_mul_of_dvd_right h _

theorem witt_subspace_prop_lem_830 (l : ℕ) (x : WittSubspaceNs46 p) : ∃ L : List (ℕ × AlgClosureLoc6 p),
    (wittTeichmullerDef_2 (IsZmodLePred4 (m := m) l L)).IsAbsEqPred2 (m + 1) (Finsupp.single l x) := by
  obtain ⟨L, hL⟩ := convex_measure_eq_lem_3700 x (m + 1)
  refine ⟨L, fun l' => ?_⟩
  rw [witt_subspace_prop_lem_716]
  by_cases e : l' = l
  · subst e
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    have h := dvd_sub (witt_teichmuller_zmod_dvd_lem (m := m) L) hL
    rwa [sub_sub_sub_cancel_right] at h
  · simp [Ne.symm e]

theorem core_arithmetic_le_of_prime_lem_10 (w : WittSubspaceAbstractNs p) (hw : w 0 = 0) : ∃ u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p),
    (∀ y ∈ u, y.1 0 = 0) ∧
    (wittTeichmullerDef_2 u).IsAbsEqPred2 (m + 1) w := by
  revert hw
  refine Finsupp.induction w (fun _ => ⟨[], by simp, by rw [witt_teichmuller_eq_zero_lem]; exact witt_subspace_eq_lem_3302 _⟩) ?_
  intro l x f hl hx ih hw
  have core_arithmetic_eq_zero_lem_46 : f 0 = 0 ∨ l = 0 := by
    by_cases h : l = 0
    · exact .inr h
    · left
      simpa [Finsupp.single_apply, Ne.symm h] using hw
  have h_ne_zero_hyp_608 : l ≠ 0 := by
    rintro rfl
    apply hx
    simpa [Finsupp.notMem_support_iff.1 hl] using hw
  obtain ⟨u, hu, hc⟩ := ih (core_arithmetic_eq_zero_lem_46.resolve_right h_ne_zero_hyp_608)
  obtain ⟨L, hL⟩ := witt_subspace_prop_lem_830 (m := m) l x
  refine ⟨IsZmodLePred4 l L ++ u, fun y hy => ?_, ?_⟩
  · rcases List.mem_append.1 hy with h | h
    · exact witt_subspace_eq_zero_lem_232 h_ne_zero_hyp_608 L y h
    · exact hu y h
  · rw [witt_subspace_eq_lem_3328]
    exact witt_subspace_prop_lem_96 hL hc

theorem witt_subspace_eq_lem_1688 (g : MatrixLinearNs806 p m) (v v' : WittSubspaceAbstractNs p) : wittSubspaceDef_1040 g (v + v') =
    wittSubspaceDef_1040 g v + wittSubspaceDef_1040 g v' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem witt_subspace_eq_lem_3354 (g : MatrixLinearNs806 p m) (c : WittSubspaceNs46 p) (v : WittSubspaceAbstractNs p) : wittSubspaceDef_1040 g (c • v) =
    c • wittSubspaceDef_1040 g v := by
  rw [wittSubspaceDef_1040, Finsupp.sum_smul_index' fun k => zero_smul (WittSubspaceNs46 p) (mvpolyPolyMvpolyDef_18 (g.1 (convexMeasureDef_40 k))), wittSubspaceDef_1040,
      Finsupp.smul_sum]
  simp only [smul_eq_mul, mul_smul]

theorem witt_subspace_eq_lem_3550 (g : MatrixLinearNs806 p m) (v v' : WittSubspaceAbstractNs p) : wittSubspaceDef_1040 g (v - v') =
    wittSubspaceDef_1040 g v - wittSubspaceDef_1040 g v' :=
  Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _

theorem witt_subspace_eq_lem_2112 (g : MatrixLinearNs806 p m) (v : WittSubspaceAbstractNs p) (l : ℕ) :
    wittSubspaceDef_1040 g v l = v.sum fun k x => x * mvpolyPolyMvpolyDef_18 (g.1 (convexMeasureDef_40 k)) l := by
  rw [wittSubspaceDef_1040, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]

theorem witt_subspace_prop_lem_582 (g : MatrixLinearNs806 p m) {v v' : WittSubspaceAbstractNs p} (h : v.IsAbsEqPred2 (m + 1) v') :
    (wittSubspaceDef_1040 g v).IsAbsEqPred2 (m + 1) (wittSubspaceDef_1040 g v') := fun l => by
  rw [← Finsupp.sub_apply, ← witt_subspace_eq_lem_3550, witt_subspace_eq_lem_2112, Finsupp.sum]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (by rw [Finsupp.sub_apply]; exact h k) _

theorem supp_subset_lem_80 (g : MatrixLinearNs806 p m) (a : IsSubmoduleIffPred42 p m) :
    (wittSubspaceDef_1040 g (mvpolyPolyMvpolyDef_18 a)).IsAbsEqPred2 (m + 1) (mvpolyPolyMvpolyDef_18 (g.1 a)) :=
  fun l => by
    have hs : (mvpolyPolyMvpolyDef_18 a).support ⊆ a.support := Finsupp.support_mapRange
    rw [witt_subspace_eq_lem_2112, Finsupp.sum_of_support_subset _ hs _ fun k _ =>
        zero_mul (mvpolyPolyMvpolyDef_18 (g.1 (convexMeasureDef_40 k)) l), zmod_eq_lem_1102]
    simp only [zmod_eq_lem_1102]
    have key : ((∑ k ∈ a.support, (a k).val * (g.1 (convexMeasureDef_40 k) l).val : ℕ) : ZMod (p ^ (m + 1))) =
        g.1 a l := by
      conv_rhs => rw [← Finsupp.sum_single a]
      rw [map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
      push_cast [ZMod.natCast_zmod_val]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have h := witt_subspace_dvd_of_zmod_lem key
    push_cast at h
    rw [← dvd_neg, neg_sub]
    exact h

theorem witt_subspace_eq_lem_416 (g : MatrixLinearNs806 p m) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    (wittSubspaceDef_1040 g (wittTeichmullerDef_2 u)).IsAbsEqPred2 (m + 1) (wittTeichmullerDef_2 (u.map fun x => (g.1 x.1, x.2))) := by
  induction u with
  | nil =>
    rw [witt_teichmuller_eq_zero_lem, List.map_nil, witt_teichmuller_eq_zero_lem, wittSubspaceDef_1040, Finsupp.sum_zero_index]
    exact witt_subspace_eq_lem_3302 _
  | cons x u ih =>
    rw [witt_teichmuller_eq_lem_50, witt_subspace_eq_lem_1688, witt_subspace_eq_lem_3354, List.map_cons, witt_teichmuller_eq_lem_50]
    exact witt_subspace_prop_lem_96 (witt_subspace_eq_lem_1050 _ (supp_subset_lem_80 g x.1)) ih

omit [Fact p.Prime] in
theorem submodule_prime_eq_zero_lem {g : MatrixLinearNs806 p m} (hH : matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0) {v : IsSubmoduleIffPred42 p m}
    (core_arithmetic_eq_lem_15176 : v 0 = 0) : g.1 v 0 = 0 :=
  zmod_iff_lem_72.1 (hH.le (Submodule.mem_map_of_mem (zmod_iff_lem_72.2 core_arithmetic_eq_lem_15176)))

omit [Fact p.Prime] in
theorem prime_eq_lem_4 {g : MatrixLinearNs806 p m} (hg : g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0) (v : IsSubmoduleIffPred42 p m) : g.1 v =
    v 0 • convexMeasureDef_40 0 + g.1 (v.erase 0) := by
  conv_lhs => rw [← Finsupp.single_add_erase 0 v]
  rw [map_add, ← Finsupp.smul_single_one, map_smul, hg]

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_2696 {g : MatrixLinearNs806 p m} (hg : g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0) (hH : matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0) (u : IsSubmoduleIffPred42 p m) :
    g * convexMeasureDef_476 0 u = convexMeasureDef_476 0 (g.1 u) * g := by
  have off : ∀ v : IsSubmoduleIffPred42 p m, g.1 (v.erase 0) 0 = 0 :=
      fun v => submodule_prime_eq_zero_lem hH Finsupp.erase_same
  have zero : ∀ v : IsSubmoduleIffPred42 p m, g.1 v 0 = v 0 := fun v => by
    rw [prime_eq_lem_4 hg v, Finsupp.add_apply, off, add_zero, Finsupp.smul_apply, smul_eq_mul]
    simp
  have erase : (g.1 u).erase 0 = g.1 (u.erase 0) := by
    rw [prime_eq_lem_4 hg u, Finsupp.erase_add,
        Finsupp.erase_of_notMem_support (f := g.1 (u.erase 0)) (by simpa using off u)]
    simp
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change g.1 ((convexMeasureDef_476 0 u).1 v) = (convexMeasureDef_476 0 (g.1 u)).1 (g.1 v)
  rw [matrix_linear_eq_lem_12624, matrix_linear_eq_lem_12624, map_add, map_smul, zero, erase]

section Action
variable {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ) {g : MatrixLinearNs806 p m}

theorem witt_subspace_eq_lem_988 (hg : g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0) (hH : matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0) (u : IsSubmoduleIffPred42 p m) (D : ℕ)
    (t : AlgClosureLoc6 p) :
    X.a g * X.artinGaloisDef_1432 0 u D t = X.artinGaloisDef_1432 0 (g.1 u) D t * X.a g := by
  have fix : X.coreArithmeticDef_2050 g (X.matrixLinearDef_216 0) = X.matrixLinearDef_216 0 := by
    rw [← X.matrix_linear_eq_lem_8248, X.matrix_linear_eq_lem_6670 hH (u := 0) (by simpa using hg) 0]
    simp
  have comm : ∀ s : (AlgClosureLoc6 p)ˣ, X.a g * convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D s) =
      convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D s) * X.a g :=
    fun s => by rw [X.matrix_linear_eq_lem_6324, fix]
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨s, rfl⟩
  · rw [X.convex_measure_eq_lem_7370, X.convex_measure_eq_lem_7370, mul_one, one_mul]
  · simp only [MatrixLinearNs850.artinGaloisDef_1432, s.ne_zero, dite_false, Units.mk0_val]
    rw [← map_inv]
    simp only [mul_assoc]
    rw [← mul_assoc (X.a g), comm, mul_assoc, ← mul_assoc (X.a g) (X.a (convexMeasureDef_476 0 u)), ← map_mul,
        witt_subspace_eq_lem_2696 hg hH,
      map_mul, mul_assoc, comm]

theorem witt_subspace_eq_lem_136 (hg : g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0) (hH : matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p))
    (D : ℕ) :
    X.a g * X.convexMeasureDef_860 D u = X.convexMeasureDef_860 D (u.map fun x => (g.1 x.1, x.2)) * X.a g := by
  induction u with
  | nil => simp [MatrixLinearNs850.convexMeasureDef_860]
  | cons x u ih =>
    simp only [MatrixLinearNs850.convexMeasureDef_860, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, witt_subspace_eq_lem_988 X hg hH, mul_assoc, ih, mul_assoc]

theorem witt_subspace_eq_lem_2900 (hg : g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0) (hH : matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p))
    (D : ℕ) :
    X.a g • X.tensorPower D u = X.tensorPower D (u.map fun x => (g.1 x.1, x.2)) := by
  rw [MatrixLinearNs850.tensorPower, MatrixLinearNs850.tensorPower, ← mul_smul, witt_subspace_eq_lem_136 X hg hH, mul_smul,
      X.matrix_linear_eq_lem_3236 g (.inl (Submodule.fg_span_singleton _))]
  congr 2
  rw [matrix_linear_eq_lem_120, Submodule.map_span, Set.image_singleton]
  simp [hg]

end Action

def IsWittSubspaceNeZeroPred38 (a : ℕ) (t : AlgClosureLoc6 p) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p) :=
  u.flatMap fun x => [(x.1 - x.1 a • convexMeasureDef_40 a, x.2), (x.1 a • convexMeasureDef_40 a, t * x.2)]

theorem witt_subspace_eq_zero_lem_168 {a : ℕ} (ha : a ≠ 0) (t : AlgClosureLoc6 p) {u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)}
    (hu : ∀ x ∈ u, x.1 0 = 0) :
    ∀ x ∈ IsWittSubspaceNeZeroPred38 a t u, x.1 0 = 0 := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [hu y hy, Ne.symm ha]

theorem witt_teichmuller_eq_lem_28 (a : ℕ) (t : AlgClosureLoc6 p) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) (l : ℕ) :
    wittTeichmullerDef_2 (IsWittSubspaceNeZeroPred38 a t u) l = if l =
        a then WittVector.teichmuller p t * wittTeichmullerDef_2 u l else wittTeichmullerDef_2 u l := by
  induction u with
  | nil => simp [IsWittSubspaceNeZeroPred38, witt_teichmuller_eq_zero_lem]
  | cons x u ih =>
    rw [IsWittSubspaceNeZeroPred38, List.flatMap_cons, ← IsWittSubspaceNeZeroPred38, witt_subspace_eq_lem_3328, witt_teichmuller_eq_lem_50, witt_teichmuller_eq_lem_50,
        witt_teichmuller_eq_zero_lem,
      witt_teichmuller_eq_lem_50]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, zmod_eq_lem_1102, ih, map_mul,
        add_zero]
    by_cases e : l = a
    · subst e
      simp only [↓reduceIte, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      simp
      ring
    · simp [e]

theorem witt_teichmuller_prop_lem {a : ℕ} (t : AlgClosureLoc6 p) {u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)} {w : WittSubspaceAbstractNs p}
    (h : (wittTeichmullerDef_2 u).IsAbsEqPred2 (m + 1) w) :
    (wittTeichmullerDef_2 (IsWittSubspaceNeZeroPred38 a t u)).IsAbsEqPred2 (m + 1) (w.update a (WittVector.teichmuller p t * w a)) :=
        fun l => by
  rw [witt_teichmuller_eq_lem_28, Finsupp.update_apply]
  split_ifs with e
  · subst e
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (h l) _
  · exact h l

def primeDef_60 (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) : ConvexMeasureNs874 p m ℕ :=
  u.map fun x => (x.1, fun i => wittSubspaceDef_1002 i x.2)

def wittSubspaceDef_438 (a : ℕ) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) : wittSubspaceDef_422 (ℕ → AlgClosureLoc6 p) :=
  (u.map fun x => ((x.1 a).val : ℤ) • matrix_linear_le_of_matrix_lem_2 fun i => wittSubspaceDef_1002 i x.2).sum

def zmodDef_142 (a : ℕ) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) : MatrixLinearNs20 p m ℕ :=
  norm_ne_zero_of_deriv_inj_lem (u.map fun x => (x.1 - x.1 a • convexMeasureDef_40 a, fun i => wittSubspaceDef_1002 i x.2))

theorem zmod_eq_lem_486 (c : ZMod (p ^ (m + 1))) (v : IsSubmoduleIffPred42 p m) : ((c.val : ℤ)) • v = c • v := by
  rw [← Int.cast_smul_eq_zsmul (ZMod (p ^ (m + 1))), Int.cast_natCast, ZMod.natCast_zmod_val]

theorem witt_subspace_eq_lem_2750 (a : ℕ) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    norm_ne_zero_of_deriv_inj_lem (primeDef_60 u) = matrix_linear_le_lem_2338 (wittSubspaceDef_438 a u) (convexMeasureDef_40 a) + zmodDef_142 a u := by
  induction u with
  | nil => simp [primeDef_60, wittSubspaceDef_438, zmodDef_142, norm_ne_zero_of_deriv_inj_lem, convex_measure_eq_zero_lem_678]
  | cons x u ih =>
    simp only [primeDef_60, wittSubspaceDef_438, zmodDef_142, List.map_cons, List.sum_cons, coeff_eq_lem_554] at ih ⊢
    rw [ih, convex_measure_eq_lem_1662, convex_measure_eq_lem_4696, zmod_eq_lem_486]
    have e : (Finsupp.single (fun i => wittSubspaceDef_1002 i x.2) x.1 : MatrixLinearNs20 p m ℕ) =
        Finsupp.single (fun i => wittSubspaceDef_1002 i x.2) (x.1 a • convexMeasureDef_40 a) +
          Finsupp.single (fun i => wittSubspaceDef_1002 i x.2) (x.1 - x.1 a • convexMeasureDef_40 a) := by
      rw [← Finsupp.single_add, add_sub_cancel]
    rw [e]
    abel

theorem abs_eq_zero_lem_284 (a : ℕ) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) (s : ℕ → AlgClosureLoc6 p) :
    zmodDef_142 a u s a = 0 := by
  classical
  induction u with
  | nil => simp [zmodDef_142, norm_ne_zero_of_deriv_inj_lem]
  | cons x u ih =>
    simp only [zmodDef_142, List.map_cons, coeff_eq_lem_554] at ih ⊢
    rw [Finsupp.add_apply, Finsupp.add_apply, ih, Finsupp.single_apply]
    split_ifs <;> simp

theorem witt_subspace_eq_lem_1626 (D : ℕ) (t s : AlgClosureLoc6 p) : wittSubspaceDef_1002 D (t * s) =
    wittSubspaceDef_1002 D t * wittSubspaceDef_1002 D s :=
  map_mul _ t s

theorem witt_subspace_eq_lem_3516 (r s : ℕ → AlgClosureLoc6 p) (z : ℤ) : matrix_linear_le_of_matrix_lem_2 r * (z • matrix_linear_le_of_matrix_lem_2 s) = z • matrix_linear_le_of_matrix_lem_2 (r * s) := by
  rw [mul_smul_comm, matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, MonoidAlgebra.single_mul_single, one_mul]

theorem witt_subspace_eq_lem_976 (a : ℕ) (t : (AlgClosureLoc6 p)ˣ) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    norm_ne_zero_of_deriv_inj_lem (primeDef_60 (IsWittSubspaceNeZeroPred38 a (t : AlgClosureLoc6 p) u)) =
      matrix_linear_le_lem_2338 ((matrix_linear_le_of_matrix_lem_2 fun i => ((wittSubspaceDef_788 i t : (AlgClosureLoc6 p)ˣ) : AlgClosureLoc6 p)) * wittSubspaceDef_438 a u)
               (convexMeasureDef_40 a) + zmodDef_142 a u := by
  induction u with
  | nil => simp [primeDef_60, IsWittSubspaceNeZeroPred38, wittSubspaceDef_438, zmodDef_142, norm_ne_zero_of_deriv_inj_lem, convex_measure_eq_zero_lem_678]
  | cons x u ih =>
    have e : (fun i => wittSubspaceDef_1002 i ((t : AlgClosureLoc6 p) * x.2)) =
        (fun i => ((wittSubspaceDef_788 i t : (AlgClosureLoc6 p)ˣ) : AlgClosureLoc6 p)) * fun i => wittSubspaceDef_1002 i x.2 :=
      funext fun i => witt_subspace_eq_lem_1626 i _ _
    simp only [primeDef_60, IsWittSubspaceNeZeroPred38, wittSubspaceDef_438, zmodDef_142, List.flatMap_cons, List.map_append,
        List.map_cons,
      List.map_nil, List.sum_cons, convex_measure_eq_lem_3638, coeff_eq_lem_554] at ih ⊢
    rw [ih, mul_add, convex_measure_eq_lem_1662, witt_subspace_eq_lem_3516, convex_measure_eq_lem_4696, zmod_eq_lem_486, ← e, show norm_ne_zero_of_deriv_inj_lem ([] : ConvexMeasureNs874 p m ℕ) =
        0 from rfl]
    abel

section Points
variable {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ)

def IsAbsAbsMemPred (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) (D : ℕ) : Ω.F := X.tensorPower D (wittSubspaceDef_346 D u)

def IsWittSubspaceExistsPred16 (w : WittSubspaceAbstractNs p) (y : Ω.F) : Prop :=
  ∃ u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p), (∀ x ∈ u, x.1 0 = 0) ∧
  (wittTeichmullerDef_2 u).IsAbsEqPred2 (m + 1) w ∧ IsPrimeEventuallyPred8 p (IsAbsAbsMemPred X u) y

def IsPrimeEventuallyPred2 (w : WittSubspaceAbstractNs p) : Ω.F := @Classical.epsilon _ ⟨X.ζ ⊥⟩ (IsWittSubspaceExistsPred16 X w)

omit [Fact p.Prime] in
theorem witt_subspace_prop_lem_590 {L : Type} [CoreArithmeticExtendNs4 L] {x x' : ℕ → FilteredRingGrading L} {y : FilteredRingGrading L}
    (h : ∃ c : ℝ, ∀ᶠ D in atTop, MatrixLinearExpansionNs (x D) (x' D) (c / (p : ℝ) ^ D)) (h' : IsPrimeEventuallyPred8 p x' y) :
        IsPrimeEventuallyPred8 p x y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun D hD => add_div c c' ((p : ℝ) ^ D) ▸ hD.1.trans hD.2⟩

theorem witt_subspace_prop_lem_780 (lim : CoreArithmeticNs2248) (hcg : IsWittSubspaceEventuallyPred4 X) (hca : IsWittSubspaceEventuallyPred6 X)
    (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) (w : WittSubspaceAbstractNs p) (hu : ∀ x ∈ u, x.1 0 = 0)
    (hw : (wittTeichmullerDef_2 u).IsAbsEqPred2 (m + 1) w) :
    IsPrimeEventuallyPred8 p (IsAbsAbsMemPred X u) (IsPrimeEventuallyPred2 X w) := by
  obtain ⟨y, hy⟩ := (lim p Ω (IsAbsAbsMemPred X u)).1 (hca u)
  obtain ⟨u', hu', hw', hl⟩ := Classical.epsilon_spec (p := IsWittSubspaceExistsPred16 X w) ⟨y, u, hu, hw, hy⟩
  exact witt_subspace_prop_lem_590 (hcg u u' hu hu' (core_arithmetic_prop_of_prime_lem_2 hw (witt_subspace_eq_lem_34 hw'))) hl

theorem witt_subspace_eq_lem_3376 (lim : CoreArithmeticNs2248) (hcg : IsWittSubspaceEventuallyPred4 X) (hca : IsWittSubspaceEventuallyPred6 X) (g : MatrixLinearNs806 p m)
    (w : WittSubspaceAbstractNs p)
    (hw : w 0 = 0) (hg : g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0) (hH : matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0) :
    X.a g • IsPrimeEventuallyPred2 X w = IsPrimeEventuallyPred2 X (wittSubspaceDef_1040 g w) := by
  obtain ⟨u, hu, hc⟩ := core_arithmetic_le_of_prime_lem_10 (m := m) w hw
  have hu' : ∀ x ∈ u.map (fun x => (g.1 x.1, x.2)), x.1 0 = 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact submodule_prime_eq_zero_lem hH (hu y hy)
  have IsSumEqZeroPred6 : IsPrimeEventuallyPred8 p (IsAbsAbsMemPred X (u.map fun x => (g.1 x.1, x.2)))
      (X.a g • IsPrimeEventuallyPred2 X w) := by
    obtain ⟨c, hc'⟩ := witt_subspace_prop_lem_780 X lim hcg hca u w hu hc
    refine ⟨c, hc'.mono fun D hD => ?_⟩
    have e : IsAbsAbsMemPred X (u.map fun x => (g.1 x.1, x.2)) D = X.a g • IsAbsAbsMemPred X u D := by
      rw [IsAbsAbsMemPred, IsAbsAbsMemPred, witt_subspace_eq_lem_2900 X hg hH]
      simp [wittSubspaceDef_346, List.map_map, Function.comp_def]
    rw [e]
    exact hD.smul _
  exact (lim p Ω _).2.1 _ _ IsSumEqZeroPred6 (witt_subspace_prop_lem_780 X lim hcg hca _ _ hu'
    (core_arithmetic_prop_of_prime_lem_2 (witt_subspace_eq_lem_34 (witt_subspace_eq_lem_416 g u)) (witt_subspace_prop_lem_582 g hc)))

theorem witt_subspace_eventually_lem_20 {a : ℕ} (ha : a ≠ 0) (t : (AlgClosureLoc6 p)ˣ) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, MatrixLinearExpansionNs (convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • IsAbsAbsMemPred X u D)
      (IsAbsAbsMemPred X (IsWittSubspaceNeZeroPred38 a (t : AlgClosureLoc6 p) u) D) (c / (p : ℝ) ^ D) := by
  have s₁ := (X.convex_measure_eq_lem_3110 (primeDef_60 u)).smul fun D i => convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 i t))
  rw [witt_subspace_eq_lem_2750 a u] at s₁
  have s₂ := X.convex_measure_eq_lem_5250 ha (wittSubspaceDef_438 a u) (abs_eq_zero_lem_284 a u) fun i => wittSubspaceDef_788 i t
  have s₃ := X.convex_measure_eq_lem_3110 (primeDef_60 (IsWittSubspaceNeZeroPred38 a (t : AlgClosureLoc6 p) u))
  rw [witt_subspace_eq_lem_976 a t u] at s₃
  obtain ⟨c, hc⟩ := s₁.trans (s₂.trans s₃.symm)
  have e : ∀ v : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p), ∀ D, X.IsPolynomialRingsExistsPred10 (primeDef_60 v) D D = IsAbsAbsMemPred X v D :=
      fun v D => by
    simp [MatrixLinearNs850.IsPolynomialRingsExistsPred10, ConvexMeasureNs874.at, primeDef_60, IsAbsAbsMemPred, wittSubspaceDef_346, List.map_map, Function.comp_def]
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have h := hD D
  simp only at h
  rwa [e, e] at h

theorem witt_teichmuller_eq_lem_44 (lim : CoreArithmeticNs2248) (hcg : IsWittSubspaceEventuallyPred4 X) (hca : IsWittSubspaceEventuallyPred6 X) {a : ℕ}
    (t : (AlgClosureLoc6 p)ˣ)
    (w : WittSubspaceAbstractNs p) (ha : a ≠ 0) (hw : w 0 = 0) :
    IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • IsPrimeEventuallyPred2 X w)
      (IsPrimeEventuallyPred2 X (w.update a (WittVector.teichmuller p (t : AlgClosureLoc6 p) * w a))) := by
  obtain ⟨u, hu, hc⟩ := core_arithmetic_le_of_prime_lem_10 (m := m) w hw
  obtain ⟨c₁, h₁⟩ := witt_subspace_prop_lem_780 X lim hcg hca u w hu hc
  obtain ⟨c₂, h₂⟩ := witt_subspace_eventually_lem_20 X ha t u
  obtain ⟨c₃, h₃⟩ := witt_subspace_prop_lem_780 X lim hcg hca _ _ (witt_subspace_eq_zero_lem_168 ha _ hu)
      (witt_teichmuller_prop_lem (t : AlgClosureLoc6 p) hc)
  refine ⟨c₁ + c₂ + c₃, (h₁.and (h₂.and h₃)).mono fun D hD => ?_⟩
  have h := ((hD.1.smul (convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)))).symm.trans hD.2.1).trans hD.2.2
  rwa [← add_div, ← add_div] at h

end Points

end WittSubspaceActionNs

open WittSubspaceActionNs in
theorem witt_subspace_eq_lem_1866 : WittSubspaceActionNs := by
  intro lim p _ m Ω κ X _ hcg hca
  exact ⟨{ pt := IsPrimeEventuallyPred2 X
           word := fun u w hu hw => witt_subspace_prop_lem_780 X lim hcg hca u w hu hw
           move := fun g w hw hg hH => witt_subspace_eq_lem_3376 X lim hcg hca g w hw hg hH
           convexMeasureDef_208 := fun a t w ha hw => witt_teichmuller_eq_lem_44 X lim hcg hca t w ha hw }⟩

end Arithmetic2.AllDegreesForm
