module
public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370TwoConvexMeasureNs90Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmetic62Part2
public import Proofs.ConvexMeasure.MatrixLinearNs1650ArtinGalois1432Part2
public import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasure860Part2
public import Proofs.ConvexMeasure.MatrixLinearNs1650MatrixLinearNs20Part2

@[expose] public section

open Filter
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408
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
    (p : WittSubspaceNs46 p) ^ n ∣ x - (L.map fun d => (p : WittSubspaceNs46 p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨L, z, hz⟩ := ih
    obtain ⟨y, hy⟩ := witt_subspace_eq_zero_of_coeff_lem_4 (z - WittVector.teichmuller p (z.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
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

theorem witt_subspace_eq_lem_1050 (c : WittSubspaceNs46 p) {v v' : WittSubspaceAbstractNs p} (h : v.IsAbsEqPred2 (m + 1) v') : (c • v).IsAbsEqPred2 (m + 1) (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right (h l) c

theorem zmod_eq_lem_1102 (a : IsSubmoduleIffPred42 p m) (l : ℕ) : mvpolyPolyMvpolyDef_18 a l = ((a l).val : WittSubspaceNs46 p) := rfl

theorem witt_teichmuller_eq_zero_lem : wittTeichmullerDef_2 ([] : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) = 0 := rfl

theorem witt_teichmuller_eq_lem_50 (x : IsSubmoduleIffPred42 p m × AlgClosureLoc6 p) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    wittTeichmullerDef_2 (x :: u) = WittVector.teichmuller p x.2 • mvpolyPolyMvpolyDef_18 x.1 + wittTeichmullerDef_2 u := by
  simp [wittTeichmullerDef_2]

theorem witt_subspace_eq_lem_3328 (u u' : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) : wittTeichmullerDef_2 (u ++ u') = wittTeichmullerDef_2 u + wittTeichmullerDef_2 u' := by
  simp [wittTeichmullerDef_2]


def IsZmodLePred4 (l : ℕ) (L : List (ℕ × AlgClosureLoc6 p)) : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p) :=
  L.map fun d => ((p : ZMod (p ^ (m + 1))) ^ d.1 • convexMeasureDef_40 l, d.2)

theorem witt_subspace_prop_lem_716 (l : ℕ) (L : List (ℕ × AlgClosureLoc6 p)) : wittTeichmullerDef_2 (IsZmodLePred4 (m := m) l L) =
    Finsupp.single l (L.map fun d =>
      WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittSubspaceNs46 p)).sum := by
  induction L with
  | nil => simp [IsZmodLePred4, witt_teichmuller_eq_zero_lem]
  | cons d L ih =>
    rw [IsZmodLePred4, List.map_cons, witt_teichmuller_eq_lem_50, ← IsZmodLePred4, ih, List.map_cons, List.sum_cons, Finsupp.single_add]
    congr 1
    simp only [mvpolyPolyMvpolyDef_18, Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem witt_subspace_eq_zero_lem_232 {l : ℕ} (hl : l ≠ 0) (L : List (ℕ × AlgClosureLoc6 p)) : ∀ y ∈ IsZmodLePred4 (m := m) l L, y.1 0 = 0 := by
  intro y hy
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
  simp [hl]

theorem witt_teichmuller_zmod_dvd_lem (L : List (ℕ × AlgClosureLoc6 p)) : (p : WittSubspaceNs46 p) ^ (m + 1) ∣
    (L.map fun d => WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittSubspaceNs46 p)).sum -
      (L.map fun d => (p : WittSubspaceNs46 p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := witt_subspace_dvd_of_zmod_lem (m := m) (N := p ^ d.1) (x := (p : ZMod (p ^ (m + 1))) ^ d.1) (by push_cast; rfl)
    push_cast at h
    have e : ∀ a b c e : WittSubspaceNs46 p, a + b - (c + e) = (a - c) + (b - e) := fun _ _ _ _ => by ring
    rw [e]
    refine dvd_add ?_ ih
    have e' : WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittSubspaceNs46 p) -
        (p : WittSubspaceNs46 p) ^ d.1 * WittVector.teichmuller p d.2 =
        WittVector.teichmuller p d.2 * ((((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittSubspaceNs46 p) - (p : WittSubspaceNs46 p) ^ d.1) := by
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

theorem core_arithmetic_le_of_prime_lem_10 (w : WittSubspaceAbstractNs p) (hw : w 0 = 0) : ∃ u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p), (∀ y ∈ u, y.1 0 = 0) ∧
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

theorem witt_subspace_eq_lem_1688 (g : MatrixLinearNs806 p m) (v v' : WittSubspaceAbstractNs p) : wittSubspaceDef_1040 g (v + v') = wittSubspaceDef_1040 g v + wittSubspaceDef_1040 g v' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem witt_subspace_eq_lem_3354 (g : MatrixLinearNs806 p m) (c : WittSubspaceNs46 p) (v : WittSubspaceAbstractNs p) : wittSubspaceDef_1040 g (c • v) = c • wittSubspaceDef_1040 g v := by
  rw [wittSubspaceDef_1040, Finsupp.sum_smul_index' fun k => zero_smul (WittSubspaceNs46 p) (mvpolyPolyMvpolyDef_18 (g.1 (convexMeasureDef_40 k))), wittSubspaceDef_1040, Finsupp.smul_sum]
  simp only [smul_eq_mul, mul_smul]

theorem witt_subspace_eq_lem_3550 (g : MatrixLinearNs806 p m) (v v' : WittSubspaceAbstractNs p) : wittSubspaceDef_1040 g (v - v') = wittSubspaceDef_1040 g v - wittSubspaceDef_1040 g v' :=
  Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _

theorem witt_subspace_eq_lem_2112 (g : MatrixLinearNs806 p m) (v : WittSubspaceAbstractNs p) (l : ℕ) :
    wittSubspaceDef_1040 g v l = v.sum fun k x => x * mvpolyPolyMvpolyDef_18 (g.1 (convexMeasureDef_40 k)) l := by
  rw [wittSubspaceDef_1040, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]

theorem witt_subspace_prop_lem_582 (g : MatrixLinearNs806 p m) {v v' : WittSubspaceAbstractNs p} (h : v.IsAbsEqPred2 (m + 1) v') :
    (wittSubspaceDef_1040 g v).IsAbsEqPred2 (m + 1) (wittSubspaceDef_1040 g v') := fun l => by
  rw [← Finsupp.sub_apply, ← witt_subspace_eq_lem_3550, witt_subspace_eq_lem_2112, Finsupp.sum]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (by rw [Finsupp.sub_apply]; exact h k) _

theorem supp_subset_lem_80 (g : MatrixLinearNs806 p m) (a : IsSubmoduleIffPred42 p m) : (wittSubspaceDef_1040 g (mvpolyPolyMvpolyDef_18 a)).IsAbsEqPred2 (m + 1) (mvpolyPolyMvpolyDef_18 (g.1 a)) :=
  fun l => by
    have hs : (mvpolyPolyMvpolyDef_18 a).support ⊆ a.support := Finsupp.support_mapRange
    rw [witt_subspace_eq_lem_2112, Finsupp.sum_of_support_subset _ hs _ fun k _ => zero_mul (mvpolyPolyMvpolyDef_18 (g.1 (convexMeasureDef_40 k)) l), zmod_eq_lem_1102]
    simp only [zmod_eq_lem_1102]
    have key : ((∑ k ∈ a.support, (a k).val * (g.1 (convexMeasureDef_40 k) l).val : ℕ) : ZMod (p ^ (m + 1))) = g.1 a l := by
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

end WittSubspaceActionNs
end ArtinDedekindLSeries.WittSubspaceNs408
