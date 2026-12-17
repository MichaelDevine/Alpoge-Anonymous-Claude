module
public import Proofs.WittVector.WittMatrixDet25
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureIntegrableIntegralDefs10
public import Proofs.Measure.MeasureSubmoduleLinearMap17
public import Proofs.Measure.MeasureZmodPrime81
public import Proofs.Measure.MeasurePrimeFilter14
public import Proofs.Measure.MeasureZmodPrime106

@[expose] public section

open Filter
noncomputable section
namespace aux_sym_10207.AuxNs2450
open aux_sym_4249 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)
namespace AuxNs3538
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem of_zmod_lem_211 {N : ℕ} {x : ZMod (p ^ (m + 1))} (h : (N : ZMod (p ^ (m + 1))) = x) :
    (p : AuxNs265 p) ^ (m + 1) ∣ (x.val : AuxNs265 p) - N := by
  have e : x.val ≡ N [MOD p ^ (m + 1)] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, h]
  have d := map_dvd (Int.castRingHom (AuxNs265 p)) e.symm.dvd
  simpa using d

theorem of_coeff_lem_17 (z : AuxNs265 p) (h : z.coeff 0 = 0) : (p : AuxNs265 p) ∣ z := by
  by_cases hz : z = 0
  · exact hz ▸ dvd_zero _
  obtain ⟨n, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
  cases n with
  | zero => exact absurd (by simpa using h) hb
  | succ n => exact ⟨(p : AuxNs265 p) ^ n * b, by ring⟩

theorem aux_lem_16472 (x : AuxNs265 p) (n : ℕ) : ∃ L : List (ℕ × aux_sym_7932 p),
    (p : AuxNs265 p) ^ n ∣ x - (L.map fun d => (p : AuxNs265 p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨L, z, hz⟩ := ih
    obtain ⟨y, hy⟩ := of_coeff_lem_17 (z - WittVector.teichmuller p (z.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self])
    refine ⟨L ++ [(n, z.coeff 0)], y, ?_⟩
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    linear_combination hz + (p : AuxNs265 p) ^ n * hy

theorem aux_lem_30720 (v : AuxNs5926 p) : v.aux_decl_141 (m + 1) v := fun l => by simp

theorem aux_lem_413 {v v' : AuxNs5926 p} (h : v.aux_decl_141 (m + 1) v') : v'.aux_decl_141 (m + 1) v := fun l => by
  rw [← neg_sub]
  exact dvd_neg.2 (h l)

theorem aux_lem_1299 {v v' v'' : AuxNs5926 p} (h : v.aux_decl_141 (m + 1) v') (h' : v'.aux_decl_141 (m + 1) v'') :
    v.aux_decl_141 (m + 1) v'' := fun l => by
  rw [← sub_add_sub_cancel _ (v' l)]
  exact dvd_add (h l) (h' l)

theorem aux_lem_2781 {v v' w w' : AuxNs5926 p} (h : v.aux_decl_141 (m + 1) v') (h' : w.aux_decl_141 (m + 1) w') :
    (v + w).aux_decl_141 (m + 1) (v' + w') := fun l => by
  rw [Finsupp.add_apply, Finsupp.add_apply, add_sub_add_comm]
  exact dvd_add (h l) (h' l)

theorem aux_lem_10057 (c : AuxNs265 p) {v v' : AuxNs5926 p} (h : v.aux_decl_141 (m + 1) v') : (c • v).aux_decl_141 (m + 1) (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right (h l) c

theorem aux_eq_lem_15243 (a : aux_sym_7019 p m) (l : ℕ) : auxDef_546 a l = ((a l).val : AuxNs265 p) := rfl

theorem list_eq_zero_lem_2 : wittListSumDef ([] : List (aux_sym_7019 p m × aux_sym_7932 p)) = 0 := rfl

theorem witt_eq_of_list_lem_3 (x : aux_sym_7019 p m × aux_sym_7932 p) (u : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    wittListSumDef (x :: u) = WittVector.teichmuller p x.2 • auxDef_546 x.1 + wittListSumDef u := by
  simp [wittListSumDef]

theorem of_list_lem_62 (u u' : List (aux_sym_7019 p m × aux_sym_7932 p)) : wittListSumDef (u ++ u') = wittListSumDef u + wittListSumDef u' := by
  simp [wittListSumDef]


def zmodListDef (l : ℕ) (L : List (ℕ × aux_sym_7932 p)) : List (aux_sym_7019 p m × aux_sym_7932 p) :=
  L.map fun d => ((p : ZMod (p ^ (m + 1))) ^ d.1 • aux_sym_253 l, d.2)

theorem witt_finsupp_lem_2 (l : ℕ) (L : List (ℕ × aux_sym_7932 p)) : wittListSumDef (zmodListDef (m := m) l L) =
    Finsupp.single l (L.map fun d =>
      WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : AuxNs265 p)).sum := by
  induction L with
  | nil => simp [zmodListDef, list_eq_zero_lem_2]
  | cons d L ih =>
    rw [zmodListDef, List.map_cons, witt_eq_of_list_lem_3, ← zmodListDef, ih, List.map_cons, List.sum_cons, Finsupp.single_add]
    congr 1
    simp only [auxDef_546, Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem eq_zero_of_list_lem_25 {l : ℕ} (hl : l ≠ 0) (L : List (ℕ × aux_sym_7932 p)) : ∀ y ∈ zmodListDef (m := m) l L, y.1 0 = 0 := by
  intro y hy
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
  simp [hl]

theorem witt_zmod_of_list_lem (L : List (ℕ × aux_sym_7932 p)) : (p : AuxNs265 p) ^ (m + 1) ∣
    (L.map fun d => WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : AuxNs265 p)).sum -
      (L.map fun d => (p : AuxNs265 p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := of_zmod_lem_211 (m := m) (N := p ^ d.1) (x := (p : ZMod (p ^ (m + 1))) ^ d.1) (by push_cast; rfl)
    push_cast at h
    have e : ∀ a b c e : AuxNs265 p, a + b - (c + e) = (a - c) + (b - e) := fun _ _ _ _ => by ring
    rw [e]
    refine dvd_add ?_ ih
    have e' : WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : AuxNs265 p) -
        (p : AuxNs265 p) ^ d.1 * WittVector.teichmuller p d.2 =
        WittVector.teichmuller p d.2 * ((((p : ZMod (p ^ (m + 1))) ^ d.1).val : AuxNs265 p) - (p : AuxNs265 p) ^ d.1) := by
      ring
    rw [e']
    exact dvd_mul_of_dvd_right h _

theorem finsupp_list_exists_lem (l : ℕ) (x : AuxNs265 p) : ∃ L : List (ℕ × aux_sym_7932 p),
    (wittListSumDef (zmodListDef (m := m) l L)).aux_decl_141 (m + 1) (Finsupp.single l x) := by
  obtain ⟨L, hL⟩ := aux_lem_16472 x (m + 1)
  refine ⟨L, fun l' => ?_⟩
  rw [witt_finsupp_lem_2]
  by_cases e : l' = l
  · subst e
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    have h := dvd_sub (witt_zmod_of_list_lem (m := m) L) hL
    rwa [sub_sub_sub_cancel_right] at h
  · simp [Ne.symm e]

theorem aux_lem_5379 (w : AuxNs5926 p) (hw : w 0 = 0) : ∃ u : List (aux_sym_7019 p m × aux_sym_7932 p), (∀ y ∈ u, y.1 0 = 0) ∧
    (wittListSumDef u).aux_decl_141 (m + 1) w := by
  revert hw
  refine Finsupp.induction w (fun _ => ⟨[], by simp, by rw [list_eq_zero_lem_2]; exact aux_lem_30720 _⟩) ?_
  intro l x f hl hx ih hw
  have aux_sym_706 : f 0 = 0 ∨ l = 0 := by
    by_cases h : l = 0
    · exact .inr h
    · left
      simpa [Finsupp.single_apply, Ne.symm h] using hw
  have h_step_17229 : l ≠ 0 := by
    rintro rfl
    apply hx
    simpa [Finsupp.notMem_support_iff.1 hl] using hw
  obtain ⟨u, hu, hc⟩ := ih (aux_sym_706.resolve_right h_step_17229)
  obtain ⟨L, hL⟩ := finsupp_list_exists_lem (m := m) l x
  refine ⟨zmodListDef l L ++ u, fun y hy => ?_, ?_⟩
  · rcases List.mem_append.1 hy with h | h
    · exact eq_zero_of_list_lem_25 h_step_17229 L y h
    · exact hu y h
  · rw [of_list_lem_62]
    exact aux_lem_2781 hL hc

theorem aux_lem_15756 (g : aux_sym_2902 p m) (v v' : AuxNs5926 p) : sumDef_236 g (v + v') = sumDef_236 g v + sumDef_236 g v' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem aux_lem_31192 (g : aux_sym_2902 p m) (c : AuxNs265 p) (v : AuxNs5926 p) : sumDef_236 g (c • v) = c • sumDef_236 g v := by
  rw [sumDef_236, Finsupp.sum_smul_index' fun k => zero_smul (AuxNs265 p) (auxDef_546 (g.1 (aux_sym_253 k))), sumDef_236, Finsupp.smul_sum]
  simp only [smul_eq_mul, mul_smul]

theorem aux_lem_33315 (g : aux_sym_2902 p m) (v v' : AuxNs5926 p) : sumDef_236 g (v - v') = sumDef_236 g v - sumDef_236 g v' :=
  Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _

theorem sum_eq_lem_542 (g : aux_sym_2902 p m) (v : AuxNs5926 p) (l : ℕ) :
    sumDef_236 g v l = v.sum fun k x => x * auxDef_546 (g.1 (aux_sym_253 k)) l := by
  rw [sumDef_236, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]

theorem aux_lem_19525 (g : aux_sym_2902 p m) {v v' : AuxNs5926 p} (h : v.aux_decl_141 (m + 1) v') :
    (sumDef_236 g v).aux_decl_141 (m + 1) (sumDef_236 g v') := fun l => by
  rw [← Finsupp.sub_apply, ← aux_lem_33315, sum_eq_lem_542, Finsupp.sum]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (by rw [Finsupp.sub_apply]; exact h k) _

theorem aux_lem_32360 (g : aux_sym_2902 p m) (a : aux_sym_7019 p m) : (sumDef_236 g (auxDef_546 a)).aux_decl_141 (m + 1) (auxDef_546 (g.1 a)) :=
  fun l => by
    have hs : (auxDef_546 a).support ⊆ a.support := Finsupp.support_mapRange
    rw [sum_eq_lem_542, Finsupp.sum_of_support_subset _ hs _ fun k _ => zero_mul (auxDef_546 (g.1 (aux_sym_253 k)) l), aux_eq_lem_15243]
    simp only [aux_eq_lem_15243]
    have key : ((∑ k ∈ a.support, (a k).val * (g.1 (aux_sym_253 k) l).val : ℕ) : ZMod (p ^ (m + 1))) = g.1 a l := by
      conv_rhs => rw [← Finsupp.sum_single a]
      rw [map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
      push_cast [ZMod.natCast_zmod_val]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have h := of_zmod_lem_211 key
    push_cast at h
    rw [← dvd_neg, neg_sub]
    exact h

theorem of_list_lem_11 (g : aux_sym_2902 p m) (u : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    (sumDef_236 g (wittListSumDef u)).aux_decl_141 (m + 1) (wittListSumDef (u.map fun x => (g.1 x.1, x.2))) := by
  induction u with
  | nil =>
    rw [list_eq_zero_lem_2, List.map_nil, list_eq_zero_lem_2, sumDef_236, Finsupp.sum_zero_index]
    exact aux_lem_30720 _
  | cons x u ih =>
    rw [witt_eq_of_list_lem_3, aux_lem_15756, aux_lem_31192, List.map_cons, witt_eq_of_list_lem_3]
    exact aux_lem_2781 (aux_lem_10057 _ (aux_lem_32360 g x.1)) ih

end AuxNs3538
end aux_sym_10207.AuxNs2450
