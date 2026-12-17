module

public import Proofs.Matrix.MatrixZmodPrime39
public import Proofs.Measure.MeasureSubmoduleZmodEq8
public import Proofs.Submodule.SubmoduleFilterFinsetEq
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureLinearMapPrime2
public import Proofs.Submodule.SubmoduleZmodPrime8
public import Proofs.Measure.MeasureFinrankSubmodule7
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterNnreal14
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Submodule.SubmodulePrimeFilterDefs2
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Metric.DistNnrealFinsetEq10

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_10207.AuxNs2450 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs2258
open aux_sym_1256 MeasureSubmoduleNs3 aux_sym_7945

variable {p m : ℕ}

theorem aux_eq_lem_7881 (l : ℕ) : (hyp (1 : aux_sym_2902 p m) l ⊓ low p m (l + 1) : aux_sym_10453 p m) = low p m l := by
  ext v
  simp only [Submodule.mem_inf, SubmoduleFilterNs.aux_iff_lem_1179, low, Finsupp.mem_supported', Set.mem_Iio, not_lt]
  constructor
  · rintro ⟨h₁, h₂⟩ x hx
    rcases hx.eq_or_lt with rfl | hx
    · exact h₁
    · exact h₂ x hx
  · intro h
    exact ⟨h l le_rfl, fun x hx => h x (Nat.le_of_succ_le hx)⟩

theorem aux_mem_lem_139 {l k : ℕ} (hk : l + 1 ≤ k) : (aux_sym_253 k : aux_sym_7019 p m) ∈ hyp (1 : aux_sym_2902 p m) l := by
  rw [SubmoduleFilterNs.aux_iff_lem_1179]
  simp [Finsupp.single_apply]
  omega

end AuxNs2258

open aux_sym_1256 MeasureSubmoduleNs3 aux_sym_7945 AuxNs2258 in
theorem aux_sym_948 : AuxNs2258 := by
  intro p _ _ W _ D S U lam m ι l _ _ ok
  set E := aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)
  set I₀ := finsetDef_233 (p ^ (m + 1)) ι l
  set B := aux_sym_4518 (Finset.range l) fun k => S.co (aux_sym_9676 U) lam (m + 1) (aux_sym_4243 ι (aux_sym_253 k : aux_sym_7019 p m))
  have h_step_36295 := aux_lem_6079 S ok.pf (aux_lem_19671 (ι := ι) (m := m) l) lam
  have h_step_43388 : DependsOn E ({aux_sym_6593 p m ι l} : Finset aux_sym_247) := of_finset_lem_47 (Finset.mem_singleton_self _)
  have aux_sym_5718 := finset_lem_12 (fun k => aux_lem_6079 S ok.pf (aux_lem_19671 (ι := ι) (m := m) k) lam) l
  have h_step_6602 := aux_lem_26873 (ι := ι) S ok.pf (le_refl (low p m l))
  have union : finsetDef_233 (p ^ (m + 1)) ι (l + 1) = {aux_sym_6593 p m ι l} ∪ I₀ := by
    rw [aux_eq_lem_1648, Finset.union_comm]
    simp [finsetDef_354]
    rfl
  have aux_sym_9193 : Disjoint ({aux_sym_6593 p m ι l} : Finset aux_sym_247) I₀ := by
    simpa [finsetDef_354] using (aux_lem_31894 (ι := ι) (p ^ (m + 1)) l).symm
  have h_step_44930 : I₀ ⊆ finsetDef_233 (p ^ (m + 1)) ι (l + 1) := union ▸ Finset.subset_union_right
  have h_step_41206 := (h_step_6602.aux_sym_7447 (of_finset_lem_354 _)).mono h_step_44930
  have h_step_36970 := (aux_sym_5718.2.aux_sym_7447 (of_finset_lem_354 _)).mono h_step_44930
  have h_step_38911 := (aux_lem_15738 (Nat.lt_succ_self l) h_step_36295.2).aux_sym_7447 (of_finset_lem_354 _)
  have h_step_14395 := (aux_sym_9660 (W := W) ⟨_, of_finset_lem_354 I₀⟩).aux_sym_7447 (of_finset_lem_354 I₀) |>.mono h_step_44930
  have swap := (dist_eq_lem_155 (aux_lem_6768 (ι := ι) (m := m) l) aux_sym_610 h_step_36295.1 (by rw [aux_sym_3680]; exact h_step_36295.1)
    ((aux_lem_5172 _).1.zero) h_step_36295.2 h_step_6602 aux_sym_5718.2).2.2
  rw [aux_sym_3680, aux_sym_3680] at swap
  have range : (Finset.range (l + 1)).erase l = Finset.range l := by
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
  have eq : S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p m) l) =
      S.co (aux_sym_9676 U) lam (m + 1) E ⊞₂ lam • finsetDef_215 W {aux_sym_6593 p m ι l} := by
    rw [S.aux_eq_lem_11996 ok (d := l + 1) fun k hk => aux_mem_lem_139 hk, aux_eq_lem_7881, aux_sym_10109.finsetDef_187,
      S.finset_lem_79 ok (Nat.lt_succ_self l), range,
      eq_of_nnreal_finset_lem_4 h_step_41206 ((of_finset_lem_31 _).1.box _ h_step_38911 _ h_step_36970), swap, finset_lem_86 S ok.pf ok.le l,
      ← eq_of_nnreal_finset_lem_4 h_step_38911 ((of_finset_lem_31 _).1.smul lam _ h_step_14395), ← aux_sym_7451, aux_eq_lem_14088 aux_sym_9193, ← union]
  refine ⟨eq, ?_⟩
  rw [eq]
  exact (of_finset_lem_31 _).1.box _ (h_step_36295.2.aux_sym_7447 h_step_43388) _ ((of_finset_lem_31 _).1.smul lam _ (DistNnrealNs3.of_finset_lem_296 _))

end aux_sym_10207.AuxNs2450.AuxNs4129
