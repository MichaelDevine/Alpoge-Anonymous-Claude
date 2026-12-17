module

public import Proofs.WittVector.WittPrimeFilter3
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureZmodPrime104

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7019 aux_sym_2902 aux_sym_253)

variable {p m : ℕ}

private lemma aux_mem_lem_1908 {k l : ℕ} (aux_sym_8910 : k ≠ l) : (aux_sym_253 k : aux_sym_7019 p m) ∈ hyp (1 : aux_sym_2902 p m) l :=
  Submodule.subset_span ⟨k, Set.mem_compl_singleton_iff.2 aux_sym_8910, rfl⟩

private lemma aux_eq_zero_lem_1489 {l : ℕ} {x : aux_sym_7019 p m} (hx : x ∈ hyp (1 : aux_sym_2902 p m) l) : x l = 0 := by
  have hle : hyp (1 : aux_sym_2902 p m) l ≤ LinearMap.ker (Finsupp.lapply l) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    have aux_sym_8910 : k ≠ l := Set.mem_compl_singleton_iff.1 hk
    simp [aux_sym_4249.aux_sym_1256.aux_sym_53, aux_sym_253, aux_sym_8910]
  simpa using hle hx

private lemma finsupp_eq_of_zmod_lem_3 {s : aux_sym_2902 p m} {i : ℕ} (hs : auxDef_2442 s i) (k : ℕ) (c : ZMod (p ^ (m + 1))) :
    s.1 (Finsupp.single k c) = Finsupp.single (Equiv.swap 0 i k) c := by
  have hk : (Finsupp.single k c : aux_sym_7019 p m) = c • aux_sym_253 k := by simp [aux_sym_253]
  rw [hk, map_smul, hs k]
  simp [aux_sym_253]

private lemma aux_eq_lem_6312 {s : aux_sym_2902 p m} {i : ℕ} (hs : auxDef_2442 s i) {x : aux_sym_7019 p m} (h0 : x 0 = 0)
    (hi : x i = 0) : s.1 x = x := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single x]
  refine Finset.sum_congr rfl fun k hk => ?_
  have aux_sym_6142 : k ≠ 0 := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) h0
  have hki : k ≠ i := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) hi
  rw [finsupp_eq_of_zmod_lem_3 hs, Equiv.swap_apply_of_ne_of_ne aux_sym_6142 hki]

private lemma aux_eq_lem_9096 {g s : aux_sym_2902 p m} {i : ℕ} (hs : auxDef_2442 s i) (hg0 : g.1 (aux_sym_253 0) = aux_sym_253 0)
    (hgi : g.1 (aux_sym_253 i) = aux_sym_253 i) (aux_sym_8602 : aux_sym_192 g (hyp 1 0) = hyp 1 0) (hhi : aux_sym_192 g (hyp 1 i) = hyp 1 i) (k : ℕ) :
    s.1 (g.1 (aux_sym_253 k)) = g.1 (s.1 (aux_sym_253 k)) := by
  by_cases aux_sym_6142 : k = 0
  · subst aux_sym_6142
    rw [hg0, hs 0, Equiv.swap_apply_left, hgi]
  by_cases hki : k = i
  · subst hki
    rw [hgi, hs k, Equiv.swap_apply_right, hg0]
  have h_step_55783 : g.1 (aux_sym_253 k) ∈ hyp (1 : aux_sym_2902 p m) 0 := by
    rw [← aux_sym_8602]; exact Submodule.mem_map_of_mem (aux_mem_lem_1908 aux_sym_6142)
  have h_step_19334 : g.1 (aux_sym_253 k) ∈ hyp (1 : aux_sym_2902 p m) i := by
    rw [← hhi]; exact Submodule.mem_map_of_mem (aux_mem_lem_1908 hki)
  rw [aux_eq_lem_6312 hs (aux_eq_zero_lem_1489 h_step_55783) (aux_eq_zero_lem_1489 h_step_19334), hs k,
    Equiv.swap_apply_of_ne_of_ne aux_sym_6142 hki]

theorem aux_lem_16045 : primeDef_5 := by
  intro p _ m g s i hs hg0 hgi aux_sym_8602 hhi
  refine Subtype.ext (LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun k c => ?_))
  have hk : (Finsupp.single k c : aux_sym_7019 p m) = c • aux_sym_253 k := by simp [aux_sym_253]
  simp only [Subgroup.coe_mul, LinearEquiv.coe_toLinearMap, LinearEquiv.mul_apply, hk, map_smul]
  rw [aux_eq_lem_9096 hs hg0 hgi aux_sym_8602 hhi k]

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
