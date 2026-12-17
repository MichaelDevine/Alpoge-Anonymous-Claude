module

public import Proofs.General.AuxLemmas1438
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureAlgHomSubgroup2

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs2450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem aux_eq_zero_lem_512 {v : AuxNs5926 p} {l : ℕ} (c : AuxNs265 p) (h : v l = 0) : (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem aux_lem_10057 {v v' : AuxNs5926 p} {n : ℕ} (c : AuxNs265 p) (h : v.aux_decl_141 n v') : (c • v).aux_decl_141 n (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact Dvd.dvd.mul_left (h l) c

private theorem aux_eq_zero_lem_523 (v : AuxNs5926 p) : v (v.support.sup id + 1) = 0 := by
  by_contra h
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h))

theorem aux_lem_13882 (digits : wittPrimeFinsetDef_3) (zero : auxDef_6100) (cancel : AuxNs5817) (h_step_23952 : primeDef_105)
    (aux_sym_4681 : AuxNs4152) (aux_sym_8578 : AuxNs3027) (base : AuxNs4557) (move : AuxNs1429) (aux_sym_2624 : wittPrimeDef_6)
    (aux_sym_7131 : AuxNs5778) (h_step_23137 : primeDef_5) (aux_sym_2379 : AuxNs846) (aux_sym_427 : AuxNs6405) : auxDef_1103 := by
  intro lim aux_sym_8790 aux_sym_3081 p _ m Ω κ X _ ⟨O⟩
  have uniq : ∀ v j y y', auxDef_9934 O v j y → auxDef_9934 O v j y' → y = y' := fun v j y y' hy hy' =>
    zero _ y y' (cancel p m Ω κ X y y' (m + 1 - j) 0 (Nat.sub_le _ _) hy.1 hy'.1
      (by rw [hy.2, hy'.2]; exact aux_sym_7087.aux_sym_169 _ le_rfl))
  let line : AuxNs5926 p → ℕ → Ω.F := fun v j => @Classical.epsilon Ω.F ⟨0⟩ (auxDef_9934 O v j)
  have aux_sym_5264 : ∀ {v j y}, auxDef_9934 O v j y → line v j = y := fun {v j y} hy =>
    uniq v j _ y (@Classical.epsilon_spec Ω.F (auxDef_9934 O v j) ⟨y, hy⟩) hy
  have h_step_2819 : ∀ v v' j, v 0 = 0 → v' 0 = 0 → v.aux_decl_141 (m + 1) v' →
      O.pt ((p : AuxNs265 p) ^ (m + 1 - j) • v) = O.pt ((p : AuxNs265 p) ^ (m + 1 - j) • v') := fun v v' j h0 h_step_51736 hc =>
    aux_sym_8578 lim (aux_sym_4681 digits) p m Ω κ X O _ _ (aux_eq_zero_lem_512 _ h0) (aux_eq_zero_lem_512 _ h_step_51736) (aux_lem_10057 _ hc)
  let C : ℕ → Set (AuxNs5926 p) := fun i => {v | v 0 = 0 → v i = 0 → ∀ j ≤ m + 1, ∃ y, auxDef_9934 O v j y ∧
    ∀ s : aux_sym_2902 p m, auxDef_2442 s i → X.a s • y = y}
  have h_step_23694 : ∀ i (v : AuxNs5926 p), v.auxDef_149 → v 0 = 0 → v i = 0 → v ∈ C i := by
    intro i v hu h0 hi
    have aux_sym_849 : (0 : ℕ) ∈ ({0, i} : Finset ℕ) := by simp
    have aux_sym_929 : i ∈ ({0, i} : Finset ℕ) := by simp
    refine aux_sym_427 aux_sym_8790 aux_sym_3081 p m {0, i} (C i) ?_ ?_ ?_ ?_ v hu ?_
    · intro a ha hF _ _ j hj
      exact ⟨X.ζ (aux_decl_292 a j), base lim p m Ω κ X O a j (hF 0 aux_sym_849) ha hj,
        fun s hs => aux_sym_7131 p m Ω κ X s i a j (hF 0 aux_sym_849) (hF i aux_sym_929) hs⟩
    · intro v v' aux_sym_6589 h_step_28090 h_step_4482 hc _ _ j hj
      obtain ⟨y, hy, hs⟩ := aux_sym_6589 (h_step_28090 0 aux_sym_849) (h_step_28090 i aux_sym_929) j hj
      exact ⟨y, ⟨hy.1, by rw [hy.2, h_step_2819 v v' j (h_step_28090 0 aux_sym_849) (h_step_4482 0 aux_sym_849) hc]⟩, hs⟩
    · intro g v aux_sym_6589 h_step_28090 hg _ _ j hj
      obtain ⟨y, hy, hs⟩ := aux_sym_6589 (h_step_28090 0 aux_sym_849) (h_step_28090 i aux_sym_929) j hj
      refine ⟨X.a g • y, move p m Ω κ X O g v j y (h_step_28090 0 aux_sym_849) (hg 0 aux_sym_849).1 (hg 0 aux_sym_849).2 hy, fun s hs' => ?_⟩
      rw [← mul_smul, ← map_mul, h_step_23137 p m g s i hs' (hg 0 aux_sym_849).1 (hg i aux_sym_929).1 (hg 0 aux_sym_849).2 (hg i aux_sym_929).2, map_mul,
        mul_smul, hs s hs']
    · intro a t v aux_sym_6589 h_step_28090 ha _ _ j hj
      obtain ⟨y, hy, hs⟩ := aux_sym_6589 (h_step_28090 0 aux_sym_849) (h_step_28090 i aux_sym_929) j hj
      have ha0 : a ≠ 0 := fun e => ha (e ▸ aux_sym_849)
      have hai : a ≠ i := fun e => ha (e ▸ aux_sym_929)
      obtain ⟨y', hy', ht⟩ := aux_sym_2624 lim cancel h_step_23952 p m Ω κ X O a t v j y ha0 (h_step_28090 0 aux_sym_849) hj hy
      exact ⟨y', hy', fun s hs' => aux_sym_2379 lim p m Ω κ X s i a t y y' hs' ha0 hai (hs s hs') ht⟩
    · intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact h0
      · rw [Finset.mem_singleton.1 hf]; exact hi
  have good : ∀ v j, v 0 = 0 → v.auxDef_149 → j ≤ m + 1 → auxDef_9934 O v j (line v j) := by
    intro v j h0 hu hj
    obtain ⟨y, hy, -⟩ := h_step_23694 _ v hu h0 (aux_eq_zero_lem_523 v) h0 (aux_eq_zero_lem_523 v) j hj
    rw [aux_sym_5264 hy]
    exact hy
  refine ⟨{
    toWittListStruct := O
    line := line
    congr := ?_
    int := ?_
    fld_2058 := ?_
    fld_733 := ?_
    swap := ?_
    aux_sym_1635 := ?_
    aux_sym_4634 := ?_ }⟩
  · intro v v' j h0 h_step_51736 hu hj hc
    have hg := good v j h0 hu hj
    exact (aux_sym_5264 (y := line v j) ⟨hg.1, by rw [hg.2, h_step_2819 v v' j h0 h_step_51736 hc]⟩).symm
  · intro a j h0 ha hj
    exact aux_sym_5264 (base lim p m Ω κ X O a j h0 ha hj)
  · intro g v j h0 hu hj hg0 hgh
    exact (aux_sym_5264 (move p m Ω κ X O g v j _ h0 hg0 hgh (good v j h0 hu hj))).symm
  · intro a t v j ha h0 hu hj
    obtain ⟨y', hy', ht⟩ := aux_sym_2624 lim cancel h_step_23952 p m Ω κ X O a t v j _ ha h0 hj (good v j h0 hu hj)
    rw [aux_sym_5264 hy']
    exact ht
  · intro g i v j h0 hi hu hj hg
    obtain ⟨y, hy, hs⟩ := h_step_23694 i v hu h0 hi h0 hi j hj
    rw [aux_sym_5264 hy]
    exact hs g hg
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).1
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).2

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
