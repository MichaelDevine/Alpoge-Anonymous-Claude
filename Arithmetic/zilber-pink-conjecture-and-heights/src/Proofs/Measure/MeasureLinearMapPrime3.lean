module

public import Proofs.Measure.MeasureSubmoduleZmod10

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_788 (aux_sym_191)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

namespace aux_sym_7945
open _root_.aux_sym_4249.aux_sym_1256.aux_sym_7945

private def finsetDef_134 (D : AuxNs413 W) (η l : ℝ) (G : aux_sym_6687 W j) (g : aux_sym_2902 p j) (i : ℕ) (t : Finset ℕ) :
    W.M.F :=
  (aux_sym_4518 t (fun a => aux_sym_283 G (a ≠ i) (aux_sym_9634 (aux_sym_53 g a))) ⊞₂ aux_sym_4518 t fun a => aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 1 a))) ⊞₂
    finsetDef_215 W (finsetDef_354 (p ^ (j + 1)) aux_sym_5913 t)

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j}
  (hG : aux_sym_8606 D η l j G) {g : aux_sym_2902 p j} {i : ℕ} {t : Finset ℕ}

include h hG

private theorem aux_ne_lem_149 (hi : i ∈ t) (hsupp : ∀ m, (aux_sym_53 g m).support ⊆ {m, i}) :
    aux_sym_34 (aux_sym_9859 (finsetDef_354 (p ^ (j + 1)) aux_sym_5913 t)) (aux_sym_4518 t fun m => aux_sym_283 G (m ≠ i) (aux_sym_9634 (aux_sym_53 g m))) ∧
      aux_sym_34 (aux_sym_9859 (finsetDef_354 (p ^ (j + 1)) aux_sym_5913 t)) (aux_sym_4518 t fun m => aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) m))) :=
  ⟨(of_finset_lem_62 h hG g t (fun m => m ≠ i) fun m hm =>
      (hsupp m).trans (Finset.insert_subset hm (Finset.singleton_subset_iff.2 hi))).2,
    (of_finset_lem_149 h hG (1 : aux_sym_2902 p j) t (t := t) fun m hm =>
      Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hm)).2⟩

private theorem aux_eq_lem_8980 (hi : i ∈ t) (hsupp : ∀ m, (aux_sym_53 g m).support ⊆ {m, i}) {a : ℕ}
    (ha : a ∉ t) (hfr : aux_sym_53 g a = aux_sym_253 a) : finsetDef_134 D η l G g i (insert a t) = finsetDef_134 D η l G g i t := by
  have hai : a ≠ i := fun e => ha (e ▸ hi)
  obtain ⟨h_step_327, h_step_11520⟩ := aux_ne_lem_149 h hG hi hsupp
  have h_step_36029 : AuxNs2909 (aux_sym_9634 (aux_sym_253 a : aux_sym_7019 p j)) := by simpa [aux_sym_53] using aux_lem_5230 (1 : aux_sym_2902 p j) a
  have h_step_39879 : aux_sym_9505 W (aux_sym_9634 (aux_sym_253 a : aux_sym_7019 p j)) = aux_sym_9505 W (aux_sym_9859 {aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 a)}) := by
    have e := aux_eq_lem_5095 (W := W) aux_sym_5913 (1 : aux_sym_2902 p j) a
    rwa [show auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) a = aux_sym_788.aux_decl_51 {aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 a)} by
      unfold auxDef_9214 aux_sym_788.aux_decl_51; rw [map_one], eq_of_finset_lem_440, eq_comm] at e
  have hdis : Disjoint (finsetDef_354 (p ^ (j + 1)) aux_sym_5913 t) {aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 a)} := by
    rw [Finset.disjoint_singleton_right, finsetDef_354, Finset.mem_image]
    rintro ⟨m, hm, e⟩
    exact ha ((aux_sym_5913.injective (by simpa [aux_sym_225] using congrArg Prod.snd e) : m = a) ▸ hm)
  have hsub : finsetDef_354 (p ^ (j + 1)) aux_sym_5913 t ⊆ finsetDef_354 (p ^ (j + 1)) aux_sym_5913 (insert a t) :=
    Finset.image_subset_image (Finset.subset_insert a t)
  have hf := hG.aux_sym_7143 h
  unfold finsetDef_134
  rw [(of_finset_lem_392 h hG g (insert a t) (fun m => m ≠ i)).aux_lem_218 ha, aux_eq_lem_13372 G hai, hfr,
    (aux_lem_18019 (aux_lem_21082 (1 : aux_sym_2902 p j) (insert a t))
      fun m _ => aux_lem_26642 h hG (aux_lem_5230 1 m)).aux_lem_218 ha, show aux_sym_53 (1 : aux_sym_2902 p j) a = aux_sym_253 a from rfl,
    aux_eq_lem_14088 hdis,
    show finsetDef_354 (p ^ (j + 1)) aux_sym_5913 t ∪ {aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 a)} = finsetDef_354 (p ^ (j + 1)) aux_sym_5913 (insert a t) by
      rw [finsetDef_354, finsetDef_354, Finset.image_insert, Finset.union_comm, ← Finset.insert_eq],
    eq_of_finset_lem_124 ((of_finset_lem_31 _).1.box _ ((h_step_327.aux_sym_7447 (of_finset_lem_354 _)).mono hsub) _
      ((h_step_11520.aux_sym_7447 (of_finset_lem_354 _)).mono hsub)) (by
      rw [← h_step_39879]
      exact (aux_lem_8376.eqv.aux_sym_35 h_step_36029).aux_sym_7447 (of_zmod_finset_lem_24 aux_sym_5913 (Finsupp.support_single_subset.trans
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a t)))))]
  congr 1
  rw [(dist_eq_lem_155 (aux_lem_32902 ha) (hf.aux_sym_3123 _ h_step_36029) (aux_lem_26642 h hG h_step_36029).1
      (by rw [hG.aux_sym_5057 h h_step_36029]; exact aux_lem_8376.aux_sym_3123 _ h_step_36029)
      (hf.eqv.aux_sym_35 h_step_36029) (aux_lem_26642 h hG h_step_36029).2 h_step_327 h_step_11520).2.2, hG.aux_sym_5057 h h_step_36029, h_step_39879, aux_sym_7494]

private theorem eq_of_finset_lem_276 (hi : i ∈ t) (hsupp : ∀ m, (aux_sym_53 g m).support ⊆ {m, i})
    (hoff : ∀ m ∉ t, aux_sym_53 g m = aux_sym_253 m) (u : Finset ℕ) (hu : Disjoint u t) :
    finsetDef_134 D η l G g i (t ∪ u) = finsetDef_134 D η l G g i t := by
  induction u using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert a u ha ih =>
    have hat : a ∉ t := Finset.disjoint_left.1 hu (Finset.mem_insert_self a u)
    rw [Finset.union_insert, aux_eq_lem_8980 h hG (Finset.mem_union_left u hi) hsupp
      (fun hm => (Finset.mem_union.1 hm).elim hat ha) (hoff a hat),
      ih (Finset.disjoint_of_subset_left (Finset.subset_insert a u) hu)]

private theorem eq_of_linear_map_finset_lem_2 {φ : AuxNs781 p} (hi : i ∈ t) (hsupp : ∀ m, (aux_sym_53 g m).support ⊆ {m, i})
    (hoff : ∀ m ∉ t, aux_sym_53 g m = aux_sym_253 m)
    (aux_sym_5150 : ∀ d, t ⊆ Finset.range d →
      AuxNs464 g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ aux_sym_7833 p d))
    {d : ℕ} (ht : t ⊆ Finset.range d) : linearMapDef_22 D η l G 1 φ d = finsetDef_134 D η l G g i t := by
  have hz : aux_sym_3952 G (LinearMap.ker φ ⊓ aux_sym_7833 p d) d =
      aux_sym_4518 (Finset.range d) fun a => aux_sym_283 G (a ≠ i) (aux_sym_9634 (aux_sym_53 g a)) := by
    rw [aux_eq_lem_9755 h hG (aux_sym_5150 d ht), finset_eq_lem_14]
    refine aux_eq_lem_11186 fun m hm => ?_
    by_cases e : m = i
    · rw [aux_eq_lem_297 G (by simp [e]), aux_eq_lem_297 G (by simp [e])]
    · rw [aux_eq_lem_13372 G (Finset.mem_erase.2 ⟨e, hm⟩), aux_eq_lem_13372 G e]
  have hy : linearMapDef_22 D η l G 1 φ d = finsetDef_134 D η l G g i (Finset.range d) := by
    show aux_sym_3952 G _ d ⊞₂ (_ ⊞₂ _) = _
    rw [eq_of_finset_lem_124 (of_submodule_zmod_lem_2 h hG inf_le_right)
      ((aux_ne_lem_149 h hG (ht hi) hsupp).2.aux_sym_7447 (of_finset_lem_354 _)), hz]
    rfl
  rw [hy, ← Finset.union_sdiff_of_subset ht, eq_of_finset_lem_276 h hG hi hsupp hoff _ Finset.sdiff_disjoint]

end aux_sym_7945

open aux_sym_7945

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j}
  (hG : aux_sym_8606 D η l j G) {d : ℕ}

include h hG

variable {φ : AuxNs781 p} (hφ : AuxNs5229 p φ)

include hφ

theorem eq_of_finsupp_lem_7 (hd : ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0) :
    aux_sym_1399 D η l G φ = linearMapDef_22 D η l G 1 φ d := by
  obtain ⟨g, i, t, hi, ht, hoff, -, hsupp, aux_sym_5150⟩ := linear_map_finset_iff_lem (j := j) hφ
  have key : ∀ e, (∀ i, e ≤ i → φ (Finsupp.single i 1) = 0) →
      linearMapDef_22 D η l G 1 φ e = finsetDef_134 D η l G g i t := fun e he => eq_of_linear_map_finset_lem_2 h hG hi hsupp hoff aux_sym_5150
    fun m hm => Finset.mem_range.2 (lt_of_not_ge fun hle => (ht m).1 hm (he m hle))
  have hex : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 := ⟨d, hd⟩
  rw [aux_sym_1399, dite_eq_left_of_eq_true (eq_true hex), key _ hex.choose_spec, key d hd]

theorem finset_finsupp_eq_zero_lem : AuxNs3846 (aux_sym_1399 D η l G φ) ∧ ∀ s : Finset ℕ, (∀ i ∉ s, φ (Finsupp.single i 1) = 0) →
    AuxNs6681 (s.image fun i => aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 i)) (aux_sym_1399 D η l G φ) := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 hφ.2
  obtain ⟨g, i, t, hi, ht, hoff, -, hsupp, aux_sym_5150⟩ := linear_map_finset_iff_lem (j := j) hφ
  have htd : t ⊆ Finset.range d :=
    fun m hm => Finset.mem_range.2 (lt_of_not_ge fun hle => (ht m).1 hm (hd m hle))
  rw [eq_of_finsupp_lem_7 h hG hφ hd]
  refine ⟨?_, fun s hs => ?_⟩
  · have aux_sym_6589 := finset_ne_zero_lem_13 h hG (aux_lem_851 d : AuxNs4788.AuxStruct101 (1 : aux_sym_2902 p j) d)
    have hK : LinearMap.ker φ ⊓ aux_sym_7833 p d ≤ aux_sym_7833 p d := inf_le_right
    have := (of_nnreal_lem_262 aux_sym_6589.1 ⟨(aux_le_lem_4179 h hG le_rfl).1, _, of_submodule_zmod_lem_2 h hG le_rfl⟩
      ⟨aux_sym_6589.2.1, _, aux_sym_6589.2.2.1⟩ (aux_le_lem_4179 h hG hK).1 (aux_sym_6589.2.2.2.1 _ d hK le_rfl) 1).2
    rwa [one_smul] at this
  · obtain ⟨h_step_327, h_step_11520⟩ := aux_sym_7945.aux_ne_lem_149 h hG hi hsupp
    have hc := (of_finset_lem_31 (X := W.M.F) (finsetDef_354 (p ^ (j + 1)) aux_sym_5913 t)).1
    rw [eq_of_linear_map_finset_lem_2 h hG hi hsupp hoff aux_sym_5150 htd]
    exact (hc.box _ (hc.box _ (h_step_327.aux_sym_7447 (of_finset_lem_354 _)) _ (h_step_11520.aux_sym_7447 (of_finset_lem_354 _))) _
      (aux_sym_2444.of_finset_lem_296 _)).mono
      (Finset.image_subset_image fun m hm => not_not.1 fun hms => (ht m).1 hm (hs m hms))

theorem eventually_filter_eq_zero_lem : ∀ᶠ d in atTop, aux_sym_6129 (aux_sym_1152 G d) (aux_sym_1399 D η l G φ) = 0 := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  rw [eq_of_finsupp_lem_7 h hG hφ fun i hi => hd₀ i (hd.trans hi)]
  have aux_sym_6589 := finset_ne_zero_lem_13 h hG (aux_lem_851 d : AuxNs4788.AuxStruct101 (1 : aux_sym_2902 p j) d)
  have h_step_24308 : aux_sym_6440.AuxNs5301 (aux_sym_4576 G d) (finsetDef_52 D η l (1 : aux_sym_2902 p j) d) (aux_sym_1152 G d) := by
    rw [← aux_eq_lem_12005 h hG]; exact aux_sym_6589.2.2.2.1 ⊥ d bot_le le_rfl
  have hp := aux_sym_6589.1.aux_iff_lem_232.1 h_step_24308
  unfold aux_sym_10020.aux_sym_5591 at hp
  show aux_sym_6129 (aux_sym_1152 G d) (aux_sym_3952 G _ d ⊞₂ finsetDef_52 D η l (1 : aux_sym_2902 p j) d) = 0
  rw [aux_sym_6589.1.symm.aux_lem_27896 (aux_sym_6589.2.2.2.1 _ d inf_le_right le_rfl).symm h_step_24308.symm, ← hp, aux_sym_4576, ← aux_eq_lem_12005 h hG,
    (finrank_submodule_eq_lem_12 h hG bot_le inf_le_right).1, (finrank_submodule_eq_lem_12 h hG bot_le le_rfl).1, bot_inf_eq, bot_inf_eq]

omit hφ in
theorem finsupp_lem_69 (i : ℕ) : aux_sym_1399 D η l G (Finsupp.lapply i) =
    G.up (j + 1) (aux_sym_9634 (aux_sym_253 i)) ⊞₂ (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_253 i)) ⊞₂ (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).aux_sym_191 W) := by
  have hφ : AuxNs5229 p (Finsupp.lapply i : AuxNs781 p) :=
    ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single i 1),
      eventually_atTop.2 ⟨i + 1, fun n hn => by simp [e, show n ≠ i by omega]⟩⟩
  obtain ⟨g, i', t, hi', ht, hoff, hfr, hsupp, aux_sym_5150⟩ := linear_map_finset_iff_lem (j := j) hφ
  obtain rfl : t = {i} := by
    ext m; rw [ht m, Finset.mem_singleton]; simp [Finsupp.single_apply, eq_comm]
  obtain rfl : i = i' := (Finset.mem_singleton.1 hi').symm
  rw [eq_of_finsupp_lem_7 h hG hφ (d := i + 1) fun n hn => by simp [show n ≠ i by omega],
    eq_of_linear_map_finset_lem_2 h hG hi' hsupp hoff aux_sym_5150
      (Finset.singleton_subset_iff.2 (Finset.self_mem_range_succ i))]
  have hU : AuxNs2909 (aux_sym_9634 (aux_sym_253 i : aux_sym_7019 p j)) := by simpa [aux_sym_53] using aux_lem_5230 (1 : aux_sym_2902 p j) i
  have h_step_32633 : DependsOn (aux_sym_9634 (aux_sym_253 i : aux_sym_7019 p j)) (finsetDef_354 (p ^ (j + 1)) aux_sym_5913 {i} : Set aux_sym_247) :=
    of_zmod_finset_lem_24 aux_sym_5913 Finsupp.support_single_subset
  rw [show (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).aux_sym_191 W = finsetDef_215 W (finsetDef_354 (p ^ (j + 1)) aux_sym_5913 {i}) by
      rw [aux_sym_788.aux_sym_191, auxDef_9214, map_one, one_smul, finsetDef_354, Finset.image_singleton],
    eq_of_finset_lem_124 ((hG.zmod_lt_lem_8 h j.le_succ).1.eqv.aux_sym_35 hU |>.aux_sym_7447 h_step_32633)
      ((aux_lem_26642 h hG hU).2.aux_sym_7447 h_step_32633),
    finsetDef_134, aux_eq_lem_1467, aux_eq_lem_1467, aux_eq_lem_297 G (not_not.2 rfl), hfr]
  rfl

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
