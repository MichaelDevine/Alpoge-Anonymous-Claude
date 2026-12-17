module

public import Proofs.Measure.MeasureSubmoduleZmod4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

namespace aux_sym_7945
private def finsetDef_134 (D : AuxNs413 W) (η l : ℝ) (G : aux_sym_6687 W j) (g : aux_sym_2902 p j) (i : ℕ) (t : Finset ℕ) : W.M.F :=
  (aux_sym_4518 t (fun a => aux_sym_283 G (a ≠ i) (aux_sym_9634 (aux_sym_53 g a))) ⊞₂ aux_sym_4518 t fun a => aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 1 a))) ⊞₂
    finsetDef_215 W (finsetDef_354 (p ^ (j + 1)) aux_sym_5913 t)

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G) {g : aux_sym_2902 p j}
  {i : ℕ} {t : Finset ℕ}
include h hG
private theorem aux_lem_17847 (hg : ∀ a, (aux_sym_53 g a).support ⊆ {a, i}) (hi : i ∈ t) :
    aux_sym_34 (aux_sym_9859 (finsetDef_354 (p ^ (j + 1)) aux_sym_5913 t)) (aux_sym_4518 t fun a => aux_sym_283 G (a ≠ i) (aux_sym_9634 (aux_sym_53 g a))) ∧
      aux_sym_34 (aux_sym_9859 (finsetDef_354 (p ^ (j + 1)) aux_sym_5913 t)) (aux_sym_4518 t fun a => aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 1 a))) :=
  ⟨(of_finset_lem_62 h hG g t _ fun a ha => (hg a).trans (Finset.insert_subset ha (by simpa using hi))).2,
    (of_finset_lem_149 h hG 1 t fun _ ha => Finsupp.support_single_subset.trans (by simpa using ha)).2⟩
private theorem aux_lem_7806 (hg : ∀ a, (aux_sym_53 g a).support ⊆ {a, i}) (hi : i ∈ t) :
    AuxNs6681 (finsetDef_354 (p ^ (j + 1)) aux_sym_5913 t) (finsetDef_134 D η l G g i t) :=
  have cone := (of_finset_lem_31 (X := W.M.F) (finsetDef_354 (p ^ (j + 1)) aux_sym_5913 t)).1
  cone.box _ (cone.box _ ((aux_lem_17847 h hG hg hi).1.aux_sym_7447 (of_finset_lem_354 _)) _
    ((aux_lem_17847 h hG hg hi).2.aux_sym_7447 (of_finset_lem_354 _))) _ (eq_of_finset_lem_362 (W := W) _ ▸ iff_of_finset_lem_63.1 (aux_sym_788.aux_lem_7423 _).2)
private theorem aux_eq_lem_8980 (hg : ∀ a, (aux_sym_53 g a).support ⊆ {a, i}) (hi : i ∈ t) {a : ℕ} (ha : a ∉ t)
    (e : aux_sym_53 g a = aux_sym_253 a) : finsetDef_134 D η l G g i (insert a t) = finsetDef_134 D η l G g i t := by
  obtain ⟨f₁, f₂⟩ := aux_lem_17847 h hG hg hi
  have u : AuxNs2909 (aux_sym_9634 (aux_sym_253 a : aux_sym_7019 p j)) := aux_lem_5230 1 a
  have h_step_38134 := of_zmod_lem_240 h hG u
  have flat : AuxNs3828 (insert a t) fun a => aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_53 1 a)) :=
    aux_lem_18019 (Z := fun a => aux_sym_9634 (aux_sym_53 1 a)) (aux_lem_21082 1 _) fun a _ => aux_lem_26642 h hG (aux_lem_5230 1 a)
  have top : aux_sym_9505 W (aux_sym_9634 (aux_sym_253 a : aux_sym_7019 p j)) = aux_sym_9505 W (aux_sym_9859 (finsetDef_354 (p ^ (j + 1)) aux_sym_5913 {a})) := by
    rw [eq_of_finset_lem_65, aux_eq_lem_1467, aux_sym_9634, finsupp_eq_lem_8, ← (aux_lem_19882 (aux_le_lem_115 p j) _).top, eq_of_finset_lem_440]
  have names : finsetDef_354 (p ^ (j + 1)) aux_sym_5913 (insert a t) = finsetDef_354 (p ^ (j + 1)) aux_sym_5913 t ∪ finsetDef_354 (p ^ (j + 1)) aux_sym_5913 {a} := by
    rw [← Finset.image_union, Finset.union_comm, ← Finset.insert_eq]
  have h_step_6862 := (((aux_lem_5172 _).1.box _ f₁ _ f₂).aux_sym_7447 (of_finset_lem_354 _)).mono (names.ge.trans' Finset.subset_union_left)
  have h_step_24966 := ((aux_sym_9660 (W := W) ⟨_, of_finset_lem_354 _⟩).aux_sym_7447 (of_finset_lem_354 _)).mono
    (names.ge.trans' Finset.subset_union_right)
  rw [finsetDef_134, finsetDef_134, (of_finset_lem_392 h hG g _ (· ≠ i)).aux_lem_218 ha, flat.aux_lem_218 ha,
    aux_eq_lem_13372 G (c := a ≠ i) fun e => ha (e ▸ hi), e,
    show aux_sym_53 (1 : aux_sym_2902 p j) a = aux_sym_253 a from rfl,
    (dist_eq_lem_155 (aux_lem_32902 ha) h_step_38134.aux_sym_3123 h_step_38134.aux_sym_4151 h_step_38134.box h_step_38134.fix h_step_38134.fix' f₁ f₂).2.2, hG.aux_sym_5057 h u, top,
    aux_sym_7494 (aux_sym_9505 W _), ← eq_of_finset_lem_124 h_step_6862 h_step_24966, names, ← aux_eq_lem_14088 (of_finset_lem_106 (by simpa using ha))]
private theorem eq_of_finset_lem_429 (hg : ∀ a, (aux_sym_53 g a).support ⊆ {a, i}) (hi : i ∈ t) (e : ∀ a ∉ t, aux_sym_53 g a = aux_sym_253 a)
    {t' : Finset ℕ} (ht : t ⊆ t') : finsetDef_134 D η l G g i t' = finsetDef_134 D η l G g i t := by
  rw [← Finset.union_eq_right.2 ht]
  clear ht
  induction t' using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert a r _ ih =>
    rw [Finset.union_insert]
    by_cases ha : a ∈ t ∪ r
    · rw [Finset.insert_eq_of_mem ha, ih]
    · rw [aux_eq_lem_8980 h hG hg (Finset.mem_union_left r hi) ha (e a fun ha' => ha (Finset.mem_union_left r ha')), ih]

private theorem finset_finsupp_iff_lem_2 {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) : ∃ (g : aux_sym_2902 p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ a, a ∈ t ↔ φ (Finsupp.single a 1) ≠ 0) ∧ aux_sym_53 g i = aux_sym_253 i ∧ (∀ a, (aux_sym_53 g a).support ⊆ {a, i}) ∧
    ∀ d, (∀ a, d ≤ a → φ (Finsupp.single a 1) = 0) → linearMapDef_22 D η l G 1 φ d = finsetDef_134 D η l G g i t := by
  obtain ⟨g, i, t, hi, ht, off, self, supp, ad⟩ := linear_map_finset_iff_lem (j := j) hφ
  refine ⟨g, i, t, hi, ht, self, supp, fun d hd => ?_⟩
  have sub : t ⊆ Finset.range d := fun a ha => Finset.mem_range.2 (lt_of_not_ge fun hda => (ht a).1 ha (hd a hda))
  have z : aux_sym_3952 G (LinearMap.ker φ ⊓ aux_sym_7833 p d) d = aux_sym_4518 (Finset.range d) fun a => aux_sym_283 G (a ≠ i) (aux_sym_9634 (aux_sym_53 g a)) :=
    (aux_eq_lem_9755 h hG (ad d sub)).trans (aux_eq_lem_11186 fun a ha => if_congr (by simp [ha]) rfl rfl)
  obtain ⟨f₁, f₂⟩ := aux_lem_17847 h hG supp (sub hi)
  rw [← eq_of_finset_lem_429 h hG supp hi off sub, linearMapDef_22, z, finsetDef_52, finsetDef_134]
  exact eq_of_finset_lem_124 (f₁.aux_sym_7447 (of_finset_lem_354 _)) (f₂.aux_sym_7447 (of_finset_lem_354 _))
end aux_sym_7945
open aux_sym_7945

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G) {d : ℕ}
include h hG
variable {φ : AuxNs781 p} (hφ : AuxNs5229 p φ)
include hφ
theorem eq_of_finsupp_lem_7 (hd : ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0) : aux_sym_1399 D η l G φ = linearMapDef_22 D η l G 1 φ d := by
  obtain ⟨g, i, t, -, -, -, -, e⟩ := finset_finsupp_iff_lem_2 h hG hφ
  have ex : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 := ⟨d, hd⟩
  rw [aux_sym_1399, dite_eq_left ex, e _ ex.choose_spec, e d hd]
theorem finset_finsupp_eq_zero_lem : AuxNs3846 (aux_sym_1399 D η l G φ) ∧ ∀ s : Finset ℕ, (∀ i ∉ s, φ (Finsupp.single i 1) = 0) →
    AuxNs6681 (s.image fun i => aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 i)) (aux_sym_1399 D η l G φ) := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 hφ.2
  rw [eq_of_finsupp_lem_7 h hG hφ hd]
  refine ⟨?_, fun s hs => ?_⟩
  · obtain ⟨aux_sym_2786, aux_sym_3123, on, aux_sym_10934, -⟩ := finset_ne_zero_lem_13 h hG (aux_lem_851 d)
    simpa [linearMapDef_22] using (of_nnreal_lem_262 aux_sym_2786 ⟨(aux_le_lem_4179 h hG le_rfl).1, _, of_submodule_zmod_lem_2 h hG le_rfl⟩ ⟨aux_sym_3123, _, on⟩
      (aux_le_lem_4179 h hG inf_le_right).1 (aux_sym_10934 (LinearMap.ker φ ⊓ aux_sym_7833 p d) d inf_le_right le_rfl) 1).2
  · obtain ⟨g, i, t, hi, ht, -, supp, e⟩ := finset_finsupp_iff_lem_2 h hG hφ
    rw [e d hd]
    exact (aux_lem_7806 h hG supp hi).mono (Finset.image_subset_image fun a ha => not_not.1 (mt (hs a) ((ht a).1 ha)))
theorem eventually_filter_eq_zero_lem : ∀ᶠ d in atTop, aux_sym_6129 (aux_sym_1152 G d) (aux_sym_1399 D η l G φ) = 0 := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  obtain ⟨aux_sym_2786, -, -, aux_sym_10934, -⟩ := finset_ne_zero_lem_13 h hG (aux_lem_851 d)
  have par : ∀ AuxStruct50 ≤ aux_sym_7833 p d, aux_sym_10020.aux_sym_5591 (finsetDef_52 D η l 1 d) (aux_sym_4576 G d) (aux_sym_3952 G AuxStruct50 d) := fun AuxStruct50 hB =>
    aux_sym_10020.aux_sym_5591.symm ((aux_sym_2786.aux_sym_6701 _).1 (aux_sym_10934 AuxStruct50 d hB le_rfl))
  have bot := par ⊥ bot_le
  rw [eq_of_finsupp_lem_7 h hG hφ fun i hi => hd₀ i (hd.trans hi), linearMapDef_22, ← aux_eq_lem_12005 h hG,
    aux_sym_10020.aux_sym_5591.aux_lem_27896 ((aux_sym_7494 _ _).trans aux_sym_2786) (par _ inf_le_right) bot, (finrank_submodule_eq_lem_12 h hG bot_le inf_le_right).1]
  rw [aux_sym_10020.aux_sym_5591, aux_sym_4576, (finrank_submodule_eq_lem_12 h hG bot_le le_rfl).1] at bot
  rw [bot_inf_eq] at bot ⊢
  linarith
omit hφ in
theorem finsupp_lem_69 (i : ℕ) : aux_sym_1399 D η l G (Finsupp.lapply i) =
    G.up (j + 1) (aux_sym_9634 (aux_sym_253 i)) ⊞₂ (aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_253 i)) ⊞₂ (auxDef_9214 aux_sym_5913 (1 : aux_sym_2902 p j) i).aux_sym_191 W) := by
  have val : ∀ a, (Finsupp.lapply i : AuxNs781 p) (Finsupp.single a 1) ≠ 0 ↔ a = i := fun a => by
    simp [Finsupp.single_apply]
  have aux_sym_3399 : ∀ a, i + 1 ≤ a → (Finsupp.lapply i : AuxNs781 p) (Finsupp.single a 1) = 0 := fun a ha =>
    not_not.1 (mt (val a).1 (by omega))
  have hφ : AuxNs5229 p (Finsupp.lapply i) :=
    ⟨fun e => (val i).2 rfl (by rw [e, LinearMap.zero_apply]), eventually_atTop.2 ⟨i + 1, aux_sym_3399⟩⟩
  obtain ⟨g, i', t, hi, ht, self, supp, e⟩ := finset_finsupp_iff_lem_2 h hG hφ
  obtain rfl : i' = i := (val i').1 ((ht i').1 hi)
  obtain rfl : t = {i'} := Finset.ext fun a => by rw [ht, val, Finset.mem_singleton]
  obtain ⟨f₁, f₂⟩ := aux_lem_17847 h hG supp hi
  rw [eq_of_finsupp_lem_7 h hG hφ aux_sym_3399, e _ aux_sym_3399, finsetDef_134, ← eq_of_finset_lem_124 (f₁.aux_sym_7447 (of_finset_lem_354 _)) (f₂.aux_sym_7447 (of_finset_lem_354 _)),
    aux_eq_lem_1467, aux_eq_lem_1467, aux_eq_lem_297 G (by simp), self, finsetDef_354, Finset.image_singleton, aux_sym_788.aux_sym_191, auxDef_9214, map_one,
    one_smul]
  rfl

end aux_sym_4249.aux_sym_1256
