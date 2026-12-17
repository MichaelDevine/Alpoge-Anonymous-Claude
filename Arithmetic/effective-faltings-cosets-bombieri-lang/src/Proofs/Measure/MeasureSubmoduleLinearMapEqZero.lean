module

public import Proofs.Measure.MeasureZmodPrime24
import Proofs.Finset.FinsetIff

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p}

def zmodDef_244 (ι : ℕ ↪ ℕ) (i : ℕ) (φ : AuxNs781 p) : aux_sym_1797 → ({d : auxDef_270 p // aux_sym_5910 p i d ∧ φ d = 0} → ZMod p) :=
  fun ω d => aux_sym_198 p ι d.1 ω

namespace aux_sym_2444
theorem aux_le_lem_115 : 2 ≤ p := (Fact.out : p.Prime).two_le

theorem eq_of_finset_lem_29 [W.IsDense] {Γ : Type} {Z : aux_sym_1797 → Γ} {I J : Finset aux_sym_247} (aux_sym_5944 : DependsOn Z (I : Set aux_sym_247))
    (hd : Disjoint I J) : aux_sym_9505 W (aux_sym_352 Z (aux_sym_9859 J)) ⊞₂ finsetDef_215 W (I ∪ J) = aux_sym_9505 W Z ⊞₂ finsetDef_215 W I := by
  have aux_sym_5952 : DependsOn (aux_sym_9859 J) (J : Set aux_sym_247) := iff_of_finset_lem_54.2 le_rfl
  have aux_sym_2786 := of_finset_lem_244 (W := W) (I ∪ J)
  have par : ∀ {y : W.M.F}, AuxNs6681 (I ∪ J) y → aux_sym_10020.aux_sym_5591 (finsetDef_215 W (I ∪ J)) (aux_sym_9505 W (aux_sym_9859 (I ∪ J))) y := fun hy =>
    aux_sym_5591.symm ((aux_sym_2786.aux_sym_6701 _).1 hy.aux_sym_10934)
  rw [(aux_sym_9780 (of_finset_lem_76 aux_sym_5944 aux_sym_5952 hd)).1, aux_eq_lem_14088 hd]
  exact aux_sym_5591.aux_lem_58 ((aux_sym_7494 _ _).trans aux_sym_2786)
    (par (((aux_sym_9660 ⟨I, aux_sym_5944⟩).aux_sym_7447 aux_sym_5944).mono Finset.subset_union_left))
    (par (((aux_sym_9660 ⟨J, aux_sym_5952⟩).aux_sym_7447 aux_sym_5952).mono Finset.subset_union_right))

theorem eq_of_finset_lem_134 {g : auxDef_4947} {I : Finset aux_sym_247} (hg : Renaming g.1 I) : g • finsetDef_215 W I = finsetDef_215 W I :=
  (aux_sym_788.aux_eq_lem_13221 (B := ⟨g, I⟩) (B' := aux_sym_788.aux_decl_51 I) hg.eq_of_finset_lem_403.2).trans (one_smul _ _)

variable (ι : ℕ ↪ ℕ)
def aux_decl_51 (p : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset aux_sym_247 := s.image fun l => aux_sym_225 p (ι l)
def aux_sym_4531 (S : Set (auxDef_270 p)) : aux_sym_1797 → (S → ZMod p) := fun ω d => aux_sym_198 p ι d.1 ω
def hyp (s : Finset ℕ) (φ : AuxNs781 p) : Set (auxDef_270 p) := {d | d.support ⊆ s ∧ φ d = 0}
def AuxNs381 (s : Finset ℕ) (φ : AuxNs781 p) : Prop := ∀ l ∉ s, φ (Finsupp.single l 1) = 0
def finsetDef_401 (W : zmodPrimeDef_17 p) (ι : ℕ ↪ ℕ) (s : Finset ℕ) (φ : AuxNs781 p) : W.M.F :=
  aux_sym_9505 W (aux_sym_4531 ι (hyp s φ)) ⊞₂ finsetDef_215 W (aux_decl_51 p ι s)

theorem finset_finsupp_iff_lem {i : ℕ} {φ : AuxNs781 p} :
    AuxNs381 (Finset.range i) φ ↔ ∀ l, i ≤ l → φ (Finsupp.single l 1) = 0 := by simp [AuxNs381]

omit [Fact p.Prime] in
theorem eq_of_finset_lem_443 (s t : Finset ℕ) : aux_decl_51 p ι (s ∪ t) = aux_decl_51 p ι s ∪ aux_decl_51 p ι t := Finset.image_union _ _
omit [Fact p.Prime] in
theorem aux_lem_15025 {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (aux_decl_51 p ι s) (aux_decl_51 p ι t) :=
  (Finset.disjoint_image fun _ _ e => ι.injective (congrArg Prod.snd e)).2 h

theorem aux_lem_11449 (d : auxDef_270 p) (ω : aux_sym_1797) :
    aux_sym_198 p ι d ω = Finsupp.linearCombination (ZMod p) (fun l => aux_sym_271 p (ι l) ω) d := rfl
theorem aux_iff_lem_1797 {l : ℕ} {ω ω' : aux_sym_1797} : aux_sym_271 p l ω = aux_sym_271 p l ω' ↔ ω (aux_sym_225 p l) = ω' (aux_sym_225 p l) := by
  have h : Setoid.ker (aux_sym_271 p l) = aux_sym_3124 {aux_sym_225 p l} := aux_lem_19882 aux_le_lem_115 l
  simpa [AuxNs2836.aux_iff_lem_2007] using Setoid.ext_iff.1 h ω ω'
theorem iff_of_finset_lem_39 {s : Finset ℕ} {ω ω' : aux_sym_1797} :
    aux_sym_9859 (aux_decl_51 p ι s) ω = aux_sym_9859 (aux_decl_51 p ι s) ω' ↔ ∀ l ∈ s, aux_sym_271 p (ι l) ω = aux_sym_271 p (ι l) ω' := by
  simp only [aux_iff_lem_1797]
  exact AuxNs2836.aux_iff_lem_2007.trans Finset.forall_mem_image

variable {ι}
theorem aux_eq_lem_4840 {d : auxDef_270 p} {ω ω' : aux_sym_1797} (h : ∀ l ∈ d.support, aux_sym_271 p (ι l) ω = aux_sym_271 p (ι l) ω') :
    aux_sym_198 p ι d ω = aux_sym_198 p ι d ω' := Finsupp.sum_congr fun l hl => by rw [h l hl]
theorem of_finset_lem_188 {d : auxDef_270 p} {s : Finset ℕ} (h : d.support ⊆ s) :
    DependsOn (aux_sym_198 p ι d) (aux_decl_51 p ι s : Set aux_sym_247) := fun _ _ e => aux_eq_lem_4840 fun _ hl =>
  aux_iff_lem_1797.2 (e _ (Finset.mem_image_of_mem _ (h hl)))
theorem aux_lem_4491 (d : auxDef_270 p) : Loc (aux_sym_198 p ι d) := ⟨_, of_finset_lem_188 subset_rfl⟩
theorem of_finset_lem_374 (s : Finset ℕ) (φ : AuxNs781 p) : DependsOn (aux_sym_4531 ι (hyp s φ)) (aux_decl_51 p ι s : Set aux_sym_247) :=
  fun _ _ e => funext fun d => of_finset_lem_188 d.2.1 e
theorem eq_of_submodule_zmod_lem_5 {S : Set (auxDef_270 p)} {ω ω' : aux_sym_1797} (h : ∀ d ∈ S, aux_sym_198 p ι d ω = aux_sym_198 p ι d ω') {d : auxDef_270 p}
    (hd : d ∈ Submodule.span (ZMod p) S) : aux_sym_198 p ι d ω = aux_sym_198 p ι d ω' := by
  simp only [aux_lem_11449] at h ⊢
  exact LinearMap.eqOn_span h hd
theorem eq_of_submodule_zmod_lem_6 {S : Set (auxDef_270 p)} {d : auxDef_270 p} (hd : d ∈ S) (h : S ⊆ Submodule.span (ZMod p) {d}) :
    aux_sym_9505 W (aux_sym_4531 ι S) = aux_sym_9505 W (aux_sym_198 p ι d) :=
  aux_eq_lem_12077 (fun _ _ e => funext fun d' => eq_of_submodule_zmod_lem_5 (by simpa using e) (h d'.2))
    fun _ _ e => congrFun e ⟨d, hd⟩

theorem aux_lem_399 {φ : AuxNs781 p} {d : auxDef_270 p} (h : ∀ l ∈ d.support, φ (Finsupp.single l 1) = 0) : φ d = 0 := by
  rw [← d.sum_single, map_finsuppSum]
  refine Finset.sum_eq_zero fun l hl => ?_
  beta_reduce
  rw [← Finsupp.smul_single_one, φ.map_smul, h l hl, _root_.smul_zero]

theorem eq_of_finset_finsupp_lem {s t : Finset ℕ} {φ : AuxNs781 p} (h : ∀ l ∈ t, φ (Finsupp.single l 1) = 0) :
    aux_sym_9505 W (aux_sym_4531 ι (hyp (s ∪ t) φ)) = aux_sym_9505 W (aux_sym_352 (aux_sym_4531 ι (hyp s φ)) (aux_sym_9859 (aux_decl_51 p ι t))) := by
  refine aux_eq_lem_12077 (fun ω ω' e => funext fun d => ?_) fun ω ω' e => Prod.ext (funext fun d => ?_) ?_
  · obtain ⟨d, sub, ker⟩ := d
    have aux_sym_3399 : ∀ l ∈ (d.filter (· ∉ s)).support, l ∈ t := fun l hl => by
      rw [Finsupp.support_filter, Finset.mem_filter] at hl
      exact (Finset.mem_union.1 (sub hl.1)).resolve_left hl.2
    have sum := d.filter_add_filter_not (· ∈ s)
    have aux_sym_3679 : d.filter (· ∈ s) ∈ hyp s φ := by
      refine ⟨fun l hl => (Finset.mem_filter.1 hl).2, ?_⟩
      rwa [← sum, map_add, aux_lem_399 fun l hl => h l (aux_sym_3399 l hl), add_zero] at ker
    change aux_sym_198 p ι d ω = aux_sym_198 p ι d ω'
    rw [← sum, aux_lem_32335]
    exact congrArg₂ (· + ·) (congrFun (congrArg Prod.fst e) ⟨_, aux_sym_3679⟩)
      (aux_eq_lem_4840 fun l hl => (iff_of_finset_lem_39 ι).1 (congrArg Prod.snd e) l (aux_sym_3399 l hl))
  · exact congrFun e ⟨d.1, d.2.1.trans Finset.subset_union_left, d.2.2⟩
  · refine (iff_of_finset_lem_39 ι).2 fun l hl => ?_
    rw [← finsupp_eq_lem_8]
    exact congrFun e ⟨Finsupp.single l 1,
      Finsupp.support_single_subset.trans (by simp [hl]), h l hl⟩

theorem eq_of_finset_lem_301 (g : auxDef_4947) (s : Finset ℕ) (φ : AuxNs781 p) :
    g • finsetDef_401 W ι s φ = aux_sym_9505 W (aux_decl_574 g (aux_sym_4531 ι (hyp s φ))) ⊞₂ g • finsetDef_215 W (aux_decl_51 p ι s) := by
  rw [finsetDef_401, aux_sym_5795, aux_sym_7913 g ⟨_, of_finset_lem_374 s φ⟩]
theorem of_finset_lem_204 {d : auxDef_270 p} {s : Finset ℕ} (h : d.support ⊆ s) : AuxNs6681 (aux_decl_51 p ι s) (aux_sym_9505 W (aux_sym_198 p ι d)) :=
  (aux_sym_9660 (aux_lem_4491 d)).aux_sym_7447 (of_finset_lem_188 h)
theorem of_finset_lem_224 (s : Finset ℕ) (φ : AuxNs781 p) : AuxNs6681 (aux_decl_51 p ι s) (aux_sym_9505 W (aux_sym_4531 ι (hyp s φ))) :=
  (aux_sym_9660 ⟨_, of_finset_lem_374 s φ⟩).aux_sym_7447 (of_finset_lem_374 s φ)
theorem of_finset_lem_296 (I : Finset aux_sym_247) : AuxNs6681 I (finsetDef_215 W I) := of_finset_lem_247 (aux_sym_1917.aux_lem_19386 le_top)
theorem of_finset_lem_215 (I : Finset aux_sym_247) : AuxNs3846 (finsetDef_215 W I) := aux_lem_3602 ⟨I, aux_sym_1917.aux_lem_19386 le_top⟩
theorem of_finset_lem_371 (s : Finset ℕ) (φ : AuxNs781 p) : AuxNs6681 (aux_decl_51 p ι s) (finsetDef_401 W ι s φ) :=
  (of_finset_lem_31 _).1.box _ (of_finset_lem_224 s φ) _ (of_finset_lem_296 _)

variable [W.IsDense]
theorem of_finset_lem_177 (s : Finset ℕ) (φ : AuxNs781 p) : AuxNs3846 (finsetDef_401 W ι s φ) := by
  have top : DependsOn (aux_sym_9859 (aux_decl_51 p ι s)) (aux_decl_51 p ι s : Set aux_sym_247) := iff_of_finset_lem_54.2 le_rfl
  simpa [finsetDef_401] using (of_nnreal_lem_262 (of_finset_lem_244 (aux_decl_51 p ι s)) ⟨aux_lem_13361 ⟨_, top⟩, (aux_sym_9660 ⟨_, top⟩).aux_sym_6757 ⟨_, top⟩⟩
    ⟨of_finset_lem_215 _, _, of_finset_lem_296 _⟩ (aux_lem_13361 ⟨_, of_finset_lem_374 s φ⟩) (of_finset_lem_224 s φ).aux_sym_10934 1).2
theorem eq_of_finset_lem_99 {s t : Finset ℕ} {φ : AuxNs781 p} (hs : AuxNs381 s φ) (ht : AuxNs381 t φ) :
    finsetDef_401 W ι s φ = finsetDef_401 W ι t φ := by
  have aux_sym_6938 : ∀ {s : Finset ℕ} (t : Finset ℕ), AuxNs381 s φ → finsetDef_401 W ι (s ∪ t) φ = finsetDef_401 W ι s φ := fun {s} t hs => by
    rw [← Finset.union_sdiff_self_eq_union, finsetDef_401, eq_of_finset_finsupp_lem fun l hl => hs l (Finset.mem_sdiff.1 hl).2,
      eq_of_finset_lem_443, eq_of_finset_lem_29 (of_finset_lem_374 s φ) (aux_lem_15025 ι Finset.disjoint_sdiff), finsetDef_401]
  rw [← aux_sym_6938 t hs, ← aux_sym_6938 s ht, Finset.union_comm]
end aux_sym_2444

end aux_sym_4249.aux_sym_1256
