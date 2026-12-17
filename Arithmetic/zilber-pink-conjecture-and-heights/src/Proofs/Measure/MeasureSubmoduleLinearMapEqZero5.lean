module

public import Proofs.Measure.MeasureZmodPrime189

import Proofs.Finset.FinsetIff3

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_788 (aux_decl_51 aux_eq_lem_13221)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_eq_lem_12077 aux_sym_9780 AuxNs781 aux_sym_5910 AuxNs3846 AuxNs6681)
export _root_.aux_sym_4249.aux_sym_1256 (Loc of_nnreal_lem_262 aux_sym_9859 aux_sym_271 iff_of_finset_lem_54 aux_sym_9660)
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_198 aux_lem_32335 finsupp_eq_lem_8 aux_sym_7913 aux_lem_13361 aux_lem_3602)
export _root_.aux_sym_4249.aux_sym_1256 (of_finset_lem_76 of_finset_lem_247 finsetDef_215 aux_eq_lem_14088 aux_sym_225 of_finset_lem_244)
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_352)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_34
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_34 (aux_sym_7447)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_34
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p}

def zmodDef_244 (ι : ℕ ↪ ℕ) (i : ℕ) (φ : AuxNs781 p) : aux_sym_1797 → ({d : auxDef_270 p // aux_sym_5910 p i d ∧ φ d = 0} → ZMod p) :=
  fun ω d => aux_sym_198 p ι d.1 ω

namespace aux_sym_2444

private theorem of_finset_lem_314 {Γ : Type} {Z : aux_sym_1797 → Γ} {I : Finset aux_sym_247}
    (aux_sym_5944 : DependsOn Z (I : Set aux_sym_247)) : AuxNs6681 I (aux_sym_9505 W Z) :=
  aux_sym_34.aux_sym_7447 (aux_sym_9660 ⟨I, aux_sym_5944⟩) aux_sym_5944

theorem aux_le_lem_115 : 2 ≤ p := (Fact.out : p.Prime).two_le

theorem eq_of_finset_lem_29 [W.IsDense] {Γ : Type} {Z : aux_sym_1797 → Γ} {I J : Finset aux_sym_247}
    (aux_sym_5944 : DependsOn Z (I : Set aux_sym_247)) (hd : Disjoint I J) :
    aux_sym_9505 W (aux_sym_352 Z (aux_sym_9859 J)) ⊞₂ finsetDef_215 W (I ∪ J) = aux_sym_9505 W Z ⊞₂ finsetDef_215 W I := by
  have h_step_39332 := (iff_of_finset_lem_54.2 le_rfl : DependsOn (aux_sym_9859 J) (J : Set aux_sym_247))
  rw [(aux_sym_9780 (of_finset_lem_76 aux_sym_5944 h_step_39332 hd)).1, aux_eq_lem_14088 hd]
  exact aux_sym_6440.aux_sym_9799.aux_eq_lem_3409 (of_finset_lem_244 (W := W) (I ∪ J)).symm
    (of_finset_lem_314 (aux_sym_5944.mono (Finset.coe_subset.2 Finset.subset_union_left))).aux_sym_10934.symm
    (of_finset_lem_314 (h_step_39332.mono (Finset.coe_subset.2 Finset.subset_union_right))).aux_sym_10934.symm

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
    AuxNs381 (Finset.range i) φ ↔ ∀ l, i ≤ l → φ (Finsupp.single l 1) = 0 := by
  simp only [AuxNs381, Finset.mem_range, not_lt]

omit [Fact p.Prime] in
theorem eq_of_finset_lem_443 (s t : Finset ℕ) : aux_decl_51 p ι (s ∪ t) = aux_decl_51 p ι s ∪ aux_decl_51 p ι t :=
  Finset.image_union s t

omit [Fact p.Prime] in
theorem aux_lem_15025 {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (aux_decl_51 p ι s) (aux_decl_51 p ι t) :=
  (Finset.disjoint_image fun _ _ hab => ι.injective (congrArg Prod.snd hab)).2 h

theorem aux_lem_11449 (d : auxDef_270 p) (ω : aux_sym_1797) :
    aux_sym_198 p ι d ω = Finsupp.linearCombination (ZMod p) (fun l => aux_sym_271 p (ι l) ω) d := rfl

theorem aux_iff_lem_1797 {l : ℕ} {ω ω' : aux_sym_1797} :
    aux_sym_271 p l ω = aux_sym_271 p l ω' ↔ ω (aux_sym_225 p l) = ω' (aux_sym_225 p l) := by
  have hs : AuxClass.size (aux_sym_225 p l) = p := show p - 2 + 2 = p from Nat.sub_add_cancel aux_le_lem_115
  unfold aux_sym_271
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt_of_lt_of_eq (ω (aux_sym_225 p l)).isLt hs),
    Nat.mod_eq_of_lt (lt_of_lt_of_eq (ω' (aux_sym_225 p l)).isLt hs), Fin.val_inj]

theorem iff_of_finset_lem_39 {s : Finset ℕ} {ω ω' : aux_sym_1797} :
    aux_sym_9859 (aux_decl_51 p ι s) ω = aux_sym_9859 (aux_decl_51 p ι s) ω' ↔ ∀ l ∈ s, aux_sym_271 p (ι l) ω = aux_sym_271 p (ι l) ω' := by
  refine ⟨fun h l hl => aux_iff_lem_1797.2 (congrFun h ⟨_, Finset.mem_image_of_mem _ hl⟩), fun h => ?_⟩
  funext ⟨n, hn⟩
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
  exact aux_iff_lem_1797.1 (h l hl)

variable {ι}

theorem aux_eq_lem_4840 {d : auxDef_270 p} {ω ω' : aux_sym_1797}
    (h : ∀ l ∈ d.support, aux_sym_271 p (ι l) ω = aux_sym_271 p (ι l) ω') : aux_sym_198 p ι d ω = aux_sym_198 p ι d ω' :=
  Finsupp.sum_congr fun l hl => by rw [h l hl]

theorem of_finset_lem_188 {d : auxDef_270 p} {s : Finset ℕ} (h : d.support ⊆ s) :
    DependsOn (aux_sym_198 p ι d) (aux_decl_51 p ι s : Set aux_sym_247) := fun _ _ h' => aux_eq_lem_4840 fun _ hl =>
  aux_iff_lem_1797.2 (h' _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl))))

theorem aux_lem_4491 (d : auxDef_270 p) : Loc (aux_sym_198 p ι d) := ⟨_, of_finset_lem_188 (subset_refl _)⟩

theorem of_finset_lem_374 (s : Finset ℕ) (φ : AuxNs781 p) :
    DependsOn (aux_sym_4531 ι (hyp s φ)) (aux_decl_51 p ι s : Set aux_sym_247) :=
  fun _ _ h => funext fun d => of_finset_lem_188 d.2.1 h

theorem eq_of_submodule_zmod_lem_5 {S : Set (auxDef_270 p)} {ω ω' : aux_sym_1797} (h : ∀ d ∈ S, aux_sym_198 p ι d ω = aux_sym_198 p ι d ω')
    {d : auxDef_270 p} (hd : d ∈ Submodule.span (ZMod p) S) : aux_sym_198 p ι d ω = aux_sym_198 p ι d ω' := by
  rw [aux_lem_11449, aux_lem_11449]
  exact LinearMap.eqOn_span' (fun x hx => by rw [← aux_lem_11449, ← aux_lem_11449]; exact h x hx) hd

theorem eq_of_submodule_zmod_lem_6 {S : Set (auxDef_270 p)} {d : auxDef_270 p} (hd : d ∈ S)
    (h : S ⊆ Submodule.span (ZMod p) {d}) : aux_sym_9505 W (aux_sym_4531 ι S) = aux_sym_9505 W (aux_sym_198 p ι d) :=
  aux_eq_lem_12077 (fun _ _ hω => funext fun x => eq_of_submodule_zmod_lem_5 (S := {d}) (by simpa using hω) (h x.2))
    fun _ _ hω => congrFun hω ⟨d, hd⟩

theorem aux_lem_399 {φ : AuxNs781 p} {d : auxDef_270 p} (h : ∀ l ∈ d.support, φ (Finsupp.single l 1) = 0) :
    φ d = 0 := by
  rw [← Finsupp.sum_single d, map_finsuppSum]
  refine Finset.sum_eq_zero fun l hl => ?_
  show φ (Finsupp.single l (d l)) = 0
  rw [← Finsupp.smul_single_one, map_smul, h l hl, _root_.smul_zero]

theorem eq_of_finset_finsupp_lem {s t : Finset ℕ} {φ : AuxNs781 p} (h : ∀ l ∈ t, φ (Finsupp.single l 1) = 0) :
    aux_sym_9505 W (aux_sym_4531 ι (hyp (s ∪ t) φ)) = aux_sym_9505 W (aux_sym_352 (aux_sym_4531 ι (hyp s φ)) (aux_sym_9859 (aux_decl_51 p ι t))) := by
  apply aux_eq_lem_12077
  · intro ω ω' hω
    simp only [aux_sym_352, Prod.mk.injEq] at hω
    funext ⟨d, h_step_24447, h_step_42809⟩
    have hsplit := Finsupp.filter_add_filter_not d (· ∈ s)
    have hd₂ : (d.filter fun l => ¬ l ∈ s).support ⊆ t := fun l hl => by
      rw [Finsupp.support_filter, Finset.mem_filter] at hl
      exact (Finset.mem_union.1 (h_step_24447 hl.1)).resolve_left hl.2
    have hd₁ : d.filter (· ∈ s) ∈ hyp s φ := by
      refine ⟨fun l hl => by rw [Finsupp.support_filter, Finset.mem_filter] at hl; exact hl.2, ?_⟩
      have := congrArg φ hsplit
      rwa [map_add, aux_lem_399 fun l hl => h l (hd₂ hl), add_zero, h_step_42809] at this
    show aux_sym_198 p ι d ω = aux_sym_198 p ι d ω'
    rw [← hsplit, congrFun (aux_lem_32335 ι _ _) ω, congrFun (aux_lem_32335 ι _ _) ω']
    exact congr_arg₂ (· + ·) (congrFun hω.1 ⟨_, hd₁⟩)
      (aux_eq_lem_4840 fun l hl => (iff_of_finset_lem_39 ι).1 hω.2 l (hd₂ hl))
  · intro ω ω' hω
    simp only [aux_sym_352, Prod.mk.injEq]
    refine ⟨funext fun ⟨d, hds, h_step_42809⟩ => congrFun hω ⟨d, hds.trans Finset.subset_union_left, h_step_42809⟩,
      (iff_of_finset_lem_39 ι).2 fun l hl => ?_⟩
    have := congrFun hω ⟨_, Finsupp.support_single_subset.trans (by simp [hl]), h l hl⟩
    simpa only [aux_sym_4531, finsupp_eq_lem_8] using this

theorem eq_of_finset_lem_301 (g : auxDef_4947) (s : Finset ℕ) (φ : AuxNs781 p) :
    g • finsetDef_401 W ι s φ = aux_sym_9505 W (aux_decl_574 g (aux_sym_4531 ι (hyp s φ))) ⊞₂ g • finsetDef_215 W (aux_decl_51 p ι s) := by
  rw [finsetDef_401, aux_sym_5795, aux_sym_7913 g ⟨_, of_finset_lem_374 s φ⟩]

theorem of_finset_lem_204 {d : auxDef_270 p} {s : Finset ℕ} (h : d.support ⊆ s) :
    AuxNs6681 (aux_decl_51 p ι s) (aux_sym_9505 W (aux_sym_198 p ι d)) := of_finset_lem_314 (of_finset_lem_188 h)

theorem of_finset_lem_224 (s : Finset ℕ) (φ : AuxNs781 p) :
    AuxNs6681 (aux_decl_51 p ι s) (aux_sym_9505 W (aux_sym_4531 ι (hyp s φ))) := of_finset_lem_314 (of_finset_lem_374 s φ)

theorem of_finset_lem_296 (I : Finset aux_sym_247) : AuxNs6681 I (finsetDef_215 W I) :=
  of_finset_lem_247 (aux_sym_1917.aux_lem_19386 le_top)

theorem of_finset_lem_215 (I : Finset aux_sym_247) : AuxNs3846 (finsetDef_215 W I) := aux_lem_3602 ⟨I, aux_sym_1917.aux_lem_19386 le_top⟩

theorem of_finset_lem_371 (s : Finset ℕ) (φ : AuxNs781 p) : AuxNs6681 (aux_decl_51 p ι s) (finsetDef_401 W ι s φ) := by
  intro g I' hg hdis
  rw [finsetDef_401, aux_sym_5795, of_finset_lem_224 s φ g I' hg hdis, of_finset_lem_296 _ g I' hg hdis]

variable [W.IsDense]

theorem of_finset_lem_177 (s : Finset ℕ) (φ : AuxNs781 p) : AuxNs3846 (finsetDef_401 W ι s φ) := by
  set I := aux_decl_51 p ι s
  have hI := (iff_of_finset_lem_54.2 le_rfl : DependsOn (aux_sym_9859 I) (I : Set aux_sym_247))
  simpa [finsetDef_401] using (of_nnreal_lem_262 (of_finset_lem_244 (W := W) I) ⟨aux_lem_13361 ⟨I, hI⟩, I, of_finset_lem_314 hI⟩
    ⟨of_finset_lem_215 I, I, of_finset_lem_296 I⟩ (aux_lem_13361 ⟨_, of_finset_lem_374 s φ⟩)
    (of_finset_lem_224 s φ).aux_sym_10934 1).2

theorem eq_of_finset_lem_99 {s t : Finset ℕ} {φ : AuxNs781 p} (hs : AuxNs381 s φ) (ht : AuxNs381 t φ) :
    finsetDef_401 W ι s φ = finsetDef_401 W ι t φ := by
  have key : ∀ {s t : Finset ℕ}, AuxNs381 s φ → finsetDef_401 W ι (s ∪ t) φ = finsetDef_401 W ι s φ := fun hs => by
    rw [← Finset.union_sdiff_self_eq_union, finsetDef_401, finsetDef_401,
      eq_of_finset_finsupp_lem fun l hl => hs l (Finset.mem_sdiff.1 hl).2, eq_of_finset_lem_443,
      eq_of_finset_lem_29 (of_finset_lem_374 _ φ) (aux_lem_15025 ι Finset.disjoint_sdiff)]
  rw [← key (t := t) hs, Finset.union_comm, key ht]

end aux_sym_2444

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
