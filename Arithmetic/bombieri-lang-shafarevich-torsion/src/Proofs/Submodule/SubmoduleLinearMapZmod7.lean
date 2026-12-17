module

public import Proofs.Measure.MeasureIntegralLinearMapDefs
public import Proofs.LinearMap.LinearMapZmodPrimeEq2
import Proofs.Finset.FinsetIff

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs6342
open aux_sym_10020
variable {p : ℕ} [hp : Fact p.Prime] {i : ℕ} {u u' : ℕ ↪ ℕ}

abbrev all : ℕ ↪ ℕ := Function.Embedding.refl ℕ
def aux_sym_9758 (g : AuxNs6406 p) : auxDef_4947 := aux_sym_7793 p all g
theorem aux_eq_lem_12698 (g : AuxNs6406 p) (d : auxDef_270 p) : aux_decl_574 (aux_sym_9758 g) (aux_sym_198 p all d) = aux_sym_198 p all (g.1 d) :=
  eq_of_zmod_lem_98 all hp.out.two_le g d

theorem aux_sym_1222 {d : auxDef_270 p} (h : aux_sym_5910 p i d) : d ∈ Submodule.span (ZMod p) (e p '' Set.Iio i) := by
  have : d ∈ Finsupp.supported (ZMod p) (ZMod p) (Set.Iio i) := fun l hl => Finset.mem_range.1 (h hl)
  rwa [Finsupp.supported_eq_span_single] at this
theorem of_zmod_lem_165 {g : AuxNs6406 p} (hg : AuxNs4788.AuxStruct101 (R := ZMod p) g i) {d : auxDef_270 p} (h : aux_sym_5910 p i d) : aux_sym_5910 p i (g.1 d) := by
  have : Submodule.span (ZMod p) (e p '' Set.Iio i) ≤
      (Finsupp.supported (ZMod p) (ZMod p) (Finset.range i)).comap g.1.toLinearMap :=
    Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hg.2 l hl)
  exact this (aux_sym_1222 h)

structure AuxNs339 (i : ℕ) (u u' : ℕ ↪ ℕ) where
  σ : Equiv.Perm ℕ
  fin : ∀ᶠ n in atTop, σ n = n
  eq : ∀ m < i, σ (u m) = u' m
theorem AuxNs339.aux_nonempty_lem (i : ℕ) (u u' : ℕ ↪ ℕ) : Nonempty (AuxNs339 i u u') := by
  induction i with
  | zero => exact ⟨1, .of_forall fun _ => rfl, by simp⟩
  | succ i ih =>
    obtain ⟨c⟩ := ih
    refine ⟨Equiv.swap (c.σ (u i)) (u' i) * c.σ, (c.fin.and (eventually_filter_eq_lem_16 (c.σ (u i)) (u' i))).mono fun n hn => ?_,
      fun m hm => ?_⟩
    · rw [Equiv.Perm.mul_apply, hn.1, hn.2]
    · rcases (Nat.lt_succ_iff.1 hm).eq_or_lt with rfl | hm
      · exact Equiv.swap_apply_left _ _
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simpa using hm.ne)
          (by rw [c.eq m hm]; simpa using hm.ne), c.eq m hm]
def AuxNs339.aux_sym_8265 (c : AuxNs339 i u u') (p : ℕ) [Fact p.Prime] : AuxNs6406 p := aux_sym_4116 c.σ c.fin
theorem AuxNs339.aux_sym_2514 (c : AuxNs339 i u u') (n : ℕ) : (c.aux_sym_8265 p).1 (e p n) = e p (c.σ n) := aux_eq_lem_8944 _ _ n
theorem AuxNs339.aux_eq_lem_10727 (c : AuxNs339 i u u') {d : auxDef_270 p} (h : aux_sym_5910 p i d) : (c.aux_sym_8265 p).1 (aux_sym_2184 u d) = aux_sym_2184 u' d :=
  LinearMap.eqOn_span' (f := (c.aux_sym_8265 p).1.toLinearMap ∘ₗ aux_sym_2184 u) (g := aux_sym_2184 u')
    (by rintro _ ⟨m, hm, rfl⟩; simp [c.aux_sym_2514, c.eq m hm]) (aux_sym_1222 h)
theorem aux_eq_zero_lem_2012 {φ : AuxNs781 p} (h : ∀ l, i ≤ l → φ (e p l) = 0) {n : ℕ} (hn : ∀ m < i, u m ≠ n) :
    aux_decl_995 u φ (e p n) = 0 := by
  by_cases h' : n ∈ Set.range u
  · obtain ⟨m, rfl⟩ := h'
    rw [← aux_eq_lem_5739, aux_eq_lem_7573, h m (not_lt.1 fun hm => hn m hm rfl)]
  · exact aux_eq_zero_lem_157 φ h'
theorem AuxNs339.aux_eq_lem_13468 (c : AuxNs339 i u u') {φ : AuxNs781 p} (h : ∀ l, i ≤ l → φ (e p l) = 0) :
    aux_decl_593 (c.aux_sym_8265 p) (aux_decl_995 u φ) = aux_decl_995 u' φ := aux_lem_26423 fun n => by
  obtain ⟨n, rfl⟩ := c.σ.surjective n
  have : aux_decl_593 (c.aux_sym_8265 p) (aux_decl_995 u φ) (e p (c.σ n)) = aux_decl_995 u φ (e p n) := by simp [← c.aux_sym_2514]
  rw [this]
  by_cases hn : ∃ m < i, u m = n
  · obtain ⟨m, hm, rfl⟩ := hn
    rw [c.eq m hm, ← aux_eq_lem_5739, ← aux_eq_lem_5739, aux_eq_lem_7573, aux_eq_lem_7573]
  · rw [aux_eq_zero_lem_2012 h (by simpa using hn), aux_eq_zero_lem_2012 h fun m hm e => hn ⟨m, hm, ?_⟩]
    exact c.σ.injective ((c.eq m hm).trans e)

omit hp in
theorem aux_injective_lem_115 : Function.Injective (aux_sym_225 p) := fun _ _ e => congrArg Prod.snd e
theorem of_finset_lem_176 (S : Finset ℕ) (ω ω' : aux_sym_1797) :
    aux_sym_3124 (S.image (aux_sym_225 p)) ω ω' ↔ ∀ l ∈ S, aux_sym_271 p l ω = aux_sym_271 p l ω' := by
  rw [AuxNs2836.aux_iff_lem_2007, Finset.forall_mem_image]
  refine forall₂_congr fun l _ => ?_
  have : Setoid.ker (aux_sym_271 p l) = aux_sym_3124 {aux_sym_225 p l} := aux_lem_19882 hp.out.two_le l
  rw [← Setoid.ker_def, this, AuxNs2836.aux_iff_lem_2007]
  simp
theorem AuxNs339.eq_of_finset_lem_403 (c : AuxNs339 i u u') (S : Finset ℕ) :
    (aux_sym_3124 (S.image (aux_sym_225 p))).move (aux_sym_9758 (c.aux_sym_8265 p)).1 = aux_sym_3124 ((S.image c.σ).image (aux_sym_225 p)) := by
  have coord : ∀ l ω, aux_sym_271 p l ((aux_sym_9758 (c.aux_sym_8265 p)).1.symm ω) = aux_sym_271 p (c.σ l) ω := fun l ω => by
    have := congrFun (aux_eq_lem_12698 (c.aux_sym_8265 p) (e p l)) ω
    rwa [c.aux_sym_2514, e, e, finsupp_eq_lem_8, finsupp_eq_lem_8] at this
  ext ω ω'
  simp only [AuxNs2836.aux_iff_lem_1832, of_finset_lem_176, Finset.forall_mem_image, coord]
theorem AuxNs339.aux_sym_3615 (c : AuxNs339 i u u') (S : Finset ℕ) :
    (aux_sym_90 (S.image (aux_sym_225 p))).move (aux_sym_9758 (c.aux_sym_8265 p)).1 = aux_sym_90 ((S.image c.σ).image (aux_sym_225 p)) := by
  obtain ⟨n, hn, hS⟩ := ((AuxNs4788.eventually_filter_lem_39 (R := ZMod p) (c.aux_sym_8265 p)).and
    (tendsto_finset_range.eventually_ge_atTop S)).exists
  have aux_sym_9758 : Renaming (aux_sym_9758 (c.aux_sym_8265 p)).1 ((Finset.range n).image (aux_sym_225 p)) := of_zmod_lem_116 all hp.out.two_le hn
  have keep : (Finset.range n).image c.σ = Finset.range n := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun l hl => ?_)
      (Finset.card_image_of_injective _ c.σ.injective).ge
    have := hn.2 l (Finset.mem_range.1 hl)
    rw [← e, c.aux_sym_2514] at this
    exact this (by simp [e])
  have split : ∀ S ⊆ Finset.range n, aux_sym_90 (S.image (aux_sym_225 p)) =
      aux_sym_3124 ((Finset.range n \ S).image (aux_sym_225 p)) ⊓ aux_sym_90 ((Finset.range n).image (aux_sym_225 p)) := fun S hS => by
    rw [← eq_of_finset_lem_94, ← Finset.image_sdiff _ _ aux_injective_lem_115, Finset.sdiff_sdiff_eq_self hS]
  rw [split S hS, split _ ((Finset.image_subset_image hS).trans keep.le), aux_sym_384.aux_eq_lem_387, aux_sym_9758.eq_of_finset_lem_403.2, c.eq_of_finset_lem_403,
    Finset.image_sdiff _ _ c.σ.injective, keep]
theorem AuxNs339.move (c : AuxNs339 i u u') : (aux_sym_3124 (finsetDef_233 p u i)).move (aux_sym_9758 (c.aux_sym_8265 p)).1 = aux_sym_3124 (finsetDef_233 p u' i) ∧
    (aux_sym_90 (finsetDef_233 p u i)).move (aux_sym_9758 (c.aux_sym_8265 p)).1 = aux_sym_90 (finsetDef_233 p u' i) := by
  have aux_sym_4418 : ∀ u : ℕ ↪ ℕ, finsetDef_233 p u i = ((Finset.range i).image u).image (aux_sym_225 p) := fun u => by
    rw [Finset.image_image]; rfl
  have : ((Finset.range i).image u).image c.σ = (Finset.range i).image u' := by
    rw [Finset.image_image]
    exact Finset.image_congr fun m hm => c.eq m (Finset.mem_range.1 hm)
  rw [aux_sym_4418, aux_sym_4418, ← this]
  exact ⟨c.eq_of_finset_lem_403 _, c.aux_sym_3615 _⟩
omit hp in
theorem aux_lem_23406 (h : Disjoint (Set.range u) (Set.range u')) : Disjoint (finsetDef_233 p u i) (finsetDef_233 p u' i) := by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
  exact Set.disjoint_left.1 h ⟨m, rfl⟩ ⟨m', aux_injective_lem_115 e⟩

theorem aux_lem_22160 (ι : ℕ ↪ ℕ) {d : auxDef_270 p} (hd : d ≠ 0) : AuxNs2909 (aux_sym_198 p ι d) :=
  (of_lin_indep_zmod_lem_2 ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd)).comp
    (aux_lem_18682 (Equiv.funUnique Unit _))
theorem aux_lem_31338 (ι : ℕ ↪ ℕ) (φ : AuxNs781 p) : DependsOn (zmodDef_244 ι i φ) (finsetDef_233 p ι i : Set aux_sym_247) :=
  fun _ _ h => funext fun d => of_zmod_finset_lem_26 ι d.2.1 h

theorem eq_of_finset_lem_270 {K : Type} [Field K] {W : AuxStruct53 K} {Y : aux_sym_384 aux_sym_247} {I : Finset aux_sym_247} (h : Y.aux_sym_7508 I) :
    W.F (.aux_sym_8411 Y I) = W.F (.F Y) ⊞₂ finsetDef_215 W I := by
  have on := aux_sym_1917.aux_lem_19386 h
  have lift : (aux_sym_1917.aux_sym_8411 Y I).lift ((1 : ℝ≥0) : ℝ) I = .F Y := by
    funext t
    simp only [aux_sym_1917.lift, aux_sym_1917.aux_decl_158, aux_sym_1917.aux_sym_8411, aux_sym_1917.F, NNReal.coe_one, tsub_le_iff_right, neg_add_cancel, zero_add]
    split_ifs
    · rw [bot_sup_eq]
      refine le_bot_iff.1 fun a b e => funext fun n => ?_
      by_cases hn : n ∈ I
      exacts [AuxNs2836.aux_iff_lem_2007.1 e.1 n hn, AuxNs2836.aux_sym_8342.1 e.2 n hn]
    · refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
      have aux_sym_3679 : aux_sym_3124 I a fun n => if n ∈ I then a n else b n := AuxNs2836.aux_iff_lem_2007.2 fun n hn => (ite_eq_left hn).symm
      exact (Y ⊓ aux_sym_90 I ⊔ aux_sym_3124 I).trans' (le_sup_right (a := Y ⊓ aux_sym_90 I) aux_sym_3679) (le_sup_left (b := aux_sym_3124 I)
        ⟨Y.trans' (Y.symm' (h aux_sym_3679)) e, AuxNs2836.aux_sym_8342.2 fun n hn => ite_eq_right hn⟩)
    · exact top_sup_eq _
  have aux_sym_10934 := W.of_finset_lem_40 on (aux_sym_1917.aux_lem_14245 (I := ∅)) (Finset.disjoint_empty_right I)
  rw [aux_sym_1917.aux_sym_627, (W.of_finset_lem_219 I).aux_sym_6701] at aux_sym_10934
  rw [← lift, W.lift 1 I _ on, one_smul, aux_sym_7494 (W.F (.F _))]
  exact (aux_sym_5591.aux_lem_114 (W.of_finset_lem_219 I) aux_sym_10934).symm

variable {W : zmodPrimeDef_17 p} (D : AuxNs413 W)
theorem aux_eq_lem_782 {d : auxDef_270 p} (hd : d ≠ 0) : (D.B all).F 1 d = aux_sym_9505 W (aux_sym_198 p all d) :=
  (D.link all 1 d (aux_sym_5666.const 1) hd).trans (D.one _ (aux_lem_22160 all hd))
theorem aux_lem_24201 (g : AuxNs6406 p) {d : auxDef_270 p} (hd : d ≠ 0) : aux_sym_9758 g • (D.B all).F 1 d = (D.B all).F 1 (g.1 d) := by
  rw [aux_eq_lem_782 D hd, aux_eq_lem_782 D (by simpa using hd), aux_sym_7913 _ (aux_lem_22160 all hd).1, aux_eq_lem_12698]
theorem aux_eq_lem_9604 (g : AuxNs6406 p) {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) :
    aux_sym_9758 g • (D.B all).H 1 φ = (D.B all).H 1 (aux_decl_593 g φ) := by
  obtain ⟨n, ⟨hg, hg'⟩, h₁, h₂⟩ := (((AuxNs4788.eventually_filter_lem_39 (R := ZMod p) g).and (AuxNs4788.eventually_filter_lem_39 (R := ZMod p) g⁻¹)).and
    ((eventually_forall_ge_atTop.2 hφ.2).and (eventually_forall_ge_atTop.2 (hφ.aux_decl_593 g).2))).exists
  have aux_sym_9758 : Renaming (aux_sym_9758 g).1 (finsetDef_233 p all n) := of_zmod_lem_116 all hp.out.two_le hg
  have neg : AuxNs6342.aux_sym_9758 g • finsetDef_215 W (finsetDef_233 p all n) = finsetDef_215 W (finsetDef_233 p all n) :=
    (aux_sym_788.aux_eq_lem_13221 (B := ⟨_, _⟩) (B' := .aux_decl_51 _) aux_sym_9758.eq_of_finset_lem_403.2).trans (one_smul _ _)
  have val : ∀ ω d, aux_decl_574 (AuxNs6342.aux_sym_9758 g) (zmodDef_244 all n φ) ω d = aux_sym_198 p all (g.1 d) ω := fun ω d =>
    congrFun (aux_eq_lem_12698 g d) ω
  rw [D.finsupp_fld all φ n h₁ hφ.1, D.finsupp_fld all _ n h₂ (hφ.aux_decl_593 g).1, aux_sym_5795, neg, aux_sym_7913 _ ⟨_, aux_lem_31338 all φ⟩]
  refine congrArg (· ⊞₂ _) (aux_eq_lem_12077 (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun d => ?_)
  · rw [val, val]
    exact congrFun h ⟨g.1 d, of_zmod_lem_165 hg d.2.1, by simpa using d.2.2⟩
  · have := congrFun h ⟨g.1.symm d, of_zmod_lem_165 hg' d.2.1, d.2.2⟩
    rwa [val, val, LinearEquiv.apply_symm_apply] at this

structure AuxNs5856 (i : ℕ) (y : (ℕ ↪ ℕ) → W.M.F) : Prop where
  aux_sym_8746 : ∃ x : aux_sym_1917 aux_sym_247, x.AuxNs6217 (finsetDef_233 p all i) ∧ W.F x = y all
  carry : ∀ u u' (c : AuxNs339 i u u'), aux_sym_9758 (c.aux_sym_8265 p) • y u = y u'
theorem AuxNs5856.aux_eq_lem_6926 {y : (ℕ ↪ ℕ) → W.M.F} (h : AuxNs5856 i y) (u : ℕ ↪ ℕ) :
    ∃ x : aux_sym_1917 aux_sym_247, x.AuxNs6217 (finsetDef_233 p u i) ∧ W.F x = y u := by
  obtain ⟨x, on, hx⟩ := h.aux_sym_8746
  obtain ⟨c⟩ := AuxNs339.aux_nonempty_lem i all u
  exact ⟨_, on.move c.move.1 c.move.2, by rw [← aux_eq_lem_8788 _ ⟨_, on⟩, hx, h.carry]⟩

theorem eventually_filter_lem_26 {d : auxDef_270 p} (hd : d ≠ 0) : ∀ᶠ i in atTop, AuxNs5856 i fun u => (D.B all).F 1 (aux_sym_2184 u d) := by
  filter_upwards [tendsto_finset_range.eventually_ge_atTop d.support] with i hi
  refine ⟨⟨_, aux_sym_1917.aux_lem_28911 (iff_of_finset_lem_54.1 (of_zmod_finset_lem_26 all hi)), ?_⟩, fun u u' c => ?_⟩
  · rw [show aux_sym_2184 all d = d from Finsupp.mapDomain_id, aux_eq_lem_782 D hd, aux_sym_9505]
  · rw [aux_lem_24201 D _ (aux_ne_zero_lem_704 hd), c.aux_eq_lem_10727 hi]
theorem eventually_filter_lem_14 {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) : ∀ᶠ i in atTop, AuxNs5856 i fun u => (D.B all).H 1 (aux_decl_995 u φ) := by
  filter_upwards [eventually_forall_ge_atTop.2 hφ.2] with i hi
  refine ⟨⟨_, aux_sym_1917.aux_lem_19386 (iff_of_finset_lem_54.1 (aux_lem_31338 all φ)), ?_⟩, fun u u' c => ?_⟩
  · have : aux_decl_995 all φ = φ := aux_lem_26423 fun n => (congrArg _ (aux_eq_lem_5739 all n).symm).trans (aux_eq_lem_7573 all φ _)
    rw [this, D.finsupp_fld all φ i hi hφ.1, eq_of_finset_lem_270 (iff_of_finset_lem_54.1 (aux_lem_31338 all φ)), aux_sym_9505]
  · rw [aux_eq_lem_9604 D _ (hφ.aux_decl_995 u), c.aux_eq_lem_13468 hi]

end aux_sym_4249.aux_sym_1256.AuxNs6342
