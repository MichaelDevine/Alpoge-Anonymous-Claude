module

public import Proofs.Topology.DetEventuallyFilterLe
public import Proofs.Matrix.MatrixTendstoEventually4

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5422

variable {I I' J : Finset auxDef_9505} {ι κ : Type} [Fintype ι] [Fintype κ] {F : Flat}

def val (F : Flat) (I : Finset auxDef_9505) (b : κ → Tag (aux_sym_1917 auxDef_9505)) (a : ι → Tag (aux_sym_1917 auxDef_9505)) (m : Matrix κ ι ℚ)
    (j : ℕ) : ℝ :=
  (aux_sym_5631 1 (fun k => (aux_sym_10296 I j (b k).c).up (-(b k).h)) (fun i => (aux_sym_10296 I j (a i).c).up (a i).h) m).ex F 1

theorem aux_sym_2936 : (aux_sym_265 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

private theorem aux_eq_lem_14785 {A B : Type} (e : aux_sym_340 A) (f : aux_sym_340 B) (c : ℝ) : (e.mul f).up c = (e.up c).mul f := by
  simp only [aux_sym_340.mul, aux_sym_340.up]
  congr 1
  ring

private theorem aux_le_lem_2957 {u v : ℝ} (h : ∀ η > (1 : ℝ), u ≤ η * v) : u ≤ v := by
  have : Tendsto (fun η : ℝ => η * v) (𝓝[>] 1) (𝓝 (1 * v)) :=
    (tendsto_id.mul_const v).mono_left nhdsWithin_le_nhds
  rw [one_mul] at this
  exact ge_of_tendsto this (eventually_nhdsWithin_of_forall h)

private theorem matrix_tendsto_of_finset_lem (I' : Finset auxDef_9505) {b : κ → Tag (aux_sym_1917 auxDef_9505)} {a : ι → Tag (aux_sym_1917 auxDef_9505)}
    {m : Matrix κ ι ℚ} {v : ℝ} (h : Tendsto (val F I b a m) aux_sym_265 (𝓝 v)) :
    Tendsto (fun j => (aux_sym_5631 1 (fun k : κ × Unit => ((aux_sym_10296 I j (b k.1).c).mul (aux_sym_10296 I' j .aux_sym_256)).up (-(b k.1).h))
      (fun i : ι × Unit => ((aux_sym_10296 I j (a i.1).c).mul (aux_sym_10296 I' j .aux_sym_256)).up (a i.1).h)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))).ex F 1) aux_sym_265 (𝓝 v) := by
  let R : ℕ → ℝ := fun j => ∑ k, (aux_sym_10296 I j (b k).c).aux_sym_6549 + ∑ i, (aux_sym_10296 I j (a i).c).aux_sym_6549
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum univ fun k _ => tendsto_nhds_of_finset_lem_9 I (b k).c).add
      (tendsto_finsetSum univ fun i _ => tendsto_nhds_of_finset_lem_9 I (a i).c)
  have aux_sym_10764 := h.mul ((((hR.mono_left aux_sym_2936).const_mul 7).mul_const
    (Real.log (Fintype.card (ι × Unit)) + Real.log (Fintype.card (κ × Unit)))).div_const 1).rexp
  simp only [mul_zero, zero_mul, zero_div, Real.exp_zero, mul_one v] at aux_sym_10764
  have key : ∀ᶠ j in (aux_sym_265 : Filter ℕ), max #I #I' ≤ j := (eventually_ge_atTop _).filter_mono aux_sym_2936
  have both : ∀ᶠ j in (aux_sym_265 : Filter ℕ), _ := key.mono fun j hj => by
    have := aux_sym_8238.aux_nonempty_lem (max_le_iff.1 hj).1
    have := aux_sym_8238.aux_nonempty_lem (max_le_iff.1 hj).2
    have hb : 0 ≤ ∑ k, (aux_sym_10296 I j (b k).c).aux_sym_6549 := sum_nonneg fun _ _ => aux_sym_340.aux_le_lem_8747 _
    have ha : 0 ≤ ∑ i, (aux_sym_10296 I j (a i).c).aux_sym_6549 := sum_nonneg fun _ _ => aux_sym_340.aux_le_lem_8747 _
    have hp : (aux_sym_340.aux_decl_189 (aux_sym_8238 I' j)).aux_sym_6549 ≤ R j := (aux_eq_zero_lem_1255 _).trans_le (add_nonneg hb ha)
    have H := of_matrix_lem_338 F (s := 1) (R := R j) one_pos (fun k => (aux_sym_10296 I j (b k).c).up (-(b k).h))
      (fun i => (aux_sym_10296 I j (a i).c).up (a i).h) m (fun _ : Unit => aux_sym_340.aux_decl_189 (aux_sym_8238 I' j))
      (fun _ : Unit => aux_sym_340.aux_decl_189 _) 1 (add_nonneg hb ha)
      (fun k => (single_le_sum (f := fun k => (aux_sym_10296 I j (b k).c).aux_sym_6549) (fun _ _ => aux_sym_340.aux_le_lem_8747 _)
        (mem_univ k)).trans (le_add_of_nonneg_right ha))
      (fun i => (single_le_sum (f := fun i => (aux_sym_10296 I j (a i).c).aux_sym_6549) (fun _ _ => aux_sym_340.aux_le_lem_8747 _)
        (mem_univ i)).trans (le_add_of_nonneg_left hb)) (fun _ => hp) fun _ => hp
    simp only [aux_eq_lem_8255, aux_eq_lem_7942 F zero_le_one, mul_one] at H
    exact H
  simp only [aux_eq_lem_14785]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h aux_sym_10764 (both.mono fun j hj => hj.1.trans ?_)
    (both.mono fun j hj => le_trans ?_ (hj.2.trans_eq (by simp only [val, Fintype.card_prod])))
  · exact aux_sym_10314.aux_sym_7606.aux_lem_7908 F (of_matrix_lem_235 (fun _ => (aux_sym_340.aux_sym_7606.aux_sym_169 _).mul aux_lem_11482.2)
      (fun _ => (aux_sym_340.aux_sym_7606.aux_sym_169 _).mul aux_lem_11482.2) _) one_pos
  · exact aux_sym_10314.aux_sym_7606.aux_lem_7908 F (of_matrix_lem_235 (fun _ => (aux_sym_340.aux_sym_7606.aux_sym_169 _).mul aux_lem_11482.1)
      (fun _ => (aux_sym_340.aux_sym_7606.aux_sym_169 _).mul aux_lem_11482.1) _) one_pos

private theorem eq_of_matrix_tendsto_lem (hd : Disjoint I I') {b : κ → Tag (aux_sym_1917 auxDef_9505)} {a : ι → Tag (aux_sym_1917 auxDef_9505)}
    {m : Matrix κ ι ℚ} (hb : ∀ k, AuxNs2717 I (b k).c) (ha : ∀ i, AuxNs2717 I (a i).c) {v v' : ℝ}
    (h : Tendsto (val F I b a m) aux_sym_265 (𝓝 v))
    (h' : Tendsto (val F (I ∪ I') (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) aux_sym_265 (𝓝 v')) : v' = v := by
  have hQ := matrix_tendsto_of_finset_lem I' h
  have cover := fun η (hη : 1 < η) => (eventually_filter_of_matrix_lem F hd (fun k : κ × Unit => ⟨((b k.1).c, .aux_sym_256), (b k.1).h⟩)
    (fun i : ι × Unit => ⟨((a i.1).c, .aux_sym_256), (a i.1).h⟩) (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))
    (fun k => ⟨hb k.1, of_finset_lem_146 I'⟩) (fun i => ⟨ha i.1, of_finset_lem_146 I'⟩) hη).filter_mono aux_sym_2936
  simp only [(aux_sym_627 _).1] at cover
  exact le_antisymm
    (aux_le_lem_2957 fun η hη => le_of_tendsto_of_tendsto h' (hQ.const_mul η) ((cover η hη).mono fun _ H => H.1))
    (aux_le_lem_2957 fun η hη => le_of_tendsto_of_tendsto hQ (h'.const_mul η) ((cover η hη).mono fun _ H => H.2))

set_option warn.classDefReducibility false in
open Classical in
def finsetDef_104 (I : Finset auxDef_9505) (x : aux_sym_1917 auxDef_9505) : aux_sym_1917 auxDef_9505 := if AuxNs2717 I x then x else .aux_sym_256

theorem of_finset_lem_29 (I : Finset auxDef_9505) (x : aux_sym_1917 auxDef_9505) : AuxNs2717 I (finsetDef_104 I x) := by
  unfold finsetDef_104
  split_ifs with h
  exacts [h, of_finset_lem_146 I]

theorem aux_eq_lem_7507 {x : aux_sym_1917 auxDef_9505} (h : AuxNs2717 I x) : finsetDef_104 I x = x := by classical exact ite_eq_left h

structure AuxNs1746 (F : Flat) (I : Finset auxDef_9505) (r : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)) : Prop where
  lim : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (aux_sym_1917 auxDef_9505)) (a : ι → Tag (aux_sym_1917 auxDef_9505))
    (m : Matrix κ ι ℚ), Tendsto (val F I (Tag.map (finsetDef_104 I) ∘ b) (Tag.map (finsetDef_104 I) ∘ a) m) aux_sym_265 (𝓝 (r.N b a m))

theorem exists_of_finset_lem_10 (F : Flat) (I : Finset auxDef_9505) : ∃ r, AuxNs1746 F I r ∧ r.AuxNs4561 := by
  have hs : AuxNs641 (aux_sym_265 : Filter ℕ) fun c j => aux_sym_10296 I j (finsetDef_104 I c) := fun c =>
    (tendsto_nhds_of_finset_lem_9 I _).mono_left aux_sym_2936
  obtain ⟨r, hr, hr'⟩ := exists_of_eventually_filter_lem_4 F aux_sym_265 one_pos _ _ hs hs fun c k =>
    (eventually_filter_le_lem_7 F (of_finset_lem_29 I c) (of_finset_lem_29 I k) one_pos).imp fun _ h => h.filter_mono aux_sym_2936
  refine ⟨r, ⟨fun b a m => ?_⟩, hr'⟩
  have := hr b a m
  simp only [one_mul] at this
  exact this

omit [Fintype ι] in
private theorem aux_eq_lem_1604 {a : ι → Tag (aux_sym_1917 auxDef_9505)} (ha : ∀ i, AuxNs2717 I (a i).c) : Tag.map (finsetDef_104 I) ∘ a = a :=
  funext fun i => Tag.ext (aux_eq_lem_7507 (ha i)) rfl

theorem AuxNs1746.tendsto_nhds_lem_8 {r} (h : AuxNs1746 F I r) {b : κ → Tag (aux_sym_1917 auxDef_9505)} {a : ι → Tag (aux_sym_1917 auxDef_9505)}
    (hb : ∀ k, AuxNs2717 I (b k).c) (ha : ∀ i, AuxNs2717 I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) aux_sym_265 (𝓝 (r.N b a m)) := by
  have := h.lim b a m
  rwa [aux_eq_lem_1604 hb, aux_eq_lem_1604 ha] at this

theorem AuxNs1746.tendsto_nhds_of_matrix_lem_13 {r} (h : AuxNs1746 F J r) (aux_sym_5952 : I ⊆ J) {b : κ → Tag (aux_sym_1917 auxDef_9505)}
    {a : ι → Tag (aux_sym_1917 auxDef_9505)} (hb : ∀ k, AuxNs2717 I (b k).c) (ha : ∀ i, AuxNs2717 I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) aux_sym_265 (𝓝 (r.N b a m)) := by
  obtain ⟨r', hr', -⟩ := exists_of_finset_lem_10 F I
  obtain ⟨I', hd, rfl⟩ : ∃ I', Disjoint I I' ∧ I ∪ I' = J := ⟨J \ I, disjoint_sdiff, union_sdiff_of_subset aux_sym_5952⟩
  have hm : Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ) =
      m.submatrix (Equiv.prodPUnit κ) (Equiv.prodPUnit ι) := by
    ext k i
    simp
  have H := h.tendsto_nhds_lem_8 (b := fun k : κ × Unit => b k.1) (a := fun i : ι × Unit => a i.1)
    (fun k => (hb k.1).mono aux_sym_5952) (fun i => (ha i.1).mono aux_sym_5952) (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))
  have H' : r.N (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ)) = r.N b a m :=
    hm ▸ r.aux_sym_89 b a m (Equiv.prodPUnit ι) (Equiv.prodPUnit κ)
  rw [← H', eq_of_matrix_tendsto_lem hd hb ha (hr'.tendsto_nhds_lem_8 hb ha m) H]
  exact hr'.tendsto_nhds_lem_8 hb ha m

private theorem aux_eq_lem_11644 (x : aux_sym_1917 auxDef_9505) : ∃ I x', AuxNs2717 I x' ∧ ∀ J, I ⊆ J → finsetDef_104 J x = x' := by
  by_cases h : ∃ I, AuxNs2717 I x
  · obtain ⟨I, h⟩ := h
    exact ⟨I, x, h, fun J aux_sym_5952 => aux_eq_lem_7507 (h.mono aux_sym_5952)⟩
  · classical
    exact ⟨∅, .aux_sym_256, of_finset_lem_146 _, fun J _ => ite_eq_right fun H => h ⟨J, H⟩⟩

private theorem eventually_filter_eq_of_matrix_lem {r : Finset auxDef_9505 → aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)} (h : ∀ J, AuxNs1746 F J (r J))
    (b : κ → Tag (aux_sym_1917 auxDef_9505)) (a : ι → Tag (aux_sym_1917 auxDef_9505)) (m : Matrix κ ι ℚ) :
    ∃ v, ∀ᶠ J in atTop, (r J).N b a m = v := by
  choose h_step_13743 aux_sym_7898 hb hb' using fun k => aux_eq_lem_11644 (b k).c
  choose Ia xa ha ha' using fun i => aux_eq_lem_11644 (a i).c
  let I := univ.biUnion h_step_13743 ∪ univ.biUnion Ia
  have aux_sym_6682 : ∀ k, h_step_13743 k ⊆ I := fun k => (subset_biUnion_of_mem h_step_13743 (mem_univ k)).trans subset_union_left
  have aux_sym_6198 : ∀ i, Ia i ⊆ I := fun i => (subset_biUnion_of_mem Ia (mem_univ i)).trans subset_union_right
  let b' : κ → Tag (aux_sym_1917 auxDef_9505) := fun k => ⟨aux_sym_7898 k, (b k).h⟩
  let a' : ι → Tag (aux_sym_1917 auxDef_9505) := fun i => ⟨xa i, (a i).h⟩
  have pb : ∀ k, AuxNs2717 I (b' k).c := fun k => (hb k).mono (aux_sym_6682 k)
  have pa : ∀ i, AuxNs2717 I (a' i).c := fun i => (ha i).mono (aux_sym_6198 i)
  refine ⟨(r I).N b' a' m, (eventually_ge_atTop I).mono fun J aux_sym_5952 => NNReal.coe_injective ?_⟩
  have aux_sym_8738 : Tag.map (finsetDef_104 J) ∘ b = b' := funext fun k => Tag.ext (hb' k J ((aux_sym_6682 k).trans aux_sym_5952)) rfl
  have aux_sym_10896 : Tag.map (finsetDef_104 J) ∘ a = a' := funext fun i => Tag.ext (ha' i J ((aux_sym_6198 i).trans aux_sym_5952)) rfl
  have h₁ := (h J).lim b a m
  rw [aux_sym_8738, aux_sym_10896] at h₁
  exact (tendsto_nhds_unique h₁ ((h J).tendsto_nhds_lem_8 (fun k => (pb k).mono aux_sym_5952) (fun i => (pa i).mono aux_sym_5952) m)).trans
    (tendsto_nhds_unique ((h J).tendsto_nhds_of_matrix_lem_13 aux_sym_5952 pb pa m) ((h I).tendsto_nhds_lem_8 pb pa m))

theorem aux_exists_lem_427 (F : Flat) : ∃ r, AuxNs2945 F r ∧ r.AuxNs4561 := by
  choose r hr hs using exists_of_finset_lem_10 F
  have h𝒰 := Ultrafilter.of_le (atTop : Filter (Finset auxDef_9505))
  obtain ⟨r', hr'⟩ := AuxNs1445.tendsto_nhds_exists_lem_6 (Ultrafilter.of atTop) r fun b a => by
    obtain ⟨v, aux_sym_6589⟩ := eventually_filter_eq_of_matrix_lem hr (fun _ : Unit => b) (fun _ : Unit => a) 1
    exact ⟨v, (aux_sym_6589.filter_mono h𝒰).mono fun J aux_sym_5952 => (congrArg NNReal.toReal aux_sym_5952).le⟩
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (aux_sym_1917 auxDef_9505)) (a : ι → Tag (aux_sym_1917 auxDef_9505))
      (m : Matrix κ ι ℚ), ∀ᶠ J in atTop, r'.N b a m = (r J).N b a m := fun b a m => by
    obtain ⟨v, aux_sym_6589⟩ := eventually_filter_eq_of_matrix_lem hr b a m
    rw [tendsto_nhds_unique (hr' b a m) (tendsto_const_nhds.congr' ((aux_sym_6589.filter_mono h𝒰).mono fun _ h => h.symm))]
    exact aux_sym_6589.mono fun _ h => h.symm
  refine ⟨r', fun I ι κ _ _ b a m hb ha => ?_, fun b a m c => ?_, fun b a m c => ?_⟩
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (eventually_ge_atTop I)).exists
    exact h₁ ▸ (hr J).tendsto_nhds_of_matrix_lem_13 h₂ hb ha m
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (key b (Tag.up c ∘ a) m)).exists
    rw [h₁, h₂, (hs J).col]
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (key (Tag.up c ∘ b) a m)).exists
    rw [h₁, h₂, (hs J).row]

theorem aux_lem_17284 {F F' : Flat} (hm : AuxNs563 F F') {r} (h : AuxNs2945 F r) : AuxNs2945 F' r.aux_sym_159 := by
  intro I ι κ _ _ b a m hb ha
  rw [AuxNs1445.matrix_eq_lem_252]
  refine (h I (Tag.aux_sym_191 ∘ a) (Tag.aux_sym_191 ∘ b) m.transpose ha hb).congr fun j => ?_
  rw [matrix_lem_17 hm]
  simp only [Function.comp, Tag.aux_sym_191, neg_neg]
  exact le_antisymm
    (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (of_matrix_lem_235 (fun _ => aux_lem_20564.2.up le_rfl) (fun _ => aux_lem_20564.2.up le_rfl) _) one_pos)
    (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (of_matrix_lem_235 (fun _ => aux_lem_20564.1.up le_rfl) (fun _ => aux_lem_20564.1.up le_rfl) _) one_pos)

end aux_sym_4249.AuxNs65.AuxNs5422
