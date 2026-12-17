module

public import Proofs.Topology.EventuallyFilterExpLe6
public import Proofs.Matrix.MatrixTendstoEventually12

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5422

variable {I I' J : Finset auxDef_9505} {ι κ : Type} [Fintype ι] [Fintype κ] {F : Flat}

def val (F : Flat) (I : Finset auxDef_9505) (b : κ → Tag (aux_sym_1917 auxDef_9505)) (a : ι → Tag (aux_sym_1917 auxDef_9505))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (aux_sym_5631 1 (fun k => (aux_sym_10296 I j (b k).c).up (-(b k).h)) (fun i => (aux_sym_10296 I j (a i).c).up (a i).h)
    m).ex F 1

theorem aux_sym_2936 : (aux_sym_265 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

private theorem aux_eq_lem_14785 {A B : Type} (e : aux_sym_340 A) (f : aux_sym_340 B) (c : ℝ) :
    (e.mul f).up c = (e.up c).mul f := by
  simp only [aux_sym_340.mul, aux_sym_340.up]; congr 1; ring

private theorem aux_le_lem_2957 {u v : ℝ} (h : ∀ η > (1 : ℝ), u ≤ η * v) : u ≤ v := by
  have ht : Tendsto (fun η : ℝ => η * v) (𝓝[>] 1) (𝓝 v) := by
    simpa using ((tendsto_id (x := 𝓝 (1 : ℝ))).mul_const v).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall h)

private theorem matrix_tendsto_of_finset_lem (I' : Finset auxDef_9505) {b : κ → Tag (aux_sym_1917 auxDef_9505)}
    {a : ι → Tag (aux_sym_1917 auxDef_9505)} {m : Matrix κ ι ℚ} {v : ℝ} (h : Tendsto (val F I b a m) aux_sym_265 (𝓝 v)) :
    Tendsto (fun j => (aux_sym_5631 1
      (fun k : κ × Unit => ((aux_sym_10296 I j (b k.1).c).mul (aux_sym_10296 I' j .aux_sym_256)).up (-(b k.1).h))
      (fun i : ι × Unit => ((aux_sym_10296 I j (a i.1).c).mul (aux_sym_10296 I' j .aux_sym_256)).up (a i.1).h)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))).ex F 1) aux_sym_265 (𝓝 v) := by
  have aux_sym_1009 : ∀ {A : Type} (e : aux_sym_340 A), 0 ≤ e.aux_sym_6549 := fun e => Real.iSup_nonneg fun _ => norm_nonneg _
  have s0 : ∀ j, 0 ≤ ∑ k, (aux_sym_10296 I j (b k).c).aux_sym_6549 := fun j => sum_nonneg fun _ _ => aux_sym_1009 _
  have s1 : ∀ j, 0 ≤ ∑ i, (aux_sym_10296 I j (a i).c).aux_sym_6549 := fun j => sum_nonneg fun _ _ => aux_sym_1009 _
  have hR := ((tendsto_finsetSum univ fun k _ => tendsto_nhds_of_finset_lem_9 I (b k).c).add
    (tendsto_finsetSum univ fun i _ => tendsto_nhds_of_finset_lem_9 I (a i).c)).mono_left aux_sym_2936
  have aux_sym_10764 : Tendsto (fun j => val F I b a m j * Real.exp (7 * (∑ k, (aux_sym_10296 I j (b k).c).aux_sym_6549 +
      ∑ i, (aux_sym_10296 I j (a i).c).aux_sym_6549) * (Real.log (Fintype.card (ι × Unit)) +
      Real.log (Fintype.card (κ × Unit))) / 1)) aux_sym_265 (𝓝 v) := by
    simpa using h.mul ((Real.continuous_exp.tendsto _).comp (((hR.const_mul 7).mul_const
      (Real.log (Fintype.card (ι × Unit)) + Real.log (Fintype.card (κ × Unit)))).div_const 1))
  simp only [aux_eq_lem_14785]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h aux_sym_10764 ?_ ?_
  all_goals
    filter_upwards [(eventually_ge_atTop (max #I #I')).filter_mono aux_sym_2936] with j hj
    have := aux_sym_8238.aux_nonempty_lem (le_of_max_le_left hj)
    have := aux_sym_8238.aux_nonempty_lem (le_of_max_le_right hj)
    obtain ⟨h1, h2⟩ := of_matrix_lem_338 F one_pos (fun k => (aux_sym_10296 I j (b k).c).up (-(b k).h))
      (fun i => (aux_sym_10296 I j (a i).c).up (a i).h) m (fun _ : Unit => aux_sym_340.aux_decl_189 (aux_sym_8238 I' j))
      (fun _ => aux_sym_340.aux_decl_189 _) (1 : Matrix Unit Unit ℚ) (add_nonneg (s0 j) (s1 j))
      (fun k => (single_le_sum (f := fun k => (aux_sym_10296 I j (b k).c).aux_sym_6549) (fun k _ => aux_sym_1009 _)
        (mem_univ k)).trans (le_add_of_nonneg_right (s1 j)))
      (fun i => (single_le_sum (f := fun i => (aux_sym_10296 I j (a i).c).aux_sym_6549) (fun i _ => aux_sym_1009 _)
        (mem_univ i)).trans (le_add_of_nonneg_left (s0 j)))
      (fun _ => (aux_eq_zero_lem_1255 _).trans_le (add_nonneg (s0 j) (s1 j)))
      (fun _ => (aux_eq_zero_lem_1255 _).trans_le (add_nonneg (s0 j) (s1 j)))
    rw [aux_eq_lem_8255, aux_eq_lem_7942 F zero_le_one, mul_one] at h1 h2
    first
    | exact h1.trans (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (of_matrix_lem_235 (fun k => (aux_sym_340.aux_sym_7606.aux_sym_169 _).mul aux_lem_11482.2)
        (fun i => (aux_sym_340.aux_sym_7606.aux_sym_169 _).mul aux_lem_11482.2) _) one_pos)
    | exact (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (of_matrix_lem_235 (fun k => (aux_sym_340.aux_sym_7606.aux_sym_169 _).mul aux_lem_11482.1)
        (fun i => (aux_sym_340.aux_sym_7606.aux_sym_169 _).mul aux_lem_11482.1) _) one_pos).trans h2

private theorem eq_of_matrix_tendsto_lem (hd : Disjoint I I') {b : κ → Tag (aux_sym_1917 auxDef_9505)} {a : ι → Tag (aux_sym_1917 auxDef_9505)}
    {m : Matrix κ ι ℚ} (hb : ∀ k, AuxNs2717 I (b k).c) (ha : ∀ i, AuxNs2717 I (a i).c) {v v' : ℝ}
    (h : Tendsto (val F I b a m) aux_sym_265 (𝓝 v))
    (h' : Tendsto (val F (I ∪ I') (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) aux_sym_265 (𝓝 v')) : v' = v := by
  have hc := fun {η : ℝ} (hη : 1 < η) => eventually_filter_of_matrix_lem F hd
    (fun k : κ × Unit => ⟨((b k.1).c, .aux_sym_256), (b k.1).h⟩)
    (fun i : ι × Unit => ⟨((a i.1).c, .aux_sym_256), (a i.1).h⟩) (Matrix.kroneckerMap (· * ·) m 1)
    (fun k => ⟨hb k.1, of_finset_lem_146 I'⟩) (fun i => ⟨ha i.1, of_finset_lem_146 I'⟩) hη
  simp only [(aux_sym_627 _).1] at hc
  have hq := matrix_tendsto_of_finset_lem I' h
  refine le_antisymm (aux_le_lem_2957 fun η hη => ?_) (aux_le_lem_2957 fun η hη => ?_)
  · exact le_of_tendsto_of_tendsto h' (hq.const_mul η)
      (((hc hη).filter_mono aux_sym_2936).mono fun j hj => hj.1)
  · exact le_of_tendsto_of_tendsto hq (h'.const_mul η)
      (((hc hη).filter_mono aux_sym_2936).mono fun j hj => hj.2)

set_option warn.classDefReducibility false in
open Classical in
def finsetDef_104 (I : Finset auxDef_9505) (x : aux_sym_1917 auxDef_9505) : aux_sym_1917 auxDef_9505 := if AuxNs2717 I x then x else .aux_sym_256

theorem of_finset_lem_29 (I : Finset auxDef_9505) (x : aux_sym_1917 auxDef_9505) : AuxNs2717 I (finsetDef_104 I x) := by
  unfold finsetDef_104; split_ifs with h
  exacts [h, of_finset_lem_146 I]

theorem aux_eq_lem_7507 {x : aux_sym_1917 auxDef_9505} (h : AuxNs2717 I x) : finsetDef_104 I x = x := by
  simp [finsetDef_104, h]

structure AuxNs1746 (F : Flat) (I : Finset auxDef_9505) (r : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)) : Prop where
  lim : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (aux_sym_1917 auxDef_9505)) (a : ι → Tag (aux_sym_1917 auxDef_9505))
    (m : Matrix κ ι ℚ),
    Tendsto (val F I (Tag.map (finsetDef_104 I) ∘ b) (Tag.map (finsetDef_104 I) ∘ a) m) aux_sym_265 (𝓝 (r.N b a m))

theorem exists_of_finset_lem_10 (F : Flat) (I : Finset auxDef_9505) : ∃ r, AuxNs1746 F I r ∧ r.AuxNs4561 := by
  obtain ⟨r, hr, hs⟩ := exists_of_eventually_filter_lem_4 F (aux_sym_265 : Ultrafilter ℕ) one_pos (fun c j => aux_sym_10296 I j (finsetDef_104 I c))
    (fun c j => aux_sym_10296 I j (finsetDef_104 I c)) (fun c => (tendsto_nhds_of_finset_lem_9 I _).mono_left aux_sym_2936)
    (fun c => (tendsto_nhds_of_finset_lem_9 I _).mono_left aux_sym_2936)
    fun c r => (eventually_filter_le_lem_7 F (of_finset_lem_29 I c) (of_finset_lem_29 I r) one_pos).imp fun B hB => aux_sym_2936 hB
  exact ⟨r, ⟨fun b a m => (hr b a m).congr fun j => by simp [val, Tag.map]⟩, hs⟩

omit [Fintype ι] in
private theorem aux_eq_lem_1604 {a : ι → Tag (aux_sym_1917 auxDef_9505)} (ha : ∀ i, AuxNs2717 I (a i).c) :
    Tag.map (finsetDef_104 I) ∘ a = a :=
  funext fun i => Tag.ext (aux_eq_lem_7507 (ha i)) rfl

theorem AuxNs1746.tendsto_nhds_lem_8 {r} (h : AuxNs1746 F I r) {b : κ → Tag (aux_sym_1917 auxDef_9505)} {a : ι → Tag (aux_sym_1917 auxDef_9505)}
    (hb : ∀ k, AuxNs2717 I (b k).c) (ha : ∀ i, AuxNs2717 I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) aux_sym_265 (𝓝 (r.N b a m)) := by
  simpa only [aux_eq_lem_1604 hb, aux_eq_lem_1604 ha] using h.lim b a m

theorem AuxNs1746.tendsto_nhds_of_matrix_lem_13 {r} (h : AuxNs1746 F J r) (aux_sym_5952 : I ⊆ J) {b : κ → Tag (aux_sym_1917 auxDef_9505)}
    {a : ι → Tag (aux_sym_1917 auxDef_9505)} (hb : ∀ k, AuxNs2717 I (b k).c) (ha : ∀ i, AuxNs2717 I (a i).c)
    (m : Matrix κ ι ℚ) : Tendsto (val F I b a m) aux_sym_265 (𝓝 (r.N b a m)) := by
  obtain ⟨r', h', -⟩ := exists_of_finset_lem_10 F I
  have hu := h.tendsto_nhds_lem_8 (b := fun k : κ × Unit => b k.1) (a := fun i : ι × Unit => a i.1)
    (fun k => AuxNs2717.mono (hb k.1) aux_sym_5952) (fun i => AuxNs2717.mono (ha i.1) aux_sym_5952)
    (Matrix.kroneckerMap (· * ·) m 1)
  rw [← union_sdiff_of_subset aux_sym_5952] at hu
  have hk : Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ) =
      m.submatrix (Equiv.prodPUnit κ) (Equiv.prodPUnit ι) := by
    ext ⟨k, ⟨⟩⟩ ⟨i, ⟨⟩⟩; simp
  have e : r.N (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m 1) = r.N b a m := by
    rw [hk]; exact AuxNs1445.aux_sym_89 r b a m (Equiv.prodPUnit ι) (Equiv.prodPUnit κ)
  rw [← e, eq_of_matrix_tendsto_lem disjoint_sdiff hb ha (h'.tendsto_nhds_lem_8 hb ha m) hu]
  exact h'.tendsto_nhds_lem_8 hb ha m

private theorem aux_eq_lem_11644 (x : aux_sym_1917 auxDef_9505) :
    ∃ I x', AuxNs2717 I x' ∧ ∀ J, I ⊆ J → finsetDef_104 J x = x' := by
  by_cases h : ∃ I, AuxNs2717 I x
  · obtain ⟨I, hI⟩ := h
    exact ⟨I, x, hI, fun J aux_sym_5952 => aux_eq_lem_7507 (AuxNs2717.mono hI aux_sym_5952)⟩
  · exact ⟨∅, .aux_sym_256, of_finset_lem_146 ∅, fun J _ => by simp [finsetDef_104, show ¬AuxNs2717 J x from fun aux_sym_5952 => h ⟨J, aux_sym_5952⟩]⟩

private theorem eventually_filter_eq_of_matrix_lem {r : Finset auxDef_9505 → aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)}
    (h : ∀ J, AuxNs1746 F J (r J)) (b : κ → Tag (aux_sym_1917 auxDef_9505)) (a : ι → Tag (aux_sym_1917 auxDef_9505))
    (m : Matrix κ ι ℚ) : ∃ v, ∀ᶠ J in atTop, (r J).N b a m = v := by
  choose h_step_13743 aux_sym_7898 hb aux_sym_8738 using fun k => aux_eq_lem_11644 (b k).c
  choose Ia xa ha aux_sym_10896 using fun i => aux_eq_lem_11644 (a i).c
  let I₀ := univ.biUnion h_step_13743 ∪ univ.biUnion Ia
  have aux_sym_6682 : ∀ k, h_step_13743 k ⊆ I₀ := fun k =>
    (subset_biUnion_of_mem h_step_13743 (mem_univ k)).trans subset_union_left
  have aux_sym_6198 : ∀ i, Ia i ⊆ I₀ := fun i =>
    (subset_biUnion_of_mem Ia (mem_univ i)).trans subset_union_right
  let b' : κ → Tag (aux_sym_1917 auxDef_9505) := fun k => ⟨aux_sym_7898 k, (b k).h⟩
  let a' : ι → Tag (aux_sym_1917 auxDef_9505) := fun i => ⟨xa i, (a i).h⟩
  have hb' : ∀ k, AuxNs2717 I₀ (b' k).c := fun k => AuxNs2717.mono (hb k) (aux_sym_6682 k)
  have ha' : ∀ i, AuxNs2717 I₀ (a' i).c := fun i => AuxNs2717.mono (ha i) (aux_sym_6198 i)
  refine ⟨(r I₀).N b' a' m, eventually_atTop.2 ⟨I₀, fun J aux_sym_5952 => ?_⟩⟩
  have l1 := (h J).lim b a m
  rw [show Tag.map (finsetDef_104 J) ∘ b = b' from funext fun k => Tag.ext (aux_sym_8738 k J ((aux_sym_6682 k).trans aux_sym_5952)) rfl,
    show Tag.map (finsetDef_104 J) ∘ a = a' from
      funext fun i => Tag.ext (aux_sym_10896 i J ((aux_sym_6198 i).trans aux_sym_5952)) rfl] at l1
  have aux_sym_1247 := (h J).tendsto_nhds_lem_8 (fun k => AuxNs2717.mono (hb' k) aux_sym_5952)
    (fun i => AuxNs2717.mono (ha' i) aux_sym_5952) m
  exact NNReal.coe_injective ((tendsto_nhds_unique l1 aux_sym_1247).trans
    (tendsto_nhds_unique ((h J).tendsto_nhds_of_matrix_lem_13 aux_sym_5952 hb' ha' m) ((h I₀).tendsto_nhds_lem_8 hb' ha' m)))

theorem aux_exists_lem_427 (F : Flat) : ∃ r, AuxNs2945 F r ∧ r.AuxNs4561 := by
  choose r hr hs using exists_of_finset_lem_10 F
  let U := Ultrafilter.of (atTop : Filter (Finset auxDef_9505))
  have hU : (U : Filter (Finset auxDef_9505)) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨r', hr'⟩ := AuxNs1445.tendsto_nhds_exists_lem_6 U r fun b a => by
    obtain ⟨v, aux_sym_6589⟩ := eventually_filter_eq_of_matrix_lem hr (fun _ : Unit => b) (fun _ : Unit => a) 1
    exact ⟨v, (aux_sym_6589.filter_mono hU).mono fun J aux_sym_5952 => by simp [AuxNs1445.aux_sym_62, aux_sym_5952]⟩
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (aux_sym_1917 auxDef_9505))
      (a : ι → Tag (aux_sym_1917 auxDef_9505)) (m : Matrix κ ι ℚ),
      ∀ᶠ J in (U : Filter _), (r J).N b a m = r'.N b a m := by
    intro ι κ _ _ b a m
    obtain ⟨v, aux_sym_6589⟩ := eventually_filter_eq_of_matrix_lem hr b a m
    have e := tendsto_nhds_unique (hr' b a m)
      (tendsto_const_nhds.congr' ((aux_sym_6589.filter_mono hU).mono fun J aux_sym_5952 => aux_sym_5952.symm))
    exact (aux_sym_6589.filter_mono hU).mono fun J aux_sym_5952 => aux_sym_5952.trans e.symm
  refine ⟨r', ?_, ⟨?_, ?_⟩⟩
  · intro I ι κ _ _ b a m hb ha
    obtain ⟨J, aux_sym_5952, e⟩ := (((eventually_ge_atTop I).filter_mono hU).and (key b a m)).exists
    rw [← e]; exact (hr J).tendsto_nhds_of_matrix_lem_13 aux_sym_5952 hb ha m
  all_goals
    intro ι κ _ _ b a m c
    obtain ⟨J, e1, e2⟩ := ((key _ _ m).and (key b a m)).exists
    rw [← e1, ← e2]
    first | exact (hs J).col b a m c | exact (hs J).row b a m c

theorem aux_lem_17284 {F F' : Flat} (hm : AuxNs563 F F') {r} (h : AuxNs2945 F r) :
    AuxNs2945 F' r.aux_sym_159 := by
  intro I ι κ _ _ b a m hb ha
  rw [AuxNs1445.matrix_eq_lem_252]
  refine (h I (Tag.aux_sym_191 ∘ a) (Tag.aux_sym_191 ∘ b) m.transpose ha hb).congr fun j => ?_
  rw [matrix_lem_17 hm]
  have aux_sym_4002 : ∀ (e : aux_sym_340 (aux_sym_8238 I j)) c, (e.up c).aux_sym_159 = e.aux_sym_159.up c := fun _ _ => rfl
  simp only [Function.comp, Tag.aux_sym_191, neg_neg, aux_sym_4002]
  exact le_antisymm
    (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (of_matrix_lem_235 (fun i => aux_lem_20564.2.up le_rfl) (fun k => aux_lem_20564.2.up le_rfl) _)
      one_pos)
    (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (of_matrix_lem_235 (fun i => aux_lem_20564.1.up le_rfl) (fun k => aux_lem_20564.1.up le_rfl) _)
      one_pos)

end aux_sym_4249.AuxNs65.AuxNs5422
