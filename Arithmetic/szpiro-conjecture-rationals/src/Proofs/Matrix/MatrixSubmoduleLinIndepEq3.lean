module

public import Proofs.Topology.SubgroupZmodPrimeLe
import Proofs.Finset.NnrealFinsetCardEq2

@[expose] public section

open Filter
open scoped NNReal BigOperators Matrix
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1767
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {ι : ℕ ↪ ℕ} {g g' : aux_sym_2902 p j} {d : ℕ} {s s' : Finset ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem aux_lem_11449 {q : ℕ} (a : ℕ →₀ ZMod q) (ω : aux_sym_1797) :
    aux_sym_198 q ι a ω = Finsupp.linearCombination (ZMod q) (fun l => aux_sym_271 q (ι l) ω) a := rfl

theorem lin_indep_finsupp_of_finset_lem {R : Type} [CommRing R] (g : AuxNs4788 R) (s : Finset ℕ) :
    LinearIndependent R fun l : s => g.1 (Finsupp.single l 1) := by
  have all := (Finsupp.linearIndependent_single_one R ℕ).map' g.1.toLinearMap g.1.ker
  exact all.comp (fun l : s => l.1) Subtype.val_injective

theorem matrix_lem_41 {R : Type} [CommRing R] [Nontrivial R] {g g' : AuxNs4788 R}
    (e : Submodule.span R ((fun l => g.1 (Finsupp.single l 1)) '' s) =
      Submodule.span R ((fun l => g'.1 (Finsupp.single l 1)) '' s')) : ∃ (i : s ≃ s') (M : Matrix s s R),
      IsUnit M ∧ ∀ α, g'.1 (Finsupp.single (i α) 1) = ∑ β, M α β • g.1 (Finsupp.single β 1) := by
  rw [Set.image_eq_range, Set.image_eq_range] at e
  let b := Module.Basis.span (lin_indep_finsupp_of_finset_lem g s)
  let b' := (Module.Basis.span (lin_indep_finsupp_of_finset_lem g' s')).map (LinearEquiv.ofEq _ _ e.symm)
  let c := b'.reindex (b.indexEquiv b').symm
  refine ⟨b.indexEquiv b', (b.toMatrix c)ᵀ, ?_, fun α => ?_⟩
  · have := b.invertibleToMatrix c
    exact (Matrix.isUnit_transpose _).2 (isUnit_of_invertible _)
  · have := congrArg Subtype.val (b.sum_toMatrix_smul_self c α)
    simpa [b, b', c] using this.symm

theorem submodule_zmod_lem_5 (hg : AuxNs4788.AuxStruct101 g d) : Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g '' Finset.range d) =
    Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 (1 : aux_sym_2902 p j) '' Finset.range d) := by
  set N := Finsupp.supported (ZMod (p ^ (j + 1))) (ZMod (p ^ (j + 1))) (Finset.range d : Set ℕ)
  have one : Submodule.span _ (aux_sym_53 (1 : aux_sym_2902 p j) '' Finset.range d) = N := (Finsupp.supported_eq_span_single _ _).symm
  have map : Submodule.span _ (aux_sym_53 g '' Finset.range d) = N.map g.1.toLinearMap := by
    rw [← one, Submodule.map_span, Set.image_image]
    rfl
  have le : N.map g.1.toLinearMap ≤ N := by
    rw [← map, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    exact Finset.coe_subset.2 (hg.2 l (by simpa using hl))
  have fin : (N : Set (aux_sym_7019 p j)).Finite := Finite.of_equiv _ (Finsupp.supportedEquivFinsupp _).symm.toEquiv
  have maps : Set.MapsTo g.1 N N := fun a ha => le ⟨a, ha, rfl⟩
  rw [map, one]
  exact le_antisymm le ((fin.injOn_iff_bijOn_of_mapsTo maps).1 g.1.injective.injOn).surjOn

omit [Fact p.Prime] in
theorem of_submodule_zmod_lem {a : aux_sym_7019 p j} (ha : a ∈ Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g '' s)) :
    auxDef_10189 (aux_sym_198 _ ι a) fun ω (l : s) => aux_sym_7649 ι g l ω := fun ω ω' e => by
  rw [aux_lem_11449, aux_lem_11449]
  refine LinearMap.eqOn_span' ?_ ha
  rintro _ ⟨l, hl, rfl⟩
  exact congrFun e ⟨l, hl⟩

theorem aux_lem_12961 {R : Type} [CommRing R] [Fintype R] {E : σ → aux_sym_1797 → R} (hE : AuxNs2909 fun ω α => E α ω)
    {M : Matrix σ σ R} (hM : IsUnit M) : AuxNs2909 fun ω α => aux_sym_378 (M α) E ω :=
  hE.comp (aux_lem_30302 M.mulVecLin.toAddMonoidHom (Matrix.mulVec_surjective_iff_isUnit.2 hM))
theorem aux_lem_21941 {R : Type} [AddCommGroup R] [Fintype R] {E : σ → aux_sym_1797 → R} (hE : AuxNs2909 fun ω α => E α ω) {a b : σ}
    (hab : a ≠ b) : AuxNs2909 (aux_sym_352 (E a) (E b)) :=
  hE.comp (aux_lem_30302 ((Pi.evalAddMonoidHom _ a).prod (Pi.evalAddMonoidHom _ b)) fun c =>
    ⟨fun α => if α = a then c.1 else c.2, by simp [hab.symm]⟩)

structure aux_sym_8530 (x : aux_sym_6687 W (j + 1)) (m : ℝ) : Prop where
  aux_sym_2841 : AuxStruct273 x
  flat : Le x x
  aux_sym_10656 : Le x (aux_sym_9505 W)
  unit : ∀ (β : (ZMod (p ^ (j + 1)))ˣ) E, AuxNs2909 E → x (fun ω => β * E ω) = x E
  mass : ∀ E, AuxNs2909 E → aux_sym_6129 (aux_sym_9505 W E) (x E) = m
def V (ι : ℕ ↪ ℕ) (x : aux_sym_6687 W (j + 1)) (g : aux_sym_2902 p j) (s : Finset ℕ) : W.M.F := aux_sym_4518 s fun l => x (aux_sym_7649 ι g l)

variable {x y : aux_sym_6687 W (j + 1)} {m : ℝ}
theorem aux_eq_lem_12495 (hx : Eqv x) (g' : aux_sym_2902 p j) : aux_sym_7793 _ ι g' • V ι x g s = V ι x (g' * g) s := by
  rw [V, eq_of_finset_lem_52]
  exact aux_eq_lem_11186 fun l _ => by rw [hx _ _ (aux_lem_3304 ι g l), aux_eq_lem_16504]
theorem finset_lem_77 (hx : Eqv x) (hg : AuxNs4788.AuxStruct101 g d) : AuxNs6681 (finsetDef_233 (p ^ (j + 1)) ι d) (V ι x g (Finset.range d)) :=
  (of_finset_lem_31 _).1.aux_sym_4518 fun l hl =>
    (hx.aux_sym_35 (aux_lem_3304 ι g l)).aux_sym_7447 (of_zmod_finset_lem_26 ι (hg.2 l (Finset.mem_range.1 hl)))

variable [W.IsDense]
theorem aux_lem_13615 {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G) :
    aux_sym_8530 (G.up (j + 1)) (j * aux_sym_197 η) :=
  let ⟨a, b, c, d, e, _⟩ := hG.zmod_lt_lem_8 h j.le_succ
  ⟨a, b, c, d, e⟩

theorem aux_lem_3230 (hx : AuxStruct273 x) {E : σ → aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, AuxNs938 𝒦 ∧ (∀ α, x (E α) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, AuxNs3846 y :=
  let ⟨one, ind⟩ := aux_iff_lem_1763.1 hE
  aux_mem_lem_1470 ind fun α => ⟨hx.aux_sym_3123 _ (one α), hx.eqv.aux_sym_35 (one α)⟩

theorem aux_eq_lem_9184 (hx : aux_sym_8530 x m) {E : σ → aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M) :
    (aux_sym_4518 Finset.univ fun α => x (aux_sym_378 (M α) E)) = aux_sym_4518 Finset.univ fun α => x (E α) := by
  let P : Matrix σ σ (ZMod (p ^ (j + 1))) → Prop := fun M =>
    IsUnit M ∧ (aux_sym_4518 Finset.univ fun α => x (aux_sym_378 (M α) E)) = aux_sym_4518 Finset.univ fun α => x (E α)
  have add : ∀ (n : ℕ) M a b, a ≠ b → P M → P (M.updateRow a (M a + (n : ZMod (p ^ (j + 1))) • M b)) := by
    rintro n M a b hab ⟨unit, e⟩
    have unit' : IsUnit (M.updateRow a (M a + (n : ZMod (p ^ (j + 1))) • M b)) := by
      rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_add_smul_self _ hab, ← Matrix.isUnit_iff_isUnit_det]
    obtain ⟨𝒦, flat, mem, -⟩ := aux_lem_3230 hx.aux_sym_2841 (aux_lem_12961 hE unit)
    obtain ⟨h_step_50515, h_step_34155, mem', -⟩ := aux_lem_3230 hx.aux_sym_2841 (aux_lem_12961 hE unit')
    have row : aux_sym_378 (M a + (n : ZMod (p ^ (j + 1))) • M b) E = fun ω => aux_sym_378 (M a) E ω + n • aux_sym_378 (M b) E ω := by
      funext ω
      simp [aux_sym_378, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    refine ⟨unit', Eq.trans ?_ e⟩
    rw [flat.finset_eq_lem_94 hab mem, h_step_34155.finset_eq_lem_94 hab mem', Matrix.updateRow_self, Matrix.updateRow_ne hab.symm, row,
      hx.flat.aux_lem_143 hx.aux_sym_2841.eqv hx.aux_sym_2841.eqv n (aux_lem_21941 (aux_lem_12961 hE unit) hab)]
    refine congrArg _ (aux_eq_lem_11186 fun c hc => ?_)
    rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc))]
  refine (of_matrix_zmod_lem_18 ∅ P ⟨isUnit_one, aux_eq_lem_11186 fun a _ => congrArg x (funext fun ω => ?_)⟩ ?_
    (fun M a b hab _ h => by simpa using add 1 M a b hab h) (add p) M hM (by simp)).2
  · simp [aux_sym_378, Matrix.one_apply]
  · rintro M a β ⟨unit, e⟩
    refine ⟨?_, Eq.trans (aux_eq_lem_11186 fun c _ => ?_) e⟩
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
      exact β.isUnit.mul ((Matrix.isUnit_iff_isUnit_det M).1 unit)
    · rcases eq_or_ne c a with rfl | hc
      · rw [Matrix.updateRow_self, ← hx.unit β _ ((aux_iff_lem_1763.1 (aux_lem_12961 hE unit)).1 c)]
        exact congrArg x (funext fun ω => by simp [aux_sym_378, Finset.mul_sum, mul_assoc])
      · rw [Matrix.updateRow_ne hc]

theorem mem_of_finset_lem_50 (hx : AuxStruct273 x) (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) (s : Finset ℕ) :
    ∃ 𝒦 : Set W.M.F, AuxNs938 𝒦 ∧ (∀ l ∈ s, x (aux_sym_7649 ι g l) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, AuxNs3846 y :=
  (aux_lem_3230 hx (of_finset_lem_372 ι g s)).imp fun _ h => ⟨h.1, fun l hl => h.2.1 ⟨l, hl⟩, h.2.2⟩

theorem eq_of_submodule_zmod_lem_7 (hx : aux_sym_8530 x m)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g' '' s')) :
    V ι x g s = V ι x g' s' := by
  have : Fact (1 < p ^ (j + 1)) := ⟨aux_le_lem_115 p j⟩
  obtain ⟨i, M, hM, row⟩ := matrix_lem_41 e
  obtain ⟨𝒦, flat, mem, -⟩ := mem_of_finset_lem_50 hx.aux_sym_2841 ι g s
  obtain ⟨h_step_50515, h_step_34155, mem', -⟩ := mem_of_finset_lem_50 hx.aux_sym_2841 ι g' s'
  have left : V ι x g s = aux_sym_4518 Finset.univ fun α : s => x (aux_sym_7649 ι g α) :=
    flat.eq_of_finset_sum_lem_3 mem (fun α _ => mem α α.2) fun z _ => (Finset.sum_coe_sort s fun l => aux_sym_6129 z (x (aux_sym_7649 ι g l))).symm
  have right : V ι x g' s' = aux_sym_4518 Finset.univ fun α : s => x (aux_sym_7649 ι g' (i α)) :=
    h_step_34155.eq_of_finset_sum_lem_3 mem' (fun α _ => mem' _ (i α).2) fun z _ =>
      (Finset.sum_coe_sort s' fun l => aux_sym_6129 z (x (aux_sym_7649 ι g' l))).symm.trans
        (i.sum_comp fun α => aux_sym_6129 z (x (aux_sym_7649 ι g' α))).symm
  rw [left, right, ← aux_eq_lem_9184 hx (of_finset_lem_372 ι g s) hM]
  refine aux_eq_lem_11186 fun α _ => congrArg x (funext fun ω => ?_)
  rw [aux_sym_7649, aux_sym_53, row, aux_lem_11449, map_sum]
  simp only [_root_.map_smul, smul_eq_mul]
  rfl
theorem finset_eq_lem_96 (hx : aux_sym_8530 x m) (hg : AuxNs4788.AuxStruct101 g d) : V ι x 1 (Finset.range d) = V ι x g (Finset.range d) :=
  eq_of_submodule_zmod_lem_7 hx (submodule_zmod_lem_5 hg).symm

theorem aux_lem_15733 (hx : AuxStruct273 x) : AuxNs3846 (V ι x g s) :=
  let ⟨_, flat, mem, aux_sym_3123⟩ := mem_of_finset_lem_50 hx ι g s
  aux_sym_3123 _ (flat.aux_mem_lem_868 mem)
theorem aux_mem_lem_2717 (hx : Eqv x) : V ι x g s ∈ aux_sym_5188 W ι g :=
  aux_lem_12716.aux_sym_4518 fun l _ => aux_mem_lem_1359 (hx.aux_sym_35 (aux_lem_3304 ι g l))

theorem aux_eq_lem_14230 (hx : AuxStruct273 x) {i : ℕ} (hi : i ∈ s) {u : W.M.F} (hu : aux_sym_34 (aux_sym_7649 ι g i) u) :
    aux_sym_6129 (V ι x g s) u = aux_sym_6129 (x (aux_sym_7649 ι g i)) u := by
  obtain ⟨𝒦, flat, mem, -⟩ := mem_of_finset_lem_50 hx ι g s
  have split : V ι x g s = V ι x g (s.erase i) ⊞₂ x (aux_sym_7649 ι g i) := by
    rw [aux_sym_7494, V, V, ← eq_of_finset_lem_289 (u := fun l => x (aux_sym_7649 ι g l)) flat (Finset.notMem_erase i s)
      (by rwa [Finset.insert_erase hi]), Finset.insert_erase hi]
  have ind : Indep (fun ω (l : s.erase i) => aux_sym_7649 ι g l ω) (aux_sym_7649 ι g i) :=
    (of_finset_lem_306 ι g (Finset.disjoint_singleton_right.2 (Finset.notMem_erase i s))).mono (fun _ _ e => e)
      fun _ _ e => congrFun e ⟨i, Finset.mem_singleton_self i⟩
  have fix : aux_sym_34 (fun ω (l : s.erase i) => aux_sym_7649 ι g l ω) (V ι x g (s.erase i)) :=
    (aux_lem_5172 _).1.aux_sym_4518 fun l hl => (hx.eqv.aux_sym_35 (aux_lem_3304 ι g l)).mono fun _ _ e => congrFun e ⟨l, hl⟩
  have := (dist_eq_lem_155 ind (x' := 0) (aux_lem_15733 hx) (fun _ _ => (aux_eq_zero_lem_1076 _).le) (by simpa using aux_lem_15733 hx) fix
    (aux_lem_5172 _).1.zero (hx.eqv.aux_sym_35 (aux_lem_3304 ι g i)) hu).2.1
  rw [split, ← aux_sym_3680 u, this, aux_eq_zero_lem_235, zero_add, aux_sym_3680]

theorem sum_eq_lem_106 (hx : aux_sym_8530 x m) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ s) :
    aux_sym_6129 (V ι x g s) (aux_sym_318 W ι g β) = (β.sum fun _ b => b) * m := by
  rw [(sum_lem_153 ι g β).aux_sym_4277 _ (aux_mem_lem_2717 hx.aux_sym_2841.eqv), Finsupp.sum_mul]
  refine Finsupp.sum_congr fun l hl => ?_
  rw [(aux_lem_8596 ι g l).top, aux_eq_lem_14230 hx.aux_sym_2841 (hβ hl) (aux_sym_9660 (aux_lem_3304 ι g l).1), aux_sym_876,
    hx.mass _ (aux_lem_3304 ι g l)]

theorem finsupp_sum_eq_lem_19 : aux_sym_318 W ι g (∑ l ∈ s, Finsupp.single l 1) = V ι (aux_sym_9505 W) g s := by
  refine (sum_lem_153 ι g _).aux_lem_392 (AuxNs2493.aux_sym_4518 aux_lem_12716 fun l _ => ?_) fun z _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm
  have := sum_lem_153 (W := W) ι g (Finsupp.single l (1 : ℝ≥0))
  rwa [finsupp_eq_of_nnreal_lem_2, one_smul] at this

theorem aux_eq_lem_3692 (hx : AuxStruct273 x) (hy : AuxStruct273 y) {A B : ℕ → aux_sym_1797 → ZMod (p ^ (j + 1))}
    (h : AuxNs2909 (aux_sym_352 (fun ω (l : s) => A l ω) fun ω (l : s) => B l ω)) :
    (aux_sym_4518 s fun l => x (A l)) ⊞₂ (aux_sym_4518 s fun l => y (B l)) = aux_sym_4518 s fun l => x (A l) ⊞₂ y (B l) := by
  have sum : AuxNs2909 fun ω (α : s ⊕ s) => Sum.elim (fun l : s => A l) (fun l : s => B l) α ω := by
    convert h.comp (aux_lem_18682 (Equiv.sumArrowEquivProdArrow s s _).symm) using 1
    funext ω α
    cases α <;> rfl
  obtain ⟨one, ind⟩ := aux_iff_lem_1763.1 sum
  obtain ⟨𝒦, flat, mem, -⟩ := aux_mem_lem_1470 ind (x := Sum.elim (fun l : s => x (A l)) fun l : s => y (B l)) (by
    rintro (l | l)
    exacts [⟨hx.aux_sym_3123 _ (one (.inl l)), hx.eqv.aux_sym_35 (one (.inl l))⟩, ⟨hy.aux_sym_3123 _ (one (.inr l)), hy.eqv.aux_sym_35 (one (.inr l))⟩])
  exact (flat.aux_sym_8544 (fun l hl => mem (.inl ⟨l, hl⟩)) fun l hl => mem (.inr ⟨l, hl⟩)).symm

theorem finset_lem_70 (hx : aux_sym_8530 x m) {τ : auxDef_4947} (hτ : AuxNs1085 (p ^ (j + 1)) (Finset.range d) τ) :
    τ • V aux_sym_5913 x 1 (Finset.range d) ⊞₂ aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) =
      V auxDef_6369 x 1 (Finset.range d) ⊞₂ aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) := by
  have one : AuxNs4788.AuxStruct101 (1 : aux_sym_2902 p j) d := ⟨fun _ _ => rfl, fun l hl =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hl))⟩
  have co : ∀ ι l, aux_sym_7649 ι (1 : aux_sym_2902 p j) l = aux_sym_271 _ (ι l) := finsupp_eq_lem_8
  have h_step_27523 := aux_lem_5798 (of_finset_lem_44 (aux_le_lem_115 p j) (Finset.range d))
  have aux_sym_864 : τ • V aux_sym_5913 x 1 (Finset.range d) =
      aux_sym_4518 (Finset.range d) fun l => x fun ω => aux_sym_271 _ (auxDef_6369 l) ω + aux_sym_271 _ (aux_sym_5913 l) ω := by
    rw [V, eq_of_finset_lem_52]
    refine aux_eq_lem_11186 fun l hl => ?_
    rw [hx.aux_sym_2841.eqv _ _ (aux_lem_3304 aux_sym_5913 1 l), co, (hτ.2 l hl).1]
    simp only [add_comm]
  rw [aux_sym_864, ← (finset_finsupp_eq_lem_3 one).1, finsupp_sum_eq_lem_19, V, V]
  simp only [co]
  rw [aux_eq_lem_3692 (A := fun l => aux_sym_271 _ (auxDef_6369 l)) hx.aux_sym_2841 aux_lem_8376 h_step_27523,
    aux_eq_lem_3692 (A := fun l ω => aux_sym_271 _ (auxDef_6369 l) ω + aux_sym_271 _ (aux_sym_5913 l) ω) hx.aux_sym_2841 aux_lem_8376 (aux_lem_15142 h_step_27523)]
  refine aux_eq_lem_11186 fun l _ => hx.aux_sym_10656 _ _ ?_
  exact aux_lem_21941 (aux_lem_25377 (aux_le_lem_115 p j) ⟨![auxDef_6369 l, aux_sym_5913 l], by simp [Function.Injective, Fin.forall_fin_two,
    aux_ne_lem_253, (aux_ne_lem_253 l l).symm]⟩) (zero_ne_one' (Fin 2))

end aux_sym_4249.aux_sym_1256.AuxNs1767
