module

public import Proofs.Measure.MeasureSubmoduleLinIndepLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

namespace AuxNs1518

theorem aux_eq_lem_14443 (g : aux_sym_2902 p j) (i : ℕ) :
    aux_decl_574 (aux_sym_7793 _ aux_sym_5913 g)⁻¹ (aux_sym_9634 (aux_sym_53 g i)) = aux_sym_271 (p ^ (j + 1)) (aux_sym_5913 i) := by
  rw [← map_inv, eq_of_zmod_lem_98 aux_sym_5913 aux_sym_2305, ← finsupp_eq_lem_8]
  exact congrArg _ (g.1.symm_apply_apply _)

theorem aux_lem_12405 (g : aux_sym_2902 p j) (i : ℕ) : AuxNs2909 (aux_sym_9634 (aux_sym_53 g i)) := aux_lem_17204 (aux_ne_zero_lem_581 g i)

theorem aux_lem_18084 {g : aux_sym_2902 p j} {i : ℕ} {y : W.M.F} (hy : aux_sym_34 (aux_sym_9634 (aux_sym_53 g i)) y) : (auxDef_9214 aux_sym_5913 g i).aux_sym_7508 y :=
  hy.on (le_of_eq (aux_lem_1318 g i).symm)

theorem iff_of_finset_lem_57 {q i : ℕ} {s : Finset ℕ} : aux_sym_225 q (aux_sym_5913 i) ∈ s.image (fun l => aux_sym_225 q (aux_sym_5913 l)) ↔ i ∈ s :=
  Function.Injective.mem_finset_image (f := fun l => aux_sym_225 q (aux_sym_5913 l)) fun _ _ e => aux_sym_5913.injective (congrArg Prod.snd e)

theorem aux_iff_lem_1740 {q n i : ℕ} : aux_sym_225 q (aux_sym_5913 i) ∈ finsetDef_233 q aux_sym_5913 n ↔ i < n := iff_of_finset_lem_57.trans Finset.mem_range

theorem aux_lem_21934 {g : aux_sym_2902 p j} {i n : ℕ} (hg : AuxNs4788.AuxStruct101 g n) (hi : i < n) {y : W.M.F}
    (hy : (auxDef_9214 aux_sym_5913 g i).aux_sym_7508 y) : AuxNs6681 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 n) y := by
  have := (AuxNs6681.mono hy (Finset.singleton_subset_iff.2 (aux_iff_lem_1740.2 hi))).renaming (of_zmod_lem_116 aux_sym_5913 aux_sym_2305 hg)
  rwa [auxDef_9214, smul_inv_smul] at this

theorem of_finset_lem_354 (I : Finset aux_sym_247) : DependsOn (aux_sym_9859 I) (I : Set aux_sym_247) :=
  fun _ _ h => funext fun n => h n n.2

variable [W.IsDense]

theorem aux_lem_28234 {g : aux_sym_2902 p j} {i : ℕ} {σ : Type} [Fintype σ] (ι : σ → ℕ) (hι : ∀ α, ι α ≠ i) {y : W.M.F}
    (hy : aux_sym_34 (fun ω α => aux_sym_9634 (aux_sym_53 g (ι α)) ω) y) : (auxDef_9214 aux_sym_5913 g i).aux_sym_10349 W y := by
  have dep : DependsOn (aux_decl_574 (aux_sym_7793 _ aux_sym_5913 g)⁻¹ fun ω α => aux_sym_9634 (aux_sym_53 g (ι α)) ω)
      (((Finset.univ.image ι).image fun l => aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 l) : Finset aux_sym_247) : Set aux_sym_247) := fun ω ω' e => by
    funext α
    have := fun ω => congrFun (aux_eq_lem_14443 g (ι α)) ω
    refine (this ω).trans (Eq.trans ?_ (this ω').symm)
    rw [aux_sym_271, aux_sym_271, e _ (Finset.mem_coe.2 (iff_of_finset_lem_57.2 (by simp)))]
  refine ((hy.smul _).aux_sym_7447 dep).aux_sym_90 ?_
  rw [auxDef_9214, Finset.disjoint_singleton_left, iff_of_finset_lem_57]
  simpa using hι

theorem aux_lem_5568 {g : aux_sym_2902 p j} {i l : ℕ} (hl : l ≠ i) {y : W.M.F} (hy : aux_sym_34 (aux_sym_9634 (aux_sym_53 g l)) y) :
    (auxDef_9214 aux_sym_5913 g i).aux_sym_10349 W y :=
  aux_lem_28234 (fun _ : Unit => l) (fun _ => hl) (hy.mono fun _ _ e => congrFun e ())

theorem aux_lem_21501 {g : aux_sym_2902 p j} {i : ℕ} (hg : ∀ l < i, aux_sym_53 g l = aux_sym_253 l) {y : W.M.F}
    (hy : aux_sym_34 (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 i)) y) : (auxDef_9214 aux_sym_5913 g i).aux_sym_10349 W y := by
  refine aux_lem_28234 (fun l : Fin i => l) (fun l => l.2.ne) (hy.mono fun ω ω' e => ?_)
  have : Setoid.ker (fun ω (l : Fin i) => aux_sym_271 (p ^ (j + 1)) (aux_sym_5913 l) ω) ω ω' := funext fun l => by
    have := congrFun e l
    rwa [hg l l.2, aux_sym_9634, finsupp_eq_lem_8] at this
  rw [aux_lem_7689 aux_sym_5913 aux_sym_2305 i] at this
  exact this

theorem of_finset_lem_35 {g : aux_sym_2902 p j} {i n : ℕ} (hg : AuxNs4788.AuxStruct101 g n) (hi : i < n) {I : Finset aux_sym_247}
    (hI : Disjoint (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 n) I) {y : W.M.F} (hy : AuxNs6681 I y) : (auxDef_9214 aux_sym_5913 g i).aux_sym_10349 W y := by
  have fix : (aux_sym_7793 _ aux_sym_5913 g)⁻¹ • y = y := inv_smul_eq_iff.2 (hy _ _ (of_zmod_lem_116 aux_sym_5913 aux_sym_2305 hg) hI.symm).symm
  rw [aux_sym_788.aux_sym_10349, auxDef_9214, fix]
  exact hy.aux_sym_90 (hI.mono_left (Finset.singleton_subset_iff.2 (aux_iff_lem_1740.2 hi)))

theorem aux_eq_lem_12232 {B : aux_sym_788} {x y u : W.M.F} (hN : AuxNs3846 x) (hx : B.aux_sym_7508 x) (hy : B.aux_sym_10349 W y) (hu : B.aux_sym_10349 W u) :
    aux_sym_6129 (x ⊞₂ y) u = aux_sym_6129 y u := by
  have cone : AuxNs5943 (Set.range fun c : ℝ≥0 => c • x) :=
    ⟨⟨0, aux_sym_10020.nnreal_eq_zero_lem_2 x⟩, by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩,
      by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (aux_sym_2792 a b x).symm⟩⟩
  have := dist_eq_lem_41 (B := B) cone (by rintro _ ⟨c, rfl⟩; exact ⟨hN.smul c, (aux_sym_6925 B).1.smul c _ hx⟩)
    ⟨1, one_smul _ x⟩ cone.zero hy hu
  simpa using this.2.1

theorem aux_lem_3230 (g : aux_sym_2902 p j) (s : Finset ℕ) {x : ℕ → W.M.F} (hx : ∀ l, AuxNs3846 (x l) ∧ aux_sym_34 (aux_sym_9634 (aux_sym_53 g l)) (x l)) :
    ∃ 𝒦 : Set W.M.F, AuxNs938 𝒦 ∧ ∀ l ∈ s, x l ∈ 𝒦 :=
  let ⟨𝒦, h, h', _⟩ := aux_mem_lem_1470 (aux_iff_lem_1763.1 (aux_lem_14047 g (Function.Embedding.subtype (· ∈ s)))).2
    (x := fun l : s => x l) fun l => hx l
  ⟨𝒦, h, fun l hl => h' ⟨l, hl⟩⟩

theorem eq_of_finset_lem_81 (g : aux_sym_2902 p j) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) {x : ℕ → W.M.F}
    (hx : ∀ l, AuxNs3846 (x l) ∧ aux_sym_34 (aux_sym_9634 (aux_sym_53 g l)) (x l)) : aux_sym_4518 s x = x i ⊞₂ aux_sym_4518 (s.erase i) x := by
  obtain ⟨𝒦, h, h'⟩ := aux_lem_3230 g s hx
  rw [← eq_of_finset_lem_289 h (s.notMem_erase i) (by rwa [Finset.insert_erase hi]), Finset.insert_erase hi]

omit [W.IsDense] in
theorem aux_eq_lem_11186 {s : Finset ℕ} {x y : ℕ → W.M.F} (e : ∀ l ∈ s, x l = y l) : aux_sym_4518 s x = aux_sym_4518 s y := by
  rw [aux_sym_4518, aux_sym_4518, List.map_congr_left fun l hl => e l (Finset.mem_toList.1 hl)]

theorem aux_exists_lem_34 {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G) {φ : AuxNs781 p}
    (hφ : AuxNs5229 p φ) {n : ℕ} (hn : finsuppDef_57 p n φ) :
    ∃ I, Disjoint (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 n) I ∧ AuxNs6681 I (aux_sym_1399 D η l G φ) := by
  obtain ⟨m, hm⟩ := (AuxNs5229.eventually_lem hφ).exists
  refine ⟨_, ?_, (finset_finsupp_eq_zero_lem h hG hφ).2 (Finset.Ico n m) fun i hi => ?_⟩
  · rw [Finset.disjoint_right]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [aux_iff_lem_1740, not_lt]
    exact (Finset.mem_Ico.1 hi).1
  · rcases lt_or_ge i n with hi' | hi'
    · exact hn i hi'
    · exact hm i (by rw [Finset.mem_Ico] at hi; omega)

variable {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
include h hG

theorem aux_sym_10068 : AuxStruct273 (G.up (j + 1)) := (hG.zmod_lt_lem_8 h j.le_succ).1

theorem aux_lem_29883 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) :
    AuxNs3846 (G.up (j + 1) (aux_sym_9634 a)) ∧ aux_sym_34 (aux_sym_9634 a) (G.up (j + 1) (aux_sym_9634 a)) :=
  ⟨(aux_sym_10068 h hG).aux_sym_3123 _ (aux_lem_17204 ha), (aux_sym_10068 h hG).eqv.aux_sym_35 (aux_lem_17204 ha)⟩

theorem aux_lem_844 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) : AuxNs3846 (auxDef_6216 G (aux_sym_9634 a)) ∧ aux_sym_34 (aux_sym_9634 a) (auxDef_6216 G (aux_sym_9634 a)) :=
  ⟨(hG.aux_sym_7143 h).aux_sym_3123 _ (aux_lem_17204 ha), (hG.aux_sym_7143 h).eqv.aux_sym_35 (aux_lem_17204 ha)⟩

theorem aux_lem_15172 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) : AuxNs3846 (aux_sym_7783 D η l j (aux_sym_9634 a)) ∧ aux_sym_34 (aux_sym_9634 a) (aux_sym_7783 D η l j (aux_sym_9634 a)) :=
  ⟨(hG.aux_lem_32039 h).aux_sym_3123 _ (aux_lem_17204 ha), (hG.aux_lem_32039 h).eqv.aux_sym_35 (aux_lem_17204 ha)⟩

theorem aux_eq_lem_3187 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) : aux_sym_2804 (G.up (j + 1) (aux_sym_9634 a)) ^ 2 = j * aux_sym_197 η :=
  hG.aux_sym_9005 h ((aux_lem_17204 ha).comp (zmod_lem_146 j.le_succ))

theorem of_finset_lem_20 (g : aux_sym_2902 p j) (i : ℕ) (s : Finset ℕ) : (auxDef_9214 aux_sym_5913 g i).aux_sym_10349 W (aux_sym_2010 G g (s.erase i)) :=
  (auxDef_9214 aux_sym_5913 g i).aux_lem_32861.1.aux_sym_4518 fun k hk =>
    aux_lem_5568 (Finset.ne_of_mem_erase hk) (aux_lem_29883 h hG (aux_ne_zero_lem_581 g k)).2

theorem eventually_filter_eq_lem_20 (g : aux_sym_2902 p j) (i : ℕ) : ∀ᶠ n in atTop,
    aux_sym_1152 G n = G.up (j + 1) (aux_sym_9634 (aux_sym_53 g i)) ⊞₂ aux_sym_2010 G g ((Finset.range n).erase i) := by
  filter_upwards [eventually_filter_eq_lem_27 h hG g, eventually_gt_atTop i] with n hn hi
  rw [hn.2]
  exact eq_of_finset_lem_81 g (Finset.mem_range.2 hi) fun k => aux_lem_29883 h hG (aux_ne_zero_lem_581 g k)

theorem submodule_zmod_lem_8 (g : aux_sym_2902 p j) (i : ℕ) : ∀ᶠ n in atTop, aux_sym_3952 G (Submodule.span (ZMod p) {zmodDef_53 (aux_sym_53 g i)}) n =
    auxDef_6216 G (aux_sym_9634 (aux_sym_53 g i)) ⊞₂ aux_sym_2010 G g ((Finset.range n).erase i) := by
  filter_upwards [AuxNs4788.eventually_filter_lem_39 g, eventually_gt_atTop i] with n hn hi
  rw [aux_eq_lem_9755 h hG (g := g) (s := {i}) ⟨hn, by simpa using hi, by simp⟩, finsetDef_130,
    eq_of_finset_lem_81 g (Finset.mem_range.2 hi) fun k => ?_, ite_eq_left (Finset.mem_singleton_self i), aux_sym_2010]
  · exact congrArg _ (aux_eq_lem_11186 fun k hk => ite_eq_right (by simpa using Finset.ne_of_mem_erase hk))
  · split_ifs
    exacts [aux_lem_844 h hG (aux_ne_zero_lem_581 g k), aux_lem_29883 h hG (aux_ne_zero_lem_581 g k)]

theorem submodule_zmod_eq_lem_3 {g : aux_sym_2902 p j} {i : ℕ} {u : W.M.F} (hu : (auxDef_9214 aux_sym_5913 g i).aux_sym_10349 W u) : ∀ᶠ n in atTop,
    aux_sym_6129 (aux_sym_3952 G (Submodule.span (ZMod p) {zmodDef_53 (aux_sym_53 g i)}) n) u = aux_sym_6129 (aux_sym_1152 G n) u ∧
    aux_sym_6129 (aux_sym_2010 G g ((Finset.range n).erase i)) u = aux_sym_6129 (aux_sym_1152 G n) u := by
  filter_upwards [eventually_filter_eq_lem_20 h hG g i, submodule_zmod_lem_8 h hG g i] with n hV hz
  have hf := aux_lem_844 h hG (aux_ne_zero_lem_581 g i)
  have hG' := aux_lem_29883 h hG (aux_ne_zero_lem_581 g i)
  rw [hV, hz, aux_eq_lem_12232 hf.1 (aux_lem_18084 hf.2) (of_finset_lem_20 h hG g i _) hu,
    aux_eq_lem_12232 hG'.1 (aux_lem_18084 hG'.2) (of_finset_lem_20 h hG g i _) hu]
  exact ⟨rfl, rfl⟩

theorem eventually_filter_eq_lem_31 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) {x : aux_sym_6687 W (j + 1)} (hx : Eqv x) (hle : Le x (aux_sym_9505 W))
    (hip : ∀ L, AuxNs2909 L → aux_sym_6129 (x L) (G.up (j + 1) L) = j * aux_sym_197 η) : ∀ᶠ n in atTop, aux_sym_6129 (aux_sym_1152 G n) (x (aux_sym_9634 a)) = j * aux_sym_197 η := by
  obtain ⟨g, rfl⟩ := aux_eq_lem_1669 ha
  filter_upwards [finsupp_of_nnreal_lem_3 h hG g 0 hx (ϱ := 1) (by simpa using hle) (by simpa using hip),
    eventually_filter_eq_lem_21 h hG g (Finsupp.single 0 ((1 : ℝ≥0) : ℝ))] with n hn e
  rw [hn.2, e]
  simp

theorem eventually_filter_eq_lem_11 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) : ∀ᶠ n in atTop, aux_sym_6129 (aux_sym_1152 G n) (auxDef_6216 G (aux_sym_9634 a)) = j * aux_sym_197 η :=
  eventually_filter_eq_lem_31 h hG ha (hG.aux_sym_7143 h).eqv (hG.aux_sym_3726 h) fun _ hL => (hG.nnreal_eq_zero_lem_8 h hL).1

theorem eventually_filter_eq_lem_4 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) : ∀ᶠ n in atTop, aux_sym_6129 (aux_sym_1152 G n) (aux_sym_9505 W (aux_sym_9634 a)) = j * aux_sym_197 η :=
  eventually_filter_eq_lem_31 h hG ha aux_lem_13833 aux_lem_10197 (hG.zmod_lt_lem_8 h j.le_succ).2.2.2.2.1

theorem eventually_filter_eq_lem_26 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) : ∀ᶠ n in atTop, aux_sym_6129 (aux_sym_1152 G n) (G.up (j + 1) (aux_sym_9634 a)) = j * aux_sym_197 η :=
  (eventually_filter_subset_lem_2 a).mono fun n hn => by rw [← aux_eq_lem_12005 h hG, eq_of_finset_lem_74 h hG bot_le ha hn]

theorem aux_eq_lem_13614 (n : ℕ) : aux_sym_6129 (aux_sym_1152 G n) (aux_sym_1152 G n) = n * (j * aux_sym_197 η) := by
  rw [← aux_eq_lem_12005 h hG, (finrank_submodule_eq_lem_12 h hG bot_le bot_le).1]
  simp

theorem aux_eq_lem_2213 {AuxStruct50 : Submodule (ZMod p) (auxDef_270 p)} {n : ℕ} (hB : AuxStruct50 ≤ aux_sym_7833 p n) :
    aux_sym_6129 (aux_sym_1152 G n) (aux_sym_3952 G AuxStruct50 n) = n * (j * aux_sym_197 η) := by
  rw [← aux_eq_lem_12005 h hG, (finrank_submodule_eq_lem_12 h hG bot_le hB).1]
  simp

theorem submodule_zmod_eq_lem {d : auxDef_270 p} (hd : d ≠ 0) {n : ℕ} (hB : Submodule.span (ZMod p) {d} ≤ aux_sym_7833 p n) :
    aux_sym_2804 (aux_sym_3952 G (Submodule.span (ZMod p) {d}) n) ^ 2 = n * (j * aux_sym_197 η) + Real.log p := by
  rw [← aux_sym_2604, (finrank_submodule_eq_lem_12 h hG hB hB).1, inf_idem, finrank_span_singleton hd]
  simp

theorem submodule_zmod_lem_4 (d : auxDef_270 p) : aux_sym_7570 (aux_sym_1152 G) (aux_sym_3952 G (Submodule.span (ZMod p) {d})) :=
  let ⟨_, hn⟩ := (submodule_zmod_le_lem d).exists
  aux_lem_10667 h hG hn

end AuxNs1518

end aux_sym_4249.aux_sym_1256
