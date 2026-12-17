module

public import Proofs.Measure.MeasureSubmoduleLinIndepLe6

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_788 (aux_lem_32861)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_1069 (of_finset_lem_354 aux_eq_lem_2021)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6681
export _root_.aux_sym_4249.aux_sym_1256.AuxNs6681 (mono)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6681
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (dist_eq_lem_41 aux_lem_10197)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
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

namespace AuxNs1518

theorem aux_eq_lem_14443 (g : aux_sym_2902 p j) (i : ℕ) :
    aux_decl_574 (aux_sym_7793 _ aux_sym_5913 g)⁻¹ (aux_sym_9634 (aux_sym_53 g i)) = aux_sym_271 (p ^ (j + 1)) (aux_sym_5913 i) := by
  have h := aux_sym_1069.aux_eq_lem_2021 (aux_sym_7793 (p ^ (j + 1)) aux_sym_5913 g)⁻¹ (aux_sym_9634 (aux_sym_253 i : aux_sym_7019 p j))
  rw [inv_inv, eq_of_zmod_lem_98 aux_sym_5913 aux_sym_2305] at h
  exact h.trans (finsupp_eq_lem_8 aux_sym_5913 i)

theorem aux_lem_12405 (g : aux_sym_2902 p j) (i : ℕ) : AuxNs2909 (aux_sym_9634 (aux_sym_53 g i)) := aux_sym_7945.aux_lem_5230 g i

theorem aux_lem_18084 {g : aux_sym_2902 p j} {i : ℕ} {y : W.M.F} (hy : aux_sym_34 (aux_sym_9634 (aux_sym_53 g i)) y) :
    (auxDef_9214 aux_sym_5913 g i).aux_sym_7508 y := by
  have h := hy.smul (aux_sym_7793 (p ^ (j + 1)) aux_sym_5913 g)⁻¹
  rw [aux_eq_lem_14443] at h
  exact h.aux_sym_7447 (I := {aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 i)}) fun x y e => by
    simp only [aux_sym_271]; rw [e _ (by simp)]

theorem iff_of_finset_lem_57 {q i : ℕ} {s : Finset ℕ} :
    aux_sym_225 q (aux_sym_5913 i) ∈ s.image (fun l => aux_sym_225 q (aux_sym_5913 l)) ↔ i ∈ s := by
  simp only [Finset.mem_image]
  refine ⟨fun ⟨l, hl, e⟩ => ?_, fun h => ⟨i, h, rfl⟩⟩
  rwa [← aux_sym_5913.injective (congrArg Prod.snd e : aux_sym_5913 l = aux_sym_5913 i)]

theorem aux_iff_lem_1740 {q n i : ℕ} : aux_sym_225 q (aux_sym_5913 i) ∈ finsetDef_233 q aux_sym_5913 n ↔ i < n := by
  rw [finsetDef_233, iff_of_finset_lem_57, Finset.mem_range]

theorem aux_lem_21934 {g : aux_sym_2902 p j} {i n : ℕ} (hg : AuxNs4788.AuxStruct101 g n) (hi : i < n) {y : W.M.F}
    (hy : (auxDef_9214 aux_sym_5913 g i).aux_sym_7508 y) : AuxNs6681 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 n) y := by
  have h := (AuxNs6681.mono hy (Finset.singleton_subset_iff.2 (aux_iff_lem_1740.2 hi))).renaming
    (of_zmod_lem_116 aux_sym_5913 aux_sym_2305 hg)
  simpa only [auxDef_9214, smul_inv_smul] using h

theorem of_finset_lem_354 (I : Finset aux_sym_247) : DependsOn (aux_sym_9859 I) (I : Set aux_sym_247) :=
  aux_sym_1069.of_finset_lem_354 I

variable [W.IsDense]

private theorem aux_eq_lem_10560 {q l : ℕ} (hq : 2 ≤ q) {ω ω' : aux_sym_1797} (h : aux_sym_271 q l ω = aux_sym_271 q l ω') :
    ω (aux_sym_225 q l) = ω' (aux_sym_225 q l) := by
  have hs : AuxClass.size (aux_sym_225 q l) = q := by simp [aux_sym_225, AuxClass.size]; omega
  have := congrArg ZMod.val h
  simp only [aux_sym_271] at this
  rw [ZMod.val_cast_of_lt ((ω _).2.trans_eq hs), ZMod.val_cast_of_lt ((ω' _).2.trans_eq hs)] at this
  exact Fin.ext this

theorem aux_lem_28234 {g : aux_sym_2902 p j} {i : ℕ} {σ : Type} [Fintype σ] (ι : σ → ℕ) (hι : ∀ α, ι α ≠ i)
    {y : W.M.F} (hy : aux_sym_34 (fun ω α => aux_sym_9634 (aux_sym_53 g (ι α)) ω) y) : (auxDef_9214 aux_sym_5913 g i).aux_sym_10349 W y := by
  classical
  refine ((hy.smul (aux_sym_7793 (p ^ (j + 1)) aux_sym_5913 g)⁻¹).aux_sym_7447
    (I := Finset.univ.image fun α => aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 (ι α)))
    fun x x' e => funext fun α => ?_).aux_sym_90
    (Finset.disjoint_singleton_left.2 ?_)
  · show aux_decl_574 _ (aux_sym_9634 (aux_sym_53 g (ι α))) x = aux_decl_574 _ (aux_sym_9634 (aux_sym_53 g (ι α))) x'
    rw [aux_eq_lem_14443]; simp only [aux_sym_271]; rw [e _ (by simp)]
  · simp only [Finset.mem_image, not_exists, not_and]
    exact fun α _ e => hι α (aux_sym_5913.injective (congrArg Prod.snd e))

theorem aux_lem_5568 {g : aux_sym_2902 p j} {i l : ℕ} (hl : l ≠ i) {y : W.M.F} (hy : aux_sym_34 (aux_sym_9634 (aux_sym_53 g l)) y) :
    (auxDef_9214 aux_sym_5913 g i).aux_sym_10349 W y :=
  aux_lem_28234 (σ := Unit) (fun _ => l) (fun _ => hl) (hy.mono fun _ _ e => congrFun e ())

theorem aux_lem_21501 {g : aux_sym_2902 p j} {i : ℕ} (hg : ∀ l < i, aux_sym_53 g l = aux_sym_253 l) {y : W.M.F}
    (hy : aux_sym_34 (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 i)) y) : (auxDef_9214 aux_sym_5913 g i).aux_sym_10349 W y := by
  refine aux_lem_28234 (σ := Fin i) Fin.val (fun α => α.2.ne)
    (hy.mono fun x x' e => funext fun ⟨n, hn⟩ => ?_)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
  have hl := Finset.mem_range.1 hl
  have := congrFun e ⟨l, hl⟩
  simp only [hg l hl, finsupp_eq_lem_8 aux_sym_5913 l] at this
  exact aux_eq_lem_10560 aux_sym_2305 this

theorem of_finset_lem_35 {g : aux_sym_2902 p j} {i n : ℕ} (hg : AuxNs4788.AuxStruct101 g n) (hi : i < n) {I : Finset aux_sym_247}
    (hI : Disjoint (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 n) I) {y : W.M.F} (hy : AuxNs6681 I y) :
    (auxDef_9214 aux_sym_5913 g i).aux_sym_10349 W y := by
  have e : (aux_sym_7793 (p ^ (j + 1)) aux_sym_5913 g)⁻¹ • y = y := hy _ _ (of_zmod_lem_116 aux_sym_5913 aux_sym_2305 hg).aux_decl_130 hI.symm
  show AuxNs1285 W {aux_sym_225 _ _} ((aux_sym_7793 _ aux_sym_5913 g)⁻¹ • y)
  rw [e]
  exact hy.aux_sym_90 (Finset.disjoint_singleton_left.2 (Finset.disjoint_left.1 hI (aux_iff_lem_1740.2 hi)))

theorem aux_eq_lem_12232 {B : aux_sym_788} {x y u : W.M.F} (hN : AuxNs3846 x) (hx : B.aux_sym_7508 x) (hy : B.aux_sym_10349 W y)
    (hu : B.aux_sym_10349 W u) : aux_sym_6129 (x ⊞₂ y) u = aux_sym_6129 y u := by
  have hK : AuxNs5943 (Set.range fun c : ℝ≥0 => c • x) := ⟨⟨0, aux_sym_10020.nnreal_eq_zero_lem_2 x⟩,
    by rintro c _ ⟨c', rfl⟩; exact ⟨c * c', mul_smul c c' x⟩,
    by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (aux_sym_2792 a b x).symm⟩⟩
  have := (dist_eq_lem_41 hK (fun z ⟨c, e⟩ => e ▸ ⟨fun q hq => by
      rw [aux_sym_1725]; exact mul_nonpos_of_nonneg_of_nonpos c.2 (hN q hq),
      (aux_sym_6925 B).1.smul c x hx⟩)
    ⟨1, one_smul _ x⟩ ⟨0, aux_sym_10020.nnreal_eq_zero_lem_2 x⟩ hy hu).2.1
  rwa [aux_sym_3680, aux_eq_zero_lem_235, zero_add] at this

theorem aux_lem_3230 (g : aux_sym_2902 p j) (s : Finset ℕ) {x : ℕ → W.M.F}
    (hx : ∀ l, AuxNs3846 (x l) ∧ aux_sym_34 (aux_sym_9634 (aux_sym_53 g l)) (x l)) :
    ∃ 𝒦 : Set W.M.F, AuxNs938 𝒦 ∧ ∀ l ∈ s, x l ∈ 𝒦 := by
  obtain ⟨𝒦, h_step_11735, hx', -⟩ := aux_mem_lem_1470 (σ := s) (Z := fun α => aux_sym_9634 (aux_sym_53 g α))
    (aux_iff_lem_1763.1 (aux_lem_14047 g (Function.Embedding.subtype _))).2 (x := fun α => x α) fun α => hx α
  exact ⟨𝒦, h_step_11735, fun l hl => hx' ⟨l, hl⟩⟩

theorem eq_of_finset_lem_81 (g : aux_sym_2902 p j) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) {x : ℕ → W.M.F}
    (hx : ∀ l, AuxNs3846 (x l) ∧ aux_sym_34 (aux_sym_9634 (aux_sym_53 g l)) (x l)) : aux_sym_4518 s x = x i ⊞₂ aux_sym_4518 (s.erase i) x := by
  classical
  obtain ⟨𝒦, h_step_11735, hK⟩ := aux_lem_3230 g s hx
  conv_lhs => rw [← Finset.insert_erase hi]
  exact eq_of_finset_lem_289 h_step_11735 (by simp) fun l hl => hK l (by rwa [Finset.insert_erase hi] at hl)

omit [W.IsDense] in
theorem aux_eq_lem_11186 {s : Finset ℕ} {x y : ℕ → W.M.F} (e : ∀ l ∈ s, x l = y l) :
    aux_sym_4518 s x = aux_sym_4518 s y := aux_sym_7945.aux_eq_lem_11186 e

theorem aux_exists_lem_34 {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
    {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) {n : ℕ} (hn : finsuppDef_57 p n φ) :
    ∃ I, Disjoint (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 n) I ∧ AuxNs6681 I (aux_sym_1399 D η l G φ) := by
  obtain ⟨g, i, t, hi, ht, -⟩ := aux_sym_7945.linear_map_finset_iff_lem (j := j) hφ
  refine ⟨t.image fun i => aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 i), Finset.disjoint_left.2 fun x hx hx' => ?_,
    (finset_finsupp_eq_zero_lem h hG hφ).2 t fun m hm => not_not.1 fun aux_sym_8036 => hm ((ht m).2 aux_sym_8036)⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
  exact (ht a).1 (iff_of_finset_lem_57.1 hx') (hn a (Finset.mem_range.1 ha))

variable {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)

include h hG

theorem aux_sym_10068 : AuxStruct273 (G.up (j + 1)) := (aux_sym_8606.zmod_lt_lem_8 h hG (Nat.le_succ j)).1

theorem aux_lem_29883 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) :
    AuxNs3846 (G.up (j + 1) (aux_sym_9634 a)) ∧ aux_sym_34 (aux_sym_9634 a) (G.up (j + 1) (aux_sym_9634 a)) :=
  ⟨(aux_sym_10068 h hG).aux_sym_3123 _ (aux_lem_17204 ha),
    fun g hg => ((aux_sym_10068 h hG).eqv g _ (aux_lem_17204 ha)).trans (by rw [hg])⟩

theorem aux_lem_844 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) : AuxNs3846 (auxDef_6216 G (aux_sym_9634 a)) ∧ aux_sym_34 (aux_sym_9634 a) (auxDef_6216 G (aux_sym_9634 a)) :=
  have d := aux_sym_7945.of_zmod_lem_240 h hG (aux_lem_17204 ha); ⟨d.aux_sym_3123, d.fix⟩

theorem aux_lem_15172 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) :
    AuxNs3846 (aux_sym_7783 D η l j (aux_sym_9634 a)) ∧ aux_sym_34 (aux_sym_9634 a) (aux_sym_7783 D η l j (aux_sym_9634 a)) :=
  aux_sym_7945.aux_lem_26642 h hG (aux_lem_17204 ha)

theorem aux_eq_lem_3187 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) : aux_sym_2804 (G.up (j + 1) (aux_sym_9634 a)) ^ 2 = j * aux_sym_197 η :=
  aux_sym_8606.aux_sym_9005 h hG ((aux_lem_17204 ha).comp (zmod_lem_146 (Nat.le_succ j)))

theorem of_finset_lem_20 (g : aux_sym_2902 p j) (i : ℕ) (s : Finset ℕ) : (auxDef_9214 aux_sym_5913 g i).aux_sym_10349 W (aux_sym_2010 G g (s.erase i)) :=
  (aux_sym_788.aux_lem_32861 _).1.aux_sym_4518 fun l hl =>
    aux_lem_5568 (Finset.ne_of_mem_erase hl) (aux_lem_29883 h hG (aux_ne_zero_lem_581 g l)).2

theorem eventually_filter_eq_lem_20 (g : aux_sym_2902 p j) (i : ℕ) : ∀ᶠ n in atTop,
    aux_sym_1152 G n = G.up (j + 1) (aux_sym_9634 (aux_sym_53 g i)) ⊞₂ aux_sym_2010 G g ((Finset.range n).erase i) := by
  filter_upwards [eventually_filter_eq_lem_27 h hG g, Filter.eventually_gt_atTop i] with n hn hi
  rw [hn.2, aux_sym_2010, aux_sym_2010, eq_of_finset_lem_81 g (Finset.mem_range.2 hi) fun l => aux_lem_29883 h hG (aux_ne_zero_lem_581 g l)]

theorem submodule_zmod_lem_8 (g : aux_sym_2902 p j) (i : ℕ) :
    ∀ᶠ n in atTop, aux_sym_3952 G (Submodule.span (ZMod p) {zmodDef_53 (aux_sym_53 g i)}) n =
      auxDef_6216 G (aux_sym_9634 (aux_sym_53 g i)) ⊞₂ aux_sym_2010 G g ((Finset.range n).erase i) := by
  classical
  filter_upwards [AuxNs4788.eventually_filter_lem_39 g, Filter.eventually_gt_atTop i] with n hn hi
  have hi' := Finset.mem_range.2 hi
  rw [aux_eq_lem_9755 h hG (g := g) (s := {i}) ⟨hn, Finset.singleton_subset_iff.2 hi', by simp⟩, finsetDef_130,
    eq_of_finset_lem_81 g hi' fun l => by
      split_ifs
      exacts [aux_lem_844 h hG (aux_ne_zero_lem_581 g l), aux_lem_29883 h hG (aux_ne_zero_lem_581 g l)], aux_sym_2010]
  simp only [Finset.mem_singleton, ite_true]
  exact congrArg _ (aux_eq_lem_11186 fun l hl => by simp [Finset.ne_of_mem_erase hl])

theorem submodule_zmod_eq_lem_3 {g : aux_sym_2902 p j} {i : ℕ} {u : W.M.F} (hu : (auxDef_9214 aux_sym_5913 g i).aux_sym_10349 W u) : ∀ᶠ n in atTop,
    aux_sym_6129 (aux_sym_3952 G (Submodule.span (ZMod p) {zmodDef_53 (aux_sym_53 g i)}) n) u = aux_sym_6129 (aux_sym_1152 G n) u ∧
    aux_sym_6129 (aux_sym_2010 G g ((Finset.range n).erase i)) u = aux_sym_6129 (aux_sym_1152 G n) u := by
  filter_upwards [eventually_filter_eq_lem_20 h hG g i, submodule_zmod_lem_8 h hG g i] with n hV hz
  have hr := of_finset_lem_20 h hG g i (Finset.range n)
  have hG' := aux_lem_29883 h hG (aux_ne_zero_lem_581 g i)
  have hf := aux_lem_844 h hG (aux_ne_zero_lem_581 g i)
  rw [hz, hV, aux_eq_lem_12232 hG'.1 (aux_lem_18084 hG'.2) hr hu, aux_eq_lem_12232 hf.1 (aux_lem_18084 hf.2) hr hu]
  exact ⟨rfl, rfl⟩

theorem eventually_filter_eq_lem_31 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) {x : aux_sym_6687 W (j + 1)} (hx : Eqv x) (hle : Le x (aux_sym_9505 W))
    (hip : ∀ L, AuxNs2909 L → aux_sym_6129 (x L) (G.up (j + 1) L) = j * aux_sym_197 η) :
    ∀ᶠ n in atTop, aux_sym_6129 (aux_sym_1152 G n) (x (aux_sym_9634 a)) = j * aux_sym_197 η := by
  obtain ⟨g, rfl⟩ := aux_eq_lem_1669 ha
  have hU := finsupp_of_nnreal_lem_3 h hG g 0 hx (ϱ := 1) (by simpa using hle) (by simpa using hip)
  filter_upwards [hU, eventually_filter_eq_lem_21 h hG g (Finsupp.single 0 ((1 : ℝ≥0) : ℝ))] with n hn e
  rw [hn.2, e]
  simp

theorem eventually_filter_eq_lem_11 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) :
    ∀ᶠ n in atTop, aux_sym_6129 (aux_sym_1152 G n) (auxDef_6216 G (aux_sym_9634 a)) = j * aux_sym_197 η :=
  eventually_filter_eq_lem_31 h hG ha (aux_sym_8606.aux_sym_7143 h hG).eqv (aux_sym_8606.aux_sym_3726 h hG) fun _ hL => (aux_sym_8606.nnreal_eq_zero_lem_8 h hG hL).1

theorem eventually_filter_eq_lem_4 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) :
    ∀ᶠ n in atTop, aux_sym_6129 (aux_sym_1152 G n) (aux_sym_9505 W (aux_sym_9634 a)) = j * aux_sym_197 η :=
  eventually_filter_eq_lem_31 h hG ha aux_lem_13833 aux_lem_10197 (aux_sym_8606.zmod_lt_lem_8 h hG (Nat.le_succ j)).2.2.2.2.1

theorem eventually_filter_eq_lem_26 {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) :
    ∀ᶠ n in atTop, aux_sym_6129 (aux_sym_1152 G n) (G.up (j + 1) (aux_sym_9634 a)) = j * aux_sym_197 η := by
  filter_upwards [Filter.eventually_ge_atTop (a.support.sup id + 1)] with n hn
  rw [← aux_eq_lem_12005 h hG (d := n)]
  exact eq_of_finset_lem_74 h hG bot_le ha fun l hl =>
    Finset.mem_range.2 (by have := Finset.le_sup (f := id) hl; simp at this; omega)

theorem aux_eq_lem_13614 (n : ℕ) : aux_sym_6129 (aux_sym_1152 G n) (aux_sym_1152 G n) = n * (j * aux_sym_197 η) := by
  have := (finrank_submodule_eq_lem_12 h hG (AuxStruct50 := ⊥) (h_step_46006 := ⊥) (d := n) bot_le bot_le).1
  rwa [aux_eq_lem_12005 h hG, inf_idem, finrank_bot, Nat.cast_zero, zero_mul, add_zero] at this

theorem aux_eq_lem_2213 {AuxStruct50 : Submodule (ZMod p) (auxDef_270 p)} {n : ℕ} (hB : AuxStruct50 ≤ aux_sym_7833 p n) :
    aux_sym_6129 (aux_sym_1152 G n) (aux_sym_3952 G AuxStruct50 n) = n * (j * aux_sym_197 η) := by
  have := (finrank_submodule_eq_lem_12 h hG (AuxStruct50 := ⊥) (h_step_46006 := AuxStruct50) bot_le hB).1
  rwa [aux_eq_lem_12005 h hG, bot_inf_eq, finrank_bot, Nat.cast_zero, zero_mul, add_zero] at this

theorem submodule_zmod_eq_lem {d : auxDef_270 p} (hd : d ≠ 0) {n : ℕ} (hB : Submodule.span (ZMod p) {d} ≤ aux_sym_7833 p n) :
    aux_sym_2804 (aux_sym_3952 G (Submodule.span (ZMod p) {d}) n) ^ 2 = n * (j * aux_sym_197 η) + Real.log p := by
  have e := (finrank_submodule_eq_lem_12 h hG hB hB).1
  rw [inf_idem, finrank_span_singleton hd, Nat.cast_one, one_mul] at e
  rw [← e, aux_sym_2604]

theorem submodule_zmod_lem_4 (d : auxDef_270 p) : aux_sym_7570 (aux_sym_1152 G) (aux_sym_3952 G (Submodule.span (ZMod p) {d})) := by
  refine aux_lem_10667 h hG (d₀ := d.support.sup id + 1)
    ((Submodule.span_singleton_le_iff_mem _ _).2 ((Finsupp.mem_supported _ _).2 fun l hl => ?_))
  simpa [Nat.lt_succ_iff] using Finset.le_sup (f := id) hl

end AuxNs1518

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
