module

public import Proofs.LinearMap.LinearMapZmodFilterIff2

public import Proofs.Metric.DistNnrealFinsetEq11

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_788 (Is aux_sym_5928 move aux_sym_191 aux_lem_7423 top)
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_788 (aux_sym_155 aux_eq_lem_10598 aux_sym_353)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_1069 (of_finset_lem_354 of_finset_lem_187)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_34
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_34 (smul)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_34
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Indep
export _root_.aux_sym_4249.aux_sym_1256.Indep (aux_decl_574)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Indep
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5943
export _root_.aux_sym_4249.aux_sym_1256.AuxNs5943 (aux_sym_4518)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5943
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (AuxNs2493 aux_eq_lem_11186 of_finset_lem_31 aux_lem_19882 aux_lem_19155 aux_eq_lem_11065)
export _root_.aux_sym_4249.aux_sym_1256 (aux_eq_lem_14066 nnreal_eq_lem_4 aux_eq_lem_4383 aux_iff_lem_1763)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2493
export _root_.aux_sym_4249.aux_sym_1256.AuxNs2493 (box aux_sym_4518 aux_sym_5807 smul)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2493
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6681
export _root_.aux_sym_4249.aux_sym_1256.AuxNs6681 (mono)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6681
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2909
export _root_.aux_sym_4249.aux_sym_1256.AuxNs2909 (aux_decl_574)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2909
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1767
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {ι : ℕ ↪ ℕ} {g : aux_sym_2902 p j} {d : ℕ}
  {β β' : ℕ →₀ ℝ}

theorem aux_le_lem_115 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)

abbrev aux_sym_7649 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) (l : ℕ) : aux_sym_1797 → ZMod (p ^ (j + 1)) := aux_sym_198 _ ι (aux_sym_53 g l)

private theorem aux_eq_lem_2329 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) (l : ℕ) :
    aux_sym_7649 ι g l = aux_decl_574 (aux_sym_7793 _ ι g) (aux_sym_271 _ (ι l)) :=
  (finsupp_eq_of_zmod_lem_2 (aux_le_lem_115 p j) ι g l).symm

private theorem aux_iff_lem_1797 (m : ℕ) (ω ω' : aux_sym_1797) :
    aux_sym_271 (p ^ (j + 1)) m ω = aux_sym_271 _ m ω' ↔ ω (aux_sym_225 (p ^ (j + 1)) m) = ω' (aux_sym_225 _ m) := by
  have lt : ∀ ω : aux_sym_1797, (ω (aux_sym_225 (p ^ (j + 1)) m) : ℕ) < p ^ (j + 1) :=
    fun ω => (ω _).2.trans_eq (Nat.sub_add_cancel (aux_le_lem_115 p j))
  rw [aux_sym_271, aux_sym_271, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt (lt ω'),
    Fin.val_inj]

private theorem of_finset_lem_145 (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    DependsOn (fun ω (l : s) => aux_sym_271 q (ι l) ω) ↑(s.image fun l => aux_sym_225 q (ι l)) := by
  intro x y h; funext l
  exact congrArg (fun n : ℕ => (n : ZMod q))
    (congrArg _ (h _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ l.2))))

theorem aux_lem_1526 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    AuxNs2909 fun ω α => aux_sym_7649 ι g (i α) ω := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h := AuxNs2909.aux_decl_574 (aux_lem_25377 (aux_le_lem_115 p j) (i.trans ι)) (aux_sym_7793 _ ι g)
  convert h using 1; funext ω α; exact congrFun (aux_eq_lem_2329 ι g (i α)) ω

theorem of_finset_lem_372 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) (s : Finset ℕ) : AuxNs2909 fun ω (l : s) => aux_sym_7649 ι g l ω :=
  aux_lem_1526 ι g (Function.Embedding.subtype _)

theorem aux_lem_3304 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) (l : ℕ) : AuxNs2909 (aux_sym_7649 ι g l) :=
  (aux_iff_lem_1763.1 (aux_lem_1526 ι g (Function.Embedding.punit l))).1 ()

theorem aux_lem_8596 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) (l : ℕ) : (auxDef_9214 ι g l).Is (aux_sym_7649 ι g l) := by
  have h := aux_lem_19882 (aux_le_lem_115 p j) (ι l)
  unfold aux_sym_788.Is at h ⊢; rw [aux_eq_lem_2329, aux_eq_lem_11065, h]; rfl

theorem aux_eq_lem_16504 (g' : aux_sym_2902 p j) (l : ℕ) : aux_decl_574 (aux_sym_7793 _ ι g') (aux_sym_7649 ι g l) = aux_sym_7649 ι (g' * g) l :=
  eq_of_zmod_lem_98 ι (aux_le_lem_115 p j) g' _

theorem of_finset_lem_306 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) {s t : Finset ℕ} (h : Disjoint s t) :
    Indep (fun ω (l : s) => aux_sym_7649 ι g l ω) fun ω (l : t) => aux_sym_7649 ι g l ω := by
  have key := Indep.aux_decl_574 (of_finset_lem_76 (of_finset_lem_145 (p ^ (j + 1)) ι s)
    (of_finset_lem_145 (p ^ (j + 1)) ι t)
    ((Finset.disjoint_image fun _ _ e => ι.injective (aux_lem_32138.1 e)).2 h))
    (aux_sym_7793 _ ι g)
  convert key using 1 <;> funext ω l <;> exact congrFun (aux_eq_lem_2329 ι g l) ω

theorem eq_of_finset_lem_178 {I : Finset aux_sym_247} {z : W.M.F} (h : AuxNs6681 I z)
    (hI : ∀ l, aux_sym_225 (p ^ (j + 1)) (ι l) ∉ I) (g : aux_sym_2902 p j) : aux_sym_7793 _ ι g • z = z := by
  obtain ⟨n, hn⟩ := (AuxNs4788.eventually_filter_lem_39 g).exists
  refine h _ _ (of_zmod_lem_116 ι (aux_le_lem_115 p j) hn) (Finset.disjoint_left.2 fun a ha hb => ?_)
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hb; exact hI l ha

theorem aux_lem_21934 (hg : AuxNs4788.AuxStruct101 g d) {l : ℕ} (hl : l < d) {z : W.M.F} (h : (auxDef_9214 ι g l).aux_sym_7508 z) :
    AuxNs6681 (finsetDef_233 (p ^ (j + 1)) ι d) z := by
  have h1 := AuxNs6681.mono (I := {aux_sym_225 (p ^ (j + 1)) (ι l)}) (y := (aux_sym_7793 _ ι g)⁻¹ • z) h
    (Finset.singleton_subset_iff.2 (aux_iff_lem_1740.2 ⟨l, hl, rfl⟩))
  simpa [smul_inv_smul] using AuxNs6681.renaming h1 (of_zmod_lem_116 ι (aux_le_lem_115 p j) hg)

def aux_sym_5188 (W : zmodPrimeDef_17 p) (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) : Set W.M.F :=
  {z | ∀ l, aux_sym_10020.aux_sym_5591 ((auxDef_9214 ι g l).top W) ((auxDef_9214 ι g l).aux_sym_191 W) z}

theorem aux_lem_12716 : AuxNs5943 (aux_sym_5188 W ι g) := by
  have o l := aux_sym_788.aux_sym_2786 (W := W) (auxDef_9214 ι g l)
  refine ⟨fun l => by simp [aux_sym_10020.aux_sym_5591, aux_sym_10020.aux_eq_zero_lem_1076], fun c z hz l => ?_,
    fun x hx y hy l => ?_⟩
  · exact (o l).aux_iff_lem_232.1 ((o l).aux_sym_5039 ((o l).aux_iff_lem_232.2 (hz l)) c)
  · exact (o l).aux_iff_lem_232.1
      ((o l).aux_lem_29127 ((o l).aux_iff_lem_232.2 (hx l)) ((o l).aux_iff_lem_232.2 (hy l)))

private theorem eq_of_finset_lem_210 {a : auxDef_4947} {I : Finset aux_sym_247} (h : Renaming a.1 I) :
    a • finsetDef_215 W I = finsetDef_215 W I :=
  (aux_sym_788.aux_eq_lem_13221 (B := ⟨a, I⟩) (B' := aux_sym_788.aux_decl_51 I) h.eq_of_finset_lem_403.2).trans (one_smul _ _)

theorem eq_of_finset_lem_288 {a : auxDef_4947} {I : Finset aux_sym_247} (h : Renaming a.1 I) :
    a • aux_sym_9505 W (aux_sym_9859 I) = aux_sym_9505 W (aux_sym_9859 I) ∧ a • finsetDef_215 W I = finsetDef_215 W I := by
  refine ⟨?_, eq_of_finset_lem_210 h⟩
  rw [aux_sym_7913 a ⟨I, aux_sym_1069.of_finset_lem_354 I⟩]
  refine aux_eq_lem_12077 (fun _ _ e => (aux_sym_1069.of_finset_lem_187 h (aux_sym_1069.of_finset_lem_354 I))
    fun n hn => congrFun e ⟨n, hn⟩) fun ω ω' hω => ?_
  have := h.2 ((↑a : Equiv.Perm aux_sym_1797).symm ω) ((↑a : Equiv.Perm aux_sym_1797).symm ω') hω
  simp only [Equiv.apply_symm_apply] at this; exact this

theorem aux_eq_lem_665 (a : auxDef_4947) (n n' : W.M.F) (b : ℝ) : a • aux_sym_5807 n n' b = aux_sym_5807 (a • n) (a • n') b := by
  unfold aux_sym_5807; rw [aux_sym_5795, nnreal_eq_lem_4, nnreal_eq_lem_4]

theorem aux_eq_lem_9631 (g' : aux_sym_2902 p j) : aux_sym_7793 _ ι g' • aux_sym_318 W ι g β = aux_sym_318 W ι (g' * g) β := by
  unfold aux_sym_318; rw [eq_of_finset_lem_52]; refine aux_eq_lem_11186 fun l _ => ?_
  have hB : auxDef_9214 ι (g' * g) l = aux_sym_788.move (aux_sym_7793 (p ^ (j + 1)) ι g') (auxDef_9214 ι g l) := by
    simp [auxDef_9214, aux_sym_788.move, map_mul]
  rw [hB, (aux_sym_788.aux_eq_lem_10598 _ _).1, (aux_sym_788.aux_eq_lem_10598 _ _).2, aux_eq_lem_665]

theorem of_finset_lem_143 (hg : AuxNs4788.AuxStruct101 g d) (hβ : β.support ⊆ Finset.range d) :
    AuxNs6681 (finsetDef_233 (p ^ (j + 1)) ι d) (aux_sym_318 W ι g β) := by
  have hc := (of_finset_lem_31 (X := W.M.F) (finsetDef_233 (p ^ (j + 1)) ι d)).1
  unfold aux_sym_318; refine AuxNs5943.aux_sym_4518 hc fun l hl => ?_
  have h_step_42921 : l < d := Finset.mem_range.1 (hβ hl)
  obtain ⟨ht, hn⟩ := aux_sym_788.aux_lem_7423 (W := W) (auxDef_9214 ι g l)
  exact hc.box _ (hc.smul _ _ (aux_lem_21934 hg h_step_42921 ht)) _ (hc.smul _ _ (aux_lem_21934 hg h_step_42921 hn))

theorem finset_eq_lem_15 (W : zmodPrimeDef_17 p) (j d : ℕ) : ∃ τ : auxDef_4947, ∀ (g : aux_sym_2902 p j) (β : ℕ →₀ ℝ),
    AuxNs4788.AuxStruct101 g d → β.support ⊆ Finset.range d → τ • aux_sym_318 W aux_sym_5913 g β = aux_sym_318 W auxDef_6369 g β := by
  obtain ⟨τ, hc, hm⟩ := zmod_lt_lem_4 (aux_le_lem_115 p j) d
  refine ⟨τ, fun g β hg hβ => ?_⟩
  unfold aux_sym_318; rw [eq_of_finset_lem_52]; refine aux_eq_lem_11186 fun l hl => ?_
  obtain ⟨h1, h2⟩ := hm l (Finset.mem_range.1 (hβ hl))
  have hB : aux_sym_788.move τ (auxDef_9214 aux_sym_5913 g l) = ⟨aux_sym_7793 _ auxDef_6369 g * τ, {aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 l)}⟩ := by
    simp [auxDef_9214, aux_sym_788.move, hc g hg]
  have ht : (aux_sym_788.move τ (auxDef_9214 aux_sym_5913 g l)).top W = (auxDef_9214 auxDef_6369 g l).top W := by
    rw [hB]; unfold aux_sym_788.top aux_sym_788.aux_sym_353; simp [auxDef_9214, Subgroup.coe_mul, aux_sym_384.move_mul, h1]
  have hn : (aux_sym_788.move τ (auxDef_9214 aux_sym_5913 g l)).aux_sym_191 W = (auxDef_9214 auxDef_6369 g l).aux_sym_191 W := by
    refine aux_sym_788.aux_eq_lem_13221 ?_
    rw [hB]; unfold aux_sym_788.aux_sym_5928; simp [auxDef_9214, Subgroup.coe_mul, aux_sym_384.move_mul, h2]
  rw [aux_eq_lem_665, ← (aux_sym_788.aux_eq_lem_10598 _ _).1, ← (aux_sym_788.aux_eq_lem_10598 _ _).2, ht, hn]

variable [W.IsDense]

private theorem of_finset_lem_388 {I : Finset aux_sym_247} {x : W.M.F} (h : AuxNs6681 I x) :
    aux_sym_10020.aux_sym_5591 (aux_sym_9505 W (aux_sym_9859 I)) (finsetDef_215 W I) x :=
  (of_finset_lem_244 I).aux_iff_lem_232.1 h.aux_sym_10934

private theorem of_finset_lem_294 {I J : Finset aux_sym_247} {x : W.M.F} (h : AuxNs6681 J x) (hd : Disjoint I J) :
    aux_sym_10020.aux_sym_5591 (aux_sym_9505 W (aux_sym_9859 I)) (finsetDef_215 W I) x :=
  (of_finset_lem_244 I).aux_iff_lem_232.1 fun t => aux_lem_19155 (h.aux_sym_90 hd t)

omit [W.IsDense] in
private theorem aux_sym_997 (r : auxDef_4947) {a b z : W.M.F} (hp : aux_sym_10020.aux_sym_5591 a b (r⁻¹ • z)) :
    aux_sym_10020.aux_sym_5591 (r • a) (r • b) z := by
  unfold aux_sym_10020.aux_sym_5591 at hp ⊢; rw [← smul_inv_smul r z, aux_sym_5245, aux_sym_5245]; exact hp

theorem mem_of_finset_lem_108 {I : Finset aux_sym_247} {z : W.M.F} (h : AuxNs6681 I ((aux_sym_7793 _ ι g)⁻¹ • z))
    (hI : ∀ l, aux_sym_225 (p ^ (j + 1)) (ι l) ∉ I ∨ I ⊆ {aux_sym_225 (p ^ (j + 1)) (ι l)}) : z ∈ aux_sym_5188 W ι g := by
  intro l; rw [aux_sym_788.aux_sym_155]; apply aux_sym_997
  rcases hI l with hn | hsub
  · exact of_finset_lem_294 h (Finset.disjoint_singleton_left.2 hn)
  · exact of_finset_lem_388 (AuxNs6681.mono h hsub)

theorem aux_mem_lem_2355 {m : ℕ} {z : W.M.F} (h : (auxDef_9214 ι g m).aux_sym_7508 z) : z ∈ aux_sym_5188 W ι g := by
  refine mem_of_finset_lem_108 (I := {aux_sym_225 (p ^ (j + 1)) (ι m)}) h fun l => ?_
  by_cases hl : aux_sym_225 (p ^ (j + 1)) (ι l) = aux_sym_225 (p ^ (j + 1)) (ι m) <;> simp [hl]

theorem aux_mem_lem_1359 {m : ℕ} {z : W.M.F} (h : aux_sym_34 (aux_sym_7649 ι g m) z) : z ∈ aux_sym_5188 W ι g := by
  refine aux_mem_lem_2355 (m := m) ?_
  have h' := aux_sym_34.smul h (aux_sym_7793 _ ι g)⁻¹
  rw [aux_eq_lem_2329, ← aux_eq_lem_8772, inv_mul_cancel] at h'
  exact h'.aux_sym_7447 (aux_lem_14394 (Finset.mem_singleton_self _))

theorem mem_of_finset_lem_8 {I : Finset aux_sym_247} {z : W.M.F} (h : AuxNs6681 I z)
    (hI : ∀ l, aux_sym_225 (p ^ (j + 1)) (ι l) ∉ I) (g : aux_sym_2902 p j) : z ∈ aux_sym_5188 W ι g :=
  mem_of_finset_lem_108 (I := I) (by rwa [inv_smul_eq_iff.2 (eq_of_finset_lem_178 h hI g).symm])
    fun l => Or.inl (hI l)

theorem aux_lem_16804 (l : ℕ) (b : ℝ) :
    AuxNs2493 (aux_sym_5188 W ι g) (aux_sym_5807 ((auxDef_9214 ι g l).top W) ((auxDef_9214 ι g l).aux_sym_191 W) b)
      fun z => b * aux_sym_6129 z ((auxDef_9214 ι g l).top W) := by
  obtain ⟨h1, h2⟩ := aux_sym_788.aux_lem_7423 (W := W) (auxDef_9214 ι g l)
  exact AuxNs2493.aux_sym_5807 aux_lem_12716 (aux_mem_lem_2355 h1) (aux_mem_lem_2355 h2) (fun z hz => hz l) b

theorem sum_lem_153 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) (β : ℕ →₀ ℝ) : AuxNs2493 (aux_sym_5188 W ι g) (aux_sym_318 W ι g β)
    fun z => β.sum fun l b => b * aux_sym_6129 z ((auxDef_9214 ι g l).top W) :=
  (AuxNs2493.aux_sym_4518 aux_lem_12716 fun l _ => aux_lem_16804 l (β l)).congr fun _ _ => rfl

omit [W.IsDense] in
theorem aux_eq_zero_lem_489 : aux_sym_318 W ι g 0 = 0 := by simp [aux_sym_318]

theorem aux_eq_lem_2660 : aux_sym_318 W ι g (β + β') = aux_sym_318 W ι g β ⊞₂ aux_sym_318 W ι g β' :=
  (sum_lem_153 ι g _).aux_lem_392 (AuxNs2493.box aux_lem_12716 (sum_lem_153 ι g β) (sum_lem_153 ι g β'))
    fun z _ => Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem aux_eq_lem_6660 (c : ℝ≥0) : aux_sym_318 W ι g ((c : ℝ) • β) = c • aux_sym_318 W ι g β := by
  refine (sum_lem_153 ι g _).aux_lem_392 (AuxNs2493.smul aux_lem_12716 (sum_lem_153 ι g β) c) fun z _ => ?_
  rw [Finsupp.sum_smul_index (fun _ => zero_mul _), Finsupp.mul_sum]
  simp only [mul_assoc]

theorem finsupp_eq_lem_135 (l : ℕ) (b : ℝ) :
    aux_sym_318 W ι g (Finsupp.single l b) = aux_sym_5807 ((auxDef_9214 ι g l).top W) ((auxDef_9214 ι g l).aux_sym_191 W) b :=
  (sum_lem_153 ι g _).aux_lem_392 (aux_lem_16804 l b) fun z _ => Finsupp.sum_single_index (zero_mul _)

theorem finsupp_eq_of_nnreal_lem_2 (l : ℕ) (c : ℝ≥0) :
    aux_sym_318 W ι g (Finsupp.single l c) = c • aux_sym_9505 W (aux_sym_7649 ι g l) := by
  have h0 : (-(c : ℝ)).toNNReal = 0 := Real.toNNReal_of_nonpos (neg_nonpos.2 c.2)
  rw [finsupp_eq_lem_135, (aux_lem_8596 ι g l).top]; simp [aux_sym_5807, h0, aux_sym_10020.nnreal_eq_zero_lem_2]

theorem finsupp_sum_of_finset_lem (s : Finset ℕ) :
    aux_sym_318 W ι g (∑ l ∈ s, Finsupp.single l 1) =
        aux_sym_7793 _ ι g • aux_sym_9505 W (aux_sym_9859 (s.image fun l => aux_sym_225 (p ^ (j + 1)) (ι l))) ∧
      aux_sym_318 W ι g (∑ l ∈ s, Finsupp.single l (-1)) =
        aux_sym_7793 _ ι g • finsetDef_215 W (s.image fun l => aux_sym_225 (p ^ (j + 1)) (ι l)) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : aux_sym_9505 W (aux_sym_9859 (∅ : Finset aux_sym_247)) = 0 := by
      rw [← aux_eq_zero_lem_579 (W := W) ()]
      exact aux_eq_lem_12077 (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
    have h1 : finsetDef_215 W (∅ : Finset aux_sym_247) = 0 := by
      have := of_finset_lem_244 (W := W) (∅ : Finset aux_sym_247)
      rwa [aux_sym_6440.aux_sym_9799, h0, aux_sym_3680] at this
    simp [h0, h1, aux_sym_9332, aux_eq_zero_lem_489]
  | insert a s ha ih =>
    have hd : Disjoint {aux_sym_225 (p ^ (j + 1)) (ι a)} (s.image fun l => aux_sym_225 (p ^ (j + 1)) (ι l)) :=
      Finset.disjoint_singleton_left.2 fun h => by
        obtain ⟨l, hl, e⟩ := Finset.mem_image.1 h; exact ha (ι.injective (aux_lem_32138.1 e) ▸ hl)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, aux_eq_lem_2660, aux_eq_lem_2660, ih.1, ih.2,
      Finset.image_insert, Finset.insert_eq, aux_eq_lem_4383 hd, aux_eq_lem_14066 hd, aux_sym_5795, aux_sym_5795,
      finsupp_eq_lem_135, finsupp_eq_lem_135]
    have hm : (-1 : ℝ).toNNReal = 0 := Real.toNNReal_of_nonpos (by norm_num)
    simp [aux_sym_5807, aux_sym_788.aux_sym_155, aux_sym_788.aux_sym_191, auxDef_9214, hm, aux_sym_10020.nnreal_eq_zero_lem_2]

theorem finset_finsupp_eq_lem_3 (hg : AuxNs4788.AuxStruct101 g d) :
    aux_sym_318 W ι g (∑ l ∈ Finset.range d, Finsupp.single l 1) = aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) ι d)) ∧
    aux_sym_318 W ι g (∑ l ∈ Finset.range d, Finsupp.single l (-1)) = finsetDef_215 W (finsetDef_233 (p ^ (j + 1)) ι d) := by
  have hr := eq_of_finset_lem_288 (W := W) (of_zmod_lem_116 ι (aux_le_lem_115 p j) hg)
  exact ⟨(finsupp_sum_of_finset_lem _).1.trans hr.1, (finsupp_sum_of_finset_lem _).2.trans hr.2⟩

theorem finsupp_sum_eq_of_finset_lem_5 (s : Finset ℕ) :
    aux_sym_318 W ι g (∑ l ∈ s, Finsupp.single l 1) = aux_sym_9505 W fun ω (l : s) => aux_sym_7649 ι g l ω := by
  rw [(finsupp_sum_of_finset_lem s).1, aux_sym_7913 _ ⟨_, aux_sym_1069.of_finset_lem_354 _⟩]
  refine aux_eq_lem_12077 (fun ω ω' e => funext fun n => ?_) fun ω ω' e => funext fun l => ?_
  · obtain ⟨n, hn⟩ := n; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    have := congrFun e ⟨l, hl⟩
    simp only [aux_eq_lem_2329, aux_decl_574] at this ⊢
    exact (aux_iff_lem_1797 _ _ _).1 this
  · have := congrFun e ⟨_, Finset.mem_image_of_mem (fun l => aux_sym_225 (p ^ (j + 1)) (ι l)) l.2⟩
    simp only [aux_eq_lem_2329, aux_decl_574] at this ⊢
    exact (aux_iff_lem_1797 _ _ _).2 this

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1767
