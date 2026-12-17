module

public import Proofs.Topology.ZmodFilterFinsetEq
public import Proofs.Metric.DistNnrealFinsetEq2

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1767
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {ι : ℕ ↪ ℕ} {g : aux_sym_2902 p j} {d : ℕ} {β β' : ℕ →₀ ℝ}

theorem aux_le_lem_115 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

abbrev aux_sym_7649 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) (l : ℕ) : aux_sym_1797 → ZMod (p ^ (j + 1)) := aux_sym_198 _ ι (aux_sym_53 g l)

theorem aux_lem_1526 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    AuxNs2909 fun ω α => aux_sym_7649 ι g (i α) ω := by
  have := (aux_lem_25377 (aux_le_lem_115 p j) (i.trans ι)).aux_decl_574 (aux_sym_7793 _ ι g)
  simp only [← finsupp_eq_of_zmod_lem_2 (aux_le_lem_115 p j)]
  exact this
theorem of_finset_lem_372 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) (s : Finset ℕ) : AuxNs2909 fun ω (l : s) => aux_sym_7649 ι g l ω :=
  aux_lem_1526 ι g (Function.Embedding.subtype _)
theorem aux_lem_3304 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) (l : ℕ) : AuxNs2909 (aux_sym_7649 ι g l) :=
  (aux_iff_lem_1763.1 (of_finset_lem_372 ι g {l})).1 ⟨l, Finset.mem_singleton_self l⟩
theorem aux_lem_8596 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) (l : ℕ) : (auxDef_9214 ι g l).Is (aux_sym_7649 ι g l) := by
  rw [aux_sym_788.Is, aux_sym_7649, ← finsupp_eq_of_zmod_lem_2 (aux_le_lem_115 p j), aux_eq_lem_11065, aux_lem_19882 (aux_le_lem_115 p j)]
  rfl
theorem aux_eq_lem_16504 (g' : aux_sym_2902 p j) (l : ℕ) : aux_decl_574 (aux_sym_7793 _ ι g') (aux_sym_7649 ι g l) = aux_sym_7649 ι (g' * g) l :=
  eq_of_zmod_lem_98 ι (aux_le_lem_115 p j) g' _
theorem of_finset_lem_306 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) {s t : Finset ℕ} (h : Disjoint s t) :
    Indep (fun ω (l : s) => aux_sym_7649 ι g l ω) fun ω (l : t) => aux_sym_7649 ι g l ω := by
  have dep : ∀ s : Finset ℕ, DependsOn (fun ω (l : s) => aux_sym_271 (p ^ (j + 1)) (ι l) ω)
      ((s.image fun l => aux_sym_225 (p ^ (j + 1)) (ι l) : Finset aux_sym_247) : Set aux_sym_247) := fun s _ _ e =>
    funext fun l => aux_lem_14394 (Finset.mem_image_of_mem (fun l => aux_sym_225 _ (ι l)) l.2) e
  have := (of_finset_lem_76 (dep s) (dep t)
    ((Finset.disjoint_image fun _ _ e => ι.injective (aux_lem_32138.1 e)).2 h)).aux_decl_574 (aux_sym_7793 _ ι g)
  simp only [← finsupp_eq_of_zmod_lem_2 (aux_le_lem_115 p j)]
  exact this

theorem eq_of_finset_lem_178 {I : Finset aux_sym_247} {z : W.M.F} (h : AuxNs6681 I z) (hI : ∀ l, aux_sym_225 (p ^ (j + 1)) (ι l) ∉ I)
    (g : aux_sym_2902 p j) : aux_sym_7793 _ ι g • z = z :=
  let ⟨d, hd⟩ := (AuxNs4788.eventually_filter_lem_39 g).exists
  h _ _ (of_zmod_lem_116 ι (aux_le_lem_115 p j) hd) (aux_lem_23406 hI d)
theorem aux_lem_21934 (hg : AuxNs4788.AuxStruct101 g d) {l : ℕ} (hl : l < d) {z : W.M.F} (h : (auxDef_9214 ι g l).aux_sym_7508 z) :
    AuxNs6681 (finsetDef_233 (p ^ (j + 1)) ι d) z := by
  have := (AuxNs6681.mono h (Finset.singleton_subset_iff.2 (aux_iff_lem_1740.2 ⟨l, hl, rfl⟩))).renaming
    (of_zmod_lem_116 ι (aux_le_lem_115 p j) hg)
  exact smul_inv_smul (aux_sym_7793 _ ι g) z ▸ this

def aux_sym_5188 (W : zmodPrimeDef_17 p) (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) : Set W.M.F :=
  {z | ∀ l, aux_sym_10020.aux_sym_5591 ((auxDef_9214 ι g l).top W) ((auxDef_9214 ι g l).aux_sym_191 W) z}
theorem aux_lem_12716 : AuxNs5943 (aux_sym_5188 W ι g) :=
  ⟨fun _ => aux_lem_28813 _ _, fun c _ h l => (h l).smul c, fun _ hx _ hy l => (hx l).box (aux_sym_788.aux_sym_2786 _) (hy l)⟩

theorem eq_of_finset_lem_288 {a : auxDef_4947} {I : Finset aux_sym_247} (h : Renaming a.1 I) :
    a • aux_sym_9505 W (aux_sym_9859 I) = aux_sym_9505 W (aux_sym_9859 I) ∧ a • finsetDef_215 W I = finsetDef_215 W I :=
  ⟨(aux_sym_788.aux_sym_155 ⟨a, I⟩).symm.trans (congrArg (fun Y => W.F (aux_sym_1917.F Y)) h.eq_of_finset_lem_403.1),
    (aux_sym_788.aux_eq_lem_13221 (B := ⟨a, I⟩) (B' := aux_sym_788.aux_decl_51 I) h.eq_of_finset_lem_403.2).trans (one_smul _ _)⟩
theorem aux_eq_lem_665 (a : auxDef_4947) (n n' : W.M.F) (b : ℝ) : a • aux_sym_5807 n n' b = aux_sym_5807 (a • n) (a • n') b := by
  rw [aux_sym_5807, aux_sym_5795, smul_comm, smul_comm a, aux_sym_5807]
theorem aux_eq_lem_9631 (g' : aux_sym_2902 p j) : aux_sym_7793 _ ι g' • aux_sym_318 W ι g β = aux_sym_318 W ι (g' * g) β := by
  rw [aux_sym_318, eq_of_finset_lem_52]
  refine aux_eq_lem_11186 fun l _ => ?_
  rw [aux_eq_lem_665, ← (aux_sym_788.aux_eq_lem_10598 _ _).1, ← (aux_sym_788.aux_eq_lem_10598 _ _).2, auxDef_9214, auxDef_9214, map_mul]
  rfl
theorem of_finset_lem_143 (hg : AuxNs4788.AuxStruct101 g d) (hβ : β.support ⊆ Finset.range d) :
    AuxNs6681 (finsetDef_233 (p ^ (j + 1)) ι d) (aux_sym_318 W ι g β) :=
  have cone := (of_finset_lem_31 (X := W.M.F) (finsetDef_233 (p ^ (j + 1)) ι d)).1
  cone.aux_sym_4518 fun _ hl => have hl' := Finset.mem_range.1 (hβ hl)
    cone.box _ (cone.smul _ _ (aux_lem_21934 hg hl' (aux_sym_788.aux_lem_7423 _).1)) _
      (cone.smul _ _ (aux_lem_21934 hg hl' (aux_sym_788.aux_lem_7423 _).2))
theorem finset_eq_lem_15 (W : zmodPrimeDef_17 p) (j d : ℕ) : ∃ τ : auxDef_4947, ∀ (g : aux_sym_2902 p j) (β : ℕ →₀ ℝ), AuxNs4788.AuxStruct101 g d →
    β.support ⊆ Finset.range d → τ • aux_sym_318 W aux_sym_5913 g β = aux_sym_318 W auxDef_6369 g β := by
  obtain ⟨τ, comm, move⟩ := zmod_lt_lem_4 (aux_le_lem_115 p j) d
  refine ⟨τ, fun g β hg hβ => ?_⟩
  rw [aux_sym_318, eq_of_finset_lem_52]
  refine aux_eq_lem_11186 fun l hl => ?_
  obtain ⟨e, e'⟩ := move l (Finset.mem_range.1 (hβ hl))
  have var : ((auxDef_9214 aux_sym_5913 g l).move τ).aux_sym_353 = (auxDef_9214 auxDef_6369 g l).aux_sym_353 := by
    rw [aux_sym_788.aux_sym_353, aux_sym_788.move, auxDef_9214, comm g hg, Subgroup.coe_mul, aux_sym_384.move_mul, e]; rfl
  have aux_sym_5928 : ((auxDef_9214 aux_sym_5913 g l).move τ).aux_sym_5928 = (auxDef_9214 auxDef_6369 g l).aux_sym_5928 := by
    rw [aux_sym_788.aux_sym_5928, aux_sym_788.move, auxDef_9214, comm g hg, Subgroup.coe_mul, aux_sym_384.move_mul, e']; rfl
  rw [aux_eq_lem_665, ← (aux_sym_788.aux_eq_lem_10598 _ _).1, ← (aux_sym_788.aux_eq_lem_10598 _ _).2, aux_sym_788.aux_eq_lem_13221 aux_sym_5928, aux_sym_788.top, var, ← aux_sym_788.top]

variable [W.IsDense]
theorem mem_of_finset_lem_108 {I : Finset aux_sym_247} {z : W.M.F} (h : AuxNs6681 I ((aux_sym_7793 _ ι g)⁻¹ • z))
    (hI : ∀ l, aux_sym_225 (p ^ (j + 1)) (ι l) ∉ I ∨ I ⊆ {aux_sym_225 (p ^ (j + 1)) (ι l)}) : z ∈ aux_sym_5188 W ι g := fun l =>
  ((aux_sym_788.aux_sym_2786 _).aux_sym_6701 z).1 ((hI l).elim
    (fun hl => aux_sym_788.aux_lem_1993 (h.aux_sym_90 (Finset.disjoint_singleton_left.2 hl))) fun hl => aux_sym_788.aux_lem_21342 (h.mono hl))
theorem aux_mem_lem_2355 {m : ℕ} {z : W.M.F} (h : (auxDef_9214 ι g m).aux_sym_7508 z) : z ∈ aux_sym_5188 W ι g :=
  mem_of_finset_lem_108 h fun l => (eq_or_ne l m).elim (fun e => .inr (e ▸ subset_rfl))
    fun hl => .inl fun e => hl (ι.injective (aux_lem_32138.1 (Finset.mem_singleton.1 e)))
theorem aux_mem_lem_1359 {m : ℕ} {z : W.M.F} (h : aux_sym_34 (aux_sym_7649 ι g m) z) : z ∈ aux_sym_5188 W ι g :=
  aux_mem_lem_2355 (h.on (aux_lem_8596 ι g m).ge)
theorem mem_of_finset_lem_8 {I : Finset aux_sym_247} {z : W.M.F} (h : AuxNs6681 I z) (hI : ∀ l, aux_sym_225 (p ^ (j + 1)) (ι l) ∉ I)
    (g : aux_sym_2902 p j) : z ∈ aux_sym_5188 W ι g :=
  mem_of_finset_lem_108 (I := I) (by rwa [← map_inv, eq_of_finset_lem_178 h hI]) fun l => .inl (hI l)

theorem aux_lem_16804 (l : ℕ) (b : ℝ) : AuxNs2493 (aux_sym_5188 W ι g) (aux_sym_5807 ((auxDef_9214 ι g l).top W) ((auxDef_9214 ι g l).aux_sym_191 W) b)
    fun z => b * aux_sym_6129 z ((auxDef_9214 ι g l).top W) :=
  AuxNs2493.aux_sym_5807 aux_lem_12716 (aux_mem_lem_2355 (aux_sym_788.aux_lem_7423 _).1) (aux_mem_lem_2355 (aux_sym_788.aux_lem_7423 _).2) (fun _ hz => hz l) b
theorem sum_lem_153 (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) (β : ℕ →₀ ℝ) : AuxNs2493 (aux_sym_5188 W ι g) (aux_sym_318 W ι g β)
    fun z => β.sum fun l b => b * aux_sym_6129 z ((auxDef_9214 ι g l).top W) :=
  AuxNs2493.aux_sym_4518 aux_lem_12716 fun l _ => aux_lem_16804 l (β l)

omit [W.IsDense] in
theorem aux_eq_zero_lem_489 : aux_sym_318 W ι g 0 = 0 := aux_sym_8059 _
theorem aux_eq_lem_2660 : aux_sym_318 W ι g (β + β') = aux_sym_318 W ι g β ⊞₂ aux_sym_318 W ι g β' :=
  (sum_lem_153 ι g _).aux_lem_392 ((sum_lem_153 ι g β).box aux_lem_12716 (sum_lem_153 ι g β')) fun _ _ =>
    Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
theorem aux_eq_lem_6660 (c : ℝ≥0) : aux_sym_318 W ι g ((c : ℝ) • β) = c • aux_sym_318 W ι g β :=
  (sum_lem_153 ι g _).aux_lem_392 ((sum_lem_153 ι g β).smul aux_lem_12716 c) fun _ _ => by
    rw [Finsupp.sum_smul_index' fun _ => zero_mul _, Finsupp.mul_sum]
    simp only [smul_eq_mul, mul_assoc]
theorem finsupp_eq_lem_135 (l : ℕ) (b : ℝ) :
    aux_sym_318 W ι g (Finsupp.single l b) = aux_sym_5807 ((auxDef_9214 ι g l).top W) ((auxDef_9214 ι g l).aux_sym_191 W) b :=
  (sum_lem_153 ι g _).aux_lem_392 (aux_lem_16804 l b) fun _ _ => Finsupp.sum_single_index (zero_mul _)
theorem finsupp_eq_of_nnreal_lem_2 (l : ℕ) (c : ℝ≥0) : aux_sym_318 W ι g (Finsupp.single l c) = c • aux_sym_9505 W (aux_sym_7649 ι g l) := by
  rw [finsupp_eq_lem_135, aux_sym_5807, Real.toNNReal_coe, Real.toNNReal_of_nonpos (neg_nonpos.2 c.coe_nonneg), aux_sym_10020.nnreal_eq_zero_lem_2,
    aux_sym_4274, (aux_lem_8596 ι g l).top]

theorem finsupp_sum_of_finset_lem (s : Finset ℕ) :
    aux_sym_318 W ι g (∑ l ∈ s, Finsupp.single l 1) = aux_sym_7793 _ ι g • aux_sym_9505 W (aux_sym_9859 (s.image fun l => aux_sym_225 (p ^ (j + 1)) (ι l))) ∧
    aux_sym_318 W ι g (∑ l ∈ s, Finsupp.single l (-1)) = aux_sym_7793 _ ι g • finsetDef_215 W (s.image fun l => aux_sym_225 (p ^ (j + 1)) (ι l)) := by
  induction s using Finset.induction_on with
  | empty =>
    have top : aux_sym_9505 W (aux_sym_9859 ∅) = 0 :=
      (aux_eq_lem_12077 (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans (aux_eq_zero_lem_579 ())
    have neg : finsetDef_215 W ∅ = 0 := by simpa [aux_sym_6440.aux_sym_9799, top] using of_finset_lem_244 (W := W) ∅
    simp [aux_eq_zero_lem_489, top, neg, aux_sym_9332]
  | insert a s ha ih =>
    have hd : Disjoint {aux_sym_225 (p ^ (j + 1)) (ι a)} (s.image fun l => aux_sym_225 (p ^ (j + 1)) (ι l)) := by
      simpa [aux_lem_32138] using ha
    rw [Finset.sum_insert ha, Finset.sum_insert ha, aux_eq_lem_2660, aux_eq_lem_2660, ih.1, ih.2, finsupp_eq_lem_135, finsupp_eq_lem_135,
      Finset.image_insert, Finset.insert_eq, aux_eq_lem_4383 hd, aux_eq_lem_14066 hd, aux_sym_5795, aux_sym_5795, aux_sym_788.aux_sym_155]
    simp [aux_sym_5807, auxDef_9214, aux_sym_788.aux_sym_191, Real.toNNReal_of_nonpos]
theorem finset_finsupp_eq_lem_3 (hg : AuxNs4788.AuxStruct101 g d) :
    aux_sym_318 W ι g (∑ l ∈ Finset.range d, Finsupp.single l 1) = aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) ι d)) ∧
    aux_sym_318 W ι g (∑ l ∈ Finset.range d, Finsupp.single l (-1)) = finsetDef_215 W (finsetDef_233 (p ^ (j + 1)) ι d) :=
  have fixed := eq_of_finset_lem_288 (W := W) (of_zmod_lem_116 ι (aux_le_lem_115 p j) hg)
  ⟨(finsupp_sum_of_finset_lem _).1.trans fixed.1, (finsupp_sum_of_finset_lem _).2.trans fixed.2⟩
theorem finsupp_sum_eq_of_finset_lem_5 (s : Finset ℕ) :
    aux_sym_318 W ι g (∑ l ∈ s, Finsupp.single l 1) = aux_sym_9505 W fun ω (l : s) => aux_sym_7649 ι g l ω := by
  have names : aux_sym_9505 W (aux_sym_9859 (s.image fun l => aux_sym_225 (p ^ (j + 1)) (ι l))) =
      aux_sym_9505 W fun ω (l : s) => aux_sym_271 (p ^ (j + 1)) (ι l) ω := by
    refine aux_eq_lem_12077 (fun ω ω' e => funext fun n => ?_) fun ω ω' e => funext fun l =>
      aux_lem_14394 (Finset.mem_image_of_mem (fun l => aux_sym_225 _ (ι l)) l.2) fun n hn => congrFun e ⟨n, hn⟩
    obtain ⟨_, hn⟩ := n
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    have aux_sym_1626 : Setoid.ker (aux_sym_271 (p ^ (j + 1)) (ι l)) ω ω' := congrFun e ⟨l, hl⟩
    rw [aux_lem_19882 (aux_le_lem_115 p j)] at aux_sym_1626
    exact congrFun aux_sym_1626 ⟨_, Finset.mem_singleton_self _⟩
  rw [(finsupp_sum_of_finset_lem s).1, names]
  simp only [← finsupp_eq_of_zmod_lem_2 (aux_le_lem_115 p j)]
  exact aux_sym_7913 _ (aux_lem_25377 (aux_le_lem_115 p j) ((Function.Embedding.subtype _).trans ι)).1

end aux_sym_4249.aux_sym_1256.AuxNs1767
