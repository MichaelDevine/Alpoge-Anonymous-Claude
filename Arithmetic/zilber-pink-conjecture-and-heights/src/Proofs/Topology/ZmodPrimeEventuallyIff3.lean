module

public import Proofs.Matrix.MatrixSubmoduleLinIndepEq7

import Proofs.ZMod.ZmodPrimeNnrealEq8

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_788 (aux_sym_7508)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1767
export _root_.aux_sym_4249.aux_sym_1256.AuxNs1767 (aux_eq_lem_7484 aux_eq_lem_16612 aux_eq_lem_8139)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1767
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2493
export _root_.aux_sym_4249.aux_sym_1256.AuxNs2493 (aux_eq_lem_11881)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2493
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6681
export _root_.aux_sym_4249.aux_sym_1256.AuxNs6681 (aux_sym_10934)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6681
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_2528 aux_lem_10197 eq_of_dist_lem_5)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1767
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256 _root_.aux_sym_4249.aux_sym_1256.AuxNs1767

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {g g' : aux_sym_2902 p j} {d : ℕ} {β β' : ℕ →₀ ℝ}
    {u u' : W.M.F}

theorem finset_iff_lem_11 : auxDef_25 d g β u ↔ auxDef_3612 p j u ∧
    aux_sym_10020.aux_sym_5591 (aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d))) (finsetDef_215 W (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) u ∧
    ∀ σ, AuxNs1085 (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ aux_sym_318 W auxDef_6369 g β) = u ⊞₂ aux_sym_318
        W auxDef_6369 g β := by
  have hFE : (aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)).top W = aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) := by
    rw [aux_sym_788.aux_sym_155]; exact one_smul _ _
  unfold auxDef_25
  rw [hFE, (of_finset_lem_244 _).aux_iff_lem_232]
  simp only [finset_iff_lem_9]

theorem mem_of_finset_lem_45 {τ : Type} {s : Finset τ} {z : τ → W.M.F} (h : ∀ i ∈ s, auxDef_3612 p j (z i)) :
    ∃ I, (∀ i ∈ s, AuxNs6681 I (z i)) ∧ ∀ l, aux_sym_225 (p ^ (j + 1)) (auxDef_6369 l) ∉ I := by
  classical
  choose! I hI hO using h
  refine ⟨s.biUnion I, fun i hi => (hI i hi).mono (Finset.subset_biUnion_of_mem I hi),
      fun l hl => ?_⟩
  obtain ⟨i, hi, hl⟩ := Finset.mem_biUnion.1 hl
  exact hO i hi l hl

omit [Fact p.Prime] in
theorem eventually_filter_subset_lem (g : aux_sym_2902 p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, AuxNs4788.AuxStruct101 g d ∧ β.support ⊆ Finset.range d := by
  refine (AuxNs4788.eventually_filter_lem_39 g).and ((eventually_ge_atTop (β.support.sup id + 1)).mono ?_)
  intro d hd l hl
  exact Finset.mem_range.2 (lt_of_le_of_lt (Finset.le_sup (f := id) hl) (Nat.lt_of_succ_le hd))

private theorem aux_lem_3788 (q d l : ℕ) : aux_sym_225 q (aux_sym_5913 l) ∉ finsetDef_233 q auxDef_6369 d := fun hl => by
  obtain ⟨l', -, e⟩ := aux_iff_lem_1740.1 hl
  exact aux_ne_lem_253 l l' (aux_lem_32138.1 e).symm

theorem of_finset_lem_48 (hg : AuxNs4788.AuxStruct101 g d) (hβ : β.support ⊆ Finset.range d) (hg' : AuxNs4788.AuxStruct101 g' d)
    (hu : auxDef_25 d g β u) :
    auxDef_25 d (g' * g) β (aux_sym_7793 _ aux_sym_5913 g' • u) := by
  have aux_sym_1492 := aux_le_lem_115 p j
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := finset_iff_lem_11.1 hu
  have aux_sym_5026 := of_zmod_lem_116 aux_sym_5913 aux_sym_1492 hg'
  have h_step_25154 : aux_sym_7793 (p ^ (j + 1)) auxDef_6369 g' • u = u := eq_of_finset_lem_178 hI hO g'
  have aux_sym_6963 : aux_sym_7793 (p ^ (j + 1)) aux_sym_5913 g' • aux_sym_318 W auxDef_6369 (g' * g) β = aux_sym_318 W auxDef_6369 (g' * g) β := by
    rw [← aux_eq_lem_9631]
    exact eq_of_finset_lem_178 ((of_finset_lem_143 hg hβ).renaming (of_zmod_lem_116 auxDef_6369 aux_sym_1492 hg'))
        (aux_lem_3788 _ d) g'
  have key : aux_sym_7793 (p ^ (j + 1)) aux_sym_5913 g' • u ⊞₂ aux_sym_318 W auxDef_6369 (g' * g) β =
      (aux_sym_7793 (p ^ (j + 1)) aux_sym_5913 g' * aux_sym_7793 (p ^ (j + 1)) auxDef_6369 g') • (u ⊞₂ aux_sym_318 W auxDef_6369 g β) := by
    rw [mul_smul, aux_sym_5795 (aux_sym_7793 (p ^ (j + 1)) auxDef_6369 g'), h_step_25154, aux_eq_lem_9631, aux_sym_5795, aux_sym_6963]
  obtain ⟨e1, e2⟩ := eq_of_finset_lem_288 (W := W) aux_sym_5026
  refine finset_iff_lem_11.2 ⟨⟨I ∪ finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d,
    (hI.mono Finset.subset_union_left).renaming (aux_sym_5026.mono Finset.subset_union_right),
    fun l hl => (Finset.mem_union.1 hl).elim (hO l) (aux_lem_5221 d l)⟩, ?_, fun σ hσ => ?_⟩
  · show aux_sym_6129 _ _ + aux_sym_6129 _ _ = 0
    rw [← e1, ← e2, aux_sym_5245, aux_sym_5245]
    exact hp
  · rw [key, ← mul_smul, AuxNs1085.aux_lem_290 aux_sym_1492 hσ hg', mul_smul, hs σ hσ]

variable [W.IsDense]

theorem aux_mem_lem_2259 (h : auxDef_3612 p j u) (g : aux_sym_2902 p j) : u ∈ aux_sym_5188 W auxDef_6369 g := by
  obtain ⟨I, hI, hO⟩ := h
  exact mem_of_finset_lem_8 hI hO g

theorem of_finset_lem_223 {I J : Finset aux_sym_247} (h : AuxNs6681 I u) (hd : Disjoint J I) :
    aux_sym_10020.aux_sym_5591 (aux_sym_9505 W (aux_sym_9859 J)) (finsetDef_215 W J) u := by
  have aux_sym_10934 : aux_sym_6440.AuxNs5301 (aux_sym_9505 W (aux_sym_9859 J)) (finsetDef_215 W J) u := fun t => aux_lem_19155 (AuxNs6681.aux_sym_90 h hd t)
  exact (of_finset_lem_244 J).aux_iff_lem_232.1 aux_sym_10934

theorem aux_lem_9795 (h : AuxNs6681 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d) u)
    (fix : ∀ σ, AuxNs1085 (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ aux_sym_318 W auxDef_6369 g β) = u ⊞₂
        aux_sym_318 W auxDef_6369 g β) :
    auxDef_25 d g β u :=
  ⟨⟨_, h, fun l => aux_lem_5221 d l⟩, AuxNs6681.aux_sym_10934 h, fun σ hσ => fix σ (finset_iff_lem_9.1 hσ)⟩

theorem finset_sum_le_lem_76 {x : aux_sym_6687 W (j + 1)} {m : ℝ} (hx : aux_sym_8530 x m) (hg : AuxNs4788.AuxStruct101 g d)
    (hβ : β.support ⊆ Finset.range d) (hu : auxDef_25 d g β u) :
    aux_sym_6129 (V aux_sym_5913 x 1 (Finset.range d)) u ≤ (β.sum fun _ b => b) * m := by
  obtain ⟨⟨I, h_step_33445, h_step_690⟩, h_step_8970, h_step_45126⟩ := finset_iff_lem_11.1 hu
  have hq := aux_le_lem_115 p j
  have : NeZero (p ^ (j + 1)) := ⟨by omega⟩
  obtain ⟨σ, hσ⟩ := exists_of_finset_lem_11 hq (Finset.range d)
  set T := aux_sym_318 W auxDef_6369 g β with h_step_53689
  set AuxNs5844 := AuxNs1767.V aux_sym_5913 x 1 (Finset.range d)
  set h_step_7166 := AuxNs1767.V auxDef_6369 x 1 (Finset.range d)
  set aux_sym_8988 := aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d))
  have h_step_19063 : aux_sym_10020.box aux_sym_8988 (finsetDef_215 W (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) = 0 := of_finset_lem_244 _
  have hdisj : Disjoint (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d) (finsetDef_233 (p ^ (j + 1)) auxDef_6369 d) := aux_lem_9699 d d
  have h1 : AuxNs4788.AuxStruct101 (1 : aux_sym_2902 p j) d := ⟨fun _ _ => rfl, fun l hl =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hl))⟩
  have h_step_33882 : AuxNs6681 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d) AuxNs5844 := finset_lem_77 hx.aux_sym_2841.eqv h1
  have h_step_34579 : AuxNs6681 (finsetDef_233 (p ^ (j + 1)) auxDef_6369 d) h_step_7166 := finset_lem_77 hx.aux_sym_2841.eqv h1
  have hT : AuxNs6681 (finsetDef_233 (p ^ (j + 1)) auxDef_6369 d) T := of_finset_lem_143 hg hβ
  have h_step_44762 := h_step_8970.box h_step_19063 (of_finset_lem_223 hT hdisj)
  have s1 : aux_sym_10020.aux_sym_6129 AuxNs5844 u ≤ aux_sym_10020.aux_sym_6129 AuxNs5844 (aux_sym_10020.box u T) := by
    have := aux_sym_10020.aux_lem_27896 AuxNs5844 u T
    linarith [eq_zero_of_finset_lem_24 hdisj (aux_lem_15733 hx.aux_sym_2841) h_step_33882 hT]
  have s2 : aux_sym_10020.aux_sym_6129 AuxNs5844 (aux_sym_10020.box u T) = aux_sym_10020.aux_sym_6129 (σ • AuxNs5844) (aux_sym_10020.box u T) := by
    rw [← aux_sym_5245 σ AuxNs5844 (aux_sym_10020.box u T), h_step_45126 σ hσ]
  have aux_sym_7098 : aux_sym_10020.aux_sym_6129 (aux_sym_10020.box u T) (σ • AuxNs5844) + aux_sym_10020.aux_sym_6129 (aux_sym_10020.box u T) aux_sym_8988 ≤
      aux_sym_10020.aux_sym_6129 (aux_sym_10020.box u T) (aux_sym_10020.box h_step_7166 aux_sym_8988) := by
    rw [← finset_lem_70 hx hσ]; exact aux_sym_10020.aux_lem_27896 _ _ _
  have aux_sym_9858 : aux_sym_10020.aux_sym_6129 (aux_sym_10020.box u T) (aux_sym_10020.box h_step_7166 aux_sym_8988) =
      aux_sym_10020.aux_sym_6129 (aux_sym_10020.box u T) h_step_7166 + aux_sym_10020.aux_sym_6129 (aux_sym_10020.box u T) aux_sym_8988 :=
    aux_sym_10020.aux_sym_5591.aux_lem_27896 h_step_19063 (of_finset_lem_223 h_step_34579 hdisj) h_step_44762
  have h_step_49056 : h_step_7166 = AuxNs1767.V auxDef_6369 x g (Finset.range d) := finset_eq_lem_96 hx hg
  have aux_sym_903 : aux_sym_10020.box T (aux_sym_318 W auxDef_6369 g (-β)) = 0 := by
    rw [h_step_53689, ← aux_eq_lem_2660, add_neg_cancel, aux_eq_zero_lem_489]
  have h_step_352 : ∀ z ∈ AuxNs1767.aux_sym_5188 W auxDef_6369 g, aux_sym_10020.aux_sym_5591 T (aux_sym_318 W auxDef_6369 g (-β)) z := fun z hz => by
    unfold aux_sym_10020.aux_sym_5591
    rw [(sum_lem_153 auxDef_6369 g β).aux_sym_4277 z hz, (sum_lem_153 auxDef_6369 g (-β)).aux_sym_4277 z hz]
    simp [Finsupp.sum, Finsupp.support_neg, Finset.sum_neg_distrib]
  have aux_sym_4813 : aux_sym_10020.aux_sym_6129 h_step_7166 (aux_sym_10020.box u T) = aux_sym_10020.aux_sym_6129 h_step_7166 u + aux_sym_10020.aux_sym_6129 h_step_7166 T :=
    aux_sym_10020.aux_sym_5591.aux_lem_27896 aux_sym_903 (h_step_352 u (mem_of_finset_lem_8 h_step_33445 h_step_690 g)) (h_step_352 h_step_7166 (h_step_49056 ▸ aux_mem_lem_2717 hx.aux_sym_2841.eqv))
  have aux_sym_2697 : aux_sym_10020.aux_sym_6129 h_step_7166 u = 0 := eq_zero_of_finset_lem_24 (aux_lem_23406 h_step_690 d).symm (aux_lem_15733 hx.aux_sym_2841) h_step_34579 h_step_33445
  have aux_sym_6329 : aux_sym_10020.aux_sym_6129 h_step_7166 T = (β.sum fun _ b => b) * m := by rw [h_step_49056]; exact sum_eq_lem_106 hx hβ
  rw [aux_sym_10020.aux_sym_876 (aux_sym_10020.box u T) h_step_7166] at aux_sym_9858
  rw [aux_sym_10020.aux_sym_876 (aux_sym_10020.box u T) (σ • AuxNs5844)] at aux_sym_7098
  linarith

theorem aux_lem_30103 (hu : auxDef_25 d g β u) (hu' : auxDef_25 d g β' u') : auxDef_25 d g (β + β') (u ⊞₂ u') := by
  have aux_sym_5271 := aux_mem_lem_2259 hu.1 g
  have h_step_36025 := aux_mem_lem_2259 hu'.1 g
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := finset_iff_lem_11.1 hu
  obtain ⟨⟨I', hI', h_step_27837⟩, hp', hs'⟩ := finset_iff_lem_11.1 hu'
  refine finset_iff_lem_11.2 ⟨⟨I ∪ I', (of_finset_lem_31 _).1.box _ (hI.mono Finset.subset_union_left) _
    (hI'.mono Finset.subset_union_right), fun l hl => (Finset.mem_union.1 hl).elim (hO l) (h_step_27837 l)⟩,
    hp.box (of_finset_lem_244 _) hp', fun σ hσ => ?_⟩
  rw [aux_eq_lem_2660, ← AuxNs2493.aux_eq_lem_11881 aux_lem_12716 (sum_lem_153 auxDef_6369 g β) (sum_lem_153 auxDef_6369 g β') aux_sym_5271 h_step_36025,
    aux_sym_5795, hs σ hσ, hs' σ hσ]

theorem of_nnreal_lem_196 (hu : auxDef_25 d g β u) (c : ℝ≥0) : auxDef_25 d g ((c : ℝ) • β) (c • u) := by
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := finset_iff_lem_11.1 hu
  refine finset_iff_lem_11.2 ⟨⟨I, fun σ I' hσ hd => by rw [smul_comm, hI σ I' hσ hd], hO⟩, hp.smul c,
      fun σ hσ => ?_⟩
  rw [aux_eq_lem_6660, ← aux_sym_7451, smul_comm, hs σ hσ]

private theorem finset_sum_le_lem_132 (N : ℕ) :
    (∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ (fun _ => 1 / (N + 1 : ℝ)) i) ∧
    ∑ i ∈ Finset.range (N + 1), (fun _ => 1 / (N + 1 : ℝ)) i = 1 :=
  ⟨fun _ _ => by positivity, by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp⟩

omit [W.IsDense] in
private theorem aux_lem_29184 {u v : ℕ → W.M.F} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : aux_sym_2528 u N = aux_sym_2528 v N :=
  dist_le_zero.1 <|
    (AuxNs355.dist_sum_le_lem_31 _ _ u (finset_sum_le_lem_132 N).1 (finset_sum_le_lem_132 N).2 v).trans_eq <|
    Finset.sum_eq_zero fun i hi => by
      rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), dist_self, mul_zero]

theorem aux_lem_16558 {z : ℕ → W.M.F} {N : ℕ} (off : ∀ i, auxDef_3612 p j (z i))
    (hz : ∀ i ≤ N, auxDef_25 d g β (z i)) :
    auxDef_25 d g β (aux_sym_2528 z N) := by
  obtain ⟨I, hI, hO⟩ := mem_of_finset_lem_45 (s := Finset.range (N + 1)) fun i _ => off i
  obtain ⟨h0, h1⟩ := finset_sum_le_lem_132 N
  refine finset_iff_lem_11.2 ⟨⟨I, aux_mem_lem_805 _ _ _ h0 h1 ((of_finset_lem_31 I).1.aux_sym_571 (of_finset_lem_31 I).2) hI, hO⟩,
    aux_mem_lem_805 _ _ _ h0 h1 (aux_lem_3139 (of_finset_lem_244 (W := W) _)) fun i hi =>
      (finset_iff_lem_11.1 (hz i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))).2.1, fun σ hσ => ?_⟩
  rw [(sum_lem_153 auxDef_6369 g β).aux_eq_lem_7775 (fun i => aux_mem_lem_2259 (off i) g),
    eq_of_dist_lem_5 (f := (σ • ·)) (K := {y | aux_sym_10020.aux_sym_5591 0 0 y}) (aux_lem_3139 (aux_sym_4274 0))
      (fun x _ y _ => dist_smul σ x y) (fun _ => by simp [aux_sym_10020.aux_sym_5591]) N]
  exact aux_lem_29184 fun i hi => (finset_iff_lem_11.1 (hz i hi)).2.2 σ hσ

theorem sum_mem_of_finset_lem_34 {τ : Type} (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    AuxNs2493 (aux_sym_5188 W ι g) (aux_sym_318 W ι g (∑ v ∈ C, β v))
      fun z => ∑ v ∈ C, (β v).sum fun l b => b * aux_sym_6129 z ((auxDef_9214 ι g l).top W) :=
  (sum_lem_153 ι g _).congr fun _ _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)).symm

theorem sum_mem_of_zmod_finset_lem {C : Finset (OnePoint (ZMod p))} {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F}
    (hz : ∀ v ∈ C, auxDef_25 d g (β v) (z v)) (s) : auxDef_25 d g (∑ v ∈ C, β v) (aux_sym_312 p C z s) := by
  obtain ⟨I, hI, hO⟩ := mem_of_finset_lem_45 fun v aux_sym_6589 => (hz v aux_sym_6589).1
  have aux_sym_5807 := aux_eq_lem_7484 (s := s) aux_lem_12716 (fun v aux_sym_6589 => aux_mem_lem_2259 (hz v aux_sym_6589).1 g)
    (fun v => sum_lem_153 auxDef_6369 g (β v)) (sum_mem_of_finset_lem_34 auxDef_6369 g C β)
  refine finset_iff_lem_11.2 ⟨⟨I, fun σ I' hσ hd => ?_, hO⟩,
    (aux_eq_lem_8139 (of_finset_lem_244 _) fun v aux_sym_6589 => (finset_iff_lem_11.1 (hz v aux_sym_6589)).2.1).1, fun σ hσ => ?_⟩
  · rw [eq_of_zmod_lem_330]; exact aux_eq_lem_16612 fun v aux_sym_6589 => hI v aux_sym_6589 σ I' hσ hd
  · rw [← aux_sym_5807, eq_of_zmod_lem_330]
    exact aux_eq_lem_16612 fun v aux_sym_6589 => (finset_iff_lem_11.1 (hz v aux_sym_6589)).2.2 σ hσ

theorem aux_lem_25376 (h : AuxNs4587 p j u) : auxDef_25 d g 0 u := by
  obtain ⟨I, hI, hO⟩ := h
  refine finset_iff_lem_11.2 ⟨⟨I, hI, fun l => hO _⟩, of_finset_lem_223 hI (aux_lem_23406 (fun l => hO _) d).symm,
      fun σ hσ => ?_⟩
  rw [aux_eq_zero_lem_489, aux_sym_4274]
  refine hI σ _ hσ.1 (Finset.disjoint_left.2 fun n hn hb => ?_)
  obtain ⟨l, -, e | e⟩ := aux_iff_lem_2084.1 hb <;> exact hO _ (e ▸ hn)

private theorem aux_lem_28247 (g : aux_sym_2902 p j) (i : ℕ) : AuxNs2909 (aux_sym_352 (aux_sym_7649 aux_sym_5913 g i) (aux_sym_7649 auxDef_6369 g i)) := by
  have aux_sym_1492 := aux_le_lem_115 p j
  obtain ⟨d, hg, hi⟩ := ((AuxNs4788.eventually_filter_lem_39 g).and (eventually_gt_atTop i)).exists
  have hs : (aux_sym_53 g i).support ⊆ Finset.range d := hg.2 i hi
  let e : Fin 2 ↪ ℕ := ⟨![aux_sym_5913 i, auxDef_6369 i], fun a b hab => by
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hab (aux_ne_lem_253 i i) | exact absurd hab.symm (aux_ne_lem_253 i i)⟩
  have U : AuxNs2909 (aux_sym_352 (aux_sym_271 (p ^ (j + 1)) (aux_sym_5913 i)) (aux_sym_271 (p ^ (j + 1)) (auxDef_6369 i))) :=
    aux_lem_21941 (E := fun α => aux_sym_271 (p ^ (j + 1)) (e α)) (aux_lem_25377 aux_sym_1492 e)
      (a := 0) (b := 1) (by decide)
  have key : aux_sym_352 (aux_sym_7649 aux_sym_5913 g i) (aux_sym_7649 auxDef_6369 g i) = aux_decl_574 (aux_sym_7793 (p ^ (j + 1)) aux_sym_5913 g * aux_sym_7793 (p ^ (j + 1)) auxDef_6369 g)
      (aux_sym_352 (aux_sym_271 (p ^ (j + 1)) (aux_sym_5913 i)) (aux_sym_271 (p ^ (j + 1)) (auxDef_6369 i))) := by
    rw [aux_eq_lem_8772]
    show aux_sym_352 _ _ = aux_sym_352 (aux_decl_574 _ (aux_decl_574 _ (aux_sym_271 (p ^ (j + 1)) (aux_sym_5913 i))))
        (aux_decl_574 _ (aux_decl_574 _ (aux_sym_271 (p ^ (j + 1)) (auxDef_6369 i))))
    rw [eq_of_finset_lem_166 (of_zmod_lem_116 auxDef_6369 aux_sym_1492 hg) (aux_lem_3788 _ d i), finsupp_eq_of_zmod_lem_2
        aux_sym_1492, finsupp_eq_of_zmod_lem_2 aux_sym_1492,
      Renaming.eq_of_finset_lem_117 (of_zmod_lem_116 aux_sym_5913 aux_sym_1492 hg) (aux_lem_9699 d d) (of_zmod_finset_lem_26 auxDef_6369 hs)]
  rw [key]
  exact AuxNs2909.aux_decl_574 U _

theorem finsupp_lem_25 (hg : AuxNs4788.AuxStruct101 g d) {i : ℕ} (hi : i < d) {x : aux_sym_6687 W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • aux_sym_9505 W E) : auxDef_25 d g (Finsupp.single i ϱ) (x (aux_sym_7649 aux_sym_5913 g i)) := by
  have hs : (aux_sym_53 g i).support ⊆ Finset.range d := hg.2 i hi
  have h_step_54936 := aux_lem_3304 aux_sym_5913 g i
  refine aux_lem_9795 (aux_sym_34.aux_sym_7447 (fun σ hσ => by rw [hx σ _ h_step_54936, hσ]) (of_zmod_finset_lem_26 aux_sym_5913 hs))
      fun σ hσ => ?_
  rw [finsupp_eq_of_nnreal_lem_2, aux_sym_5795, hx σ _ h_step_54936, smul_comm, aux_sym_7913 σ (aux_lem_3304 auxDef_6369 g i).1,
      AuxNs1085.eq_of_zmod_lem_63 hσ hs,
    AuxNs1085.eq_of_zmod_lem_388 hσ hs]
  exact hle _ _ (aux_lem_28247 g i)

private theorem finsupp_sum_mem_of_nnreal_lem {g : aux_sym_2902 p j} {d : ℕ} (hg : AuxNs4788.AuxStruct101 g d) (γ : ℕ → ℝ≥0)
    (s : Finset ℕ)
    (hs : s ⊆ Finset.range d) :
    auxDef_25 d g (∑ l ∈ s, Finsupp.single l (γ l : ℝ))
        (aux_sym_318 W aux_sym_5913 g (∑ l ∈ s, Finsupp.single l (γ l : ℝ))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, aux_eq_zero_lem_489]
    exact aux_lem_25376 ⟨∅, fun σ _ _ _ => aux_sym_9332 σ, fun _ => Finset.notMem_empty _⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, aux_eq_lem_2660]
    refine aux_lem_30103 ?_ (ih ((Finset.subset_insert a s).trans hs))
    have one := finsupp_lem_25 hg (Finset.mem_range.1 (hs (Finset.mem_insert_self a s))) (x := aux_sym_9505 W)
      (aux_lem_13833 (W := W)) (ϱ := 1) (by simpa only [one_smul] using aux_lem_10197 (W := W))
    have := of_nnreal_lem_196 one (γ a)
    rw [finsupp_eq_of_nnreal_lem_2]
    simpa only [Finsupp.smul_single, NNReal.coe_one, smul_eq_mul, mul_one] using this

private theorem finset_finsupp_mem_lem {g : aux_sym_2902 p j} {d : ℕ} (hg : AuxNs4788.AuxStruct101 g d) :
    auxDef_25 d g (∑ l ∈ Finset.range d, Finsupp.single l (-1 : ℝ))
        (finsetDef_215 W (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) := by
  have hl : AuxNs6681 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d) (finsetDef_215 W (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) := by
    simpa [aux_sym_788.aux_sym_7508, aux_sym_788.aux_decl_51, aux_sym_788.aux_sym_191] using
        (aux_sym_788.aux_lem_7423 (W := W) (aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d))).2
  refine aux_lem_9795 hl fun σ hσ => ?_
  rw [(finset_finsupp_eq_lem_3 hg).2, ← aux_eq_lem_14066 (aux_lem_9699 d d)]
  exact (eq_of_finset_lem_288 (W := W) (I := finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d ∪ finsetDef_233 (p ^ (j + 1)) auxDef_6369 d) hσ.1).2

theorem of_finset_lem_134 (hg : AuxNs4788.AuxStruct101 g d) (hβ : β.support ⊆ Finset.range d) : auxDef_25 d g β
    (aux_sym_318 W aux_sym_5913 g β) := by
  classical
  set c : ℝ := ∑ l ∈ Finset.range d, |β l| with hc
  have c0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have split : β = ∑ l ∈ Finset.range d, Finsupp.single l ((β l + c).toNNReal : ℝ) +
      ((c.toNNReal : ℝ≥0) : ℝ) • ∑ l ∈ Finset.range d, Finsupp.single l (-1 : ℝ) := by
    ext l
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_finsetSum, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range, smul_eq_mul]
    by_cases hl : l < d
    · have : |β l| ≤ c := Finset.single_le_sum (f := fun l => |β l|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hl)
      rw [ite_eq_left hl, ite_eq_left hl, Real.coe_toNNReal _ (by linarith [neg_abs_le (β l)]),
          Real.coe_toNNReal _ c0]
      ring
    · rw [ite_eq_right hl, ite_eq_right hl, mul_zero, add_zero]
      exact Finsupp.notMem_support_iff.1 fun hm => hl (Finset.mem_range.1 (hβ hm))
  rw [split, aux_eq_lem_2660, aux_eq_lem_6660, (finset_finsupp_eq_lem_3 hg).2]
  exact aux_lem_30103 (finsupp_sum_mem_of_nnreal_lem hg _ _ subset_rfl) (of_nnreal_lem_196 (finset_finsupp_mem_lem hg) _)

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1767
