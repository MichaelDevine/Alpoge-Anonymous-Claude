module

public import Proofs.Matrix.MatrixSubmoduleLinIndepEq3
import Proofs.ZMod.ZmodPrimeNnrealEq2

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1767
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {g g' : aux_sym_2902 p j} {d : ℕ} {β β' : ℕ →₀ ℝ} {u u' : W.M.F}

theorem finset_iff_lem_11 : auxDef_25 d g β u ↔ auxDef_3612 p j u ∧
    aux_sym_10020.aux_sym_5591 (aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d))) (finsetDef_215 W (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)) u ∧
    ∀ σ, AuxNs1085 (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ aux_sym_318 W auxDef_6369 g β) = u ⊞₂ aux_sym_318 W auxDef_6369 g β := by
  simp only [auxDef_25, finset_iff_lem_9]
  exact and_congr_right fun _ => and_congr_left' ((of_finset_lem_244 _).aux_sym_6701 u)

theorem mem_of_finset_lem_45 {τ : Type} {s : Finset τ} {z : τ → W.M.F} (h : ∀ i ∈ s, auxDef_3612 p j (z i)) :
    ∃ I, (∀ i ∈ s, AuxNs6681 I (z i)) ∧ ∀ l, aux_sym_225 (p ^ (j + 1)) (auxDef_6369 l) ∉ I := by
  choose! I on off using h
  exact ⟨s.biUnion I, fun i hi => (on i hi).mono (Finset.subset_biUnion_of_mem I hi),
    fun l hl => let ⟨i, hi, mem⟩ := Finset.mem_biUnion.1 hl; off i hi l mem⟩

omit [Fact p.Prime] in
theorem eventually_filter_subset_lem (g : aux_sym_2902 p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, AuxNs4788.AuxStruct101 g d ∧ β.support ⊆ Finset.range d :=
  (AuxNs4788.eventually_filter_lem_39 g).and ((eventually_gt_atTop (β.support.sup id)).mono fun _ h _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt h))

theorem of_finset_lem_48 (hg : AuxNs4788.AuxStruct101 g d) (hβ : β.support ⊆ Finset.range d) (hg' : AuxNs4788.AuxStruct101 g' d) (hu : auxDef_25 d g β u) :
    auxDef_25 d (g' * g) β (aux_sym_7793 _ aux_sym_5913 g' • u) := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := finset_iff_lem_11.1 hu
  have aux_sym_9758 := of_zmod_lem_116 aux_sym_5913 (aux_le_lem_115 p j) hg'
  refine finset_iff_lem_11.2 ⟨⟨I ∪ finsetDef_233 _ aux_sym_5913 d, (on.mono Finset.subset_union_left).renaming
    (aux_sym_9758.mono Finset.subset_union_right), fun l hl => (Finset.mem_union.1 hl).elim (off l) (aux_lem_5221 d l)⟩, ?_,
    fun σ hσ => ?_⟩
  · rwa [aux_sym_10020.aux_sym_5591, ← aux_sym_5245 (aux_sym_7793 _ aux_sym_5913 g'), ← aux_sym_5245 (aux_sym_7793 _ aux_sym_5913 g') u, (eq_of_finset_lem_288 aux_sym_9758).1, (eq_of_finset_lem_288 aux_sym_9758).2] at par
  · have both : aux_sym_7793 _ aux_sym_5913 g' • u ⊞₂ aux_sym_318 W auxDef_6369 (g' * g) β =
        (aux_sym_7793 _ aux_sym_5913 g' * aux_sym_7793 _ auxDef_6369 g') • (u ⊞₂ aux_sym_318 W auxDef_6369 g β) := by
      have supp : AuxNs6681 (finsetDef_233 (p ^ (j + 1)) auxDef_6369 d) (aux_sym_318 W auxDef_6369 (g' * g) β) := aux_eq_lem_9631 (W := W) g' ▸
        (of_finset_lem_143 hg hβ).renaming (of_zmod_lem_116 auxDef_6369 (aux_le_lem_115 p j) hg')
      rw [aux_sym_5795, mul_smul, mul_smul, eq_of_finset_lem_178 on off, aux_eq_lem_9631, supp _ _ aux_sym_9758 (aux_lem_9699 d d).symm]
    rw [both, ← mul_smul, hσ.aux_lem_290 (aux_le_lem_115 p j) hg', mul_smul, fix σ hσ]

variable [W.IsDense]
theorem aux_mem_lem_2259 (h : auxDef_3612 p j u) (g : aux_sym_2902 p j) : u ∈ aux_sym_5188 W auxDef_6369 g :=
  let ⟨_, on, off⟩ := h
  mem_of_finset_lem_8 on off g
theorem of_finset_lem_223 {I J : Finset aux_sym_247} (h : AuxNs6681 I u) (hd : Disjoint J I) :
    aux_sym_10020.aux_sym_5591 (aux_sym_9505 W (aux_sym_9859 J)) (finsetDef_215 W J) u :=
  ((of_finset_lem_244 J).aux_sym_6701 u).1 fun t => aux_lem_19155 (h.aux_sym_90 hd t)
theorem aux_lem_9795 (h : AuxNs6681 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d) u)
    (fix : ∀ σ, AuxNs1085 (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ aux_sym_318 W auxDef_6369 g β) = u ⊞₂ aux_sym_318 W auxDef_6369 g β) :
    auxDef_25 d g β u :=
  finset_iff_lem_11.2 ⟨⟨_, h, aux_lem_5221 d⟩, ((of_finset_lem_244 _).aux_sym_6701 u).1 h.aux_sym_10934, fix⟩

theorem finset_sum_le_lem_76 {x : aux_sym_6687 W (j + 1)} {m : ℝ} (hx : aux_sym_8530 x m) (hg : AuxNs4788.AuxStruct101 g d) (hβ : β.support ⊆ Finset.range d)
    (hu : auxDef_25 d g β u) : aux_sym_6129 (V aux_sym_5913 x 1 (Finset.range d)) u ≤ (β.sum fun _ b => b) * m := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := finset_iff_lem_11.1 hu
  obtain ⟨σ, hσ⟩ := exists_of_finset_lem_11 (aux_le_lem_115 p j) (Finset.range d)
  have level := sum_lem_153 (W := W) auxDef_6369 g β
  have aux_sym_4773 := mem_of_finset_lem_8 on off g
  have h_step_43388 : AuxNs6681 (finsetDef_233 _ aux_sym_5913 d) (V aux_sym_5913 x 1 (Finset.range d)) := finset_eq_lem_96 hx hg ▸ finset_lem_77 hx.aux_sym_2841.eqv hg
  have h_step_55698 : AuxNs6681 (finsetDef_233 _ auxDef_6369 d) (V auxDef_6369 x g (Finset.range d)) := finset_lem_77 hx.aux_sym_2841.eqv hg
  have h_step_48113 := of_finset_lem_143 (W := W) (ι := auxDef_6369) hg hβ
  have h₁ : aux_sym_6129 (V aux_sym_5913 x 1 (Finset.range d)) u = aux_sym_6129 (σ • V aux_sym_5913 x 1 (Finset.range d)) (u ⊞₂ aux_sym_318 W auxDef_6369 g β) := by
    rw [← fix σ hσ, aux_sym_5245, level.aux_lem_27896 aux_sym_4773 (mem_of_finset_lem_8 h_step_43388 (aux_lem_5221 d) g),
      eq_zero_of_finset_lem_24 (aux_lem_9699 d d) (aux_lem_15733 hx.aux_sym_2841) h_step_43388 h_step_48113, add_zero]
  have h₂ := aux_lem_27896 (u ⊞₂ aux_sym_318 W auxDef_6369 g β) (σ • V aux_sym_5913 x 1 (Finset.range d)) (aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d)))
  rw [finset_lem_70 hx hσ, finset_eq_lem_96 (ι := auxDef_6369) hx hg, aux_sym_10020.aux_sym_5591.aux_lem_27896 (of_finset_lem_244 _) (of_finset_lem_223 h_step_55698 (aux_lem_9699 d d))
    (par.box (of_finset_lem_244 _) (of_finset_lem_223 h_step_48113 (aux_lem_9699 d d)))] at h₂
  have h₃ : aux_sym_6129 (V auxDef_6369 x g (Finset.range d)) (u ⊞₂ aux_sym_318 W auxDef_6369 g β) = (β.sum fun _ b => b) * m := by
    rw [level.aux_lem_27896 aux_sym_4773 (aux_mem_lem_2717 hx.aux_sym_2841.eqv), eq_zero_of_finset_lem_24 (aux_lem_23406 off d).symm (aux_lem_15733 hx.aux_sym_2841) h_step_55698 on, zero_add,
      sum_eq_lem_106 hx hβ]
  rw [h₁, ← h₃, aux_sym_876, aux_sym_876 (V auxDef_6369 x g _)]
  linarith

theorem aux_lem_30103 (hu : auxDef_25 d g β u) (hu' : auxDef_25 d g β' u') : auxDef_25 d g (β + β') (u ⊞₂ u') := by
  obtain ⟨off, par, fix⟩ := finset_iff_lem_11.1 hu
  obtain ⟨h_step_31934, par', fix'⟩ := finset_iff_lem_11.1 hu'
  refine finset_iff_lem_11.2 ⟨?_, par.box (of_finset_lem_244 _) par', fun σ hσ => ?_⟩
  · obtain ⟨I, on, hI⟩ := off
    obtain ⟨I', aux_sym_10396, hI'⟩ := h_step_31934
    exact ⟨I ∪ I', (of_finset_lem_31 _).1.box _ (on.mono Finset.subset_union_left) _ (aux_sym_10396.mono Finset.subset_union_right),
      fun l hl => (Finset.mem_union.1 hl).elim (hI l) (hI' l)⟩
  · rw [aux_eq_lem_2660, ← (sum_lem_153 auxDef_6369 g β).aux_eq_lem_11881 aux_lem_12716 (sum_lem_153 auxDef_6369 g β') (aux_mem_lem_2259 off g)
      (aux_mem_lem_2259 h_step_31934 g), aux_sym_5795, fix σ hσ, fix' σ hσ]

theorem of_nnreal_lem_196 (hu : auxDef_25 d g β u) (c : ℝ≥0) : auxDef_25 d g ((c : ℝ) • β) (c • u) := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := finset_iff_lem_11.1 hu
  refine finset_iff_lem_11.2 ⟨⟨I, (of_finset_lem_31 I).1.smul c u on, off⟩, par.smul c, fun σ hσ => ?_⟩
  rw [aux_eq_lem_6660, ← aux_sym_7451, smul_comm, fix σ hσ]

theorem aux_lem_16558 {z : ℕ → W.M.F} {N : ℕ} (off : ∀ i, auxDef_3612 p j (z i)) (hz : ∀ i ≤ N, auxDef_25 d g β (z i)) :
    auxDef_25 d g β (aux_sym_2528 z N) := by
  have mem := fun (z : ℕ → W.M.F) {𝒦} (h : AuxNs5943 𝒦 ∧ IsClosed 𝒦) => (dist_finset_le_lem_4 z N).2.2.2 𝒦 (h.1.aux_sym_571 h.2)
  obtain ⟨I, on, hI⟩ := mem_of_finset_lem_45 (s := Finset.Iic N) fun i _ => off i
  refine finset_iff_lem_11.2 ⟨⟨I, mem z (of_finset_lem_31 I) fun i hi => on i (Finset.mem_Iic.2 hi), hI⟩,
    (dist_finset_le_lem_4 z N).2.2.2 _ (aux_lem_3139 (of_finset_lem_244 _)) fun i hi => (finset_iff_lem_11.1 (hz i hi)).2.1, fun σ hσ => ?_⟩
  rw [(sum_lem_153 auxDef_6369 g β).aux_eq_lem_7775 fun i => aux_mem_lem_2259 (off i) g]
  exact mem _ (aux_eq_lem_13789 {σ}) (fun i hi _ e => e ▸ (finset_iff_lem_11.1 (hz i hi)).2.2 σ hσ) σ rfl

theorem sum_mem_of_finset_lem_34 {τ : Type} (ι : ℕ ↪ ℕ) (g : aux_sym_2902 p j) (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    AuxNs2493 (aux_sym_5188 W ι g) (aux_sym_318 W ι g (∑ v ∈ C, β v))
      fun z => ∑ v ∈ C, (β v).sum fun l b => b * aux_sym_6129 z ((auxDef_9214 ι g l).top W) :=
  (sum_lem_153 ι g _).congr fun _ _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm

theorem sum_mem_of_zmod_finset_lem {C : Finset (OnePoint (ZMod p))} {β : OnePoint (ZMod p) → ℕ →₀ ℝ} {z : OnePoint (ZMod p) → W.M.F}
    (hz : ∀ v ∈ C, auxDef_25 d g (β v) (z v)) (s) : auxDef_25 d g (∑ v ∈ C, β v) (aux_sym_312 p C z s) := by
  obtain ⟨I, on, hI⟩ := mem_of_finset_lem_45 fun v aux_sym_6589 => (hz v aux_sym_6589).1
  refine finset_iff_lem_11.2 ⟨⟨I, fun a I' ha hd => ?_, hI⟩,
    (aux_eq_lem_8139 (of_finset_lem_244 _) fun v aux_sym_6589 => (finset_iff_lem_11.1 (hz v aux_sym_6589)).2.1).1, fun σ hσ => ?_⟩
  · rw [eq_of_zmod_lem_330]
    exact aux_eq_lem_16612 fun v aux_sym_6589 => on v aux_sym_6589 a I' ha hd
  · rw [← aux_eq_lem_7484 aux_lem_12716 (fun v aux_sym_6589 => mem_of_finset_lem_8 (on v aux_sym_6589) hI g) (fun v => sum_lem_153 auxDef_6369 g (β v))
      (sum_mem_of_finset_lem_34 auxDef_6369 g C β), eq_of_zmod_lem_330]
    exact aux_eq_lem_16612 fun v aux_sym_6589 => (finset_iff_lem_11.1 (hz v aux_sym_6589)).2.2 σ hσ

theorem aux_lem_25376 (h : AuxNs4587 p j u) : auxDef_25 d g 0 u := by
  obtain ⟨I, on, off⟩ := h
  refine finset_iff_lem_11.2 ⟨⟨I, on, fun l => off _⟩, of_finset_lem_223 on (aux_lem_23406 (fun l => off _) d).symm, fun σ hσ => ?_⟩
  rw [aux_eq_zero_lem_489, aux_sym_4274]
  refine on σ _ hσ.1 (Finset.disjoint_right.2 fun n hn => ?_)
  obtain ⟨l, -, rfl | rfl⟩ := aux_iff_lem_2084.1 hn <;> exact off _

theorem finsupp_lem_25 (hg : AuxNs4788.AuxStruct101 g d) {i : ℕ} (hi : i < d) {x : aux_sym_6687 W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • aux_sym_9505 W E) : auxDef_25 d g (Finsupp.single i ϱ) (x (aux_sym_7649 aux_sym_5913 g i)) := by
  have h_step_36047 := of_zmod_finset_lem_26 aux_sym_5913 (hg.2 i hi)
  have aux_sym_4795 : AuxNs2909 (aux_sym_352 (aux_sym_7649 aux_sym_5913 g i) (aux_sym_7649 auxDef_6369 g i)) := aux_sym_3104.2 ⟨aux_lem_3304 aux_sym_5913 g i, aux_lem_3304 auxDef_6369 g i,
    of_finset_lem_76 h_step_36047 (of_zmod_finset_lem_26 auxDef_6369 (hg.2 i hi)) (aux_lem_9699 d d)⟩
  refine aux_lem_9795 ((hx.aux_sym_35 (aux_lem_3304 aux_sym_5913 g i)).aux_sym_7447 h_step_36047) fun σ hσ => ?_
  rw [finsupp_eq_of_nnreal_lem_2, aux_sym_5795, hx _ _ (aux_lem_3304 aux_sym_5913 g i), smul_comm, aux_sym_7913 _ (aux_lem_3304 auxDef_6369 g i).1,
    hσ.eq_of_zmod_lem_63 (hg.2 i hi), hσ.eq_of_zmod_lem_388 (hg.2 i hi)]
  exact hle _ _ aux_sym_4795

theorem of_finset_lem_134 (hg : AuxNs4788.AuxStruct101 g d) (hβ : β.support ⊆ Finset.range d) : auxDef_25 d g β (aux_sym_318 W aux_sym_5913 g β) := by
  have add : ∀ a b, auxDef_25 d g a (aux_sym_318 W aux_sym_5913 g a) → auxDef_25 d g b (aux_sym_318 W aux_sym_5913 g b) →
      auxDef_25 d g (a + b) (aux_sym_318 W aux_sym_5913 g (a + b)) := fun a b ha hb => aux_eq_lem_2660 (W := W) ▸ aux_lem_30103 ha hb
  have zero : auxDef_25 d g 0 (aux_sym_318 W aux_sym_5913 g 0) :=
    aux_lem_25376 ⟨∅, fun a _ _ _ => by rw [aux_eq_zero_lem_489, aux_sym_9332], fun _ => Finset.notMem_empty _⟩
  have pos : ∀ l < d, ∀ c : ℝ≥0, auxDef_25 d g (Finsupp.single l c) (aux_sym_318 W aux_sym_5913 g (Finsupp.single l c)) := fun l hl c => by
    rw [finsupp_eq_of_nnreal_lem_2]
    exact finsupp_lem_25 hg hl (x := fun E => c • aux_sym_9505 W E) (fun a E hE => by rw [smul_comm, aux_sym_7913 a hE.1]) (aux_lem_10197.smul c)
  have neg : auxDef_25 d g (∑ l ∈ Finset.range d, Finsupp.single l (-1))
      (aux_sym_318 W aux_sym_5913 g (∑ l ∈ Finset.range d, Finsupp.single l (-1))) := by
    rw [(finset_finsupp_eq_lem_3 hg).2]
    refine aux_lem_9795 (by simpa [aux_sym_788.aux_sym_7508, aux_sym_788.aux_sym_191, aux_sym_788.aux_decl_51] using (aux_sym_788.aux_decl_51 _).aux_lem_7423.2) fun σ hσ => ?_
    rw [(finset_finsupp_eq_lem_3 hg).2, ← aux_eq_lem_14066 (aux_lem_9699 d d)]
    exact (eq_of_finset_lem_288 hσ.1).2
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, ∀ l, 0 ≤ β l + c := by
    obtain ⟨c, hc⟩ := β.finite_range.bddBelow
    exact ⟨(-c).toNNReal, fun l => by linarith [hc ⟨l, rfl⟩, Real.le_coe_toNNReal (-c)]⟩
  have split : β = ∑ l ∈ Finset.range d, Finsupp.single l (β l + c) +
      (c : ℝ) • ∑ l ∈ Finset.range d, Finsupp.single l (-1) := by
    ext l
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with hl
    · simp
    · simpa using Finsupp.notMem_support_iff.1 fun h => hl (hβ h)
  rw [split]
  exact add _ _ (Finset.sum_induction _ (fun a => auxDef_25 d g a (aux_sym_318 W aux_sym_5913 g a)) add zero
    fun l hl => pos l (Finset.mem_range.1 hl) ⟨_, hc l⟩) (aux_eq_lem_6660 (W := W) c ▸ of_nnreal_lem_196 neg c)

end aux_sym_4249.aux_sym_1256.AuxNs1767
