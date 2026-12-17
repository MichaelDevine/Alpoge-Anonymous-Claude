module
public import Proofs.Measure.MeasureEventuallyFilterEq6
import Proofs.Measure.MeasureIntegralFinset
import Proofs.Convex.ConvexMeasureIntegralDefs

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
variable {N : Type} [AuxClass N] [DecidableEq N]

namespace aux_sym_1917
open AuxNs6200
variable {I I' : Finset N} {x x' y : aux_sym_1917 N}

private lemma aux_eq_lem_11220 {r : ℝ} (hr : r ∈ Set.Ioc 0 (aux_sym_6188 I (aux_sym_3124 I))) : (F (aux_sym_3124 I)).aux_sym_217 I r = 1 := by
  rw [aux_le_lem_10331 le_rfl hr]; simp [hr.2]

private lemma aux_lem_29844 {r : ℝ} (hr : r ∈ Set.Ioc 0 (aux_sym_6188 I (aux_sym_3124 I))) : (aux_sym_256 : aux_sym_1917 N).aux_sym_217 I r = 0 := by
  rw [aux_sym_256, aux_le_lem_10331 le_top hr, eq_zero_of_finset_lem_53]; simp [not_le.2 hr.1]

private lemma aux_eq_lem_11849 {r : ℝ} (hr : r ∈ Set.Ioc 0 (aux_sym_6188 I (aux_sym_3124 I))) : (aux_sym_8411 ⊤ I).aux_sym_217 I r = -1 := by
  have e := aux_eq_lem_15975 (aux_lem_19386 (I := I) le_top) 1 hr
  rw [aux_eq_lem_14916, aux_lem_29844 hr] at e
  linarith

private lemma aux_sym_4642 (I : Finset N) (x : aux_sym_1917 N) : 0 ≤ aux_sym_4755 I x x :=
  intervalIntegral.integral_nonneg (le_of_finset_lem_73 _ _) fun _ _ => mul_self_nonneg _

theorem AuxNs6159.symm (h : AuxNs6159 I x x') : AuxNs6159 I x' x := aux_lem_12108 h

theorem AuxNs6217.aux_lem_26652 (h : x.AuxNs6217 I) {ξ aux_sym_444 : ℝ} (hξ : 0 < ξ) (h_step_26704 : 0 < aux_sym_444) :
    AuxNs6159 I (x.aux_sym_226 ξ) (x.aux_sym_226 aux_sym_444) :=
  ⟨h.aux_sym_226 hξ, h.aux_sym_226 h_step_26704, fun s t =>
    (le_total (s / ξ) (t / aux_sym_444)).imp (fun e => aux_lem_7015 h e) fun e => aux_lem_7015 h e⟩

theorem AuxNs6217.aux_lem_25131 (h : x.AuxNs6217 I) : AuxNs6159 I x aux_sym_256 :=
  ⟨h, aux_lem_14245, fun s t => by rw [aux_le_lem_1916]; exact aux_le_lem_5921 (of_finset_lem_96 x I s) _⟩

theorem AuxNs6159.lift' (h : AuxNs6159 I x x') {ϱ h_step_25787 : ℝ} (h_step_2350 : 0 ≤ ϱ) (h_step_11919 : 0 ≤ h_step_25787) :
    AuxNs6159 I (x.lift ϱ I) (x'.lift h_step_25787 I) :=
  ⟨h.1.lift h_step_2350, h.2.1.lift h_step_11919, fun s t => by rw [aux_eq_lem_9700, aux_eq_lem_9700]; exact h.2.2 _ _⟩

theorem AuxNs6217.aux_lem_21446 (h : x.AuxNs6217 I) {ϱ h_step_25787 : ℝ} (h_step_2350 : 0 ≤ ϱ) (h_step_11919 : 0 ≤ h_step_25787) :
    AuxNs6159 I (x.lift ϱ I) (x.lift h_step_25787 I) ∧ AuxNs6159 I (x.lift ϱ I) (F (aux_sym_3124 I)) ∧
      AuxNs6159 I x (aux_sym_8411 ⊤ I) :=
  ⟨aux_lem_15274 h |>.lift' h_step_2350 h_step_11919,
    ⟨h.lift h_step_2350, aux_lem_28911 le_rfl, fun s t => by rw [aux_le_lem_9036]; exact aux_le_lem_5921 (of_finset_lem_96 _ I s) _⟩,
    ⟨h, aux_lem_19386 le_top, fun s t => by rw [aux_le_lem_232]; exact aux_le_lem_5921 (of_finset_lem_96 x I s) _⟩⟩

theorem AuxNs6159.lift (h : AuxNs6159 I x x') {ϱ : ℝ} (h_step_2350 : 0 ≤ ϱ) :
    AuxNs6159 I (x.lift ϱ I) (x'.lift ϱ I) ∧ integralFinsetDef I (x.lift ϱ I) (x'.lift ϱ I) = integralFinsetDef I x x' := by
  refine ⟨h.lift' h_step_2350 h_step_2350, ?_⟩
  unfold integralFinsetDef
  rw [integral_eq_lem_2 fun r hr => by rw [aux_eq_lem_15975 h.1 ϱ hr, aux_eq_lem_15975 h.2.1 ϱ hr, add_sub_add_left_eq_sub]]

theorem aux_eq_lem_15720 (x x' : aux_sym_1917 N) {ξ aux_sym_444 : ℝ} (hξ : 0 < ξ) (h_step_26704 : 0 < aux_sym_444) :
    aux_sym_4755 I (x.aux_sym_226 ξ) (x'.aux_sym_226 aux_sym_444) = ξ * aux_sym_444 * aux_sym_4755 I x x' := by
  simp only [aux_sym_4755, aux_eq_lem_4668 _ hξ, aux_eq_lem_4668 _ h_step_26704, ← intervalIntegral.integral_const_mul]
  congr 1; ext r; ring

theorem AuxNs6159.aux_sym_226 (h : AuxNs6159 I x x') {ξ aux_sym_444 : ℝ} (hξ : 0 < ξ) (h_step_26704 : 0 < aux_sym_444) :
    AuxNs6159 I (x.aux_sym_226 ξ) (x'.aux_sym_226 aux_sym_444) ∧ aux_sym_4755 I (x.aux_sym_226 ξ) (x'.aux_sym_226 aux_sym_444) = ξ * aux_sym_444 * aux_sym_4755 I x x' :=
  ⟨⟨h.1.aux_sym_226 hξ, h.2.1.aux_sym_226 h_step_26704, fun s t => h.2.2 (s / ξ) (t / aux_sym_444)⟩, aux_eq_lem_15720 x x' hξ h_step_26704⟩

theorem aux_eq_lem_10505 {Y Y' : aux_sym_384 N} (h : Y.aux_sym_7508 I) (le : Y ≤ Y') :
    AuxNs6159 I (F Y) (F Y') ∧ aux_sym_4755 I (F Y) (F Y') = aux_sym_6188 I Y' := by
  have h' : Y'.aux_sym_7508 I := le_trans h le
  refine ⟨⟨aux_lem_28911 h, aux_lem_28911 h', fun s t => ?_⟩, aux_eq_lem_12805 h le⟩
  rw [aux_le_lem_4363 h, aux_le_lem_4363 h']
  split_ifs <;> first
    | exact Or.inl le_rfl | exact Or.inl le | exact Or.inl h | exact Or.inl h' | exact Or.inl le_top
    | exact Or.inr h | exact Or.inr h' | exact Or.inr le_top

theorem aux_eq_lem_12484 (h : AuxNs6159 I x x') (h' : AuxNs6159 I' x x') : aux_sym_4755 I x x' = aux_sym_4755 I' x x' := by
  have hx := h.1.aux_lem_4 h'.1
  have hx' := h.2.1.aux_lem_4 h'.2.1
  rw [aux_eq_lem_2688 hx hx' Finset.inter_subset_left h, aux_eq_lem_2688 hx hx' Finset.inter_subset_right h']

theorem eq_of_finset_lem_175 (I : Finset N) (x x' : aux_sym_1917 N) : aux_sym_4755 I x x' = aux_sym_4755 I x' x := by
  simp only [aux_sym_4755]; congr 1; ext r; ring

private lemma integral_eq_of_finset_lem (I : Finset N) (x x' : aux_sym_1917 N) :
    aux_sym_4755 I x x' = ∫ r in (0 : ℝ)..aux_sym_6188 I (aux_sym_3124 I), auxDef_14205 (aux_sym_8338 I x) r * auxDef_14205 (aux_sym_8338 I x') r := by
  simp only [aux_sym_4755, eq_of_finset_lem_277]

theorem aux_eq_lem_11929 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I) :
    integralFinsetDef I x x' ^ 2 = aux_sym_4755 I x x + aux_sym_4755 I x' x' - 2 * aux_sym_4755 I x x' := by
  rw [integralFinsetDef, Real.sq_sqrt (intervalIntegral.integral_nonneg (le_of_finset_lem_73 _ _) fun _ _ => sq_nonneg _)]
  simp only [integral_eq_of_finset_lem, eq_of_finset_lem_277]
  have := (aux_decl_740 h).integral_lem_12 (aux_decl_740 h') 1
  simp only [one_mul, one_pow, mul_one] at this
  rw [this]

theorem aux_le_lem_9773 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I) :
    aux_sym_4755 I x x' ^ 2 ≤ aux_sym_4755 I x x * aux_sym_4755 I x' x' := by
  simp only [integral_eq_of_finset_lem]; exact (aux_decl_740 h).integral_le_lem_9 (aux_decl_740 h')

set_option linter.unusedVariables false in
theorem aux_eq_lem_15994 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I) {ϱ : ℝ} (h_step_2350 : 0 ≤ ϱ) :
    aux_sym_4755 I (x.lift ϱ I) x' = ϱ * aux_sym_4755 I (F (aux_sym_3124 I)) x' + aux_sym_4755 I x x' := by
  have e : aux_sym_4755 I (x.lift ϱ I) x' = ∫ r in (0 : ℝ)..aux_sym_6188 I (aux_sym_3124 I),
      (ϱ * ((F (aux_sym_3124 I)).aux_sym_217 I r * x'.aux_sym_217 I r) + x.aux_sym_217 I r * x'.aux_sym_217 I r) := by
    unfold aux_sym_4755
    exact integral_eq_lem_2 fun r hr => by rw [aux_eq_lem_15975 h ϱ hr, aux_eq_lem_11220 hr]; ring
  have i₁ := (aux_decl_740 (aux_lem_28911 (I := I) le_rfl)).measure_lem_7 (aux_decl_740 h')
  have i₂ := (aux_decl_740 h).measure_lem_7 (aux_decl_740 h')
  simp only [← eq_of_finset_lem_277] at i₁ i₂
  rw [e, intervalIntegral.integral_add (i₁.const_mul ϱ) i₂, intervalIntegral.integral_const_mul]
  rfl

set_option linter.unusedVariables false in
theorem aux_eq_lem_1569 (h : x.AuxNs6217 I) : aux_sym_4755 I (aux_sym_8411 ⊤ I) x = -aux_sym_4755 I (F (aux_sym_3124 I)) x := by
  unfold aux_sym_4755
  rw [← intervalIntegral.integral_neg]
  exact integral_eq_lem_2 fun r hr => by rw [aux_eq_lem_11849 hr, aux_eq_lem_11220 hr]; ring

open Classical in
def norm (x : aux_sym_1917 N) : ℝ := if h : x.AuxNs392 then √(aux_sym_4755 h.choose x x) else 0

theorem norm_le_lem_4 (x : aux_sym_1917 N) : 0 ≤ x.norm := by
  unfold norm
  split_ifs
  exacts [Real.sqrt_nonneg _, le_rfl]

theorem AuxNs6217.norm_eq_lem_3 (h : x.AuxNs6217 I) : x.norm ^ 2 = aux_sym_4755 I x x := by
  have hp : x.AuxNs392 := ⟨I, h⟩
  simp only [norm, hp, ↓reduceDIte]
  rw [Real.sq_sqrt (aux_sym_4642 _ _)]
  exact aux_eq_lem_12484 (aux_lem_15274 hp.choose_spec) (aux_lem_15274 h)

private lemma norm_eq_lem_84 {b : ℝ} (hb : 0 ≤ b) (e : x.norm ^ 2 = b ^ 2) : x.norm = b := by
  rw [← Real.sqrt_sq (norm_le_lem_4 x), e, Real.sqrt_sq hb]

theorem norm_eq_zero_lem_5 : (aux_sym_256 : aux_sym_1917 N).norm = 0 :=
  norm_eq_lem_84 le_rfl <| by rw [(aux_lem_14245 (I := (∅ : Finset N))).norm_eq_lem_3, aux_eq_zero_lem_1845]; ring

theorem AuxNs392.norm_iff_lem (h : x.AuxNs392) : x.norm = 0 ↔ x = aux_sym_256 := by
  obtain ⟨I, hI⟩ := h
  refine ⟨fun h0 => aux_eq_lem_14504 hI ?_, fun e => e ▸ norm_eq_zero_lem_5⟩
  rw [← hI.norm_eq_lem_3, h0]; ring

theorem AuxNs392.norm_eq_lem_136 (h : x.AuxNs392) {ξ : ℝ} (hξ : 0 < ξ) : (x.aux_sym_226 ξ).norm = ξ * x.norm := by
  obtain ⟨I, hI⟩ := h
  refine norm_eq_lem_84 (mul_nonneg hξ.le (norm_le_lem_4 _)) ?_
  rw [(hI.aux_sym_226 hξ).norm_eq_lem_3, aux_eq_lem_15720 _ _ hξ hξ, mul_pow, hI.norm_eq_lem_3]; ring

theorem AuxNs392.norm_eq_lem_67 (h : x.AuxNs392) {g : Equiv.Perm (auxDef_77 N)} (hg : AuxNs4763 g) : (x.move g).norm = x.norm := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, aux_sym_5952⟩ := hg
  have hK := aux_sym_5952.mono (Finset.subset_union_right (s₁ := I))
  have hx := hI.aux_lem_256 (Finset.subset_union_left (s₂ := J))
  refine norm_eq_lem_84 (norm_le_lem_4 _) ?_
  rw [(hx.move hK.eq_of_finset_lem_403.1 hK.eq_of_finset_lem_403.2).norm_eq_lem_3, hx.norm_eq_lem_3]
  simp only [aux_sym_4755, aux_eq_lem_6615 hK]

theorem norm_eq_lem_2 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I') (hd : Disjoint I I') :
    (x.add x').norm ^ 2 = x.norm ^ 2 + x'.norm ^ 2 := by
  rw [(h.add h' hd).norm_eq_lem_3, aux_eq_lem_13171 h h' hd, h.norm_eq_lem_3, h'.norm_eq_lem_3]

theorem AuxNs6217.norm_eq_lem_123 (h : x.AuxNs6217 I) {ξ aux_sym_444 : ℝ} (hξ : 0 < ξ) (h_step_26704 : 0 < aux_sym_444) :
    integralFinsetDef I (x.aux_sym_226 ξ) (x.aux_sym_226 aux_sym_444) = |ξ - aux_sym_444| * x.norm := by
  have e : integralFinsetDef I (x.aux_sym_226 ξ) (x.aux_sym_226 aux_sym_444) = √((ξ - aux_sym_444) ^ 2 * aux_sym_4755 I x x) := by
    simp only [integralFinsetDef, aux_sym_4755, aux_eq_lem_4668 _ hξ, aux_eq_lem_4668 _ h_step_26704, ← intervalIntegral.integral_const_mul]
    congr 2; ext r; ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, ← h.norm_eq_lem_3, Real.sqrt_sq (norm_le_lem_4 _)]

theorem AuxNs6217.norm_eq_lem_45 (h : x.AuxNs6217 I) : integralFinsetDef I x aux_sym_256 = x.norm := by
  rw [← Real.sqrt_sq (norm_le_lem_4 x), h.norm_eq_lem_3, integralFinsetDef, aux_sym_4755]
  congr 1
  exact integral_eq_lem_2 fun r hr => by rw [aux_lem_29844 hr]; ring

theorem norm_sum_eq_lem {J : Type} (s : Finset J) (x : J → aux_sym_1917 N) (A : J → Finset N)
    (h : ∀ j ∈ s, (x j).AuxNs6217 (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (aux_sym_39 s x).norm ^ 2 = ∑ j ∈ s, (x j).norm ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [aux_eq_lem_8, norm_eq_zero_lem_5]; simp
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, (x i).AuxNs6217 (A i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hds : (s : Set J).PairwiseDisjoint A := hd.subset (by simp)
    have hdj : Disjoint (A j) (s.biUnion A) := (Finset.disjoint_biUnion_right _ _ _).2 fun i hi =>
      hd (by simp) (by simp [hi]) fun e => hj (e ▸ hi)
    rw [eq_of_finset_lem_8, norm_eq_lem_2 (h j (Finset.mem_insert_self _ _)) (i_union_of_finset_lem_4 s x A hs hds) hdj, ih hs hds,
      Finset.sum_insert hj]
end aux_sym_1917

open aux_sym_1917 in
theorem AuxNs6246.norm_eq_lem_5 {m : ℕ} (c : AuxNs6246 m) {x : Fin m → aux_sym_1917 aux_sym_247}
    (h : ∀ j, (x j).AuxNs6217 (c.I j)) :
    (c.pow x).norm = (aux_sym_1917.listDef_84 (List.ofFn x)).norm := by
  classical
  have hm : ∀ j k, ((x j).move (c.g j k).1).AuxNs6217 (c.I' j k) := fun j k => (h j).move (c.aux_sym_8187 j k) (c.fld_771 j k)
  have hB : ∀ j, (aux_sym_39 Finset.univ fun k => (x j).move (c.g j k).1).AuxNs6217 (Finset.univ.biUnion (c.I' j)) := fun j =>
    i_union_of_finset_lem_4 _ _ _ (fun k _ => hm j k) fun k _ k' _ hk => c.aux_sym_809 fun e => hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have hq : ∀ j, (0 : ℝ) < 1 / √(c.q j) := fun j => by have := c.pos j; positivity
  refine norm_eq_lem_84 (norm_le_lem_4 _) ?_
  simp only [AuxNs6246.pow, finset_list_eq_lem]
  rw [norm_sum_eq_lem _ _ _ (fun j _ => (hB j).aux_sym_226 (hq j)) fun j _ j' _ hj =>
      (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2 fun k' _ =>
        c.aux_sym_809 fun e => hj (Sigma.mk.inj_iff.1 e).1,
    norm_sum_eq_lem _ _ c.I (fun j _ => h j) fun j _ j' _ hj => c.aux_sym_9193 hj]
  refine Finset.sum_congr rfl fun j _ => ?_
  have aux_sym_2439 : (c.q j : ℝ) ≠ 0 := by exact_mod_cast (c.pos j).ne'
  rw [AuxNs392.norm_eq_lem_136 ⟨_, hB j⟩ (hq j), mul_pow, norm_sum_eq_lem _ _ _ (fun k _ => hm j k)
      fun k _ k' _ hk => c.aux_sym_809 fun e => hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)]
  simp only [AuxNs392.norm_eq_lem_67 ⟨_, h j⟩ (c.g _ _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

open aux_sym_1917 in
theorem AuxNs5728.norm_eq_lem_22 (W : AuxNs5728) {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) : (W.AuxNs283 x).norm = x.norm := by
  obtain ⟨I, hI⟩ := h
  have hcp : ∀ c, (x.aux_decl_2 c).norm = x.norm := fun c => by
    obtain ⟨g, -, -, hg⟩ := eq_of_finset_lem_372 c I
    rw [hg x hI]; exact AuxNs392.norm_eq_lem_67 ⟨I, hI⟩ g.2
  refine norm_eq_lem_84 (norm_le_lem_4 _) ?_
  rw [AuxNs5728.AuxNs283, norm_sum_eq_lem _ _ (fun c => I.image (aux_sym_247.aux_sym_240 c)) (fun c hc => (hI.aux_decl_2 c).aux_sym_226 (W.pos c hc))
    fun c _ c' _ hcc => Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
      exact hcc (aux_sym_247.aux_lem_20930 e).1.symm]
  calc ∑ c ∈ W.s, ((x.aux_decl_2 c).aux_sym_226 (W.w c)).norm ^ 2 = ∑ c ∈ W.s, W.w c ^ 2 * x.norm ^ 2 :=
        Finset.sum_congr rfl fun c hc => by rw [AuxNs392.norm_eq_lem_136 ⟨_, hI.aux_decl_2 c⟩ (W.pos c hc), mul_pow, hcp]
    _ = x.norm ^ 2 := by rw [← Finset.sum_mul, W.sq, one_mul]
end aux_sym_4249
