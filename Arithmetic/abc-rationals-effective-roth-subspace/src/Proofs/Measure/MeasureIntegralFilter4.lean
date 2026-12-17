module

public import Proofs.Measure.MeasureEventuallyFilterEq3
import Proofs.Integration.IntegralFinsetIndicator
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
theorem AuxNs6159.symm (h : AuxNs6159 I x x') : AuxNs6159 I x' x := aux_lem_12108 h
theorem AuxNs6217.aux_lem_26652 (h : x.AuxNs6217 I) {ξ aux_sym_444 : ℝ} (hξ : 0 < ξ) (h_step_26704 : 0 < aux_sym_444) :
    AuxNs6159 I (x.aux_sym_226 ξ) (x.aux_sym_226 aux_sym_444) :=
  ⟨h.aux_sym_226 hξ, h.aux_sym_226 h_step_26704, fun _ _ => (aux_lem_15274 h).2.2 _ _⟩
theorem AuxNs6217.aux_lem_25131 (h : x.AuxNs6217 I) : AuxNs6159 I x aux_sym_256 :=
  ⟨h, aux_lem_14245, fun s t => aux_le_lem_1916 (I := I) t ▸ aux_le_lem_5921 (of_finset_lem_96 x I s) _⟩
theorem AuxNs6159.lift' (h : AuxNs6159 I x x') {ϱ h_step_25787 : ℝ} (h_step_2350 : 0 ≤ ϱ) (h_step_11919 : 0 ≤ h_step_25787) :
    AuxNs6159 I (x.lift ϱ I) (x'.lift h_step_25787 I) :=
  ⟨h.1.lift h_step_2350, h.2.1.lift h_step_11919, fun s t => by rw [aux_eq_lem_9700, aux_eq_lem_9700]; exact h.2.2 _ _⟩
theorem AuxNs6217.aux_lem_21446 (h : x.AuxNs6217 I) {ϱ h_step_25787 : ℝ} (h_step_2350 : 0 ≤ ϱ) (h_step_11919 : 0 ≤ h_step_25787) :
    AuxNs6159 I (x.lift ϱ I) (x.lift h_step_25787 I) ∧ AuxNs6159 I (x.lift ϱ I) (F (aux_sym_3124 I)) ∧
      AuxNs6159 I x (aux_sym_8411 ⊤ I) :=
  ⟨(aux_lem_15274 h).lift' h_step_2350 h_step_11919,
    ⟨h.lift h_step_2350, aux_lem_28911 le_rfl, fun s t => aux_le_lem_9036 (I := I) t ▸ aux_le_lem_5921 (of_finset_lem_96 _ I s) _⟩,
    ⟨h, aux_lem_19386 le_top, fun s t => aux_le_lem_232 (I := I) t ▸ aux_le_lem_5921 (of_finset_lem_96 x I s) _⟩⟩
theorem AuxNs6159.lift (h : AuxNs6159 I x x') {ϱ : ℝ} (h_step_2350 : 0 ≤ ϱ) :
    AuxNs6159 I (x.lift ϱ I) (x'.lift ϱ I) ∧ integralFinsetDef I (x.lift ϱ I) (x'.lift ϱ I) = integralFinsetDef I x x' := by
  refine ⟨h.lift' h_step_2350 h_step_2350, congrArg Real.sqrt (AuxNs6200.integral_eq_lem_2 fun r hr => ?_)⟩
  rw [aux_eq_lem_15975 h.1 ϱ hr, aux_eq_lem_15975 h.2.1 ϱ hr, add_sub_add_left_eq_sub]
theorem aux_eq_lem_15720 (x x' : aux_sym_1917 N) {ξ aux_sym_444 : ℝ} (hξ : 0 < ξ) (h_step_26704 : 0 < aux_sym_444) :
    aux_sym_4755 I (x.aux_sym_226 ξ) (x'.aux_sym_226 aux_sym_444) = ξ * aux_sym_444 * aux_sym_4755 I x x' := by
  simp only [aux_sym_4755, aux_eq_lem_4668 _ hξ, aux_eq_lem_4668 _ h_step_26704, mul_mul_mul_comm ξ _ aux_sym_444,
    intervalIntegral.integral_const_mul]
theorem AuxNs6159.aux_sym_226 (h : AuxNs6159 I x x') {ξ aux_sym_444 : ℝ} (hξ : 0 < ξ) (h_step_26704 : 0 < aux_sym_444) :
    AuxNs6159 I (x.aux_sym_226 ξ) (x'.aux_sym_226 aux_sym_444) ∧ aux_sym_4755 I (x.aux_sym_226 ξ) (x'.aux_sym_226 aux_sym_444) = ξ * aux_sym_444 * aux_sym_4755 I x x' :=
  ⟨⟨h.1.aux_sym_226 hξ, h.2.1.aux_sym_226 h_step_26704, fun _ _ => h.2.2 _ _⟩, aux_eq_lem_15720 x x' hξ h_step_26704⟩
theorem aux_eq_lem_10505 {Y Y' : aux_sym_384 N} (h : Y.aux_sym_7508 I) (le : Y ≤ Y') :
    AuxNs6159 I (F Y) (F Y') ∧ aux_sym_4755 I (F Y) (F Y') = aux_sym_6188 I Y' := by
  have h' : Y'.aux_sym_7508 I := h.trans le
  refine ⟨⟨aux_lem_28911 h, aux_lem_28911 h', fun s t => ?_⟩, aux_eq_lem_12805 h le⟩
  rw [aux_le_lem_4363 h, aux_le_lem_4363 h']
  split_ifs
  exacts [.inl le_rfl, .inl h', .inl le_top, .inr h, .inl le, .inl le_top, .inr le_top, .inr le_top, .inl le_rfl]
theorem aux_eq_lem_12484 (h : AuxNs6159 I x x') (h' : AuxNs6159 I' x x') : aux_sym_4755 I x x' = aux_sym_4755 I' x x' :=
  (aux_eq_lem_2688 (h.1.aux_lem_4 h'.1) (h.2.1.aux_lem_4 h'.2.1) Finset.inter_subset_left h).trans
    (aux_eq_lem_2688 (h.1.aux_lem_4 h'.1) (h.2.1.aux_lem_4 h'.2.1) Finset.inter_subset_right h').symm
theorem eq_of_finset_lem_175 (I : Finset N) (x x' : aux_sym_1917 N) : aux_sym_4755 I x x' = aux_sym_4755 I x' x := by
  simp only [aux_sym_4755, mul_comm]
theorem aux_eq_lem_11929 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I) :
    integralFinsetDef I x x' ^ 2 = aux_sym_4755 I x x + aux_sym_4755 I x' x' - 2 * aux_sym_4755 I x x' := by
  have := (aux_decl_740 h).integral_lem_12 (aux_decl_740 h') 1
  simp only [one_mul, one_pow, mul_one] at this
  rw [integralFinsetDef, Real.sq_sqrt (intervalIntegral.integral_nonneg (le_of_finset_lem_73 _ _) fun _ _ => sq_nonneg _)]
  exact this
theorem aux_le_lem_9773 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I) :
    aux_sym_4755 I x x' ^ 2 ≤ aux_sym_4755 I x x * aux_sym_4755 I x' x' := (aux_decl_740 h).integral_le_lem_9 (aux_decl_740 h')
set_option linter.unusedVariables false in
theorem aux_eq_lem_15994 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I) {ϱ : ℝ} (h_step_2350 : 0 ≤ ϱ) :
    aux_sym_4755 I (x.lift ϱ I) x' = ϱ * aux_sym_4755 I (F (aux_sym_3124 I)) x' + aux_sym_4755 I x x' := by
  have top := ((aux_decl_740 (aux_lem_28911 (I := I) le_rfl)).measure_lem_7 (aux_decl_740 h')).const_mul ϱ
  have pair := (aux_decl_740 h).measure_lem_7 (aux_decl_740 h')
  simp only [← eq_of_finset_lem_277] at top pair
  rw [aux_sym_4755, aux_sym_4755, aux_sym_4755, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add top pair]
  refine AuxNs6200.integral_eq_lem_2 fun r hr => ?_
  rw [aux_eq_lem_15975 h ϱ hr, aux_eq_lem_14456 aux_le_lem_9036 hr, one_mul, add_mul]
set_option linter.unusedVariables false in
theorem aux_eq_lem_1569 (h : x.AuxNs6217 I) : aux_sym_4755 I (aux_sym_8411 ⊤ I) x = -aux_sym_4755 I (F (aux_sym_3124 I)) x := by
  rw [aux_sym_4755, aux_sym_4755, ← intervalIntegral.integral_neg]
  refine AuxNs6200.integral_eq_lem_2 fun r hr => ?_
  rw [aux_eq_lem_14456 aux_le_lem_232 hr, aux_eq_lem_14456 aux_le_lem_9036 hr, neg_mul]

open Classical in
def norm (x : aux_sym_1917 N) : ℝ := if h : x.AuxNs392 then √(aux_sym_4755 h.choose x x) else 0
theorem norm_le_lem_4 (x : aux_sym_1917 N) : 0 ≤ x.norm := by
  rw [norm]
  split_ifs
  exacts [Real.sqrt_nonneg _, le_rfl]
theorem AuxNs6217.norm_eq_lem_3 (h : x.AuxNs6217 I) : x.norm ^ 2 = aux_sym_4755 I x x := by
  have plus : x.AuxNs392 := ⟨I, h⟩
  rw [norm, dite_eq_left plus, aux_eq_lem_12484 (aux_lem_15274 plus.choose_spec) (aux_lem_15274 h), Real.sq_sqrt]
  exact intervalIntegral.integral_nonneg (le_of_finset_lem_73 _ _) fun _ _ => mul_self_nonneg _
theorem norm_eq_zero_lem_5 : (aux_sym_256 : aux_sym_1917 N).norm = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 ((aux_lem_14245 (I := ∅)).norm_eq_lem_3.trans (aux_eq_zero_lem_1845 _))
theorem AuxNs392.norm_iff_lem (h : x.AuxNs392) : x.norm = 0 ↔ x = aux_sym_256 := by
  obtain ⟨I, h⟩ := h
  exact ⟨fun h₀ => aux_eq_lem_14504 h (by rw [← h.norm_eq_lem_3, h₀, zero_pow two_ne_zero]),
    fun h₀ => h₀ ▸ norm_eq_zero_lem_5⟩
theorem AuxNs392.norm_eq_lem_136 (h : x.AuxNs392) {ξ : ℝ} (hξ : 0 < ξ) : (x.aux_sym_226 ξ).norm = ξ * x.norm := by
  obtain ⟨I, h⟩ := h
  rw [← pow_left_inj₀ (norm_le_lem_4 _) (mul_nonneg hξ.le (norm_le_lem_4 _)) two_ne_zero, (h.aux_sym_226 hξ).norm_eq_lem_3,
    aux_eq_lem_15720 x x hξ hξ, mul_pow, h.norm_eq_lem_3, sq]
theorem AuxNs392.norm_eq_lem_67 (h : x.AuxNs392) {g : Equiv.Perm (auxDef_77 N)} (hg : AuxNs4763 g) : (x.move g).norm = x.norm := by
  obtain ⟨I, h⟩ := h
  obtain ⟨J, hg⟩ := hg
  have on : x.AuxNs6217 (I ∪ J) := h.aux_lem_256 Finset.subset_union_left
  have aux_sym_9758 : Renaming g (I ∪ J) := hg.mono Finset.subset_union_right
  rw [← pow_left_inj₀ (norm_le_lem_4 _) (norm_le_lem_4 _) two_ne_zero, on.norm_eq_lem_3,
    (on.move aux_sym_9758.eq_of_finset_lem_403.1 aux_sym_9758.eq_of_finset_lem_403.2).norm_eq_lem_3, aux_sym_4755, aux_sym_4755, aux_eq_lem_6615 aux_sym_9758]
theorem norm_eq_lem_2 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I') (hd : Disjoint I I') :
    (x.add x').norm ^ 2 = x.norm ^ 2 + x'.norm ^ 2 := by
  rw [(h.add h' hd).norm_eq_lem_3, h.norm_eq_lem_3, h'.norm_eq_lem_3, aux_eq_lem_13171 h h' hd]
theorem AuxNs6217.norm_eq_lem_123 (h : x.AuxNs6217 I) {ξ aux_sym_444 : ℝ} (hξ : 0 < ξ) (h_step_26704 : 0 < aux_sym_444) :
    integralFinsetDef I (x.aux_sym_226 ξ) (x.aux_sym_226 aux_sym_444) = |ξ - aux_sym_444| * x.norm := by
  rw [← pow_left_inj₀ (show 0 ≤ integralFinsetDef I _ _ from Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg _) (norm_le_lem_4 _))
    two_ne_zero, aux_eq_lem_11929 (h.aux_sym_226 hξ) (h.aux_sym_226 h_step_26704), aux_eq_lem_15720 x x hξ hξ, aux_eq_lem_15720 x x h_step_26704 h_step_26704,
    aux_eq_lem_15720 x x hξ h_step_26704, mul_pow, sq_abs, h.norm_eq_lem_3]
  ring
theorem AuxNs6217.norm_eq_lem_45 (h : x.AuxNs6217 I) : integralFinsetDef I x aux_sym_256 = x.norm := by
  rw [← pow_left_inj₀ (show 0 ≤ integralFinsetDef I _ _ from Real.sqrt_nonneg _) (norm_le_lem_4 _) two_ne_zero,
    aux_eq_lem_11929 h aux_lem_14245, aux_eq_zero_lem_1845, aux_eq_zero_lem_1845, h.norm_eq_lem_3]
  ring

theorem norm_sum_eq_lem {J : Type} (s : Finset J) (x : J → aux_sym_1917 N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).AuxNs6217 (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (aux_sym_39 s x).norm ^ 2 = ∑ j ∈ s, (x j).norm ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [aux_eq_lem_8, norm_eq_zero_lem_5, Finset.sum_empty, zero_pow two_ne_zero]
  | insert j s hj ih =>
    have sub : (s : Set J) ⊆ (insert j s : Finset J) := Finset.coe_subset.2 (Finset.subset_insert j s)
    have on : ∀ k ∈ s, (x k).AuxNs6217 (A k) := fun k hk => h k (sub hk)
    have aux_sym_9193 : Disjoint (A j) (s.biUnion A) := (Finset.disjoint_biUnion_right _ _ _).2 fun k hk =>
      hd (Finset.mem_insert_self j s) (sub hk) fun e => hj (e ▸ hk)
    rw [eq_of_finset_lem_8, norm_eq_lem_2 (h j (Finset.mem_insert_self j s)) (i_union_of_finset_lem_4 s x A on (hd.subset sub)) aux_sym_9193,
      ih on (hd.subset sub), Finset.sum_insert hj]
end aux_sym_1917

open aux_sym_1917 in
theorem AuxNs6246.norm_eq_lem_5 {m : ℕ} (c : AuxNs6246 m) {x : Fin m → aux_sym_1917 aux_sym_247}
    (h : ∀ j, (x j).AuxNs6217 (c.I j)) :
    (c.pow x).norm = (aux_sym_1917.listDef_84 (List.ofFn x)).norm := by
  have aux_sym_6434 : ∀ {j j'} (k : Fin (c.q j)) (k' : Fin (c.q j')), (⟨j, k⟩ : Σ j, Fin (c.q j)) ≠ ⟨j', k'⟩ →
      Disjoint (c.I' j k) (c.I' j' k') := fun _ _ ne => c.aux_sym_809 ne
  have inner : ∀ j, ((Finset.univ : Finset (Fin (c.q j))) : Set _).PairwiseDisjoint (c.I' j) :=
    fun j k _ k' _ ne => aux_sym_6434 k k' fun e => ne (by simpa using e)
  have copy : ∀ j k, ((x j).move (c.g j k).1).AuxNs6217 (c.I' j k) := fun j k => (h j).move (c.aux_sym_8187 j k) (c.fld_771 j k)
  have block : ∀ j, (aux_sym_39 Finset.univ fun k => (x j).move (c.g j k).1).AuxNs6217 (Finset.univ.biUnion (c.I' j)) :=
    fun j => i_union_of_finset_lem_4 _ _ _ (fun k _ => copy j k) (inner j)
  have q_pos : ∀ j, (0 : ℝ) < c.q j := fun j => Nat.cast_pos.2 (c.pos j)
  have aux_sym_717 : ∀ j, 0 < 1 / √(c.q j) := fun j => one_div_pos.2 (Real.sqrt_pos.2 (q_pos j))
  have aux_sym_6262 : ((Finset.univ : Finset (Fin m)) : Set _).PairwiseDisjoint fun j => Finset.univ.biUnion (c.I' j) :=
    fun j _ j' _ ne => (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2
      fun k' _ => aux_sym_6434 k k' fun e => ne (congrArg Sigma.fst e)
  simp only [AuxNs6246.pow, finset_list_eq_lem]
  rw [← pow_left_inj₀ (aux_sym_1917.norm_le_lem_4 _) (aux_sym_1917.norm_le_lem_4 _) two_ne_zero,
    norm_sum_eq_lem _ _ _ (fun j _ => (block j).aux_sym_226 (aux_sym_717 j)) aux_sym_6262,
    norm_sum_eq_lem _ _ c.I (fun j _ => h j) fun j _ j' _ ne => c.aux_sym_9193 ne]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [AuxNs392.norm_eq_lem_136 ⟨_, block j⟩ (aux_sym_717 j), mul_pow, norm_sum_eq_lem _ _ _ (fun k _ => copy j k) (inner j)]
  simp only [fun k => AuxNs392.norm_eq_lem_67 ⟨_, h j⟩ (c.g j k).2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt (q_pos j).le,
    one_pow, ← mul_assoc, one_div_mul_cancel (q_pos j).ne', one_mul]

open aux_sym_1917 in
theorem AuxNs5728.norm_eq_lem_22 (W : AuxNs5728) {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) : (W.AuxNs283 x).norm = x.norm := by
  obtain ⟨I, h⟩ := h
  have copy : ∀ c, (x.aux_decl_2 c).norm = x.norm := fun c => by
    obtain ⟨g, -, -, hg⟩ := eq_of_finset_lem_372 c I
    rw [hg x h, AuxNs392.norm_eq_lem_67 ⟨I, h⟩ g.2]
  have aux_sym_6434 : (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (aux_sym_247.aux_sym_240 c) := fun c _ c' _ ne =>
    Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
      exact ne (aux_sym_247.aux_lem_20930 e).1.symm
  rw [← pow_left_inj₀ (aux_sym_1917.norm_le_lem_4 _) (aux_sym_1917.norm_le_lem_4 _) two_ne_zero, AuxNs5728.AuxNs283,
    norm_sum_eq_lem _ _ _ (fun c hc => (h.aux_decl_2 c).aux_sym_226 (W.pos c hc)) aux_sym_6434,
    Finset.sum_congr rfl fun c hc => by rw [AuxNs392.norm_eq_lem_136 ⟨_, h.aux_decl_2 c⟩ (W.pos c hc), copy, mul_pow],
    ← Finset.sum_mul, W.sq, one_mul]

end aux_sym_4249
