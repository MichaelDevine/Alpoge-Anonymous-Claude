module

public import Proofs.Topology.FilterLogFinsetNeZero3
public import Proofs.Topology.FilterLogFinsetNeZero5
import Proofs.Finset.LogFinsetCardEq11

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
set_option linter.unusedSectionVars false
variable {V : Type} {aux_sym_10136 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (aux_sym_10136 v)]
  [∀ v, Fintype (Wo v)]

def auxDef_4628 {m : ℕ} (q : V → Fin m) (v : V) : V → Fin (m + 1) :=
  fun u => if u = v then (q u).castSucc else (q u).succ

abbrev aux_sym_311 (V : Type) [DecidableEq V] (m : ℕ) : Type :=
  {s : (V → Fin (m + 1)) × V // ¬ ∃ q : V → Fin m, auxDef_4628 q s.2 = s.1}

def sumDef_135 (y : V → AuxNs119) {m : ℕ} (s : (V → Fin (m + 1)) × V) : AuxNs119 :=
  ∑ u, ((s.1 u : ℕ) : ℝ) • y u + y s.2

def prodDef_28 (T : (∀ v, aux_sym_10136 v × Wo v) → ℚ) (m R : ℕ) :
    AuxStruct302 (V → Fin m) ((∀ v, aux_sym_10136 v) × Fin R) (∀ v, Wo v) (aux_sym_311 V m)
      fun s => aux_sym_10136 s.1.2 × Wo s.1.2 :=
  fun z w x => ∏ t : V → Fin (m + 1), T fun v =>
    if h : ∃ q : V → Fin m, auxDef_4628 q v = t then ((z h.choose).1 v, w h.choose v)
    else x ⟨(t, v), h⟩

theorem aux_injective_lem_355 {m : ℕ} (v : V) : Function.Injective fun q : V → Fin m => auxDef_4628 q v :=
  fun q q' h => funext fun u => by
    have := congrFun h u
    by_cases hu : u = v <;> simpa [auxDef_4628, hu] using this

instance [Nonempty V] (m : ℕ) : Nonempty (aux_sym_311 V m) :=
  ⟨⟨(fun _ => Fin.last m, Classical.arbitrary V), fun ⟨q, hq⟩ => by
    simpa [auxDef_4628, (Fin.castSucc_lt_last _).ne] using congrFun hq (Classical.arbitrary V)⟩⟩

theorem card_le_lem_90 (m : ℕ) :
    Fintype.card (aux_sym_311 V m) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
  choose u hu using fun s : aux_sym_311 V m => show ∃ u, s.1.1 u = if u = s.1.2 then Fin.last m else 0 by
    by_contra h
    push_neg at h
    choose q hq using fun u =>
      show ∃ j : Fin m, (if u = s.1.2 then j.castSucc else j.succ) = s.1.1 u by
      have := h u
      split_ifs at this ⊢ <;> simpa [Fin.exists_castSucc_eq, Fin.exists_succ_eq]
    exact s.2 ⟨q, funext hq⟩
  have := Fintype.card_le_of_injective (fun p : aux_sym_311 V m × Fin (m + 1) =>
    ((p.1.1.2, u p.1), Function.update p.1.1.1 (u p.1) p.2)) fun ⟨s, j⟩ ⟨s', j'⟩ h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨aux_sym_6589, hus⟩, ht⟩ := h
    rw [hus] at ht
    refine Prod.ext (Subtype.ext (Prod.ext (funext fun w => ?_) aux_sym_6589))
      (by simpa using congrFun ht (u s'))
    by_cases hw : w = u s'
    · have h1 := hu s
      rw [hus, aux_sym_6589] at h1
      rw [hw, h1, hu]
    · simpa [hw] using congrFun ht w
  simpa [sq] using this

theorem norm_sum_le_lem_26 (y : V → AuxNs119) {m : ℕ} (s : (V → Fin (m + 1)) × V) :
    ‖sumDef_135 y s‖ ≤ (m + 1) * ∑ u, ‖y u‖ := by
  rw [sumDef_135, add_mul, one_mul, mul_sum]
  refine norm_add_le_of_le (norm_sum_le_of_le _ fun u _ => ?_)
    (single_le_sum (f := fun u => ‖y u‖) (fun _ _ => norm_nonneg _) (mem_univ _))
  rw [norm_smul, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (s.1 u).is_le) (norm_nonneg _)

section h_step_2477
open LogFinsetNs
variable {m : ℕ} {A : Type} [Fintype A] [DecidableEq A] {node : A → V → Fin m}

private def auxDef_9768 (node : A → V → Fin m) (t : V → Fin (m + 1)) (p : V × auxDef_129 node) :
    aux_sym_311 V m ⊕ A :=
  if h : ∃ q : V → Fin m, auxDef_4628 q p.1 = t then .inr (p.2 h.choose) else .inl ⟨(t, p.1), h⟩

private theorem aux_eq_lem_12142 (q : V → Fin m) (v : V) (a : auxDef_129 node) :
    auxDef_9768 node (auxDef_4628 q v) (v, a) = .inr (a q) := by
  have h : ∃ q', auxDef_4628 q' v = auxDef_4628 q v := ⟨q, rfl⟩
  simp only [auxDef_9768, dif_pos h]
  exact congrArg (fun b => Sum.inr (a b).1) (aux_injective_lem_355 v h.choose_spec)

open Classical in
private theorem aux_eq_lem_16490 {B Z W P : Type} {X : P → Type} [Fintype B] [DecidableEq B]
    [Fintype Z] [Fintype W] (S : AuxStruct302 B Z W P X) {node : A → B} (a₀ : auxDef_129 node)
    (x : ∀ p, aux_sym_10363 X (fun _ : A => Z × W) p) :
    S.sumDef_5 node x = if ∀ b a, node a = b → x (.inr a) = x (.inr (a₀ b)) then
      S (fun b => (x (.inr (a₀ b))).1) (fun b => (x (.inr (a₀ b))).2) fun v => x (.inl v)
    else 0 := by
  rw [AuxStruct302.sumDef_5, ← Fintype.sum_prod_type',
    Fintype.sum_eq_single ((fun b => (x (.inr (a₀ b))).1), fun b => (x (.inr (a₀ b))).2)]
  · congr 1
    exact propext
      ⟨fun h b a ha => by subst ha; simpa using h a, fun h a => by simpa using h _ a rfl⟩
  · rintro ⟨z, w⟩ aux_sym_8036
    refine if_neg fun h => aux_sym_8036 ?_
    simp only [h, (a₀ _).2]

private theorem aux_lem_21557 (T : (∀ v, aux_sym_10136 v × Wo v) → ℚ) (R : ℕ)
    (hn : Function.Surjective node) :
    AuxNs451 (aux_sym_6806 (aux_decl_529 (X := fun _ _ => ∀ v, aux_sym_10136 v × Wo v) fun t => aux_sym_8788 (auxDef_9768 node t) T)
      (aux_decl_529 (X := fun _ _ => Fin R) fun q => finset_aux (({a | node a = q} : Finset A).map .inr)))
      ((prodDef_28 T m R).sumDef_5 node) := by
  obtain ⟨a₀⟩ := aux_nonempty_lem_26 hn
  have ha₀ b : node (a₀ b : A) = b := (a₀ b).2
  refine AuxNs451.sub' (fun
    | .inl s => fun x => x.1 s.1.1 s.1.2
    | .inr a => fun x => ((fun v => (x.1 (auxDef_4628 (node a) v) v).1, x.2 (node a)),
        fun v => (x.1 (auxDef_4628 (node a) v) v).2)) fun x => ?_
  rw [aux_eq_lem_16490 _ a₀]
  simp only [aux_sym_6806, aux_decl_529]
  split_ifs with hP
  · refine Eq.trans ?_ (mul_one _)
    congr 1
    · simp only [prodDef_28]
      refine prod_congr rfl fun t _ => ?_
      rw [aux_sym_8788, aux_eq_lem_309 T a₀, if_pos]
      · congr 1
        funext v
        by_cases h : ∃ q, auxDef_4628 q v = t
        · rw [auxDef_9768, dif_pos h, dif_pos h]
          simp [ha₀, h.choose_spec]
        · rw [auxDef_9768, dif_neg h, dif_neg h]
      · intro v a
        by_cases h : ∃ q, auxDef_4628 q v = t
        · obtain ⟨q, rfl⟩ := h
          have := hP q (a q) (a q).2
          simp only [Prod.mk.injEq, funext_iff, aux_eq_lem_12142, (a q).2, ha₀] at this ⊢
          exact Prod.ext (this.1.1 v) (this.2 v)
        · simp [auxDef_9768, dif_neg h]
    · refine prod_eq_one fun q _ => ?_
      rw [finset_aux, if_pos]
      simp only [Finset.mem_map, Finset.mem_filter, mem_univ, true_and,
        Function.Embedding.inr_apply]
      rintro _ ⟨a, rfl, rfl⟩ _ ⟨a', ha', rfl⟩
      have h1 := hP _ a rfl
      have h2 := hP _ a' ha'
      simp only [Prod.mk.injEq, ha₀, ha'] at h1 h2
      rw [h1.1.2, h2.1.2]
  ·
    push_neg at hP
    obtain ⟨_, a, rfl, aux_sym_8036⟩ := hP
    by_cases aux_sym_6589 : ∀ v, (x (.inr a)).1 (auxDef_4628 (node a) v) v =
      (x (.inr (a₀ (node a)))).1 (auxDef_4628 (node a) v) v
    · refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (node a)) ?_)
      rw [finset_aux, if_neg]
      intro h
      have hl := h (.inr a) (by simp) (.inr (a₀ (node a))) (by simp [ha₀])
      exact aux_sym_8036 (by simp [ha₀, aux_sym_6589, hl])
    · push_neg at aux_sym_6589
      obtain ⟨v, aux_sym_6589⟩ := aux_sym_6589
      refine mul_eq_zero_of_left (prod_eq_zero (mem_univ (auxDef_4628 (node a) v)) ?_) _
      rw [aux_sym_8788, aux_eq_lem_309 T a₀, if_neg]
      intro h
      exact aux_sym_6589 (by simpa [aux_eq_lem_12142] using h v (Function.update a₀ (node a) ⟨a, rfl⟩))

private theorem log_sum_le_lem_62 (G : Flat) {T : (∀ v, aux_sym_10136 v × Wo v) → ℚ} (h0 : T ≠ 0) (R : ℕ)
    [Nonempty (Fin R)] (hn : Function.Surjective node) (y : aux_sym_311 V m → AuxNs119) (pos : A → AuxNs119) :
    ∑ t, G.val (aux_sym_2072 (auxDef_8697 T (auxDef_129 node)) (Sum.elim y pos ∘ auxDef_9768 node t)) +
      (∑ q, aux_sym_8658 (aux_sym_278 node pos q)) * Real.log R ≤
        G.val (aux_sym_2072 ((prodDef_28 T m R).sumDef_5 node) (Sum.elim y pos)) := by
  haveI := aux_nonempty_lem_26 hn
  have h1 t : aux_sym_8788 (auxDef_9768 node t) T ≠ 0 := aux_ne_zero_lem_1161 _ h0
  have h2 q :
      finset_aux (V := aux_sym_311 V m ⊕ A) (A := Fin R) (({a | node a = q} : Finset A).map .inr) ≠ 0 :=
    ne_zero_of_finset_lem_31 _
  refine le_trans ?_
    (G.mono _ _ _ (aux_lem_21557 T R hn) (aux_ne_zero_lem_132 (aux_ne_zero_lem_475 h1) (aux_ne_zero_lem_475 h2)))
  rw [G.mul _ _ _ (aux_ne_zero_lem_475 h1) (aux_ne_zero_lem_475 h2), G.aux_decl_529 _ h1, G.aux_decl_529 _ h2, sum_mul]
  exact add_le_add (sum_le_sum fun t _ => aux_le_lem_5251 G.toAuxStruct18 _ T _)
    (sum_congr rfl fun q _ => by rw [log_finset_eq_lem G hn, Fintype.card_fin]).le

private theorem sum_lem_45 (y : V → AuxNs119) (pos : A → AuxNs119) (p : V × auxDef_129 node) :
    ∑ t, (Sum.elim (fun s : aux_sym_311 V m => sumDef_135 y s.1) pos (auxDef_9768 node t p) -
      sumDef_135 y (t, p.1)) =
      ∑ q, pos (p.2 q) - ∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u := by
  obtain ⟨v, a⟩ := p
  rw [← sum_sub_distrib]
  refine (Fintype.sum_of_injective _ (aux_injective_lem_355 v) _ _ (fun t ht => ?_) fun q => ?_).symm
  · simp [auxDef_9768, fun q => mt (⟨q, ·⟩) ht]
  have e u : ((auxDef_4628 q v u : ℕ) : ℝ) • y u =
      ((q u : ℕ) + 1 : ℝ) • y u - if u = v then y u else 0 := by
    by_cases hu : u = v <;> simp [auxDef_4628, hu, add_smul]
  simp [aux_eq_lem_12142, sumDef_135, e, sum_sub_distrib]

private theorem card_sum_le_lem_39 (G : Flat) {T : (∀ v, aux_sym_10136 v × Wo v) → ℚ} (y : V → AuxNs119) {c : ℝ}
    (h_step_7003 : AuxNs3422 G T y c) (hn : Function.Surjective node) (pos : A → AuxNs119) :
    (m + 1) ^ Fintype.card V * G.val (aux_sym_2072 T y) + (∑ q, aux_sym_8658 (aux_sym_278 node pos q)) * c ≤ ∑ t,
      G.val (aux_sym_2072 (auxDef_8697 T (auxDef_129 node))
        (Sum.elim (fun s => sumDef_135 y s.1) pos ∘ auxDef_9768 node t)) := by
  haveI := aux_nonempty_lem_26 hn
  set N : ℝ := (m + 1) ^ Fintype.card V with h_step_3918
  have hN : 0 < N := by positivity
  set P : AuxNs119 := ∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u with hP
  have h1 := h_step_7003 (auxDef_129 node) fun a => N⁻¹ • (∑ q, pos (a q) - P)
  have hk : Flat.aux_sym_9435 (fun a : auxDef_129 node => N⁻¹ • (∑ q, pos (a q) - P)) =
      N⁻¹ * ∑ q, aux_sym_8658 (aux_sym_278 node pos q) := by
    simp_rw [smul_sub, sub_eq_add_neg]
    rw [aux_eq_lem_15364, aux_eq_lem_3665 _ (inv_nonneg.2 hN.le), sum_eq_lem_521 hn]
  have hc : (Fintype.card (V → Fin (m + 1)) : ℝ) = N := by simp [h_step_3918]
  have h2 := card_sum_le_lem_71 G (auxDef_8697 T (auxDef_129 node))
    (fun t => Sum.elim (fun s : aux_sym_311 V m => sumDef_135 y s.1) pos ∘ auxDef_9768 node t)
    (fun t => ∑ u, ((t u : ℕ) : ℝ) • y u) (fun p => y p.1 + N⁻¹ • (∑ q, pos (p.2 q) - P))
    fun p => by
      have e := sum_lem_45 y pos p
      simp only [Function.comp, sumDef_135, sub_add_eq_sub_sub, sum_sub_distrib, sum_const,
        card_univ, ← Nat.cast_smul_eq_nsmul ℝ, hc] at e ⊢
      rw [smul_add, smul_smul, mul_inv_cancel₀ hN.ne', one_smul, hP, ← e]
      abel
  rw [hk] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hN.le
  rw [mul_add, mul_left_comm, mul_inv_cancel_left₀ hN.ne'] at h3
  rw [hc] at h2
  linarith

end h_step_2477

theorem card_ne_zero_of_log_sum_lem (G : Flat) [Nonempty V] {T : (∀ v, aux_sym_10136 v × Wo v) → ℚ} (h0 : T ≠ 0) (y : V → AuxNs119)
    {c : ℝ} (h_step_7003 : AuxNs3422 G T y c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ ((prodDef_28 T m R).aux_sym_9569 ν).aux_decl_17 u θ ≠ 0 ∧
      ν * ((m + 1) ^ Fintype.card V * G.val (aux_sym_2072 T y) - ε) ≤
        G.val (aux_sym_2072 (((prodDef_28 T m R).aux_sym_9569 ν).aux_decl_17 u θ) fun s => sumDef_135 y s.1) := by
  haveI : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  have h_step_51736 : prodDef_28 T m R ≠ 0 := fun h => hx₀ <| by
    obtain ⟨t, -, ht⟩ := prod_eq_zero_iff.1 (congrFun (congrFun (congrFun h
      fun _ => (fun v => (x₀ v).1, ⟨0, hR⟩)) fun _ v => (x₀ v).2) fun s => x₀ s.1.2)
    convert ht using 2
    funext v
    split_ifs <;> rfl
  refine aux_sym_229 G h_step_51736 _ _ (fun A _ _ node pos hn => ?_) hε
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun v _ =>
    Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨(x₀ v).2⟩).ne']
  have h_step_20369 : 0 ≤ ∑ b, aux_sym_8658 (aux_sym_278 node pos b) :=
    sum_nonneg fun b _ => aux_le_lem_9185 ((Set.toFinite {a | node a = b}).image pos).isBounded
  linarith [card_sum_le_lem_39 G y h_step_7003 hn pos, log_sum_le_lem_62 G h0 R hn (fun s => sumDef_135 y s.1) pos,
    mul_le_mul_of_nonneg_left hc h_step_20369]

end aux_sym_4249.AuxNs65
