module

public import Proofs.Topology.FilterLogFinsetNeZero
public import Proofs.Topology.FilterLogFinsetEq3
import Proofs.Finset.LogFinsetCardEq5

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
set_option linter.unusedSectionVars false
variable {V : Type} {aux_sym_10136 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (aux_sym_10136 v)] [∀ v, Fintype (Wo v)]

def auxDef_4628 {m : ℕ} (q : V → Fin m) (v : V) : V → Fin (m + 1) :=
  fun u => if u = v then (q u).castSucc else (q u).succ

abbrev aux_sym_311 (V : Type) [DecidableEq V] (m : ℕ) : Type :=
  {s : (V → Fin (m + 1)) × V // ¬ ∃ q : V → Fin m, auxDef_4628 q s.2 = s.1}

def sumDef_135 (y : V → AuxNs119) {m : ℕ} (s : (V → Fin (m + 1)) × V) : AuxNs119 := ∑ u, ((s.1 u : ℕ) : ℝ) • y u + y s.2

def prodDef_28 (T : (∀ v, aux_sym_10136 v × Wo v) → ℚ) (m R : ℕ) :
    AuxStruct302 (V → Fin m) ((∀ v, aux_sym_10136 v) × Fin R) (∀ v, Wo v) (aux_sym_311 V m) fun s => aux_sym_10136 s.1.2 × Wo s.1.2 :=
  fun z w x => ∏ t : V → Fin (m + 1), T fun v =>
    if h : ∃ q : V → Fin m, auxDef_4628 q v = t then ((z h.choose).1 v, w h.choose v) else x ⟨(t, v), h⟩

theorem aux_injective_lem_355 {m : ℕ} (v : V) : Function.Injective fun q : V → Fin m => auxDef_4628 q v := by
  intro q q' h
  funext u
  have hu := congrFun h u
  by_cases huv : u = v <;> simpa [auxDef_4628, huv] using hu

private theorem aux_eq_lem_13008 {m : ℕ} {t : V → Fin (m + 1)} {v : V}
    (h : ∀ u, t u ≠ if u = v then Fin.last m else 0) : ∃ q : V → Fin m, auxDef_4628 q v = t := by
  have hq : ∀ u, ∃ i : Fin m, (if u = v then i.castSucc else i.succ) = t u := fun u => by
    have hu := h u
    split_ifs at hu ⊢
    exacts [Fin.exists_castSucc_eq.2 hu, Fin.exists_succ_eq.2 hu]
  choose q hq using hq
  exact ⟨q, funext hq⟩

instance [Nonempty V] (m : ℕ) : Nonempty (aux_sym_311 V m) :=
  ⟨⟨(fun _ => Fin.last m, Classical.arbitrary V), fun ⟨q, hq⟩ => by
    simpa [auxDef_4628, (Fin.castSucc_lt_last _).ne] using congrFun hq (Classical.arbitrary V)⟩⟩

theorem card_le_lem_90 (m : ℕ) :
    Fintype.card (aux_sym_311 V m) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
  have hu : ∀ s : aux_sym_311 V m, ∃ u, s.1.1 u = if u = s.1.2 then Fin.last m else 0 := fun s => by
    by_contra h
    exact s.2 (aux_eq_lem_13008 (not_exists.1 h))
  choose u hu using hu
  let f : aux_sym_311 V m × Fin (m + 1) → (V × V) × (V → Fin (m + 1)) := fun p =>
    ((p.1.1.2, u p.1), Function.update p.1.1.1 (u p.1) p.2)
  have hf : Function.Injective f := by
    rintro ⟨s, j⟩ ⟨s', j'⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨⟨aux_sym_6589, h_step_22072⟩, ht⟩ := h
    rw [← h_step_22072] at ht
    refine Prod.ext (Subtype.ext (Prod.ext (funext fun w => ?_) aux_sym_6589)) (by simpa using congrFun ht (u s))
    by_cases hw : w = u s
    · rw [hw, hu s, aux_sym_6589, h_step_22072, hu s']
    · simpa [hw] using congrFun ht w
  simpa [sq] using Fintype.card_le_of_injective f hf

theorem norm_sum_le_lem_26 (y : V → AuxNs119) {m : ℕ} (s : (V → Fin (m + 1)) × V) :
    ‖sumDef_135 y s‖ ≤ (m + 1) * ∑ u, ‖y u‖ := by
  have h1 : ‖∑ u, ((s.1 u : ℕ) : ℝ) • y u‖ ≤ m * ∑ u, ‖y u‖ := by
    rw [mul_sum]
    refine norm_sum_le_of_le _ fun u _ => ?_
    rw [norm_smul, Real.norm_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (s.1 u).is_le) (norm_nonneg _)
  have h2 := single_le_sum (f := fun u => ‖y u‖) (fun _ _ => norm_nonneg _) (mem_univ s.2)
  exact (norm_add_le _ _).trans (by linarith)

section h_step_2477
open LogFinsetNs
variable {m : ℕ} {A : Type} [Fintype A] [DecidableEq A] {node : A → V → Fin m}

private def auxDef_9768 (node : A → V → Fin m) (t : V → Fin (m + 1)) (p : V × auxDef_129 node) : aux_sym_311 V m ⊕ A :=
  if h : ∃ q : V → Fin m, auxDef_4628 q p.1 = t then .inr (p.2 h.choose) else .inl ⟨(t, p.1), h⟩

private theorem aux_eq_lem_12142 (q : V → Fin m) (v : V) (a : auxDef_129 node) :
    auxDef_9768 node (auxDef_4628 q v) (v, a) = .inr (a q) := by
  have h : ∃ q' : V → Fin m, auxDef_4628 q' v = auxDef_4628 q v := ⟨q, rfl⟩
  rw [auxDef_9768, dite_eq_left h, aux_injective_lem_355 v h.choose_spec]

private theorem aux_eq_lem_2667 (s : aux_sym_311 V m) (a : auxDef_129 node) : auxDef_9768 node s.1.1 (s.1.2, a) = .inl s :=
  dite_eq_right s.2

open Classical in
private theorem aux_eq_lem_16490 {B Z W P : Type} {X : P → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
    (S : AuxStruct302 B Z W P X) {node : A → B} (a₀ : auxDef_129 node) (x : ∀ p, aux_sym_10363 X (fun _ : A => Z × W) p) :
    S.sumDef_5 node x = if ∀ b a, node a = b → x (.inr a) = x (.inr (a₀ b)) then
      S (fun b => (x (.inr (a₀ b))).1) (fun b => (x (.inr (a₀ b))).2) fun v => x (.inl v) else 0 := by
  rw [AuxStruct302.sumDef_5, ← Fintype.sum_prod_type',
    Fintype.sum_eq_single (fun b => (x (.inr (a₀ b))).1, fun b => (x (.inr (a₀ b))).2)]
  · congr 1
    exact propext ⟨fun h b a ha => ha ▸ h a, fun h a => h _ a rfl⟩
  · intro aux_sym_2275 hzw
    refine ite_eq_right fun h => hzw ?_
    have hb : ∀ b, x (.inr (a₀ b)) = (aux_sym_2275.1 b, aux_sym_2275.2 b) := fun b => by simpa only [(a₀ b).2] using h (a₀ b)
    simp only [hb]

private theorem aux_lem_21557 (T : (∀ v, aux_sym_10136 v × Wo v) → ℚ) (R : ℕ) (hn : Function.Surjective node) :
    AuxNs451 (aux_sym_6806 (aux_decl_529 (X := fun _ _ => ∀ v, aux_sym_10136 v × Wo v) fun t => aux_sym_8788 (auxDef_9768 node t) T)
      (aux_decl_529 (X := fun _ _ => Fin R) fun q => finset_aux (({a | node a = q} : Finset A).map .inr)))
      ((prodDef_28 T m R).sumDef_5 node) := by
  classical
  obtain ⟨a₀⟩ := aux_nonempty_lem_26 hn
  refine AuxNs451.sub' (fun p x => match p with
    | .inl s => x.1 s.1.1 s.1.2
    | .inr a => ((fun v => (x.1 (auxDef_4628 (node a) v) v).1, x.2 (node a)), fun v => (x.1 (auxDef_4628 (node a) v) v).2))
    fun z => ?_
  simp only [aux_eq_lem_16490 _ a₀, aux_sym_6806, aux_decl_529, aux_sym_8788, aux_eq_lem_309 T a₀, finset_aux, Fintype.prod_ite_zero, prod_const_one,
    ite_zero_mul_ite_zero, mul_one, fun q => (a₀ q).2, forall_mem_map, mem_filter, mem_univ, true_and,
    Function.Embedding.inr_apply]
  refine if_congr ⟨fun h q a ha => ?_, fun h => ⟨fun t v a => ?_, fun q a ha a' ha' => ?_⟩⟩
    (prod_congr rfl fun t _ => congrArg T (funext fun v => ?_)) rfl
  ·
    have h_step_3829 : ∀ v, (z (.inr a)).1 (auxDef_4628 q v) v = (z (.inr (a₀ q))).1 (auxDef_4628 q v) v := fun v => by
      simpa only [aux_eq_lem_12142, Function.update_self] using h.1 (auxDef_4628 q v) v (Function.update a₀ q ⟨a, ha⟩)
    simp only [ha, h_step_3829, h.2 q a ha _ (a₀ q).2]
  · by_cases ht : ∃ q : V → Fin m, auxDef_4628 q v = t
    · obtain ⟨q, rfl⟩ := ht
      have hq := h q (a q) (a q).2
      simp only [(a q).2, Prod.mk.injEq] at hq
      rw [aux_eq_lem_12142, aux_eq_lem_12142]
      exact Prod.ext (congrFun hq.1.1 v) (congrFun hq.2 v)
    · rw [aux_eq_lem_2667 ⟨(t, v), ht⟩, aux_eq_lem_2667 ⟨(t, v), ht⟩]
  · have h1 := congrArg (·.1.2) (h q a ha)
    have h2 := congrArg (·.1.2) (h q a' ha')
    simp only [ha, ha'] at h1 h2
    exact h1.trans h2.symm
  · by_cases ht : ∃ q : V → Fin m, auxDef_4628 q v = t
    · simp only [auxDef_9768, dite_eq_left ht, ht.choose_spec]
    · simp only [auxDef_9768, dite_eq_right ht]

private theorem log_sum_le_lem_62 (G : Flat) {T : (∀ v, aux_sym_10136 v × Wo v) → ℚ} (h0 : T ≠ 0) (R : ℕ) [Nonempty (Fin R)]
    (hn : Function.Surjective node) (y : aux_sym_311 V m → AuxNs119) (pos : A → AuxNs119) :
    ∑ t, G.val (aux_sym_2072 (auxDef_8697 T (auxDef_129 node)) (Sum.elim y pos ∘ auxDef_9768 node t)) +
      (∑ q, aux_sym_8658 (aux_sym_278 node pos q)) * Real.log R ≤ G.val (aux_sym_2072 ((prodDef_28 T m R).sumDef_5 node) (Sum.elim y pos)) := by
  have := aux_nonempty_lem_26 hn
  refine le_trans ?_ (G.aux_sym_81 (aux_lem_21557 T R hn) _)
  rw [G.mul _ _ _ (aux_ne_zero_lem_475 fun t => aux_ne_zero_lem_1161 _ h0) (aux_ne_zero_lem_475 fun q => ne_zero_of_finset_lem_31 _),
    G.aux_decl_529 _ fun t => aux_ne_zero_lem_1161 _ h0, G.aux_decl_529 _ fun q => ne_zero_of_finset_lem_31 _, sum_mul]
  refine add_le_add (sum_le_sum fun t _ => aux_le_lem_5251 _ _ _ _) (le_of_eq (sum_congr rfl fun q _ => ?_))
  rw [log_finset_eq_lem G hn, Fintype.card_fin]

private theorem sum_eq_lem_434 (y : V → AuxNs119) (q : V → Fin m) (v : V) :
    sumDef_135 y (auxDef_4628 q v, v) = ∑ u, ((q u : ℕ) + 1 : ℝ) • y u := by
  rw [sumDef_135, ← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ _ (mem_univ v), add_right_comm, add_smul,
    one_smul]
  simp only [auxDef_4628, ite_true, Fin.val_castSucc, add_right_inj]
  exact sum_congr rfl fun u hu => by simp [ne_of_mem_erase hu]

private theorem sum_lem_45 (y : V → AuxNs119) (pos : A → AuxNs119) (p : V × auxDef_129 node) :
    ∑ t, (Sum.elim (fun s : aux_sym_311 V m => sumDef_135 y s.1) pos (auxDef_9768 node t p) - sumDef_135 y (t, p.1)) =
      ∑ q, pos (p.2 q) - ∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u := by
  rw [← sum_sub_distrib]
  refine (Fintype.sum_of_injective _ (aux_injective_lem_355 p.1) _ _ (fun t ht => ?_) fun q => ?_).symm
  · rw [aux_eq_lem_2667 ⟨(t, p.1), ht⟩, Sum.elim_inl, sub_self]
  · rw [aux_eq_lem_12142, sum_eq_lem_434, Sum.elim_inr]

private theorem card_sum_le_lem_39 (G : Flat) {T : (∀ v, aux_sym_10136 v × Wo v) → ℚ} (y : V → AuxNs119) {c : ℝ} (h_step_7003 : AuxNs3422 G T y c)
    (hn : Function.Surjective node) (pos : A → AuxNs119) :
    (m + 1) ^ Fintype.card V * G.val (aux_sym_2072 T y) + (∑ q, aux_sym_8658 (aux_sym_278 node pos q)) * c ≤ ∑ t,
      G.val (aux_sym_2072 (auxDef_8697 T (auxDef_129 node)) (Sum.elim (fun s => sumDef_135 y s.1) pos ∘ auxDef_9768 node t)) := by
  have := aux_nonempty_lem_26 hn
  obtain ⟨N, hN⟩ : ∃ N : ℝ, (Fintype.card (V → Fin (m + 1)) : ℝ) = N := ⟨_, rfl⟩
  have aux_sym_6804 : 0 < N := hN ▸ Nat.cast_pos.2 Fintype.card_pos
  let k : auxDef_129 node → AuxNs119 := fun a =>
    N⁻¹ • (∑ q, pos (a q) + -∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u)
  have hk : N * Flat.aux_sym_9435 k = ∑ q, aux_sym_8658 (aux_sym_278 node pos q) := by
    rw [aux_eq_lem_3665 _ (inv_pos.2 aux_sym_6804).le, aux_eq_lem_15364, sum_eq_lem_521 hn, mul_inv_cancel_left₀ aux_sym_6804.ne']
  refine le_trans ?_ (card_sum_le_lem_71 G _ _ (fun t => ∑ u, ((t u : ℕ) : ℝ) • y u) (fun p => y p.1 + k p.2) fun p => ?_)
  · rw [← hk, hN, show (m + 1 : ℝ) ^ Fintype.card V = N by simp [← hN]]
    linarith [mul_le_mul_of_nonneg_left (h_step_7003 _ k) aux_sym_6804.le]
  · rw [hN, smul_add, smul_inv_smul₀ aux_sym_6804.ne', ← sub_eq_add_neg, ← sum_lem_45, ← hN, Nat.cast_smul_eq_nsmul,
      ← card_univ, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by rw [sumDef_135, Function.comp_apply]; abel

end h_step_2477

theorem card_ne_zero_of_log_sum_lem (G : Flat) [Nonempty V] {T : (∀ v, aux_sym_10136 v × Wo v) → ℚ} (h0 : T ≠ 0) (y : V → AuxNs119) {c : ℝ}
    (h_step_7003 : AuxNs3422 G T y c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ ((prodDef_28 T m R).aux_sym_9569 ν).aux_decl_17 u θ ≠ 0 ∧
      ν * ((m + 1) ^ Fintype.card V * G.val (aux_sym_2072 T y) - ε) ≤
        G.val (aux_sym_2072 (((prodDef_28 T m R).aux_sym_9569 ν).aux_decl_17 u θ) fun s => sumDef_135 y s.1) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have hR' : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have aux_sym_8036 : prodDef_28 T m R ≠ 0 := by
    refine Function.ne_iff.2 ⟨fun _ => (fun v => (x v).1, ⟨0, hR⟩), Function.ne_iff.2 ⟨fun _ v => (x v).2,
      Function.ne_iff.2 ⟨fun s => x s.1.2, ?_⟩⟩⟩
    simpa [prodDef_28] using hx
  refine aux_sym_229 G aux_sym_8036 _ _ (fun A _ _ node pos hn => ?_) hε
  have aux_sym_5417 : Real.log (Fintype.card (∀ v, Wo v)) = ∑ v, Real.log (Fintype.card (Wo v)) := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun v _ =>
      Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨(x v).2⟩).ne']
  have h_step_46102 : 0 ≤ ∑ q, aux_sym_8658 (aux_sym_278 node pos q) :=
    sum_nonneg fun q _ => aux_le_lem_9185 ((Set.toFinite _).image _).isBounded
  have h_step_7159 := mul_le_mul_of_nonneg_left hc h_step_46102
  have aux_sym_8200 := log_sum_le_lem_62 G h0 R hn (fun s => sumDef_135 y s.1) pos
  have h_step_52232 := card_sum_le_lem_39 G y h_step_7003 hn pos
  rw [aux_sym_5417]
  linarith

end aux_sym_4249.AuxNs65
