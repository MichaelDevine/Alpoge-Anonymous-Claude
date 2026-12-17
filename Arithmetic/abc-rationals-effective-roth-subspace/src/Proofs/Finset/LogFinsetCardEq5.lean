module

public import Proofs.Topology.TendstoNhdsFilterEqZero
public import Proofs.Integration.IntegralLogFinset

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.LogFinsetNs
open Flat (aux_sym_9435)
variable {V P A B : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

open Classical in
theorem aux_eq_lem_309 (T : (∀ v, X v) → ℚ) (a₀ : A) (z : ∀ p : V × A, X p.1) :
    auxDef_8697 T A z = if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [auxDef_8697, sum_eq_single fun v => z (v, a₀)]
  · exact if_congr Prod.forall rfl rfl
  · exact fun x _ hx => ite_eq_right fun hz => hx (funext fun v => (hz (v, a₀)).symm)
  · simp

def aux_sym_8788 (h : V × A → P) (T : (∀ v, X v) → ℚ) (x : P → ∀ v, X v) : ℚ := auxDef_8697 T A fun p => x (h p) p.1

theorem aux_ne_zero_lem_1161 [Nonempty A] (h : V × A → P) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : aux_sym_8788 h T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun _ => x, ?_⟩
  simpa [aux_sym_8788, aux_eq_lem_309 T (Classical.arbitrary A)] using hx

theorem aux_le_lem_5251 {Q : Type} (F : AuxStruct18 Q) [Fintype A] [DecidableEq A] [Nonempty A] [Fintype P] [DecidableEq P]
    (h : V × A → P) (T : (∀ v, X v) → ℚ) (y : P → Q) :
    F.val (aux_sym_2072 (auxDef_8697 T A) (y ∘ h)) ≤ F.val (aux_sym_2072 (aux_sym_8788 h T) y) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hσ : ∀ p v, ∃ s : A, ∀ a, h (v, a) = p → h (v, s) = p := fun p v => by
    by_cases hp : ∃ a, h (v, a) = p
    · exact ⟨hp.choose, fun _ _ => hp.choose_spec⟩
    · exact ⟨a₀, fun a ha => (hp ⟨a, ha⟩).elim⟩
  choose σ hσ using hσ
  rw [← F.push']
  refine F.aux_sym_81 (AuxNs451.aux_sym_60 (fun p x => if ∀ v a, h (v, a) = p → x (v, a) = x (v, σ p v) then 1 else 0)
    (fun p x v => x (v, σ p v)) fun z => ?_) y
  rw [Fintype.prod_boole]
  by_cases hz : ∀ p v a, h (v, a) = p → z p (v, a) = z p (v, σ p v)
  · rw [ite_eq_left hz, one_mul]
    exact congrArg (auxDef_8697 T A) (funext fun p => hz _ p.1 p.2 rfl)
  · rw [ite_eq_right hz, zero_mul, push, aux_eq_lem_309 T a₀]
    refine ite_eq_right fun aux_sym_3246 => hz fun p v a ha => ?_
    have h1 := aux_sym_3246 v a
    have h2 := aux_sym_3246 v (σ p v)
    rw [ha] at h1
    rw [hσ p v a ha] at h2
    exact h1.trans h2.symm

open Pointwise in
theorem sum_eq_of_finset_lem_16 {K : B → Set AuxNs119} (hK : ∀ b, (K b).Finite) (aux_sym_8036 : ∀ b, (K b).Nonempty) (s : Finset B) :
    aux_sym_8658 (∑ b ∈ s, K b) = ∑ b ∈ s, aux_sym_8658 (K b) := by
  classical
  have hsum : ∀ s : Finset B, (∑ b ∈ s, K b).Finite ∧ (∑ b ∈ s, K b).Nonempty := fun s =>
    sum_induction K (fun S => S.Finite ∧ S.Nonempty) (fun _ _ h h' => ⟨h.1.add h'.1, h.2.add h'.2⟩)
      ⟨Set.finite_zero, Set.zero_nonempty⟩ fun b _ => ⟨hK b, aux_sym_8036 b⟩
  induction s using Finset.induction_on with
  | empty => exact aux_eq_zero_lem_1794 0
  | insert b s hb ih =>
    rw [sum_insert hb, sum_insert hb, aux_eq_lem_8675 (hK b).isBounded (hsum s).1.isBounded (aux_sym_8036 b) (hsum s).2, ih]

abbrev auxDef_129 (node : A → B) : Type := ∀ b, {a // node a = b}

theorem aux_nonempty_lem_26 {node : A → B} (hn : Function.Surjective node) : Nonempty (auxDef_129 node) :=
  ⟨fun b => ⟨(hn b).choose, (hn b).choose_spec⟩⟩

open Pointwise in
theorem sum_eq_lem_521 [Fintype A] [Fintype B] [DecidableEq B] {node : A → B} (hn : Function.Surjective node)
    (pos : A → AuxNs119) : aux_sym_9435 (fun a : auxDef_129 node => ∑ b, pos (a b)) = ∑ b, aux_sym_8658 (aux_sym_278 node pos b) := by
  rw [aux_eq_lem_11216, ← sum_eq_of_finset_lem_16 (K := aux_sym_278 node pos) (fun b => (Set.toFinite _).image _)
    fun b => ⟨_, _, (hn b).choose_spec, rfl⟩]
  refine congrArg aux_sym_8658 (Set.ext fun p => ?_)
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun b => pos (a b), fun b => ⟨a b, (a b).2, rfl⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    choose a ha hpos using hg
    exact ⟨fun b => ⟨a b, ha b⟩, sum_congr rfl fun b _ => hpos b⟩

theorem log_finset_eq_lem (G : Flat) [Fintype A] [Fintype P] [DecidableEq P] [DecidableEq A] [DecidableEq B]
    {M : Type} [Fintype M] [DecidableEq M] {node : A → B} (hn : Function.Surjective node) (y : P → AuxNs119)
    (pos : A → AuxNs119) (b : B) :
    G.val (aux_sym_2072 (finset_aux (A := M) (({a | node a = b} : Finset A).map .inr)) (Sum.elim y pos)) =
      aux_sym_8658 (aux_sym_278 node pos b) * Real.log (Fintype.card M) := by
  have : Nonempty (({a | node a = b} : Finset A).map (Function.Embedding.inr (α := P))) :=
    ⟨⟨_, mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, (hn b).choose_spec⟩)⟩⟩
  rw [G.log_card_eq_of_finset_lem_3, G.aux_eq_lem_6618, aux_eq_lem_11216]
  congr 2
  ext p
  simp [aux_sym_278]

theorem card_sum_le_lem_71 (G : Flat) {ι : Type} [Fintype ι] [Nonempty ι] (T : (∀ v, X v) → ℚ) (y : ι → V → AuxNs119)
    (o : ι → AuxNs119) (aux_sym_3184 : V → AuxNs119) (hm : ∀ v, ∑ i, (y i v - o i) = (Fintype.card ι : ℝ) • aux_sym_3184 v) :
    Fintype.card ι * G.val (aux_sym_2072 T aux_sym_3184) ≤ ∑ i, G.val (aux_sym_2072 T (y i)) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := (G.convex_lem T).map_sum_le (t := univ) (w := fun _ => (Fintype.card ι : ℝ)⁻¹)
    (p := fun i v => y i v + -o i) (fun _ _ => by positivity) (by simp [hN.ne']) fun _ _ => trivial
  have h_step_47938 : ∑ i, (Fintype.card ι : ℝ)⁻¹ • (fun v => y i v + -o i) = aux_sym_3184 := funext fun v => by
    simp only [Finset.sum_apply, Pi.smul_apply, ← smul_sum, ← sub_eq_add_neg, hm, smul_smul,
      inv_mul_cancel₀ hN.ne', one_smul]
  have aux_sym_6778 : ∀ i, G.val (aux_sym_2072 T fun v => y i v + -o i) = G.val (aux_sym_2072 T (y i)) := fun i =>
    G.aux_decl_183 (aux_sym_2072 T (y i)) _
  simp only [h_step_47938, aux_sym_6778, smul_eq_mul, ← mul_sum] at h
  rwa [le_inv_mul_iff₀ hN] at h

end aux_sym_4249.AuxNs65.LogFinsetNs
