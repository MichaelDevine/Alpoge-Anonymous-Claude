module

public import Proofs.Topology.TendstoNhdsFilterEqZero2
public import Proofs.Integration.IntegralLogFinset

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.LogFinsetNs
open Flat (aux_sym_9435)
variable {V P A B : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]


open Classical in
theorem aux_eq_lem_309 (T : (∀ v, X v) → ℚ) (a₀ : A) (z : ∀ p : V × A, X p.1) :
    auxDef_8697 T A z =
      if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [auxDef_8697, sum_eq_single fun v => z (v, a₀)]
  · exact if_congr ⟨fun h v a => h (v, a), fun h p => h p.1 p.2⟩ rfl rfl
  · exact fun x _ hx => if_neg fun h => hx (funext fun v => (h (v, a₀)).symm)
  · simp

def aux_sym_8788 (h : V × A → P) (T : (∀ v, X v) → ℚ) (x : P → ∀ v, X v) : ℚ :=
  auxDef_8697 T A fun p => x (h p) p.1

theorem aux_ne_zero_lem_1161 [Nonempty A] (h : V × A → P) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) :
    aux_sym_8788 h T ≠ 0 := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨x₀, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun _ => x₀, ?_⟩
  simpa [aux_sym_8788, aux_eq_lem_309 T a₀] using hx

theorem aux_le_lem_5251 {Q : Type} (F : AuxStruct18 Q) [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype P] [DecidableEq P]
    (h : V × A → P) (T : (∀ v, X v) → ℚ) (y : P → Q) :
    F.val (aux_sym_2072 (auxDef_8697 T A) (y ∘ h)) ≤ F.val (aux_sym_2072 (aux_sym_8788 h T) y) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let σ : P → V → A := fun p v => Classical.epsilon fun a => h (v, a) = p
  have hσ : ∀ v a, h (v, σ (h (v, a)) v) = h (v, a) := fun v a =>
    Classical.epsilon_spec (p := fun a' => h (v, a') = h (v, a)) ⟨a, rfl⟩
  rw [← F.push']
  refine F.aux_sym_81 (AuxNs451.aux_sym_60 (fun p w => if ∀ q, h q = p → w q = w (q.1, σ p q.1) then 1 else 0)
    (fun p w v => w (v, σ p v)) fun z => ?_) y
  simp only [aux_sym_4249.push, aux_sym_8788, Fintype.prod_boole]
  by_cases hA : ∀ p q, h q = p → z p q = z p (q.1, σ p q.1)
  · rw [if_pos hA, one_mul]
    congr 1
    funext q
    exact hA _ q rfl
  · rw [if_neg hA, zero_mul, aux_eq_lem_309 T a₀]
    push_neg at hA
    obtain ⟨p, ⟨v, a⟩, rfl, hq⟩ := hA
    refine if_neg fun hc => hq ?_
    have h1 := (hc v a).trans (hc v (σ (h (v, a)) v)).symm
    simp only [hσ] at h1
    exact h1

open Pointwise in
theorem sum_eq_of_finset_lem_16 {K : B → Set AuxNs119} (hK : ∀ b, (K b).Finite) (aux_sym_8036 : ∀ b, (K b).Nonempty)
    (s : Finset B) :
    aux_sym_8658 (∑ b ∈ s, K b) = ∑ b ∈ s, aux_sym_8658 (K b) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, ← Set.singleton_zero, aux_eq_zero_lem_1794]
  | @insert b s hb ih =>
    rw [sum_insert hb, sum_insert hb, aux_eq_lem_8675 (hK b).isBounded
      (sum_induction K (·.Finite) (fun _ _ => Set.Finite.add) Set.finite_zero
        fun b _ => hK b).isBounded (aux_sym_8036 b)
      (sum_induction K (·.Nonempty) (fun _ _ => Set.Nonempty.add) Set.zero_nonempty
        fun b _ => aux_sym_8036 b), ih]

abbrev auxDef_129 (node : A → B) : Type := ∀ b, {a // node a = b}

theorem aux_nonempty_lem_26 {node : A → B} (hn : Function.Surjective node) :
    Nonempty (auxDef_129 node) :=
  ⟨fun b => ⟨_, (hn b).choose_spec⟩⟩

open Pointwise in
theorem sum_eq_lem_521 [Fintype A] [Fintype B] [DecidableEq B] {node : A → B}
    (hn : Function.Surjective node)
    (pos : A → AuxNs119) : aux_sym_9435 (fun a : auxDef_129 node => ∑ b, pos (a b)) = ∑ b, aux_sym_8658 (aux_sym_278 node pos b) := by
  rw [aux_eq_lem_11216, ← sum_eq_of_finset_lem_16 (K := aux_sym_278 node pos) (fun b => (Set.toFinite _).image pos)
    (fun b => (hn b).elim fun a ha => ⟨pos a, a, ha, rfl⟩) univ]
  congr 1
  ext p
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun b => pos (a b), fun b => ⟨a b, (a b).2, rfl⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    choose f hf hfg using hg
    exact ⟨fun b => ⟨f b, hf b⟩, sum_congr rfl fun b _ => hfg b⟩

theorem log_finset_eq_lem (G : Flat) [Fintype A] [Fintype P] [DecidableEq P] [DecidableEq A]
    [DecidableEq B]
    {M : Type} [Fintype M] [DecidableEq M] {node : A → B} (hn : Function.Surjective node)
    (y : P → AuxNs119)
    (pos : A → AuxNs119) (b : B) :
    G.val (aux_sym_2072 (finset_aux (A := M) (({a | node a = b} : Finset A).map .inr)) (Sum.elim y pos)) =
      aux_sym_8658 (aux_sym_278 node pos b) * Real.log (Fintype.card M) := by
  obtain ⟨a₀, ha₀⟩ := hn b
  haveI : Nonempty ((({a | node a = b} : Finset A).map .inr : Finset (P ⊕ A))) :=
    ⟨⟨.inr a₀, by simp [ha₀]⟩⟩
  rw [G.log_card_eq_of_finset_lem_3, G.aux_eq_lem_6618, aux_eq_lem_11216]
  congr 2
  ext p
  simp [aux_sym_278]

theorem card_sum_le_lem_71 (G : Flat) {ι : Type} [Fintype ι] [Nonempty ι] (T : (∀ v, X v) → ℚ)
    (y : ι → V → AuxNs119)
    (o : ι → AuxNs119) (aux_sym_3184 : V → AuxNs119) (hm : ∀ v, ∑ i, (y i v - o i) = (Fintype.card ι : ℝ) • aux_sym_3184 v) :
    Fintype.card ι * G.val (aux_sym_2072 T aux_sym_3184) ≤ ∑ i, G.val (aux_sym_2072 T (y i)) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have h_step_50446 : aux_sym_3184 = ∑ i, (Fintype.card ι : ℝ)⁻¹ • fun v => y i v - o i := by
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, ← smul_sum, hm, smul_smul, inv_mul_cancel₀ hN.ne',
      one_smul]
  have ht : ∀ i, G.val (aux_sym_2072 T fun v => y i v - o i) = G.val (aux_sym_2072 T (y i)) := fun i => by
    simpa [sub_eq_add_neg] using G.aux_decl_183 (aux_sym_2072 T (y i)) (-o i)
  have h := (G.convex_lem T).map_sum_le (t := univ) (w := fun _ => (Fintype.card ι : ℝ)⁻¹)
    (p := fun i v => y i v - o i) (fun _ _ => inv_nonneg.2 hN.le)
    (by simp [hN.ne'])
    fun _ _ => Set.mem_univ _
  simp only [smul_eq_mul] at h
  rw [← h_step_50446] at h
  simp only [ht, ← mul_sum] at h
  rwa [← div_eq_inv_mul, le_div_iff₀' hN] at h

end aux_sym_4249.AuxNs65.LogFinsetNs
