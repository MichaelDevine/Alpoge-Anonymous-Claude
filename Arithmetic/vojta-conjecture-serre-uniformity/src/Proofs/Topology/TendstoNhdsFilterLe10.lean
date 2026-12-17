module

public import Proofs.Topology.TendstoNhdsFilterLe6

@[expose] public section

open Filter Topology
noncomputable section
namespace aux_sym_4249

namespace AuxStruct315
variable {L L' : Type*} [Lattice L] [AuxStruct315 L] [Lattice L'] [AuxStruct315 L']

theorem aux_le_lem_10416 (a b : L) : rel a b ≤ aux_decl_247 a b := by linarith [aux_eq_lem_3486 a b, aux_le_lem_9282 b a]

theorem aux_le_lem_2420 (a b a' b' : L) : rel a b ≤ rel a' b' + aux_decl_247 a a' + aux_decl_247 b b' := by
  linarith [aux_le_lem_7259 a a' b, aux_le_lem_7259 a' b' b, aux_le_lem_10416 a a', aux_le_lem_10416 b' b, aux_eq_lem_10867 b b']

section Extend
variable {P : L → L' → Prop} (short : ∀ {a a' b b'}, P a a' → P b b' → rel a' b' ≤ rel a b)
  (dense : ∀ a, a ∈ aux_decl_224 {b | ∃ b', P b b'})
include short

theorem aux_le_lem_9242 {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : aux_decl_247 a' b' ≤ aux_decl_247 a b := by
  rw [aux_eq_lem_3486, aux_eq_lem_3486]
  exact add_le_add (short ha hb) (short hb ha)

include dense

theorem aux_le_lem_3911 (a : L) : ∃ c : L', ∀ x x', P x x' → aux_decl_247 c x' ≤ aux_decl_247 a x := by
  choose b hb aux_sym_3679 using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := aux_lem_21994 b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    linarith [aux_le_lem_9242 short (hb' m) (hb' n), aux_le_lem_7107 (b m) a (b n), aux_eq_lem_10867 (b m) a, aux_sym_3679 m, aux_sym_3679 n,
      hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (aux_decl_247 a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  linarith [aux_le_lem_9242 short (hb' n) hx, aux_le_lem_7107 c (b' n) x', aux_eq_lem_10867 c (b' n), aux_le_lem_7107 (b n) a x,
    aux_eq_lem_10867 (b n) a, aux_sym_3679 n]

theorem aux_eq_lem_9419 (val_eq : ∀ {a a'}, P a a' → val a' = val a) :
    ∃ f : L →o L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  choose f hf using aux_le_lem_3911 short dense
  refine ⟨⟨f, fun a b hab => aux_le_lem_4638 (le_of_forall_pos_le_add fun ε hε => ?_)⟩, fun a a' h =>
    aux_eq_lem_553 (le_antisymm ((hf a a a' h).trans_eq (aux_sym_5233 a)) (aux_le_lem_7355 _ _)), fun a => ?_⟩
  · obtain ⟨x, ⟨x', hx⟩, aux_sym_3679⟩ := dense a (ε / 4) (by positivity)
    obtain ⟨y, ⟨y', hy⟩, aux_sym_827⟩ := dense b (ε / 4) (by positivity)
    linarith [aux_le_lem_2420 (f a) (f b) x' y', short hx hy, aux_le_lem_2420 x y a b, aux_sym_7315 hab, hf a x x' hx,
      hf b y y' hy, aux_eq_lem_10867 x a, aux_eq_lem_10867 y b]
  · refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, aux_sym_3679⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (aux_le_lem_3476 (f a) x')
    have h₂ := abs_le.1 (aux_le_lem_3476 a x)
    change |val (f a) - val a| ≤ _
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
end Extend

theorem aux_le_lem_4960 {s : Set L} (dense : ∀ a, a ∈ aux_decl_224 s) {f : L → ℝ} {c : ℝ}
    (hf : ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ b, aux_decl_247 a b < δ → f a ≤ f b + ε) (h : ∀ a ∈ s, f a ≤ c) (a : L) : f a ≤ c :=
  le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨δ, hδ, aux_sym_3679⟩ := hf a ε hε
    obtain ⟨b, hb, hab⟩ := dense a δ hδ
    linarith [aux_sym_3679 b hab, h b hb]

end AuxStruct315

namespace aux_sym_7861
variable {L L' : Type*} [aux_sym_7861 L] [aux_sym_7861 L']

theorem eq_of_sum_lem_8 {f : L → L'} (hf : Monotone f) (aux_sym_6589 : ∀ a, val (f a) = val a) {x a b : L} (ha : a ≤ x) (hb : b ≤ x)
    (sum : val x ≤ val a + val b) (ind : Disjoint (f a) (f b)) : f x = f a ⊔ f b := by
  refine (AuxStruct315.aux_eq_lem_1841 (sup_le (hf ha) (hf hb)) ?_).symm
  have := AuxStruct315.aux_sym_4634 (f a) (f b)
  rw [ind.eq_bot, val_bot, aux_sym_6589, aux_sym_6589] at this
  rw [aux_sym_6589]
  linarith

end aux_sym_7861

end aux_sym_4249
