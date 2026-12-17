module

public import Proofs.Topology.TendstoNhdsFilterEq6

@[expose] public section

open Filter Topology
noncomputable section
namespace aux_sym_4249

namespace AuxStruct315
variable {L L' : Type*} [Lattice L] [AuxStruct315 L] [Lattice L'] [AuxStruct315 L']

theorem aux_le_lem_10416 (a b : L) : rel a b ≤ aux_decl_247 a b := by
  linarith [aux_eq_lem_3486 a b, aux_le_lem_9282 b a]

theorem aux_le_lem_2420 (a b a' b' : L) : rel a b ≤ rel a' b' + aux_decl_247 a a' + aux_decl_247 b b' := by
  linarith [aux_le_lem_7259 a a' b, aux_le_lem_7259 a' b' b, aux_le_lem_10416 a a', aux_le_lem_10416 b' b,
    aux_eq_lem_10867 b' b]

section Extend
variable {P : L → L' → Prop} (short : ∀ {a a' b b'}, P a a' → P b b' → rel a' b' ≤ rel a b)
  (dense : ∀ a, a ∈ aux_decl_224 {b | ∃ b', P b b'})
include short

theorem aux_le_lem_9242 {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : aux_decl_247 a' b' ≤ aux_decl_247 a b := by
  linarith [aux_eq_lem_3486 a b, aux_eq_lem_3486 a' b', short ha hb, short hb ha]

include dense

theorem aux_le_lem_3911 (a : L) : ∃ c : L', ∀ x x', P x x' → aux_decl_247 c x' ≤ aux_decl_247 a x := by
  choose b hP hb using fun n : ℕ => dense a _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  choose b' hP using hP
  have aux_sym_989 : Tendsto (fun n => aux_decl_247 a (b n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => aux_le_lem_7355 _ _) (fun n => (hb n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := aux_lem_21994 b' fun ε hε => by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨k, fun m hm n hn => ?_⟩
    linarith [aux_le_lem_9242 short (hP m) (hP n), aux_le_lem_7107 (b m) a (b n), aux_eq_lem_10867 (b m) a, hb m,
      hb n, Nat.one_div_le_one_div (α := ℝ) hm, Nat.one_div_le_one_div (α := ℝ) hn]
  refine ⟨c, fun x x' hx =>
    ge_of_tendsto' (by simpa using (hc.add aux_sym_989).add_const (aux_decl_247 a x)) fun n => ?_⟩
  linarith [aux_le_lem_7107 c (b' n) x', aux_eq_lem_10867 c (b' n), aux_le_lem_9242 short (hP n) hx,
    aux_le_lem_7107 (b n) a x, aux_eq_lem_10867 (b n) a]

theorem aux_eq_lem_9419 (val_eq : ∀ {a a'}, P a a' → val a' = val a) :
    ∃ f : L →o L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  choose g hg using aux_le_lem_3911 short dense
  have aux_sym_3679 : ∀ a {ε : ℝ}, 0 < ε → ∃ x x', P x x' ∧ aux_decl_247 a x < ε ∧ aux_decl_247 (g a) x' < ε := fun a ε hε => by
    obtain ⟨x, ⟨x', hx⟩, h⟩ := dense a ε hε
    exact ⟨x, x', hx, h, (hg a x x' hx).trans_lt h⟩
  have hrel : ∀ a b, rel (g a) (g b) ≤ rel a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, x', hx, h1, h2⟩ := aux_sym_3679 a (by positivity : 0 < ε / 4)
    obtain ⟨y, y', hy, h3, h4⟩ := aux_sym_3679 b (by positivity : 0 < ε / 4)
    linarith [aux_le_lem_2420 (g a) (g b) x' y', short hx hy, aux_le_lem_2420 x y a b, aux_eq_lem_10867 x a,
      aux_eq_lem_10867 y b]
  have aux_sym_1515 : ∀ a, val (g a) = val a := fun a => sub_eq_zero.mp <| abs_nonpos_iff.mp <|
    le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨x, x', hx, h1, h2⟩ := aux_sym_3679 a (by positivity : 0 < ε / 2)
      have e := aux_le_lem_3476 (g a) x'
      rw [val_eq hx] at e
      linarith [abs_sub_le (val (g a)) (val x) (val a), abs_sub_comm (val x) (val a),
        aux_le_lem_3476 a x]
  exact ⟨⟨g, fun a b h => aux_le_lem_4638 ((hrel a b).trans (aux_sym_7315 h).le)⟩, fun a a' ha =>
    aux_eq_lem_553 (le_antisymm ((hg a a a' ha).trans (aux_sym_5233 a).le) (aux_le_lem_7355 _ _)), aux_sym_1515⟩
end Extend

theorem aux_le_lem_4960 {s : Set L} (dense : ∀ a, a ∈ aux_decl_224 s) {f : L → ℝ} {c : ℝ}
    (hf : ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ b, aux_decl_247 a b < δ → f a ≤ f b + ε) (h : ∀ a ∈ s, f a ≤ c)
    (a : L) : f a ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, aux_sym_8343⟩ := hf a ε hε
  obtain ⟨b, hb, hab⟩ := dense a δ hδ
  linarith [aux_sym_8343 b hab, h b hb]

end AuxStruct315

namespace aux_sym_7861
variable {L L' : Type*} [aux_sym_7861 L] [aux_sym_7861 L']

theorem eq_of_sum_lem_8 {f : L → L'} (hf : Monotone f) (aux_sym_6589 : ∀ a, val (f a) = val a) {x a b : L}
    (ha : a ≤ x) (hb : b ≤ x) (sum : val x ≤ val a + val b) (ind : Disjoint (f a) (f b)) :
    f x = f a ⊔ f b := by
  refine (AuxStruct315.aux_eq_lem_1841 (sup_le (hf ha) (hf hb)) ?_).symm
  have hm := AuxStruct315.aux_sym_4634 (f a) (f b)
  rw [disjoint_iff.mp ind, aux_sym_7861.val_bot] at hm
  linarith [aux_sym_6589 a, aux_sym_6589 b, aux_sym_6589 x]

end aux_sym_7861

end aux_sym_4249
