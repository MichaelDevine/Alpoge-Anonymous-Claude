module

public import Proofs.General.AuxLeLemmas25

@[expose] public section

open Filter Topology
noncomputable section
namespace aux_sym_4249

namespace AuxStruct315
variable {L L' L'' : Type*} [Lattice L] [AuxStruct315 L] [Lattice L'] [AuxStruct315 L'] [Lattice L''] [AuxStruct315 L'']

theorem aux_le_lem_8386 {f : L → L'} (hf : Monotone f)
    (aux_sym_6589 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) : aux_decl_247 (f a) (f b) ≤ aux_decl_247 a b :=
  (sub_le_sub (aux_sym_5520 (hf.le_map_sup a b)) (aux_sym_5520 (hf.map_inf_le a b))).trans (aux_sym_6589 _ _ inf_le_sup)

theorem aux_eq_lem_7791 {s : Set L} (dense : ∀ a, a ∈ aux_decl_224 s) {f g : L → L'} (hf : ∀ a b, aux_decl_247 (f a) (f b) ≤ aux_decl_247 a b)
    (hg : ∀ a b, aux_decl_247 (g a) (g b) ≤ aux_decl_247 a b) (h : ∀ a ∈ s, f a = g a) (a : L) : f a = g a := by
  refine aux_eq_lem_553 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (aux_le_lem_7355 _ _))
  obtain ⟨b, hb, hab⟩ := dense a (ε / 2) (half_pos hε)
  have h₁ := aux_le_lem_7107 (f a) (f b) (g a)
  have h₂ := hg a b
  rw [← h b hb, aux_eq_lem_10867] at h₂
  linarith [hf a b]

section Extend
variable {P : L → L' → Prop} (val_eq : ∀ {a a'}, P a a' → val a' = val a)
  (inf : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊓ b) (a' ⊓ b')) (dense : ∀ a, a ∈ aux_decl_224 {b | ∃ b', P b b'})
include val_eq inf

theorem aux_eq_lem_9639 {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : aux_decl_247 a' b' = aux_decl_247 a b := by
  rw [aux_eq_lem_1684, aux_eq_lem_1684, val_eq ha, val_eq hb, val_eq (inf ha hb)]

include dense

theorem aux_le_lem_10318 (a : L) : ∃ c : L', ∀ x x', P x x' → aux_decl_247 c x' ≤ aux_decl_247 a x := by
  choose b hb aux_sym_3679 using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := aux_lem_21994 b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [aux_eq_lem_9639 val_eq inf (hb' m) (hb' n)]
    linarith [aux_le_lem_7107 (b m) a (b n), aux_eq_lem_10867 (b m) a, aux_sym_3679 m, aux_sym_3679 n, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (aux_decl_247 a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  have e := aux_eq_lem_9639 val_eq inf (hb' n) hx
  linarith [aux_le_lem_7107 c (b' n) x', aux_eq_lem_10867 c (b' n), aux_le_lem_7107 (b n) a x, aux_eq_lem_10867 (b n) a, aux_sym_3679 n]

theorem aux_lem_131 : ∃ f : L → L', (∀ a a', P a a' → f a = a') ∧ (∀ a, val (f a) = val a) ∧
    ∀ a b, f (a ⊓ b) = f a ⊓ f b := by
  choose f hf using aux_le_lem_10318 val_eq inf dense
  have ext : ∀ a a', P a a' → f a = a' := fun a a' h =>
    aux_eq_lem_553 (le_antisymm ((hf a a a' h).trans_eq (aux_sym_5233 a)) (aux_le_lem_7355 _ _))
  have aux_sym_10973 : ∀ a b, aux_decl_247 (f a) (f b) ≤ aux_decl_247 a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, ⟨x', hx⟩, aux_sym_3679⟩ := dense b (ε / 2) (half_pos hε)
    linarith [aux_le_lem_7107 (f a) x' (f b), aux_eq_lem_10867 x' (f b), hf a x x' hx, hf b x x' hx, aux_le_lem_7107 a b x]
  refine ⟨f, ext, fun a => ?_, fun a b => ?_⟩
  · refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, aux_sym_3679⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (aux_le_lem_3476 (f a) x')
    have h₂ := abs_le.1 (aux_le_lem_3476 a x)
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
  · refine aux_eq_lem_7791 dense (f := fun a => f (a ⊓ b)) (g := fun a => f a ⊓ f b)
      (fun _ _ => (aux_sym_10973 _ _).trans (aux_le_lem_9678 ..)) (fun _ _ => (aux_le_lem_9678 ..).trans (aux_sym_10973 _ _)) ?_ a
    rintro a ⟨a', ha⟩
    simp only [inf_comm a, inf_comm (f a)]
    refine aux_eq_lem_7791 dense (f := fun b => f (b ⊓ a)) (g := fun b => f b ⊓ f a)
      (fun _ _ => (aux_sym_10973 _ _).trans (aux_le_lem_9678 ..)) (fun _ _ => (aux_le_lem_9678 ..).trans (aux_sym_10973 _ _)) ?_ b
    rintro b ⟨b', hb⟩
    rw [ext _ _ (inf hb ha), ext _ _ ha, ext _ _ hb]
end Extend
end AuxStruct315

end aux_sym_4249
