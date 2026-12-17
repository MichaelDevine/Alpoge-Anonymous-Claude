module

public import Proofs.General.AuxLeLemmas180

@[expose] public section

open Filter Topology
noncomputable section
namespace aux_sym_4249

namespace AuxStruct315
variable {L L' L'' : Type*} [Lattice L] [AuxStruct315 L] [Lattice L'] [AuxStruct315 L'] [Lattice L'']
  [AuxStruct315 L'']

private theorem aux_eq_lem_8162 {a b : L} (h : ∀ ε > 0, aux_decl_247 a b ≤ ε) : a = b :=
  letI := distDef_2 (L := L); eq_of_forall_dist_le h

private theorem aux_le_lem_6183 (a b c d : L) : aux_decl_247 (a ⊓ b) (c ⊓ d) ≤ aux_decl_247 a c + aux_decl_247 b d := by
  linarith [aux_le_lem_4938 a c b d, aux_le_lem_7355 (a ⊔ b) (c ⊔ d)]

theorem aux_le_lem_8386 {f : L → L'} (hf : Monotone f)
    (aux_sym_6589 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) :
    aux_decl_247 (f a) (f b) ≤ aux_decl_247 a b := by
  unfold aux_decl_247
  linarith [aux_sym_5520 (le_inf (hf inf_le_left) (hf inf_le_right) : f (a ⊓ b) ≤ f a ⊓ f b),
    aux_sym_5520 (sup_le (hf le_sup_left) (hf le_sup_right) : f a ⊔ f b ≤ f (a ⊔ b)),
    aux_sym_6589 (a ⊔ b) (a ⊓ b) (inf_le_left.trans le_sup_left)]

theorem aux_eq_lem_7791 {s : Set L} (dense : ∀ a, a ∈ aux_decl_224 s) {f g : L → L'}
    (hf : ∀ a b, aux_decl_247 (f a) (f b) ≤ aux_decl_247 a b)
    (hg : ∀ a b, aux_decl_247 (g a) (g b) ≤ aux_decl_247 a b) (h : ∀ a ∈ s, f a = g a) (a : L) : f a = g a := by
  refine aux_eq_lem_8162 fun ε hε => ?_
  obtain ⟨b, hb, hab⟩ := dense a (ε / 2) (by positivity)
  linarith [aux_le_lem_7107 (f a) (f b) (g a), hf a b, (h b hb).symm ▸ hg b a, aux_eq_lem_10867 b a]

section Extend
variable {P : L → L' → Prop} (val_eq : ∀ {a a'}, P a a' → val a' = val a)
  (inf : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊓ b) (a' ⊓ b'))
  (dense : ∀ a, a ∈ aux_decl_224 {b | ∃ b', P b b'})
include val_eq inf

theorem aux_eq_lem_9639 {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') :
    aux_decl_247 a' b' = aux_decl_247 a b := by
  rw [aux_eq_lem_1684, aux_eq_lem_1684, val_eq ha, val_eq hb, val_eq (inf ha hb)]

include dense

theorem aux_le_lem_10318 (a : L) : ∃ c : L', ∀ x x', P x x' → aux_decl_247 c x' ≤ aux_decl_247 a x := by
  choose y hy hd using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) (by positivity)
  choose y' hy using hy
  have ht : Tendsto (fun n : ℕ => aux_decl_247 a (y n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => aux_le_lem_7355 _ _) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := aux_lem_21994 y' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hε)))
    exact ⟨k, fun m hm n hn => by
      linarith [aux_eq_lem_9639 val_eq inf (hy m) (hy n), hk m hm, hk n hn,
        aux_le_lem_7107 (y m) a (y n), aux_eq_lem_10867 (y m) a]⟩
  refine ⟨c, fun x x' hxx => ?_⟩
  simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds ((hc.add ht).add_const (aux_decl_247 a x))
    fun n => by linarith [aux_le_lem_7107 c (y' n) x', aux_eq_lem_10867 c (y' n), aux_le_lem_7107 (y n) a x,
      aux_eq_lem_9639    val_eq inf (hy n) hxx, aux_eq_lem_10867 (y n) a]

theorem aux_lem_131 : ∃ f : L → L', (∀ a a', P a a' → f a = a') ∧ (∀ a, val (f a) = val a) ∧
    ∀ a b, f (a ⊓ b) = f a ⊓ f b := by
  choose f hf using aux_le_lem_10318 val_eq inf dense
  refine ⟨f, fun a a' h => ?_, fun a => ?_, fun a b => ?_⟩
  · exact aux_eq_lem_553 (le_antisymm (by simpa [aux_sym_5233] using hf a a a' h) (aux_le_lem_7355 _ _))
  · refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨x, ⟨x', hx⟩, hax⟩ := dense a (ε / 2) (by positivity)
    rw [Real.dist_eq]
    linarith [val_eq hx ▸ aux_le_lem_3476 (f a) x', abs_sub_le (val (f a)) (val x) (val a),
      aux_le_lem_3476 x a, hf a x x' hx, aux_eq_lem_10867 x a]
  · refine aux_eq_lem_8162 fun ε hε => ?_
    obtain ⟨x, ⟨x', hx⟩, hax⟩ := dense a (ε / 4) (by positivity)
    obtain ⟨y, ⟨y', hy⟩, hby⟩ := dense b (ε / 4) (by positivity)
    linarith [hf (a ⊓ b) _ _ (inf hx hy), aux_le_lem_6183 a b x y, hf a x x' hx, hf b y y' hy,
      aux_le_lem_6183 (f a) (f b) x' y', aux_le_lem_7107 (f (a ⊓ b)) (x' ⊓ y') (f a ⊓ f b),
      aux_eq_lem_10867 (x' ⊓ y') (f a ⊓ f b)]
end Extend
end AuxStruct315

end aux_sym_4249
