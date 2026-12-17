module

public import Proofs.Topology.TendstoNhdsFilterEqZero

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1410
variable {B A A' : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  {R : Set AuxNs119} {G : ℝ} {F : Flat} {ψ : AuxNs5882 R B G}

theorem aux_eq_lem_8783 (F : Flat) (y : A → AuxNs119) : F.g y = aux_sym_8658 (Set.range y) := by
  rw [← aux_eq_lem_11216]
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [AuxStruct18.g, F.aux_sym_10984 _ _ fun u => hA.elim u, zero_div, Subsingleton.elim y fun _ => 0, aux_eq_zero_lem_1873]
  · exact F.aux_eq_lem_6618 y

theorem aux_le_lem_9219 (ψ : AuxNs5882 R B G) (b : B) {pos : A → R} {pos' : A' → R} (h : Set.range pos ⊆ Set.range pos') :
    ψ.I b pos ≤ ψ.I b pos' := by
  choose f hf using fun a => h ⟨a, rfl⟩
  have := ψ.aux_le_lem_9922 b pos' f
  rwa [show pos' ∘ f = pos from funext hf] at this

section
variable (hG : 0 < G) (h : ψ.AuxNs652 F.toAuxStruct18 Subtype.val id)
include hG h

private theorem aux_le_lem_7003 [Nonempty A] (b : B) (pos : A → R) (q : R) {pos' : A' → R}
    (hp : Set.range pos' ⊆ insert q (Set.range pos)) :
    ψ.I b pos' ≤ ψ.I b pos +
      (aux_sym_8658 (Subtype.val '' insert q (Set.range pos)) - aux_sym_8658 (Subtype.val '' Set.range pos)) := by
  have ht := ψ.option_le_lem hG (F := F.toAuxStruct18.aux_sym_254 Subtype.val) (fun T y => h T y) b pos q
  have hr : Set.range (fun o : Option A => o.elim q pos) = insert q (Set.range pos) := by
    ext p
    simp [Option.exists, eq_comm]
  rw [AuxStruct18.aux_eq_lem_2955, AuxStruct18.aux_eq_lem_2955, aux_eq_lem_8783, aux_eq_lem_8783, Set.range_comp, Set.range_comp, hr] at ht
  exact (aux_le_lem_9219 ψ b (hp.trans hr.ge)).trans ht

private theorem le_of_finset_lem_134 [Nonempty A'] (b : B) (pos' : A' → R) (Z : Finset R) :
    ∀ (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), Set.range pos ⊆ Set.range pos' ∪ Z →
      ψ.I b pos ≤ ψ.I b pos' + (aux_sym_8658 (Subtype.val '' (Set.range pos' ∪ Z)) - aux_sym_8658 (Subtype.val '' Set.range pos')) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro A _ _ pos hp
    simpa using aux_le_lem_9219 ψ b (by simpa using hp)
  | insert q Z _ ih =>
    intro A _ _ pos hp
    let h_step_47278 : A' ⊕ Z → R := Sum.elim pos' Subtype.val
    have hr : Set.range h_step_47278 = Set.range pos' ∪ Z := by
      rw [Set.Sum.elim_range, Subtype.range_val]
    rw [coe_insert, Set.union_insert] at hp ⊢
    have h1 := aux_le_lem_7003 hG h b h_step_47278 q (hr ▸ hp)
    have h2 := ih _ h_step_47278 hr.le
    rw [hr] at h1
    linarith

theorem aux_le_lem_5783 [Nonempty A'] (b : B) {K : Set AuxNs119} (hK : Bornology.IsBounded K) (pos : A → R)
    (hp : ∀ a, (pos a : AuxNs119) ∈ K) (pos' : A' → R) (hp' : ∀ a, (pos' a : AuxNs119) ∈ K) :
    ψ.I b pos ≤ aux_sym_8658 K + (ψ.I b pos' - aux_sym_8658 (Set.range (Subtype.val ∘ pos'))) := by
  classical
  have h1 := le_of_finset_lem_134 hG h b pos' (univ.image pos) A pos (by simp)
  have h2 : aux_sym_8658 (Subtype.val '' (Set.range pos' ∪ (univ.image pos : Finset R))) ≤ aux_sym_8658 K := by
    refine aux_le_lem_2406 ?_ hK
    rintro _ ⟨p, ⟨a, rfl⟩ | hp₀, rfl⟩
    · exact hp' a
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hp₀
      exact hp a
  rw [Set.range_comp]
  linarith

theorem card_le_of_dist_lem (b : B) (pos pos' : A → R) {δ : ℝ} (hd : ∀ a, dist (pos a : AuxNs119) (pos' a) ≤ δ) :
    ψ.I b pos ≤ ψ.I b pos' + Fintype.card A * δ := by
  have hm := ψ.sum_le_lem_262 hG (F := F.toAuxStruct18.aux_sym_254 Subtype.val) (fun T y => h T y) b pos' pos
  refine hm.trans (add_le_add le_rfl ?_)
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun a _ => ?_
  rw [AuxStruct18.aux_eq_lem_2930, F.aux_sym_8423, dist_comm]
  exact hd a
end

end aux_sym_4249.AuxNs65.AuxNs1410
