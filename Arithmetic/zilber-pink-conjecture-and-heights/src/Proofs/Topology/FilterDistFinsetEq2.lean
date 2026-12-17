module

public import Proofs.Topology.TendstoNhdsFilterEqZero2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1410
variable {B A A' : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype A']
  [DecidableEq A'] {R : Set AuxNs119} {G : ℝ} {F : Flat} {ψ : AuxNs5882 R B G}

theorem aux_eq_lem_8783 (F : Flat) (y : A → AuxNs119) : F.g y = aux_sym_8658 (Set.range y) := by
  cases isEmpty_or_nonempty A
  · rw [AuxStruct18.g, F.aux_sym_10984 _ y isEmptyElim, zero_div, ← aux_eq_lem_11216,
      Subsingleton.elim y fun _ => 0, aux_eq_zero_lem_1873]
  · rw [F.aux_eq_lem_6618, aux_eq_lem_11216]

theorem aux_le_lem_9219 (ψ : AuxNs5882 R B G) (b : B) {pos : A → R} {pos' : A' → R}
    (h : Set.range pos ⊆ Set.range pos') :
    ψ.I b pos ≤ ψ.I b pos' := by
  obtain ⟨f, rfl⟩ := Set.range_subset_range_iff_exists_comp.1 h
  exact ψ.aux_le_lem_9922 b pos' f

section
variable (hG : 0 < G) (h : ψ.AuxNs652 F.toAuxStruct18 Subtype.val id)
include hG h

private theorem aux_le_lem_7003 [Nonempty A] (b : B) (pos : A → R) (q : R) {pos' : A' → R}
    (hp : Set.range pos' ⊆ insert q (Set.range pos)) :
    ψ.I b pos' ≤ ψ.I b pos +
      (aux_sym_8658 (Subtype.val '' insert q (Set.range pos)) - aux_sym_8658 (Subtype.val '' Set.range pos)) := by
  have e : Set.range (fun o : Option A => o.elim q pos) = insert q (Set.range pos) :=
    Option.range_eq _
  have h1 := ψ.option_le_lem hG (F := F.toAuxStruct18.aux_sym_254 Subtype.val) (fun T y => h T y) b pos q
  simp only [AuxStruct18.aux_eq_lem_2955, aux_eq_lem_8783, Set.range_comp, e] at h1
  linarith [aux_le_lem_9219 ψ b (pos' := fun o : Option A => o.elim q pos) (e ▸ hp)]

private theorem le_of_finset_lem_134 [Nonempty A'] (b : B) (pos' : A' → R) (Z : Finset R) :
    ∀ (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), Set.range pos ⊆ Set.range pos' ∪ Z →
      ψ.I b pos ≤ ψ.I b pos' +
        (aux_sym_8658 (Subtype.val '' (Set.range pos' ∪ Z)) - aux_sym_8658 (Subtype.val '' Set.range pos')) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro A _ _ pos hp
    simpa using aux_le_lem_9219 ψ b (pos' := pos') (hp.trans (by simp))
  | insert q Z _ ih =>
    intro A _ _ pos hp
    rw [Finset.coe_insert, Set.union_insert] at hp ⊢
    have e0 : Set.range (Sum.elim pos' (Subtype.val : Z → R)) = Set.range pos' ∪ ↑Z := by
      simp [Set.Sum.elim_range]
    have h2 := aux_le_lem_7003 hG h b (Sum.elim pos' (Subtype.val : Z → R)) q (pos' := pos) (e0 ▸ hp)
    rw [e0] at h2
    linarith [ih _ _ e0.le]

theorem aux_le_lem_5783 [Nonempty A'] (b : B) {K : Set AuxNs119} (hK : Bornology.IsBounded K)
    (pos : A → R) (hp : ∀ a, (pos a : AuxNs119) ∈ K) (pos' : A' → R) (hp' : ∀ a, (pos' a : AuxNs119) ∈ K) :
    ψ.I b pos ≤ aux_sym_8658 K + (ψ.I b pos' - aux_sym_8658 (Set.range (Subtype.val ∘ pos'))) := by
  classical
  have h2 : aux_sym_8658 (Subtype.val '' (Set.range pos' ∪ ↑(univ.image pos))) ≤ aux_sym_8658 K :=
    aux_le_lem_2406 (Set.image_subset_iff.2 (Set.union_subset (Set.range_subset_iff.2 hp')
      fun x hx => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx; exact hp a)) hK
  rw [Set.range_comp]
  linarith [le_of_finset_lem_134 hG h b pos' (univ.image pos) A pos
    fun x hx => Or.inr (by simpa using hx)]

theorem card_le_of_dist_lem (b : B) (pos pos' : A → R) {δ : ℝ}
    (hd : ∀ a, dist (pos a : AuxNs119) (pos' a) ≤ δ) :
    ψ.I b pos ≤ ψ.I b pos' + Fintype.card A * δ := by
  have h1 := ψ.sum_le_lem_262 hG (F := F.toAuxStruct18.aux_sym_254 Subtype.val) (fun T y => h T y) b pos' pos
  simp [F.aux_sym_8423] at h1
  have h2 := Finset.sum_le_card_nsmul univ (fun a => dist (pos' a : AuxNs119) (pos a)) δ
    fun a _ => by rw [dist_comm]; exact hd a
  simp at h2
  linarith
end

end aux_sym_4249.AuxNs65.AuxNs1410
