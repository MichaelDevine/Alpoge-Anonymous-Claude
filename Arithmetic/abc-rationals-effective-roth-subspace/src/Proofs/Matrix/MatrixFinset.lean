module

public import Proofs.Finset.FinsetOption

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.aux_sym_9906
variable {B V : Type} {D : AuxNs6751 B}

def aux_decl_1016 (D : AuxNs6751 B) : Q D → AuxNs119 := Sum.elim D.pos (Sum.elim (fun j => D.pos (D.aux_sym_4640 j)) D.aux_sym_6377)

open Classical in
def finsetDef_348 (V : Type) [Fintype V] (r : Q D → Prop) : Finset (V ⊕ Q D) := {p | ∃ q, p = .inr q ∧ r q}

variable [Fintype V] {r r' : Q D → Prop}

@[simp] theorem aux_lem_25692 (v : V) : (Sum.inl v : V ⊕ Q D) ∉ finsetDef_348 V r := by simp [finsetDef_348]
@[simp] theorem aux_iff_lem_160 {q : Q D} : (Sum.inr q : V ⊕ Q D) ∈ finsetDef_348 V r ↔ r q := by simp [finsetDef_348]

theorem aux_subset_lem_137 (h : ∀ q, r q → r' q) : finsetDef_348 V r ⊆ finsetDef_348 V r' := by
  rintro (v | q) hp
  · exact absurd hp (aux_lem_25692 v)
  · exact aux_iff_lem_160.2 (h q (aux_iff_lem_160.1 hp))

theorem finset_eq_lem_145 (y : V → AuxNs119) : D.auxDef_5393 y '' (finsetDef_348 V r : Finset _) = aux_decl_1016 D '' {q | r q} := by
  ext x
  constructor
  · rintro ⟨v | q, hp, rfl⟩
    · exact absurd hp (aux_lem_25692 v)
    · exact ⟨q, aux_iff_lem_160.1 hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨.inr q, aux_iff_lem_160.2 hq, rfl⟩

theorem aux_lem_19146 (r : Q D → Prop) : Bornology.IsBounded (aux_decl_1016 D '' {q | r q}) := (Set.toFinite _).isBounded

theorem aux_lem_24153 (b : B) : Bornology.IsBounded (D.aux_sym_31 b) :=
  (Set.toFinite (D.pos '' {a | D.node a = b})).isBounded

theorem aux_eq_lem_323 (b : B) : aux_decl_1016 D '' {q | q.isLeft ∧ aux_sym_115 D q = b} = D.aux_sym_31 b := by
  ext x
  constructor
  · rintro ⟨a | j, hq, rfl⟩
    · exact ⟨a, hq.2, rfl⟩
    · simp at hq
  · rintro ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨rfl, ha⟩, rfl⟩

theorem aux_eq_lem_8496 (j : D.J) : aux_sym_8658 (aux_decl_1016 D '' {q | q = .inr (.inl j) ∨ q = .inr (.inr j)}) = D.aux_sym_272 j := by
  rw [AuxNs6751.aux_sym_272, ← dist_eq_lem_102, aux_eq_lem_11216]
  congr 1
  rw [show {q : Q D | q = .inr (.inl j) ∨ q = .inr (.inr j)} = {.inr (.inl j), .inr (.inr j)} from rfl,
    Set.image_pair, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
  rfl

theorem aux_eq_zero_lem_2116 (q₀ : Q D) : aux_sym_8658 (aux_decl_1016 D '' {q | q = q₀}) = 0 := by
  rw [show {q : Q D | q = q₀} = {q₀} from rfl, Set.image_singleton, aux_eq_zero_lem_1794]

theorem aux_le_lem_7929 [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.aux_sym_8606 ε γ₀) (i : D.C) :
    aux_sym_8658 (aux_decl_1016 D '' {q | optionDef_62 D q = some i}) ≤ aux_sym_8658 (D.pos '' {a | D.aux_sym_3239 a = some i}) := by
  refine aux_le_lem_2406 ?_ (Set.toFinite _).isBounded
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact ⟨a, hq, rfl⟩
  · exact ⟨D.aux_sym_4640 j, (hD.fld_1352 j).trans hq, rfl⟩
  · exact nomatch hq

theorem aux_le_lem_4098 [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.aux_sym_8606 ε γ₀) {b : B} (h : ∀ q, r q → aux_sym_115 D q = b) :
    aux_sym_8658 (aux_decl_1016 D '' {q | r q}) ≤ aux_sym_8658 (D.aux_sym_31 b) := by
  rw [← convex_eq_lem_2 (aux_lem_24153 b)]
  refine aux_le_lem_2406 ?_ (isBounded_convexHull.2 (aux_lem_24153 b))
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact subset_convexHull ℝ _ ⟨a, h _ hq, rfl⟩
  · exact subset_convexHull ℝ _ ⟨D.aux_sym_4640 j, h _ hq, rfl⟩
  · exact h _ hq ▸ hD.aux_sym_9379 j

end aux_sym_4249.AuxNs65.aux_sym_9906
