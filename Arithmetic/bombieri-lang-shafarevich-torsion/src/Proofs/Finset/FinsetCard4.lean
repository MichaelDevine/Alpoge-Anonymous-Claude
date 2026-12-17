module

public import Proofs.Finset.FinsetCardSum44
public import Proofs.Finset.FinsetCardSum37
public import Mathlib.Data.Fintype.Sort

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs3241
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {I J J' AuxStruct224 Kv h_step_41137 : Type}

def AuxStruct23 [LinearOrder I] (f : I → ℕ) (σ : I → I) : Prop :=
  ∀ p q, p < q → f (σ p) < f (σ q) ∨ f (σ p) = f (σ q) ∧ σ p < σ q

def aux_decl_290 (σ : (I × Kv → F) → Equiv.Perm I) (x : I × Kv → F) (p : I × Kv) : F := x (σ x p.1, p.2)

def aux_sym_287 (e : J → J') (f : h_step_41137 → Kv) (y : J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F) (p : J' × ((Bool ⊕ AuxStruct224) ⊕ h_step_41137)) : F :=
  if o : ∃ j, e j = p.1 then y (o.choose, p.2.map id f) else 0

lemma aux_lem_28912 [Nonempty J] (e : J → J') (f : h_step_41137 → Kv) (p : J' × ((Bool ⊕ AuxStruct224) ⊕ h_step_41137)) : aux_sym_9419 (aux_sym_287 e f · p) :=
  aux_sym_9419.aux_lem_459 (fun _ => .aux_sym_353 _) fun _ => .const _

lemma aux_eq_lem_2749 {e : J → J'} (he : e.Injective) (f : h_step_41137 → Kv) (y : J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F) (j k) :
    aux_sym_287 e f y (e j, k) = y (j, k.map id f) := by
  have o : ∃ i, e i = e j := ⟨j, rfl⟩
  rw [aux_sym_287, dite_eq_left o, he o.choose_spec]

lemma aux_eq_lem_4264 {e : J → J'} (he : e.Injective) {f : h_step_41137 → Kv} (hf : f.Surjective) (y : J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F) :
    aux_sym_7730 y = aux_sym_7730 (aux_sym_287 e f y) := by
  have h1 : aux_sym_7730 y = aux_sym_7730 fun p : J × ((Bool ⊕ AuxStruct224) ⊕ h_step_41137) => y (p.1, p.2.map id f) := by
    simp only [aux_sym_7730, hf.forall, Sum.map_inl, Sum.map_inr, id]
  rw [h1, prod_eq_lem_110 (K := Unit) (fun _ (p : J × ((Bool ⊕ AuxStruct224) ⊕ h_step_41137)) => y (p.1, p.2.map id f)) (aux_sym_287 e f y) fun _ => e]
  · simp
  · intro j hj
    by_cases o : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := o
      exact ⟨(), i, (aux_eq_lem_2749 he ..).symm.trans hj, rfl⟩
    · simp [aux_sym_287, o] at hj
  · intro _ i _
    simp only [aux_eq_lem_2749 he]
    exact ⟨fun _ => trivial, fun _ => trivial, fun _ _ _ => trivial, fun j _ => ⟨fun o => he o, trivial⟩⟩

variable [Fintype I] [LinearOrder I] [Fintype Kv] {h n N τ v : ℕ}

lemma of_card_lem_6 [Nonempty Kv] (aux_sym_10871 : Fin h → Kv) (hn : n + 1 ≤ N) (hN : N ≤ 2 ^ τ) (aux_sym_6589 : card Kv ≤ v) :
    AuxNs2685 (N * (5 * (h + τ) + 3)) (N * τ) (AuxNs1204 (n := n + 1) aux_sym_10871) (aux_sym_7730 (J := Fin (2 * N)) (AuxStruct224 := Fin τ) (Kv := Fin v)) := by
  obtain ⟨L, r, h1, h2, h3, h4⟩ := sum_eq_lem_336 aux_sym_10871 (hn.trans hN)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin (n + 1)) (β := Fin (2 * N))
    (by simp; omega)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin v) (by simpa using aux_sym_6589)
  refine AuxNs2685.target ⟨_, inferInstance, L, r, ?_, aux_lem_18852 h2 ?_, h3, h1, h4⟩ _ (aux_lem_28912 e _)
    (aux_eq_lem_4264 e.injective (Function.invFun_surjective e'.injective))
  · simpa using Nat.mul_le_mul_right τ hn
  · exact Nat.mul_le_mul_right _ (by omega)

lemma exists_of_card_lem [Nonempty I] [Nonempty Kv] (aux_sym_10871 : Fin h → Kv) (hI : card I ≤ N) (hN : N ≤ 2 ^ τ) (aux_sym_6589 : card Kv ≤ v) :
    ∃ σ : (I × Kv → F) → Equiv.Perm I, (∀ x, AuxStruct23 (fun p => aux_sym_8261 fun b => x (p, aux_sym_10871 b)) (σ x)) ∧
      AuxNs5900 (N * (5 * (h + τ) + 3)) (N * τ) (aux_decl_290 σ) (aux_sym_7730 (J := Fin (2 * N)) (AuxStruct224 := Fin τ) (Kv := Fin v)) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort fun q => aux_sym_8261 fun b => x (o q, aux_sym_10871 b)), fun x p q l => ?_, ?_⟩
  · obtain ⟨a, b⟩ := Tuple.eq_sort_iff.1 (rfl : Tuple.sort (fun q => aux_sym_8261 fun b => x (o q, aux_sym_10871 b)) = _)
    have l := o.symm.strictMono l
    exact (a l.le).lt_or_eq.imp id fun c => ⟨c, o.strictMono (b _ _ l c)⟩
  · refine ((of_card_lem_6 aux_sym_10871 (e.symm.trans_le hI) hN aux_sym_6589).comp (fun (x : I × Kv ⊕ I × Kv → F) y =>
      x (cond y.1 Sum.inr Sum.inl (o y.2.1, y.2.2))) fun _ => .aux_sym_353 _).congr fun x => aux_eq_lem_4920 ?_
    rw [funext_iff, Prod.forall, o.surjective.forall]
    simp [aux_decl_290]

end
end aux_sym_4249.AuxNs385.AuxNs3241
