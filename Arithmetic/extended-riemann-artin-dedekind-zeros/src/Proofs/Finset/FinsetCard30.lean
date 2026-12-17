module

public import Proofs.Finset.FinsetCardSum83
public import Proofs.Finset.FinsetCardSum78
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

def aux_sym_287 (e : J → J') (f : h_step_41137 → Kv) (y : J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F)
    (p : J' × ((Bool ⊕ AuxStruct224) ⊕ h_step_41137)) : F :=
  if o : ∃ j, e j = p.1 then y (o.choose, p.2.map id f) else 0

lemma aux_eq_lem_2749 {e : J → J'} (he : e.Injective) (f : h_step_41137 → Kv) (y : J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F)
    (j k) :
    aux_sym_287 e f y (e j, k) = y (j, k.map id f) := by
  have o : ∃ j', e j' = e j := ⟨j, rfl⟩
  simp only [aux_sym_287, o, dite_true, he o.choose_spec]

lemma aux_eq_lem_4264 {e : J → J'} (he : e.Injective) {f : h_step_41137 → Kv} (hf : f.Surjective)
    (y : J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F) :
    aux_sym_7730 y = aux_sym_7730 (aux_sym_287 e f y) := by
  rw [prod_eq_lem_110 (K := Unit) (fun _ p => y (p.1, p.2.map id f)) (aux_sym_287 e f y) (fun _ => e) ?_ ?_,
    Fintype.prod_unique]
  · simp only [aux_sym_7730, Sum.map_inl, Sum.map_inr, id_eq, hf.forall]
  · intro j h
    by_cases o : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := o
      exact ⟨(), i, by simpa [aux_eq_lem_2749 he] using h, rfl⟩
    · simp [aux_sym_287, o] at h
  · intro _ i _
    refine ⟨fun b => aux_eq_lem_2749 he f y i _, fun k => aux_eq_lem_2749 he f y i _, fun _ _ _ => rfl,
      fun j _ => ⟨fun h => he h, by simp only [aux_eq_lem_2749 he, Sum.map_inl, id_eq]⟩⟩

variable [Fintype I] [LinearOrder I] [Fintype Kv] {h n N τ v : ℕ}

lemma of_card_lem_6 [Nonempty Kv] (aux_sym_10871 : Fin h → Kv) (hn : n + 1 ≤ N) (hN : N ≤ 2 ^ τ)
    (aux_sym_6589 : card Kv ≤ v) :
    AuxNs2685 (N * (5 * (h + τ) + 3)) (N * τ) (AuxNs1204 (n := n + 1) aux_sym_10871)
      (aux_sym_7730 (J := Fin (2 * N)) (AuxStruct224 := Fin τ) (Kv := Fin v)) := by
  obtain ⟨L, r, hr, hL, sg, e⟩ := sum_eq_lem_336 (τ := τ) aux_sym_10871 (hn.trans hN)
  obtain ⟨e1⟩ :=
    Function.Embedding.nonempty_of_card_le (α := Bool × Fin (n + 1)) (β := Fin (2 * N))
      (by simp; omega)
  obtain ⟨e2⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin v) (by simpa using aux_sym_6589)
  refine AuxNs2685.target (AuxNs2685.mono ⟨_, inferInstance, L, r, by simp, hL, sg, hr, e⟩
    (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ hn)) (aux_sym_287 e1 (Function.invFun e2))
    (fun _ => aux_sym_9419.aux_lem_459 (fun _ => .aux_sym_353 _) fun _ => .const 0)
    (aux_eq_lem_4264 e1.injective (Function.invFun_surjective e2.injective))

lemma exists_of_card_lem [Nonempty I] [Nonempty Kv] (aux_sym_10871 : Fin h → Kv) (hI : card I ≤ N) (hN : N ≤ 2 ^ τ)
    (aux_sym_6589 : card Kv ≤ v) :
    ∃ σ : (I × Kv → F) → Equiv.Perm I, (∀ x, AuxStruct23 (fun p => aux_sym_8261 fun b => x (p, aux_sym_10871 b)) (σ x)) ∧
      AuxNs5900 (N * (5 * (h + τ) + 3)) (N * τ) (aux_decl_290 σ)
        (aux_sym_7730 (J := Fin (2 * N)) (AuxStruct224 := Fin τ) (Kv := Fin v)) := by
  obtain ⟨n, hn⟩ : ∃ n, card I = n + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  let o := monoEquivOfFin I hn
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort fun q => aux_sym_8261 fun b => x (o q, aux_sym_10871 b)),
    fun x p q hpq => ?_, ?_⟩
  · obtain ⟨m, st⟩ :=
      Tuple.eq_sort_iff.mp (rfl : Tuple.sort (fun q => aux_sym_8261 fun b => x (o q, aux_sym_10871 b)) = _)
    have hab : o.symm p < o.symm q := o.symm.lt_iff_lt.mpr hpq
    simp only [Equiv.permCongr_apply]
    rcases (m hab.le).lt_or_eq with h | h
    · exact .inl h
    · exact .inr ⟨h, o.lt_iff_lt.mpr (st _ _ hab h)⟩
  · unfold AuxNs5900
    refine ((of_card_lem_6 (n := n) aux_sym_10871 (by omega) hN aux_sym_6589).comp
      (fun x (z : Bool × Fin (n + 1) × Kv) =>
        x (cond z.1 (.inr (o z.2.1, z.2.2)) (.inl (o z.2.1, z.2.2))))
      fun _ => .aux_sym_353 _).congr fun x => aux_eq_lem_4920 ?_
    simp [funext_iff, aux_decl_290, o.surjective.forall]

end
end aux_sym_4249.AuxNs385.AuxNs3241
