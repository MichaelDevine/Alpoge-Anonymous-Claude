module

public import Proofs.Topology.SubringFilterLog

@[expose] public section

open Finset

namespace aux_sym_4249.AuxStruct13

variable {V V' : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def aux_sym_62 (V : Type) : (V → Unit) → ℚ := fun _ => 1

omit [Fintype V] [DecidableEq V] in
theorem one_ne_zero' : aux_sym_62 V ≠ 0 := fun h => by simpa [aux_sym_62] using congrFun h fun _ => ()

theorem finset_of_sum_prod_lem [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] {S : (∀ v, X v) → ℚ}
    (α : A → ∀ v, X v → ℚ) (h : ∀ z, S z = ∑ a, ∏ v, α a v (z v)) :
    AuxNs451 S (finset_aux (A := A) (univ : Finset V)) := by
  have hS : S = ∑ a, fun z : ∀ v, X v => ∏ v, α a v (z v) := funext fun z => by simp [h]
  rw [hS]
  refine (AuxNs451.aux_sym_39 fun a => AuxNs451.aux_lem_228 (α a) (one_ne_zero' (V := V))).trans ?_
  exact AuxNs451.sub' (fun _ x => x.1) fun x => by simp [aux_sym_6806, aux_sym_62]

theorem finset_lem_17 [Nonempty V] [Fintype V'] [DecidableEq V'] (h : V → V') :
    AuxNs451 (push h (finset_aux (A := Bool) (univ : Finset V))) (finset_aux (A := Bool) (univ : Finset V')) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have : Nonempty V' := ⟨h v₀⟩
  refine finset_of_sum_prod_lem (fun b v' x => if ∀ v, h v = v' → x v = b then 1 else 0) fun z => ?_
  have key : ∀ b : Bool, (∀ v' v, h v = v' → z v' v = b) ↔ ∀ v, z (h v) v = b :=
    fun b => ⟨fun H v => H _ v rfl, fun H v' v aux_sym_6589 => aux_sym_6589 ▸ H v⟩
  simp only [Fintype.prod_boole, key, push, finset_aux, mem_univ, forall_const]
  rw [Fintype.sum_eq_single (z (h v₀) v₀)]
  · exact if_congr ⟨fun H v => H v v₀, fun H u v => (H u).trans (H v).symm⟩ rfl rfl
  · exact fun b hb => ite_eq_right fun H => hb (H v₀).symm

theorem prod_mem_of_finset_card_lem (S T : (∀ v, X v) → ℚ) {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) :
    AuxNs451 (fun z : ∀ v, Fin n → X v => (∏ i ∈ s, S fun v => z v i) * ∏ i ∈ sᶜ, T fun v => z v i)
      (aux_sym_6806 (aux_sym_9569 k S) (aux_sym_9569 (n - k) T)) := by
  have hc : sᶜ.card = n - k := by rw [card_compl, Fintype.card_fin, hs]
  refine AuxNs451.sub' (fun _ x => (fun j => x ((s.equivFinOfCardEq hs).symm j),
    fun j => x ((sᶜ.equivFinOfCardEq hc).symm j))) fun z => ?_
  simp only [aux_sym_6806, aux_sym_9569]
  rw [← prod_coe_sort s, ← prod_coe_sort sᶜ, ← (s.equivFinOfCardEq hs).symm.prod_comp,
    ← (sᶜ.equivFinOfCardEq hc).symm.prod_comp]

theorem finset_sum_eq_lem_138 [Nonempty V] (S T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∃ W : ℕ → (∀ v, Fin n → X v) → ℚ, aux_sym_9569 n (S + T) = ∑ k ∈ range (n + 1), W k ∧ ∀ k,
      AuxNs451 (W k) (aux_sym_6806 (finset_aux (A := powersetCard k (univ : Finset (Fin n))) univ) (aux_sym_6806 (aux_sym_9569 k S) (aux_sym_9569 (n - k) T))) := by
  refine ⟨fun k => ∑ s : powersetCard k (univ : Finset (Fin n)),
    fun z => (∏ i ∈ s.1, S fun v => z v i) * ∏ i ∈ s.1ᶜ, T fun v => z v i, funext fun z => ?_,
    fun k => AuxNs451.aux_sym_39 fun s => prod_mem_of_finset_card_lem S T s.1 (mem_powersetCard.1 s.2).2⟩
  simp only [aux_sym_9569, Pi.add_apply, Finset.sum_apply]
  rw [prod_add, sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_coe_sort]
  simp only [compl_eq_univ_sdiff]

omit [Fintype V] in
theorem aux_eq_lem_8035 {A : Type} [DecidableEq A] (u v : V) (z : V → A) :
    finset_aux {u, v} z = if z u = z v then 1 else 0 := by
  refine if_congr ?_ rfl rfl
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, true_and, and_true]
  exact ⟨fun H => H.1, fun H => ⟨H, H.symm⟩⟩

omit [Fintype V] in
theorem aux_lem_14907 {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] :
    aux_decl_662 en A = aux_decl_529 (X := fun e _ => A e) fun e => finset_aux (A := A e) {en e false, en e true} := by
  funext z
  simp only [aux_decl_662, aux_decl_529, aux_eq_lem_8035, Fintype.prod_boole]

theorem aux_le_lem_9687 {a c : ℝ} (h : ∀ n : ℕ, n * a ≤ c) : a ≤ 0 := by
  by_contra ha
  obtain ⟨n, hn⟩ := exists_nat_gt (c / a)
  exact absurd (h n) (not_le.2 ((div_lt_iff₀ (not_le.1 ha)).1 hn))

end aux_sym_4249.AuxStruct13
