module

public import Proofs.Topology.SubringFilterLog

@[expose] public section

open Finset

namespace aux_sym_4249.AuxStruct13

variable {V V' : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

def aux_sym_62 (V : Type) : (V → Unit) → ℚ := fun _ => 1

omit [Fintype V] [DecidableEq V] in
theorem one_ne_zero' : aux_sym_62 V ≠ 0 :=
  fun h => by simpa [aux_sym_62] using congrFun h fun _ => ()

theorem finset_of_sum_prod_lem [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    {S : (∀ v, X v) → ℚ}
    (α : A → ∀ v, X v → ℚ) (h : ∀ z, S z = ∑ a, ∏ v, α a v (z v)) :
    AuxNs451 S (finset_aux (A := A) (univ : Finset V)) := by
  rw [show S = ∑ a, fun x => ∏ v, α a v (x v) from
    funext fun z => by simp [h, Finset.sum_apply]]
  exact (AuxNs451.aux_sym_39 (T := aux_sym_62 V) fun a => AuxNs451.aux_lem_228 (α a) one_ne_zero').trans
    (AuxNs451.sub' (fun _ x => x.1) fun z => by simp [aux_sym_6806, aux_sym_62])

theorem finset_lem_17 [Nonempty V] [Fintype V'] [DecidableEq V'] (h : V → V') :
    AuxNs451 (push h (finset_aux (A := Bool) (univ : Finset V)))
      (finset_aux (A := Bool) (univ : Finset V')) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  haveI : Nonempty V' := ⟨h v₀⟩
  refine finset_of_sum_prod_lem (fun b v' x => if ∀ v, h v = v' → x v = b then 1 else 0) fun z => ?_
  have key : ∀ b, (∀ v' v, h v = v' → z v' v = b) ↔ ∀ v, z (h v) v = b :=
    fun b => ⟨fun H v => H _ v rfl, fun H v' v aux_sym_6589 => aux_sym_6589 ▸ H v⟩
  simp only [push, finset_aux, Fintype.prod_boole, key, mem_univ, true_implies]
  rw [sum_eq_single (z (h v₀) v₀) (fun b _ hb => if_neg fun H => hb (H v₀).symm) (by simp)]
  exact if_congr ⟨fun H v => H v v₀, fun H u v => (H u).trans (H v).symm⟩ rfl rfl

theorem prod_mem_of_finset_card_lem (S T : (∀ v, X v) → ℚ) {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) :
    AuxNs451 (fun z : ∀ v, Fin n → X v =>
            (∏ i ∈ s, S fun v => z v i) * ∏ i ∈ sᶜ, T fun v => z v i)
      (aux_sym_6806 (aux_sym_9569 k S) (aux_sym_9569 (n - k) T)) := by
  let aux_sym_4847 := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)).symm
  let aux_sym_4538 := (Fintype.equivFinOfCardEq ((Fintype.card_coe sᶜ).trans
    (by rw [card_compl, Fintype.card_fin, hs]))).symm
  refine AuxNs451.sub' (fun v x => (fun j => x (aux_sym_4847 j), fun j => x (aux_sym_4538 j))) fun z => ?_
  simp only [aux_sym_6806, aux_sym_9569]
  rw [← prod_coe_sort s, ← prod_coe_sort sᶜ]
  congr 1 <;> exact (Equiv.prod_comp _ _).symm

theorem finset_sum_eq_lem_138 [Nonempty V] (S T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∃ W : ℕ → (∀ v, Fin n → X v) → ℚ, aux_sym_9569 n (S + T) = ∑ k ∈ range (n + 1), W k ∧ ∀ k,
      AuxNs451 (W k) (aux_sym_6806 (finset_aux (A := powersetCard k (univ : Finset (Fin n))) univ)
        (aux_sym_6806 (aux_sym_9569 k S) (aux_sym_9569 (n - k) T))) := by
  refine ⟨fun k => ∑ t : powersetCard k (univ : Finset (Fin n)), fun z =>
    (∏ i ∈ t.1, S fun v => z v i) * ∏ i ∈ t.1ᶜ, T fun v => z v i, ?_, fun k =>
    AuxNs451.aux_sym_39 fun t => prod_mem_of_finset_card_lem S T t.1 (mem_powersetCard.1 t.2).2⟩
  funext z
  simp only [aux_sym_9569, Pi.add_apply, Finset.sum_apply, prod_add, sum_powerset, card_univ,
    Fintype.card_fin, compl_eq_univ_sdiff]
  exact sum_congr rfl fun k _ => (sum_coe_sort _ _).symm

omit [Fintype V] in
theorem aux_eq_lem_8035 {A : Type} [DecidableEq A] (u v : V) (z : V → A) :
    finset_aux {u, v} z = if z u = z v then 1 else 0 := by
  by_cases h : z u = z v
  · simp [finset_aux, h]
  · simp [finset_aux, h, Ne.symm h]

omit [Fintype V] in
theorem aux_lem_14907 {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] :
    aux_decl_662 en A =
      aux_decl_529 (X := fun e _ => A e) fun e => finset_aux (A := A e) {en e false, en e true} := by
  funext z; simp only [aux_decl_662, aux_decl_529, aux_eq_lem_8035, Fintype.prod_boole]

theorem aux_le_lem_9687 {a c : ℝ} (h : ∀ n : ℕ, n * a ≤ c) : a ≤ 0 := by
  by_contra ha
  obtain ⟨n, hn⟩ := exists_nat_gt (c / a)
  exact (h n).not_gt ((div_lt_iff₀ (not_le.1 ha)).1 hn)

end aux_sym_4249.AuxStruct13
