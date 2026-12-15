module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleTensorLiouvilleLe

@[expose] public section

open Finset

namespace PlacedTensorLiouville.CoreArithmeticNs62

variable {V V' : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def mvpoly_poly_eq_lem (V : Type) : (V → Unit) → ℚ := fun _ => 1

omit [Fintype V] [DecidableEq V] in
theorem one_ne_zero' : mvpoly_poly_eq_lem V ≠ 0 := fun h => by simpa [mvpoly_poly_eq_lem] using congrFun h fun _ => ()

theorem core_arithmetic_prop_of_sum_prod_lem_10 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] {S : (∀ v, X v) → ℚ}
    (α : A → ∀ v, X v → ℚ) (h : ∀ z, S z = ∑ a, ∏ v, α a v (z v)) :
    TensorRestricts S (core_arithmetic_prop_lem_1934 (A := A) (univ : Finset V)) := by
  have hS : S = ∑ a, fun z : ∀ v, X v => ∏ v, α a v (z v) := funext fun z => by simp [h]
  rw [hS]
  refine (TensorRestricts.core_arithmetic_prop_lem_8 fun a => TensorRestricts.prod_eq_lem (α a) (one_ne_zero' (V := V))).trans ?_
  exact TensorRestricts.sub' (fun _ x => x.1) fun x => by simp [tensorKronecker, mvpoly_poly_eq_lem]

theorem core_arithmetic_prop_lem_660 [Nonempty V] [Fintype V'] [DecidableEq V'] (h : V → V') :
    TensorRestricts (push h (core_arithmetic_prop_lem_1934 (A := Bool) (univ : Finset V))) (core_arithmetic_prop_lem_1934 (A := Bool) (univ : Finset V')) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have : Nonempty V' := ⟨h v₀⟩
  refine core_arithmetic_prop_of_sum_prod_lem_10 (fun b v' x => if ∀ v, h v = v' → x v = b then 1 else 0) fun z => ?_
  have key : ∀ b : Bool, (∀ v' v, h v = v' → z v' v = b) ↔ ∀ v, z (h v) v = b :=
    fun b => ⟨fun H v => H _ v rfl, fun H v' v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176 ▸ H v⟩
  simp only [Fintype.prod_boole, key, push, core_arithmetic_prop_lem_1934, mem_univ, forall_const]
  rw [Fintype.sum_eq_single (z (h v₀) v₀)]
  · exact if_congr ⟨fun H v => H v v₀, fun H u v => (H u).trans (H v).symm⟩ rfl rfl
  · exact fun b hb => ite_eq_right fun H => hb (H v₀).symm

theorem prod_mem_of_card_lem (S T : (∀ v, X v) → ℚ) {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) :
    TensorRestricts (fun z : ∀ v, Fin n → X v => (∏ i ∈ s, S fun v => z v i) * ∏ i ∈ sᶜ, T fun v => z v i)
      (tensorKronecker (tensorPower k S) (tensorPower (n - k) T)) := by
  have hc : sᶜ.card = n - k := by rw [card_compl, Fintype.card_fin, hs]
  refine TensorRestricts.sub' (fun _ x => (fun j => x ((s.equivFinOfCardEq hs).symm j),
    fun j => x ((sᶜ.equivFinOfCardEq hc).symm j))) fun z => ?_
  simp only [tensorKronecker, tensorPower]
  rw [← prod_coe_sort s, ← prod_coe_sort sᶜ, ← (s.equivFinOfCardEq hs).symm.prod_comp,
    ← (sᶜ.equivFinOfCardEq hc).symm.prod_comp]

theorem sum_mem_lem_1736 [Nonempty V] (S T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∃ W : ℕ → (∀ v, Fin n → X v) → ℚ, tensorPower n (S + T) = ∑ k ∈ range (n + 1), W k ∧ ∀ k,
      TensorRestricts (W k) (tensorKronecker (core_arithmetic_prop_lem_1934 (A := powersetCard k (univ : Finset (Fin n))) univ) (tensorKronecker (tensorPower k S) (tensorPower (n - k) T))) := by
  refine ⟨fun k => ∑ s : powersetCard k (univ : Finset (Fin n)),
    fun z => (∏ i ∈ s.1, S fun v => z v i) * ∏ i ∈ s.1ᶜ, T fun v => z v i, funext fun z => ?_,
    fun k => TensorRestricts.core_arithmetic_prop_lem_8 fun s => prod_mem_of_card_lem S T s.1 (mem_powersetCard.1 s.2).2⟩
  simp only [tensorPower, Pi.add_apply, Finset.sum_apply]
  rw [prod_add, sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_coe_sort]
  simp only [compl_eq_univ_sdiff]

omit [Fintype V] in
theorem core_arithmetic_eq_lem_12438 {A : Type} [DecidableEq A] (u v : V) (z : V → A) :
    core_arithmetic_prop_lem_1934 {u, v} z = if z u = z v then 1 else 0 := by
  refine if_congr ?_ rfl rfl
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, true_and, and_true]
  exact ⟨fun H => H.1, fun H => ⟨H, H.symm⟩⟩

omit [Fintype V] in
theorem core_arithmetic_eq_lem_11530 {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] :
    log_card_sum_eq_lem_8 en A = sum_eq_lem_390 (X := fun e _ => A e) fun e => core_arithmetic_prop_lem_1934 (A := A e) {en e false, en e true} := by
  funext z
  simp only [log_card_sum_eq_lem_8, sum_eq_lem_390, core_arithmetic_eq_lem_12438, Fintype.prod_boole]

theorem core_arithmetic_le_lem_6144 {a c : ℝ} (h : ∀ n : ℕ, n * a ≤ c) : a ≤ 0 := by
  by_contra ha
  obtain ⟨n, hn⟩ := exists_nat_gt (c / a)
  exact absurd (h n) (not_le.2 ((div_lt_iff₀ (not_le.1 ha)).1 hn))

end PlacedTensorLiouville.CoreArithmeticNs62
