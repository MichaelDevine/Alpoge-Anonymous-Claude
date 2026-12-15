module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleTensorLiouvilleLe

@[expose] public section

open Finset

namespace PlacedTensorLiouville.CoreArithmeticNs62

variable {V V' : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

def mvpoly_poly_eq_lem (V : Type) : (V → Unit) → ℚ := fun _ => 1

omit [Fintype V] [DecidableEq V] in
theorem one_ne_zero' : mvpoly_poly_eq_lem V ≠ 0 :=
  fun h => by simpa [mvpoly_poly_eq_lem] using congrFun h fun _ => ()

theorem core_arithmetic_prop_of_sum_prod_lem_10 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    {S : (∀ v, X v) → ℚ}
    (α : A → ∀ v, X v → ℚ) (h : ∀ z, S z = ∑ a, ∏ v, α a v (z v)) :
    TensorRestricts S (core_arithmetic_prop_lem_1934 (A := A) (univ : Finset V)) := by
  rw [show S = ∑ a, fun x => ∏ v, α a v (x v) from
    funext fun z => by simp [h, Finset.sum_apply]]
  exact (TensorRestricts.core_arithmetic_prop_lem_8 (T := mvpoly_poly_eq_lem V) fun a => TensorRestricts.prod_eq_lem (α a) one_ne_zero').trans
    (TensorRestricts.sub' (fun _ x => x.1) fun z => by simp [tensorKronecker, mvpoly_poly_eq_lem])

theorem core_arithmetic_prop_lem_660 [Nonempty V] [Fintype V'] [DecidableEq V'] (h : V → V') :
    TensorRestricts (push h (core_arithmetic_prop_lem_1934 (A := Bool) (univ : Finset V)))
      (core_arithmetic_prop_lem_1934 (A := Bool) (univ : Finset V')) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  haveI : Nonempty V' := ⟨h v₀⟩
  refine core_arithmetic_prop_of_sum_prod_lem_10 (fun b v' x => if ∀ v, h v = v' → x v = b then 1 else 0) fun z => ?_
  have key : ∀ b, (∀ v' v, h v = v' → z v' v = b) ↔ ∀ v, z (h v) v = b :=
    fun b => ⟨fun H v => H _ v rfl, fun H v' v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176 ▸ H v⟩
  simp only [push, core_arithmetic_prop_lem_1934, Fintype.prod_boole, key, mem_univ, true_implies]
  rw [sum_eq_single (z (h v₀) v₀) (fun b _ hb => if_neg fun H => hb (H v₀).symm) (by simp)]
  exact if_congr ⟨fun H v => H v v₀, fun H u v => (H u).trans (H v).symm⟩ rfl rfl

theorem prod_mem_of_card_lem (S T : (∀ v, X v) → ℚ) {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) :
    TensorRestricts (fun z : ∀ v, Fin n → X v =>
            (∏ i ∈ s, S fun v => z v i) * ∏ i ∈ sᶜ, T fun v => z v i)
      (tensorKronecker (tensorPower k S) (tensorPower (n - k) T)) := by
  let sum_eq_lem_1098 := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)).symm
  let mvpoly_poly_eq_lem_1066 := (Fintype.equivFinOfCardEq ((Fintype.card_coe sᶜ).trans
    (by rw [card_compl, Fintype.card_fin, hs]))).symm
  refine TensorRestricts.sub' (fun v x => (fun j => x (sum_eq_lem_1098 j), fun j => x (mvpoly_poly_eq_lem_1066 j))) fun z => ?_
  simp only [tensorKronecker, tensorPower]
  rw [← prod_coe_sort s, ← prod_coe_sort sᶜ]
  congr 1 <;> exact (Equiv.prod_comp _ _).symm

theorem sum_mem_lem_1736 [Nonempty V] (S T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∃ W : ℕ → (∀ v, Fin n → X v) → ℚ, tensorPower n (S + T) = ∑ k ∈ range (n + 1), W k ∧ ∀ k,
      TensorRestricts (W k) (tensorKronecker (core_arithmetic_prop_lem_1934 (A := powersetCard k (univ : Finset (Fin n))) univ)
        (tensorKronecker (tensorPower k S) (tensorPower (n - k) T))) := by
  refine ⟨fun k => ∑ t : powersetCard k (univ : Finset (Fin n)), fun z =>
    (∏ i ∈ t.1, S fun v => z v i) * ∏ i ∈ t.1ᶜ, T fun v => z v i, ?_, fun k =>
    TensorRestricts.core_arithmetic_prop_lem_8 fun t => prod_mem_of_card_lem S T t.1 (mem_powersetCard.1 t.2).2⟩
  funext z
  simp only [tensorPower, Pi.add_apply, Finset.sum_apply, prod_add, sum_powerset, card_univ,
    Fintype.card_fin, compl_eq_univ_sdiff]
  exact sum_congr rfl fun k _ => (sum_coe_sort _ _).symm

omit [Fintype V] in
theorem core_arithmetic_eq_lem_12438 {A : Type} [DecidableEq A] (u v : V) (z : V → A) :
    core_arithmetic_prop_lem_1934 {u, v} z = if z u = z v then 1 else 0 := by
  by_cases h : z u = z v
  · simp [core_arithmetic_prop_lem_1934, h]
  · simp [core_arithmetic_prop_lem_1934, h, Ne.symm h]

omit [Fintype V] in
theorem core_arithmetic_eq_lem_11530 {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] :
    log_card_sum_eq_lem_8 en A =
      sum_eq_lem_390 (X := fun e _ => A e) fun e => core_arithmetic_prop_lem_1934 (A := A e) {en e false, en e true} := by
  funext z; simp only [log_card_sum_eq_lem_8, sum_eq_lem_390, core_arithmetic_eq_lem_12438, Fintype.prod_boole]

theorem core_arithmetic_le_lem_6144 {a c : ℝ} (h : ∀ n : ℕ, n * a ≤ c) : a ≤ 0 := by
  by_contra ha
  obtain ⟨n, hn⟩ := exists_nat_gt (c / a)
  exact (h n).not_gt ((div_lt_iff₀ (not_le.1 ha)).1 hn)

end PlacedTensorLiouville.CoreArithmeticNs62
