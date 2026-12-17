module
public import Foundations.Finset.FinsetEqZero
public import Foundations.ZMod.ZmodFinsetSum
public import Foundations.Finset.FinsetList

@[expose] public section

namespace aux_sym_6343
open Finset

variable {k : ℕ}
lemma aux_sym_8686 (x y : zmodDef k) : ∑ t, auxDef_998 ℝ k x t * auxDef_998 ℝ k y t = aux_sym_294 (x = y) * 2 ^ k := by
  rw [← sum_eq_lem_814 two_ne_zero, sum_mul]
  exact sum_congr rfl fun t _ => by rw [aux_eq_lem_12954 t]; field_simp
lemma aux_eq_lem_14217 (x : zmodDef k) : auxDef_998 ℝ k 0 x = 1 := by simp [auxDef_998]
lemma aux_decl_324 (f : zmodDef k → ℝ) : ∃ c : zmodDef k → ℝ, c 0 * 2 ^ k = ∑ u, f u ∧
    ∀ u, f u = ∑ ξ, c ξ * auxDef_998 ℝ k ξ u := by
  refine ⟨fun ξ => ∑ v, f v / 2 ^ k * auxDef_998 ℝ k ξ v, by simp [aux_eq_lem_14217, sum_mul], fun u => ?_⟩
  simp only [sum_mul]; rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, aux_eq_lem_12954 _ u]
  rw [← sum_eq_lem_921 u f]
  refine sum_congr rfl fun v _ => ?_
  simp only [aux_eq_lem_12954 _ v, aux_sym_8686]; field_simp
lemma conv (c : zmodDef k → ℝ) (g : zmodDef k) :
    ∑ u, (∑ ξ, c ξ * auxDef_998 ℝ k ξ u) * (∑ ξ, c ξ * auxDef_998 ℝ k ξ (u + g)) =
      2 ^ k * ∑ ξ, c ξ ^ 2 * auxDef_998 ℝ k ξ g := by
  simp only [sum_mul_sum, aux_eq_lem_8736]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [sum_comm, sum_congr rfl (g := fun η => aux_sym_294 (ξ = η) * (2 ^ k * (c ξ * c η * auxDef_998 ℝ k η g)))
    fun η _ => by rw [← mul_assoc, ← aux_sym_8686, sum_mul]; exact sum_congr rfl fun _ _ => by ring,
    sum_eq_lem_914, sq]

lemma aux_sym_1281 (a : ℕ) (h : k ≤ a * a) : ∃ g : Fin (4 ^ a) → zmodDef k, ∀ ξ ≠ 0,
    2 * ∑ p, auxDef_998 ℝ k ξ (g p) ≤ 4 ^ a := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := Fin a × Fin a) (by simpa)
  let q : Fin (4 ^ a) ≃ zmodDef a × zmodDef a := (Fintype.equivFinOfCardEq (by simp [← mul_pow])).symm
  refine ⟨fun p s => (q p).1 (e s).1 * (q p).2 (e s).2, fun ξ hξ => ?_⟩
  let w : zmodDef a → zmodDef a := fun u j => ∑ s, if (e s).2 = j then ξ s * u (e s).1 else 0
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hξ
  rw [q.sum_comp fun p => auxDef_998 ℝ k ξ fun s => p.1 (e s).1 * p.2 (e s).2, Fintype.sum_prod_type,
    sum_congr rfl (g := fun u => aux_sym_294 (w u = 0) * 2 ^ a) fun u _ => by
      rw [← aux_sym_8686]
      refine sum_congr rfl fun v _ => ?_
      simp only [aux_eq_lem_14217, mul_one]
      simp only [auxDef_998, w, sum_mul]; rw [sum_comm]; simp [mul_assoc], ← sum_mul, ← mul_assoc,
    show (4:ℝ) = 2 * 2 by norm_num, mul_pow, two_mul]
  gcongr
  nth_rewrite 2 [← Equiv.sum_comp (Equiv.addRight (Pi.single (e s).1 1))]
  rw [← sum_add_distrib]
  refine (sum_le_card_nsmul _ _ 1 fun u _ => ?_).trans (by simp)
  by_cases h0 : w u = 0
  · rw [aux_sym_7818 (p := w (Equiv.addRight _ u) = 0) fun h1 => hs ?_]; · simp [h0]
    have : w (u + Pi.single (e s).1 1) (e s).2 = w u (e s).2 + ξ s := by
      rw [← sum_ite_eq_of_mem' univ s ξ (mem_univ s), ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      have := e.injective.eq_iff (a := t) (b := s)
      simp only [Pi.add_apply, Pi.single_apply, Prod.ext_iff] at this ⊢
      grind
    rw [show w (u + Pi.single (e s).1 1) = 0 from h1] at this
    simpa [h0] using this.symm
  · rw [aux_sym_7818 h0, aux_sym_1225]; split_ifs <;> simp

end aux_sym_6343
