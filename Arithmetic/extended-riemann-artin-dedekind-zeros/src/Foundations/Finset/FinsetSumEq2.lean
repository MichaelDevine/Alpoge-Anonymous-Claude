module
public import Foundations.Finset.FinsetEqZero2
public import Foundations.ZMod.ZmodFinsetSum2
public import Foundations.Finset.FinsetList

@[expose] public section

namespace aux_sym_6343
open Finset

variable {k : ℕ}
lemma aux_sym_8686 (x y : zmodDef k) : ∑ t, auxDef_998 ℝ k x t * auxDef_998 ℝ k y t = aux_sym_294 (x = y) * 2 ^ k := by
  rw [← sum_eq_lem_814 two_ne_zero x y, sum_mul]
  exact sum_congr rfl fun t _ => by rw [aux_eq_lem_12954 t y]; field_simp
lemma aux_eq_lem_14217 (x : zmodDef k) : auxDef_998 ℝ k 0 x = 1 := by
  simp [auxDef_998]
lemma aux_decl_324 (f : zmodDef k → ℝ) : ∃ c : zmodDef k → ℝ, c 0 * 2 ^ k = ∑ u, f u ∧
    ∀ u, f u = ∑ ξ, c ξ * auxDef_998 ℝ k ξ u := by
  refine ⟨fun ξ => ∑ v, f v * ((2 ^ k)⁻¹ * auxDef_998 ℝ k v ξ), by
    rw [sum_mul]; simp [aux_eq_lem_12954 _ 0, aux_eq_lem_14217], fun u => ?_⟩
  rw [← sum_eq_lem_921 u f]
  simp only [← sum_eq_lem_814 (K := ℝ) two_ne_zero, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma conv (c : zmodDef k → ℝ) (g : zmodDef k) :
    ∑ u, (∑ ξ, c ξ * auxDef_998 ℝ k ξ u) * (∑ ξ, c ξ * auxDef_998 ℝ k ξ (u + g)) =
      2 ^ k * ∑ ξ, c ξ ^ 2 * auxDef_998 ℝ k ξ g := by
  have h ξ η : ∑ u, c ξ * auxDef_998 ℝ k ξ u * (c η * (auxDef_998 ℝ k η u * auxDef_998 ℝ k η g)) =
      aux_sym_294 (ξ = η) * (2 ^ k * (c ξ * c η * auxDef_998 ℝ k η g)) := by
    rw [← mul_assoc, ← aux_sym_8686, sum_mul]
    exact sum_congr rfl fun u _ => by ring
  simp only [sum_mul_sum, aux_eq_lem_8736]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun ξ _ => by rw [sum_comm]; simp only [h, sum_eq_lem_914]; ring

lemma aux_sym_1281 (a : ℕ) (h : k ≤ a * a) : ∃ g : Fin (4 ^ a) → zmodDef k, ∀ ξ ≠ 0,
    2 * ∑ p, auxDef_998 ℝ k ξ (g p) ≤ 4 ^ a := by
  have e : Fin k ↪ Fin a × Fin a := (Fin.castLEEmb h).trans finProdFinEquiv.symm.toEmbedding
  have E : Fin (4 ^ a) ≃ zmodDef a × zmodDef a := (Fintype.equivFinOfCardEq (by simp [← mul_pow])).symm
  refine ⟨fun p s => (E p).1 (e s).1 * (E p).2 (e s).2, fun ξ hξ => ?_⟩
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hξ
  let w : zmodDef a → zmodDef a := fun u j => ∑ i, u i * ∑ t, if e t = (i, j) then ξ t else 0
  let δ : zmodDef a := Pi.single (e s).1 1
  have hw u : w (u + δ) (e s).2 = w u (e s).2 + ξ s := by
    simp [w, δ, add_mul, sum_add_distrib, Pi.single_apply]
  have hg u v : auxDef_998 ℝ k ξ (fun t => u (e t).1 * v (e t).2) = auxDef_998 ℝ a (w u) v := by
    simp only [auxDef_998, w, mul_sum, sum_mul]
    rw [sum_comm, ← Fintype.sum_prod_type', sum_comm]
    simp [mul_ite, ite_mul, mul_comm, mul_left_comm]
  have hp u : aux_sym_294 (w u = 0) + aux_sym_294 (w (u + δ) = 0) ≤ (1 : ℝ) := by
    by_cases h0 : w u = 0 <;> by_cases h1 : w (u + δ) = 0 <;> simp [h0, h1]
    exact (hs (by simpa [h0, h1] using (hw u).symm)).elim
  have hS : 2 * ∑ u, (aux_sym_294 (w u = 0) : ℝ) ≤ 2 ^ a := by
    have := Fintype.sum_equiv (Equiv.addRight δ) (fun u => (aux_sym_294 (w (u + δ) = 0) : ℝ))
      (fun u => aux_sym_294 (w u = 0)) fun _ => rfl
    calc _ = ∑ u, (aux_sym_294 (w u = 0) + aux_sym_294 (w (u + δ) = 0)) := by
          rw [sum_add_distrib, this]; ring
      _ ≤ ∑ _u : zmodDef a, 1 := sum_le_sum fun u _ => hp u
      _ = 2 ^ a := by simp
  rw [E.sum_comp fun q => auxDef_998 ℝ k ξ fun t => q.1 (e t).1 * q.2 (e t).2, Fintype.sum_prod_type]
  have aux_sym_6589 u : ∑ v, auxDef_998 ℝ a (w u) v = aux_sym_294 (w u = 0) * 2 ^ a := by simpa [aux_eq_lem_14217] using aux_sym_8686 (w u) 0
  simp only [hg, aux_sym_6589, ← sum_mul]
  rw [← mul_assoc, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  gcongr

end aux_sym_6343
