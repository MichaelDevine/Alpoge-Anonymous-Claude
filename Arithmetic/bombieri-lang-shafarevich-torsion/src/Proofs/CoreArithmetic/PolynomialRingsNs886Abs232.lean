import Mathlib

set_option autoImplicit false
namespace UniformPoints2.PolynomialRingsNs886
def absDef_232 (c : ℕ → ℕ) (δ : ℕ) : ℕ := c (δ + (c (δ + 1) + 1) * 2 + 1) + (δ + (c (δ + 1) + 1) * 2)
def IsMvpolyPolyCardExistsPred10 (T n : ℕ) : ℕ := 2 ^ ((T + 1) * n) * (T + 1)
theorem abs_sum_eq_lem_10 {a e T : ℕ} (h : a ≤ T) (h' : e ≤ T) (n : ℕ) : 2 ^ a * (IsMvpolyPolyCardExistsPred10 T n + e + 1) ≤ IsMvpolyPolyCardExistsPred10 T (n + 1) := by
  have l : T + 1 ≤ IsMvpolyPolyCardExistsPred10 T n := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have : IsMvpolyPolyCardExistsPred10 T (n + 1) = 2 ^ T * (IsMvpolyPolyCardExistsPred10 T n + IsMvpolyPolyCardExistsPred10 T n) := by unfold IsMvpolyPolyCardExistsPred10; ring
  rw [this]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos h) (by omega)
theorem convex_measure_prop_lem_8 (c : ℕ → ℕ) (n δ : ℕ) : δ ≤ (absDef_232 c)^[n] δ := Function.id_le_iterate_of_id_le (f := absDef_232 c) (fun x => show x ≤ absDef_232 c x by unfold absDef_232; omega) n δ
theorem norm_le_lem_532 {c : ℕ → ℕ} (h : Computable c) : Computable fun σ => IsMvpolyPolyCardExistsPred10 ((absDef_232 c)^[2 ^ σ + 1] (7 * σ + 2)) (2 ^ σ + 1) := by
  have ad := Primrec.nat_add.to_comp
  have mu := Primrec.nat_mul.to_comp
  have tensorPower := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have mvpoly_poly_ideal_mem_lem_34 := Computable.succ
  have m : Computable fun δ => δ + (c (δ + 1) + 1) * 2 := ad.comp .id (mu.comp (mvpoly_poly_ideal_mem_lem_34.comp (h.comp mvpoly_poly_ideal_mem_lem_34)) (.const 2))
  have p : Computable (absDef_232 c) := ad.comp (h.comp (mvpoly_poly_ideal_mem_lem_34.comp m)) m
  have n : Computable fun σ : ℕ => 2 ^ σ + 1 := mvpoly_poly_ideal_mem_lem_34.comp (tensorPower.comp (.const 2) .id)
  have e : ∀ k x, Nat.rec (motive := fun _ => ℕ) x (fun _ y => absDef_232 c y) k = (absDef_232 c)^[k] x := fun k x => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]
  have t : Computable fun σ => (absDef_232 c)^[2 ^ σ + 1] (7 * σ + 2) + 1 := mvpoly_poly_ideal_mem_lem_34.comp ((Computable.nat_rec n (ad.comp (mu.comp (.const 7) .id) (.const 2)) (h := fun _ q => absDef_232 c q.2)
    (p.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun σ => e (2 ^ σ + 1) (7 * σ + 2))
  exact mu.comp (tensorPower.comp (.const 2) (mu.comp t n)) t
end UniformPoints2.PolynomialRingsNs886
