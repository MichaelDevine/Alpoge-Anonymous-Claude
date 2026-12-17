import Mathlib

set_option autoImplicit false
namespace AuxNs2186.AuxNs2720
def aux_sym_4184 (c : ℕ → ℕ) (δ : ℕ) : ℕ := c (δ + (c (δ + 1) + 1) * 2 + 1) + (δ + (c (δ + 1) + 1) * 2)
def aux_sym_2926 (T n : ℕ) : ℕ := 2 ^ ((T + 1) * n) * (T + 1)
theorem aux_sym_4865 {a e T : ℕ} (h : a ≤ T) (h' : e ≤ T) (n : ℕ) : 2 ^ a * (aux_sym_2926 T n + e + 1) ≤ aux_sym_2926 T (n + 1) := by
  have l : T + 1 ≤ aux_sym_2926 T n := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have : aux_sym_2926 T (n + 1) = 2 ^ T * (aux_sym_2926 T n + aux_sym_2926 T n) := by unfold aux_sym_2926; ring
  rw [this]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos h) (by omega)
theorem aux_decl_208 (c : ℕ → ℕ) (n δ : ℕ) : δ ≤ (aux_sym_4184 c)^[n] δ := Function.id_le_iterate_of_id_le (f := aux_sym_4184 c) (fun x => show x ≤ aux_sym_4184 c x by unfold aux_sym_4184; omega) n δ
theorem aux_sym_4901 {c : ℕ → ℕ} (h : Computable c) : Computable fun σ => aux_sym_2926 ((aux_sym_4184 c)^[2 ^ σ + 1] (7 * σ + 2)) (2 ^ σ + 1) := by
  have ad := Primrec.nat_add.to_comp
  have mu := Primrec.nat_mul.to_comp
  have aux_sym_9569 := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have aux_sym_6786 := Computable.succ
  have m : Computable fun δ => δ + (c (δ + 1) + 1) * 2 := ad.comp .id (mu.comp (aux_sym_6786.comp (h.comp aux_sym_6786)) (.const 2))
  have p : Computable (aux_sym_4184 c) := ad.comp (h.comp (aux_sym_6786.comp m)) m
  have n : Computable fun σ : ℕ => 2 ^ σ + 1 := aux_sym_6786.comp (aux_sym_9569.comp (.const 2) .id)
  have e : ∀ k x, Nat.rec (motive := fun _ => ℕ) x (fun _ y => aux_sym_4184 c y) k = (aux_sym_4184 c)^[k] x := fun k x => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]
  have t : Computable fun σ => (aux_sym_4184 c)^[2 ^ σ + 1] (7 * σ + 2) + 1 := aux_sym_6786.comp ((Computable.nat_rec n (ad.comp (mu.comp (.const 7) .id) (.const 2)) (h := fun _ q => aux_sym_4184 c q.2)
    (p.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun σ => e (2 ^ σ + 1) (7 * σ + 2))
  exact mu.comp (aux_sym_9569.comp (.const 2) (mu.comp t n)) t
end AuxNs2186.AuxNs2720
