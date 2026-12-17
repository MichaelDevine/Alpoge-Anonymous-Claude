module
public import Proofs.IntermediateField.IntermediateFieldPolyTrace
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEqZero2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096
open aux_sym_6463.V AuxNs4718 Polynomial
open scoped WithZero
variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [aux_sym_6047 k K] [CharP K p]

open Classical in
def auxDef_6254 (x n g : K) : aux_sym_360 k K → K := fun P => if P.1 x ≤ 1 ∧ P.1 n = 1 then 0 else g

theorem aeval_eq_of_poly_lem_13 {x : K} (hx : auxDef_12956 k x) {a b n m : k[X]} (hab : a * n + b * m = 1) {g : K}
    {N : ℕ} (hN : N ≤ 3 * p) (hg : ∀ P : aux_sym_360 k K, P.1 x ≤ 1 → P.1 (g * aeval x n ^ N * aeval x m ^ p) ≤ 1) :
    sumDef_32 k x (auxDef_6254 x (aeval x n) g) = sumDef_32 k x (aux_sym_7233 x (aeval x (a * n) ^ (3 * p) * g)) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : K, ψ = aeval x (a * n) ^ (3 * p) := ⟨_, rfl⟩
  rw [← hψ]
  obtain ⟨α, hα⟩ : ∃ α : aux_sym_360 k K → K, ∀ P, α P = auxDef_6254 x (aeval x n) g P - aux_sym_7233 (k := k) x (ψ * g) P + ψ * g - g :=
    ⟨_, fun _ => rfl⟩
  have hab' : aeval x a * aeval x n + aeval x b * aeval x m = 1 := by simpa using congrArg (aeval x) hab
  have hfin : ∀ P : aux_sym_360 k K, P.1 x ≤ 1 → P.1 (α P) ≤ 1 := by
    intro P hP
    have h_step_12339 := hg P hP
    have hn1 := aeval_le_of_poly_lem_7 P hP n
    by_cases hn : P.1 (aeval x n) = 1
    · have h1 : aeval x (a * n) = 1 - aeval x b * aeval x m := by
        rw [map_mul]; exact eq_sub_of_add_eq hab'
      have h3 : ψ = (1 - (aeval x b * aeval x m) ^ p) ^ 3 := by
        rw [hψ, mul_comm 3 p, pow_mul, h1, sub_pow_char, one_pow]
      have e : α P = aeval x (-(b ^ p * (3 - 3 * (b * m) ^ p + (b * m) ^ p * (b * m) ^ p))) *
          (g * aeval x m ^ p) := by
        rw [hα]
        simp only [auxDef_6254, aux_sym_7233, hP, hn, and_self, ↓reduceIte, map_neg, map_mul, map_sub, map_add, map_pow,
          map_ofNat]
        linear_combination g * h3
      have h_step_56129 : P.1 (g * aeval x m ^ p) ≤ 1 := by
        simpa only [map_mul, map_pow, hn, one_pow, mul_one] using h_step_12339
      rw [e, map_mul]
      exact mul_le_one' (aeval_le_of_poly_lem_7 P hP _) h_step_56129
    · have hlt : P.1 (aeval x n) < 1 := lt_of_le_of_ne hn1 hn
      have hAN : P.1 (aeval x (a * n)) < 1 := by
        rw [map_mul, map_mul]
        calc P.1 (aeval x a) * P.1 (aeval x n) ≤ 1 * P.1 (aeval x n) :=
              mul_le_mul_left (aeval_le_of_poly_lem_7 P hP a) _
          _ < 1 := by rwa [one_mul]
      have h_step_18645 : P.1 (aeval x b * aeval x m) = 1 := by
        have : aeval x b * aeval x m = 1 - aeval x (a * n) := by rw [map_mul]; linear_combination hab'
        rw [this]
        exact Valuation.map_one_sub_of_lt _ hAN
      have aux_sym_5406 : aeval x n ^ (3 * p) = aeval x n ^ (3 * p - N) * aeval x n ^ N := by
        rw [← pow_add, Nat.sub_add_cancel hN]
      have key : ψ * g * (aeval x b * aeval x m) ^ p =
          aeval x (a ^ (3 * p) * n ^ (3 * p - N) * b ^ p) * (g * aeval x n ^ N * aeval x m ^ p) := by
        simp only [hψ, map_mul, map_pow, mul_pow, aux_sym_5406]
        ring
      have e : α P = ψ * g := by
        rw [hα]
        simp only [auxDef_6254, aux_sym_7233, hP, hn, and_false, ↓reduceIte]
        ring
      have aux_sym_6589 : P.1 (ψ * g) = P.1 (ψ * g * (aeval x b * aeval x m) ^ p) := by
        rw [map_mul P.1 (ψ * g), map_pow, h_step_18645, one_pow, mul_one]
      rw [e, aux_sym_6589, key, map_mul]
      exact mul_le_one' (aeval_le_of_poly_lem_7 P hP _) h_step_12339
  have h_step_5380 : α ∈ aux_sym_7833 (aux_sym_10661 k x) := by
    intro P
    by_cases hP : P.1 x ≤ 1
    · refine (hfin P hP).trans ?_
      have h := exp_le_lem_329 hx P hP
      rwa [aux_eq_lem_14274 hx, map_one] at h
    · have h0 : α P = 0 := by
        rw [hα]
        simp [auxDef_6254, aux_sym_7233, hP]
      simp [h0]
  have h_step_56181 : α ∈ aux_sym_4330 k K := ⟨_, h_step_5380⟩
  have hi := aux_mem_lem_1777 (k := k) x (ψ * g)
  have hsplit : auxDef_6254 x (aeval x n) g = (α + aux_sym_7233 (k := k) x (ψ * g) + fun _ => g) - fun _ => ψ * g := by
    funext P
    simp only [Pi.add_apply, Pi.sub_apply, hα]
    ring
  rw [hsplit, aux_eq_lem_643 hx (add_mem (add_mem h_step_56181 hi) (aux_mem_lem_2040 _)) (aux_mem_lem_2040 _),
    aux_eq_lem_758 hx (add_mem h_step_56181 hi) (aux_mem_lem_2040 _), aux_eq_lem_758 hx h_step_56181 hi, aux_eq_zero_lem_764 hx h_step_5380,
    aux_eq_zero_lem_462 hx, aux_eq_zero_lem_462 hx]
  ring

end aux_sym_5167.aux_sym_3096
