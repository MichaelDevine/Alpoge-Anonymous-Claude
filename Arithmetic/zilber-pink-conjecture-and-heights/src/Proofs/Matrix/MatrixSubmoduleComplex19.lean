import Proofs.Matrix.MatrixFinsetCardLt

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.AuxNs4767
open Matrix aux_sym_2832 aux_sym_2832.aux_sym_2594 aux_sym_2832.AuxNs5557 aux_sym_9078

theorem aux_lem_16067 (aux_sym_3490 : aux_sym_9078.aux_sym_1764) (hA : aux_sym_2832.aux_sym_2594.auxDef_3277) : aux_sym_2832.aux_sym_2594.AuxNs335 := by
  intro g r m
  obtain ⟨c, hc⟩ := hA (aux_sym_6975 g) (Fin r)
  refine ⟨(m * r + 3 + 2 + m) * c, fun τ hτ v ψ D X aux_sym_6589 hψ hE hR => ?_⟩
  have aux_sym_8919 := fun b => prod_eq_lem_46 ψ D (fun l => (hψ l).1) b v
  generalize (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (aux_sym_345 (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ = V at hR aux_sym_8919
  obtain ⟨B, hB⟩ : ∃ B, B = {b : Fin (m * r) → ℤ | (∀ j, |(b j : ℝ)| ≤ X) ∧ ∃ (e : ℕ) (a : aux_sym_6975 g → ℤ), 0 < e ∧ (e : ℝ) ≤ X ∧
    e • (V *ᵥ fun j => (b j : ℝ)) = fun i => (a i : ℝ)} := ⟨_, rfl⟩
  obtain ⟨q, z, U, q0, aux_sym_1323, aux_sym_7014, aux_sym_4540, aux_sym_9513, aux_sym_8256, aux_sym_3476⟩ := hc (m * r * (X * ((X + 2) ^ m * X)) + X + 1)
    {a | ∃ b ∈ B, ∃ i, a = matrixSumDef_10 ψ D b i} (aux_sym_267 v) (fun i j => (aux_sym_6589 i j).trans (by exact_mod_cast Nat.le_add_left 1 _)) (by
      rintro _ ⟨b, hb, i, rfl⟩
      rw [hB] at hb
      obtain ⟨aux_sym_8407, e, a, e0, e1, e2⟩ := hb
      have aux_sym_7858 : e ≤ X := by exact_mod_cast e1
      refine ⟨fun k j => (aux_le_lem_6086 ψ D b i (fun p => by exact_mod_cast aux_sym_8407 p) (fun l => (hψ l).2.2.2) (fun l => (hψ l).2.1)
        k j).trans ?_, e, (∏ l, D l : ℕ) * a i, e0, by omega, ?_⟩
      · push_cast
        linarith [Int.natCast_nonneg X]
      · have h1 : (e : ℝ) * ∑ k, ∑ j, ((matrixSumDef_10 ψ D b i k j : ℤ) : ℝ) * v k j = (∏ l, D l : ℕ) * (a i : ℝ) := by
          rw [sum_eq_of_matrix_lem_63, aux_sym_8919, mul_left_comm, ← congrFun e2 i, Pi.smul_apply, nsmul_eq_mul]
        have h2 := congrArg Complex.ofReal h1
        simp only [aux_sym_267, map_apply]
        push_cast at h2 ⊢
        exact h2)
  have hb : (m * r * (X * ((X + 2) ^ m * X)) + X + 1 + 2) ^ c ≤ (X + 2) ^ ((m * r + 3 + 2 + m) * c) := by
    rw [pow_mul, pow_add _ _ m]
    exact Nat.pow_le_pow_left (aux_lem_33133 _ _ _ (Nat.one_le_pow _ _ (by omega))) _
  have hU : ∀ w, w ∈ U ↔ ∀ b ∈ B, ∀ i, matrixSumDef ψ D b w i = 0 := fun w => (aux_sym_9513 w).trans
    ⟨fun h b hb i => (sum_eq_of_matrix_lem_63 ψ D b w i).symm.trans (h _ ⟨b, hb, i, rfl⟩), by
      rintro h _ ⟨b, hb, i, rfl⟩
      exact (sum_eq_of_matrix_lem_63 ψ D b w i).trans (h b hb i)⟩
  refine ⟨q, z, U, q0, aux_sym_1323.trans hb, fun i j => (aux_sym_7014 i j).trans (by exact_mod_cast hb), of_matrix_lem_315 aux_sym_4540 hb, fun a ha w hw => ?_,
    (aux_sym_3476 ℝ _).2 fun a ha => ?_, fun φ hφ ⟨b, hb⟩ w hw => ?_⟩
  · obtain ⟨𝔷, h1, h2⟩ := (aux_sym_3490 g).2.2.2.1 (Set.range fun l => aux_sym_345 (ψ l))
    have h3 := (h1 a).1 (((aux_sym_3490 g).2.2.2.2 τ hτ).2 𝔷 ((h2 _).2 (by
      rintro _ ⟨l, rfl⟩
      have : -aux_sym_822 τ * toR (aux_sym_345 (ψ l)) = toR (aux_sym_345 (ψ l)) * -aux_sym_822 τ := (hψ l).2.2.1
      rwa [neg_mul, mul_neg, neg_inj] at this)) ha)
    refine (hU _).2 fun b hb i => ?_
    rw [sum_eq_of_matrix_lem_9 ψ D b a fun l => h3 _ ⟨l, rfl⟩]
    exact Finset.sum_eq_zero fun i' _ => by rw [(hU w).1 hw b hb, mul_zero]
  · have h1 := aux_sym_8256 a ha
    have h2 : ∀ i j, (v + aux_sym_4062 (aux_sym_8277 q z)) i j = v i j + z i j / q := fun i j => by
      simp [aux_sym_4062, aux_sym_8277, div_eq_inv_mul]
    simp only [aux_sym_267, map_apply] at h1
    simp only [h2]
    exact_mod_cast h1
  · choose t ht using fun j => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hE (hφ j))
    have h1 : ∀ j i k, φ j i k = ∑ l, t j l * (ψ l i k : ℚ) := fun j i k => by
      rw [← ht j, Matrix.sum_apply]
      rfl
    obtain ⟨N, aux_sym_3759, n, hn⟩ := aux_lt_lem_751 fun p : Fin (m * r) => t p.modNat p.divNat * D p.divNat
    obtain ⟨e, e0, a, ha⟩ := aux_lt_lem_751 fun i => N * b i
    have P0 : (∏ l, D l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => (hψ l).1.ne'
    obtain ⟨s, s0, hs⟩ := hR n ⟨e, a, e0, funext fun i => by
      have h2 : ∑ j, ∑ k, ((φ j i k : ℚ) : ℝ) * v k j = b i := by
        rw [← congrFun hb i, Finset.sum_apply]
        rfl
      have h3 := (aux_sym_8919 n i).symm.trans (sum_prod_eq_of_matrix_lem_4 ψ D φ t h1 N n hn v i)
      rw [h2, mul_assoc, mul_left_comm] at h3
      rw [Pi.smul_apply, nsmul_eq_mul, mul_left_cancel₀ (Nat.cast_ne_zero.2 P0) h3]
      exact_mod_cast ha i⟩
    rw [← hB] at hs
    funext i
    have h2 : ∀ x ∈ Submodule.span ℤ B, matrixSumDef ψ D x w i = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx => exact (hU w).1 hw x hx i
      | zero => simp [matrixSumDef]
      | add _ _ _ _ p p' => rw [eq_of_matrix_lem_395, p, p', add_zero]
      | smul _ _ _ p => rw [eq_of_matrix_lem_536, p, mul_zero]
    have h3 := h2 _ hs
    rw [eq_of_matrix_lem_536, sum_prod_eq_of_matrix_lem_4 ψ D φ t h1 N n hn w i] at h3
    rw [Finset.sum_apply]
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (Int.cast_ne_zero.2 s0))).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.2 aux_sym_3759.ne') (Nat.cast_ne_zero.2 P0))

end aux_sym_2832.AuxNs4767
