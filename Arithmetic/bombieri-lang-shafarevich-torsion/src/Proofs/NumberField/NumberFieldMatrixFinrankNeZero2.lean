import Proofs.Matrix.MatrixLinearMapComplex8
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankEq2

namespace AuxNs4304

open AuxNs2092.K Matrix Module Height

theorem ne_zero_of_matrix_complex_lem_14 {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) (hM : Even M) (M₀ : M ≠ 0) :
    aux_sym_1156 M Ω ≠ 0 := fun e => aux_ne_zero_lem_1156 h hM M₀ 0 (funext fun b => by
  rw [aux_eq_lem_13289 h, aux_sym_79, zero_add, show aux_sym_4578 _ _ = 0 from congrFun e b, mul_zero, Pi.zero_apply])

theorem aux_sym_1165 : ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h k M n : ℕ) (L : Type) [Field L] [NumberField L]
    (z : AuxNs4635 g M L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k + M ≤ n → k ≠ 0 → M ≠ 0 → finrank ℚ L ≤ n → aux_sym_4990 W →
      AuxNs3430 n W → AuxNs5164 z.Ω W k → logHeight z.y ≤ H n := by
  refine ⟨fun n => n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n)), by fun_prop, ?_⟩
  rintro g h k M n L _ _ z W hn k₀ hM hL hW ⟨L', _, i', w, κ, e, -, hw⟩ s
  obtain ⟨r, hr, c, c₀, hc⟩ := s.complex_lem_56 k₀ hM z.aux_sym_5808 hW
  obtain ⟨μ, μ₀, hμ⟩ := z.aux_sym_8965
  have M₀ : 2 * M * k * k ≠ 0 := by positivity
  have two : 2 ∣ 2 * M * k * k := ⟨M * k * k, by ring⟩
  have ne : κ • (i' ∘ w) ≠ 0 := fun q => ne_zero_of_matrix_complex_lem_14 hW (M := 8) (by decide) (by decide) (funext fun b => by
    rw [sum_eq_lem_25 hW, e, q, Pi.zero_apply, mul_zero])
  have aux_sym_6518 := left_ne_zero_of_smul ne
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  have key := finrank_card_le_of_ring_hom_lem_2 (δ := aux_sym_6119 (Fin h) 2) (ε := aux_sym_6119 (Fin g) (2 * k)) z.i i' (y := z.y) (w := w)
    (fun q => ne (by ext; simp [q])) (θ := κ⁻¹ • aux_sym_1156 (2 * M * k * k) W)
    (smul_ne_zero (inv_ne_zero aux_sym_6518) (ne_zero_of_matrix_complex_lem_14 hW (even_iff_two_dvd.2 two) M₀)) (m := 2 ^ h) (n := r)
    (by positivity) (c := κ⁻¹ ^ r * (c * μ)) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, q⟩ := complex_sum_eq_lem_29 hW M₀ two b
      refine ⟨u, s, t, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, e, Function.comp_apply] at q ⊢
      rw [mul_pow, mul_left_comm, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨u, s, hu, q⟩ := hc b
      refine ⟨u, s, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hμ, Function.comp_apply, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at q ⊢
      rw [mul_assoc, mul_assoc, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm ..
  have low : logHeight w / finrank ℚ L' ≤ n :=
    (div_le_self (logHeight_nonneg w) (Nat.one_le_cast.2 finrank_pos)).trans
      ((Real.log_le_self (mulHeight_pos w).le).trans hw)
  have card (a m b : ℕ) (ha : a ≤ n) (hm : m ≤ b) (hb : 0 < b) : Fintype.card (aux_sym_6119 (Fin a) m) ≤ b ^ n * b ^ n := by
    have := (Nat.pow_le_pow_left hm a).trans (Nat.pow_le_pow_right hb ha)
    simpa using Nat.mul_le_mul this this
  have := logHeight_nonneg w
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos)] at key
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul n, Nat.cast_add]
  refine key.trans ?_
  gcongr
  exacts [card _ _ _ (by omega) (by omega) (by omega), by omega, card _ _ _ (by omega) le_rfl two_pos]

theorem aux_sym_10552 : numberFieldMatrixFinrankDef_11 := by
  obtain ⟨H, hH, bound⟩ := aux_sym_1165
  refine ⟨fun n => 3 ^ (H (n + 8) + n), by fun_prop, ?_⟩
  rintro g h k n L _ z W hn k₀ hL hW ⟨L', _, i', w, κ, e, d, hw⟩ s
  exact z.of_number_field_finrank_lem_5 (by decide) dvd_rfl (hL.trans le_add_self) ((bound g h k 8 (n + 8) L z W (by omega) k₀ (by decide)
    (hL.trans le_self_add) hW ⟨L', ‹_›, i', w, κ, e, d.trans le_self_add, hw.trans (Nat.cast_le.2 le_self_add)⟩
      s).trans (Nat.cast_le.2 le_self_add))

end AuxNs4304
