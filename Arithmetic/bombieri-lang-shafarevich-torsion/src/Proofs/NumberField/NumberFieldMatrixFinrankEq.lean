import Proofs.General.AuxModule36
import Proofs.NumberField.NumberFieldFinrankRingHom5
import Proofs.NumberField.NumberFieldLogComputable

namespace AuxNs4304

open AuxNs2092.K aux_sym_5167.aux_sym_6953 NumberField Height Module Matrix Complex

variable {g M : ℕ} {L : Type} [Field L] [NumberField L]

theorem aux_sym_3965 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Ω.IsSymm) (b : aux_sym_6119 (Fin g) M) :
    matrixComplexDef_138 M Ω b = ex (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) * aux_sym_1156 M Ω b := by
  obtain ⟨x, hx⟩ : ∃ x : Fin g → ℂ, x = fun i => (b.1 i : ℂ) / M := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin g → ℂ, y = fun i => (b.2 i : ℂ) / M := ⟨_, rfl⟩
  have h₁ : aux_sym_822 (aux_sym_283 b).1 = x := funext fun i => by simp [hx, aux_sym_822, aux_sym_283]
  have h₂ : aux_sym_822 (aux_sym_283 b).2 = y := funext fun i => by simp [hy, aux_sym_822, aux_sym_283]
  have h₃ : ex (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) = ex (x ⬝ᵥ y) := by
    rw [ex, ex, ← exp_nat_mul, mul_left_comm, hx, hy, dotProduct, Nat.cast_sum, Finset.sum_mul]
    exact congrArg (fun s => exp (_ * s)) (Finset.sum_congr rfl fun i _ => by push_cast; ring)
  rw [aux_sym_1156, aux_sym_4578, aux_sym_153, aux_sym_5201, h₁, h₂, h₃, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  obtain ⟨z, hz⟩ : ∃ z : Fin g → ℂ, z = fun i => (l i : ℂ) := ⟨_, rfl⟩
  have hs : x ⬝ᵥ Ω *ᵥ z = z ⬝ᵥ Ω *ᵥ x := by rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
  simp only [Pi.zero_apply, zero_add]
  rw [show (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = z + x by rw [hx, hz]; rfl, ← hy, ← hz, ex, ex, ex,
    ← exp_add, ← exp_add]
  simp only [two_smul, mulVec_add, dotProduct_add, add_dotProduct, hs]
  congr 1
  ring

theorem aux_eq_lem_14856 {ι : Type} [Finite ι] {ζ : L} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1) (k : ι → ℕ)
    (y : ι → L) : logHeight (fun i => ζ ^ k i * y i) = logHeight y := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hN) ?_
  rw [← logHeight_pow, ← logHeight_pow]
  exact congrArg logHeight (funext fun i => by simp [mul_pow, pow_right_comm ζ, hζ])

theorem AuxNs4635.aux_eq_lem_3504 (z : AuxNs4635 g M L) (hM : M ≠ 0) :
    ∃ y, ringHomComplexDef_4 z.i (matrixComplexDef_138 M z.Ω) y ∧ logHeight y = logHeight z.y := by
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, -, hκ⟩ := z.aux_sym_8965
  refine ⟨_, ⟨κ, funext fun b => ?_⟩, aux_eq_lem_14856 (ζ := ζ) (N := 2 * M ^ 2) (by positivity)
    (z.i.injective ?_) (fun b => ∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) z.y⟩
  · simp [aux_sym_3965 z.aux_sym_5808.1, hκ, hζ, mul_left_comm]
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [map_pow, hζ, map_one, ex, ← exp_nat_mul]
  refine (congrArg exp ?_).trans exp_two_pi_mul_I
  push_cast
  field_simp

theorem number_field_finrank_ne_zero_lem_5 (h : numberFieldMatrixFinrankDef_14) (g : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ M ≠ 0, 8 ∣ M ∧ ∃ C : ℕ → ℕ,
    ∀ (L : Type) [Field L] [NumberField L] (z : AuxNs4635 g M L),
      2 * logHeight z.y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C (finrank ℚ L) := by
  obtain ⟨M, hM, h⟩ := h g ε hε
  choose C hC using h (8 * M) (by omega) (dvd_mul_left M 8)
  refine ⟨8 * M, by omega, dvd_mul_right 8 M, fun d => ⌈C d⌉₊, fun L _ _ z => ?_⟩
  obtain ⟨y, hy, e⟩ := z.aux_eq_lem_3504 (by omega)
  exact e ▸ (hC _ _ z.aux_sym_5808 L _ y rfl hy).trans (add_le_add_right (Nat.le_ceil _) _)

theorem aux_exists_lem_480 (h : numberFieldMatrixFinrankDef_14) : ∃ M C, auxDef_7746 M C := by
  choose M hM h_step_21241 C hC using fun g => number_field_finrank_ne_zero_lem_5 h g one_pos
  refine ⟨M, fun g d => g + 1 + C g d, fun g => ⟨hM g, h_step_21241 g, fun L _ _ z => ?_⟩⟩
  push_cast
  nlinarith [hC g L z, logHeight_nonneg z.y, mul_nonneg (C g (finrank ℚ L)).cast_nonneg (log_le_lem_384 L),
    g.cast_nonneg (α := ℝ)]

theorem aux_ne_zero_lem_644 (h : numberFieldMatrixFinrankDef_14) :
    auxDef_11397 ∧ ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∀ k ≠ 0, ∃ D A, numberFieldMatrixDetDef_17 g M d k D A := by
  obtain ⟨M, C, h⟩ := aux_exists_lem_480 h
  obtain ⟨D, -, p⟩ := aux_lem_14706
  exact ⟨aux_lem_29461 aux_sym_555 h, fun g => ⟨_, (h g).1, (h g).2.1, fun d k hk => ⟨_, _, p g _ d k _ _ (h g).1
    (h g).2.1 hk (h g).2.2 fun _ l => Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩⟩

end AuxNs4304
