import Proofs.NumberField.NumberFieldMatrixFinrank37
import Proofs.Computability.ComputableNeZero
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq8

section

open aux_sym_4781.AuxNs25
namespace AuxNs4304

open AuxNs2565 AuxNs2315

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem aux_lem_14773 (e : ℕ → ℕ) (g : ℕ) : auxDef_8533 g ∣ aux_decl_718 e g :=
  dvd_mul_left _ _

theorem aux_lem_26885 (h : AuxNs2475 e C) :
    auxDef_7746 (aux_decl_718 e) fun g => finsetSumDef_161 e C g (aux_decl_718 e g) := fun g =>
  have z : aux_decl_718 e g ≠ 0 :=
    mul_ne_zero (aux_ne_zero_lem_834 e g) (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _))
  ⟨z, ((aux_lem_4477 g).mul_right _).mul_right _,
    aux_lem_24266 h z (dvd_mul_right _ _)⟩

theorem computable_lem_569 (he : Computable e) : Computable (aux_decl_718 e) := by
  have h : Computable fun g => auxDef_10764 g 2 := computable_lem_690.comp .id (.const 2)
  have h' : Computable auxDef_8533 := by
    unfold auxDef_8533
    exact ComputableListNs.computable_lem_804 (.const 2) (ComputableListNs.computable_lem_802
      (ComputableListNs.computable_lem_804 (by fun_prop) h))
  unfold aux_decl_718
  exact ComputableListNs.computable_lem_804 (computable_lem_342 he) h'

theorem computable_lem_395 (he : Computable e) (hC : Computable₂ C) {M : ℕ →
    ℕ} (hM : Computable M) :
    Computable₂ fun g => finsetSumDef_161 e C g (M g) := by
  have h₁ : Computable fun x : ℕ × ℕ => auxDef_8119 e x.1 := (computable_lem_377 he).comp .fst
  have h₂ : Computable fun g => auxDef_629 (auxDef_3319 g (M g) (4 * (g + 1).factorial)) :=
    computable_lem_870.comp (computable_lem_487 .id hM (by fun_prop))
  exact ComputableListNs.computable_lem_674 (ComputableListNs.computable_lem_804
    (ComputableListNs.computable_lem_804 h₁ (ComputableListNs.computable_lem_674 (h₂.comp .fst)
    (.const 1))) .snd)
    (ComputableListNs.computable_sum_of_list_lem (ComputableListNs.computable_lem_200
      (ComputableListNs.computable_list_lem_19 h₁) (h := fun x n =>
      C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open aux_sym_5167.aux_sym_6953 NumberField Height Module Matrix Complex

variable {g M : ℕ} {L : Type} [Field L] [NumberField L]

theorem aux_sym_3965 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Ω.IsSymm) (b : auxDef_246 (Fin g) M) :
    matrixComplexDef_138 M Ω b = complexExpDef_7 (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) * aux_sym_1156 M Ω b := by
  obtain ⟨x, hx⟩ : ∃ x : Fin g → ℂ, x = fun i => (b.1 i : ℂ) / M := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin g → ℂ, y = fun i => (b.2 i : ℂ) / M := ⟨_, rfl⟩
  have h₁ : complexDef_592 (auxDef_9866 b).1 = x :=
    funext fun i => by simp [hx, complexDef_592, auxDef_9866]
  have h₂ : complexDef_592 (auxDef_9866 b).2 = y :=
    funext fun i => by simp [hy, complexDef_592, auxDef_9866]
  have h₃ : complexExpDef_7 (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) = complexExpDef_7 (x ⬝ᵥ y) := by
    rw [complexExpDef_7, complexExpDef_7, ← exp_nat_mul, mul_left_comm, hx, hy, dotProduct, Nat.cast_sum,
      Finset.sum_mul]
    exact congrArg (fun s => exp (_ * s)) (Finset.sum_congr rfl fun i _ => by push_cast; ring)
  rw [aux_sym_1156, matrixComplexDef_110, matrixComplexSumDef_18, matrixComplexDef_131, h₁, h₂, h₃, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  obtain ⟨z, hz⟩ : ∃ z : Fin g → ℂ, z = fun i => (l i : ℂ) := ⟨_, rfl⟩
  have hs : x ⬝ᵥ Ω *ᵥ z = z ⬝ᵥ Ω *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
  simp only [Pi.zero_apply, zero_add]
  rw [show (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = z + x by
    rw [hx, hz]; rfl, ← hy, ← hz, complexExpDef_7, complexExpDef_7, complexExpDef_7,
    ← exp_add, ← exp_add]
  simp only [two_smul, mulVec_add, dotProduct_add, add_dotProduct, hs]
  congr 1
  ring

theorem aux_eq_lem_14856 {ι : Type} [Finite ι] {ζ : L} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1)
    (k : ι → ℕ)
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
  rw [map_pow, hζ, map_one, complexExpDef_7, ← exp_nat_mul]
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
  nlinarith [hC g L z, logHeight_nonneg z.y,
    mul_nonneg (C g (finrank ℚ L)).cast_nonneg (log_le_lem_384 L),
    g.cast_nonneg (α := ℝ)]

theorem aux_ne_zero_lem_644 (h : numberFieldMatrixFinrankDef_14) :
    auxDef_11397 ∧ ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∀ k ≠ 0, ∃ D A, numberFieldMatrixDetDef_17 g M d k D A := by
  obtain ⟨M, C, h⟩ := aux_exists_lem_480 h
  obtain ⟨D, -, p⟩ := aux_lem_14706
  exact ⟨aux_lem_29461 aux_sym_555 h, fun g => ⟨_, (h g).1, (h g).2.1, fun d k hk =>
    ⟨_, _, p g _ d k _ _ (h g).1
    (h g).2.1 hk (h g).2.2 fun _ l => Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩⟩

end AuxNs4304

end
