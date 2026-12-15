import Proofs.AbelianHeights.LogHeightDiscrPart3
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticNe
import Proofs.ArtinGalois.AbelianHeightsNs338SumExists298

section

open ExplicitBounds.LinearRecurrenceNatNs
namespace CoreArithmeticNs2522

open WittSubspaceNs424 CombinatoricsGraphNs334

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem core_arithmetic_dvd_lem_66 (e : ℕ → ℕ) (g : ℕ) : polynomialRingsDef_776 g ∣ core_arithmetic_eq_lem_12580 e g :=
  dvd_mul_left _ _

theorem core_arithmetic_eq_lem_20786 (h : PolynomialRingsNs780 e C) :
    IsWittSubspaceNeZeroPred26 (core_arithmetic_eq_lem_12580 e) fun g => sumDef_642 e C g (core_arithmetic_eq_lem_12580 e g) := fun g =>
  have z : core_arithmetic_eq_lem_12580 e g ≠ 0 :=
    mul_ne_zero (core_arithmetic_ne_zero_lem_548 e g) (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _))
  ⟨z, ((core_arithmetic_ne_zero_lem_132 g).mul_right _).mul_right _,
    core_arithmetic_prop_lem_2826 h z (dvd_mul_right _ _)⟩

theorem computable_eq_lem_888 (he : Computable e) : Computable (core_arithmetic_eq_lem_12580 e) := by
  have h : Computable fun g => computableDef_38 g 2 := computable_eq_lem_1060.comp .id (.const 2)
  have h' : Computable polynomialRingsDef_776 := by
    unfold polynomialRingsDef_776
    exact LinearRecurrenceNatNs4.computable_eq_lem_1212 (.const 2) (LinearRecurrenceNatNs4.computable_eq_lem_1208
      (LinearRecurrenceNatNs4.computable_eq_lem_1212 (by fun_prop) h))
  unfold core_arithmetic_eq_lem_12580
  exact LinearRecurrenceNatNs4.computable_eq_lem_1212 (computable_eq_lem_532 he) h'

theorem computable_eq_lem_620 (he : Computable e) (hC : Computable₂ C) {M : ℕ →
    ℕ} (hM : Computable M) :
    Computable₂ fun g => sumDef_642 e C g (M g) := by
  have h₁ : Computable fun x : ℕ × ℕ => coreArithmeticDef_1710 e x.1 := (computable_eq_lem_600 he).comp .fst
  have h₂ : Computable fun g => abelianHeightsDef_44 (coreArithmeticDef_714 g (M g) (4 * (g + 1).factorial)) :=
    computable_eq_lem_1332.comp (computable_eq_lem_744 .id hM (by fun_prop))
  exact LinearRecurrenceNatNs4.computable_eq_lem_1048 (LinearRecurrenceNatNs4.computable_eq_lem_1212
    (LinearRecurrenceNatNs4.computable_eq_lem_1212 h₁ (LinearRecurrenceNatNs4.computable_eq_lem_1048 (h₂.comp .fst)
    (.const 1))) .snd)
    (LinearRecurrenceNatNs4.computable_eq_lem_356 (LinearRecurrenceNatNs4.computable_eq_lem_338
      (LinearRecurrenceNatNs4.computable_eq_lem_790 h₁) (h := fun x n =>
      C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Arithmetic2.AbelianHeights NumberField Height Module Matrix Complex

variable {g M : ℕ} {L : Type} [Field L] [NumberField L]

theorem sum_eq_of_matrix_lem_112 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Ω.IsSymm) (b : CoreArithmeticStruct10 (Fin g) M) :
    matrixDef_668 M Ω b = wittSubspaceDef_304 (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) * matrixMatrixDef_44 M Ω b := by
  obtain ⟨x, hx⟩ : ∃ x : Fin g → ℂ, x = fun i => (b.1 i : ℂ) / M := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin g → ℂ, y = fun i => (b.2 i : ℂ) / M := ⟨_, rfl⟩
  have h₁ : matrixDef_856 (matrixDef_680 b).1 = x :=
    funext fun i => by simp [hx, matrixDef_856, matrixDef_680]
  have h₂ : matrixDef_856 (matrixDef_680 b).2 = y :=
    funext fun i => by simp [hy, matrixDef_856, matrixDef_680]
  have h₃ : wittSubspaceDef_304 (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) = wittSubspaceDef_304 (x ⬝ᵥ y) := by
    rw [wittSubspaceDef_304, wittSubspaceDef_304, ← exp_nat_mul, mul_left_comm, hx, hy, dotProduct, Nat.cast_sum,
      Finset.sum_mul]
    exact congrArg (fun s => exp (_ * s)) (Finset.sum_congr rfl fun i _ => by push_cast; ring)
  rw [matrixMatrixDef_44, matrixDef_518, matrixSumMatrixDef_28, matrixDef_640, h₁, h₂, h₃, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  obtain ⟨z, hz⟩ : ∃ z : Fin g → ℂ, z = fun i => (l i : ℂ) := ⟨_, rfl⟩
  have hs : x ⬝ᵥ Ω *ᵥ z = z ⬝ᵥ Ω *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
  simp only [Pi.zero_apply, zero_add]
  rw [show (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = z + x by
    rw [hx, hz]; rfl, ← hy, ← hz, wittSubspaceDef_304, wittSubspaceDef_304, wittSubspaceDef_304,
    ← exp_add, ← exp_add]
  simp only [two_smul, mulVec_add, dotProduct_add, add_dotProduct, hs]
  congr 1
  ring

theorem log_height_eq_lem_64 {ι : Type} [Finite ι] {ζ : L} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1)
    (k : ι → ℕ)
    (y : ι → L) : logHeight (fun i => ζ ^ k i * y i) = logHeight y := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hN) ?_
  rw [← logHeight_pow, ← logHeight_pow]
  exact congrArg logHeight (funext fun i => by simp [mul_pow, pow_right_comm ζ, hζ])

theorem WittSubspaceNs800.log_height_exists_lem_2 (z : WittSubspaceNs800 g M L) (hM : M ≠ 0) :
    ∃ y, IsAbelianHeightsExistsPred10 z.i (matrixDef_668 M z.Ω) y ∧ logHeight y = logHeight z.y := by
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, -, hκ⟩ := z.core_arithmetic_prop_of_matrix_lem_110
  refine ⟨_, ⟨κ, funext fun b => ?_⟩, log_height_eq_lem_64 (ζ := ζ) (N := 2 * M ^ 2) (by positivity)
    (z.i.injective ?_) (fun b => ∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) z.y⟩
  · simp [sum_eq_of_matrix_lem_112 z.absDef_314.1, hκ, hζ, mul_left_comm]
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [map_pow, hζ, map_one, wittSubspaceDef_304, ← exp_nat_mul]
  refine (congrArg exp ?_).trans exp_two_pi_mul_I
  push_cast
  field_simp

theorem LogHeightDiscrFinrankStruct8 (h : IsLogHeightDiscrFinrankExistsPred26) (g : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ M ≠ 0, 8 ∣ M ∧ ∃ C : ℕ → ℕ,
    ∀ (L : Type) [Field L] [NumberField L] (z : WittSubspaceNs800 g M L),
      2 * logHeight z.y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C (finrank ℚ L) := by
  obtain ⟨M, hM, h⟩ := h g ε hε
  choose C hC using h (8 * M) (by omega) (dvd_mul_left M 8)
  refine ⟨8 * M, by omega, dvd_mul_right 8 M, fun d => ⌈C d⌉₊, fun L _ _ z => ?_⟩
  obtain ⟨y, hy, e⟩ := z.log_height_exists_lem_2 (by omega)
  exact e ▸ (hC _ _ z.absDef_314 L _ y rfl hy).trans (add_le_add_right (Nat.le_ceil _) _)

theorem log_height_finrank_exists_lem_18 (h : IsLogHeightDiscrFinrankExistsPred26) : ∃ M C, IsWittSubspaceNeZeroPred26 M C := by
  choose M hM h_dvd_hyp_98 C hC using fun g => LogHeightDiscrFinrankStruct8 h g one_pos
  refine ⟨M, fun g d => g + 1 + C g d, fun g => ⟨hM g, h_dvd_hyp_98 g, fun L _ _ z => ?_⟩⟩
  push_cast
  nlinarith [hC g L z, logHeight_nonneg z.y,
    mul_nonneg (C g (finrank ℚ L)).cast_nonneg (discr_abs_le_lem_22 L),
    g.cast_nonneg (α := ℝ)]

theorem abelian_heights_exists_lem_102 (h : IsLogHeightDiscrFinrankExistsPred26) :
    IsAbelianHeightsExistsPred254 ∧ ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∀ k ≠ 0, ∃ D A, IsFinrankMatrixLePred2 g M d k D A := by
  obtain ⟨M, C, h⟩ := log_height_finrank_exists_lem_18 h
  obtain ⟨D, -, p⟩ := abelian_heights_eq_lem_1450
  exact ⟨core_arithmetic_eq_lem_22790 abelian_heights_exists_lem_2 h, fun g => ⟨_, (h g).1, (h g).2.1, fun d k hk =>
    ⟨_, _, p g _ d k _ _ (h g).1
    (h g).2.1 hk (h g).2.2 fun _ l => Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩⟩

end CoreArithmeticNs2522

end
