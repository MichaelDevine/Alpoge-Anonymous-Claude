import Proofs.PolynomialRings.CSubmoduleAbs18

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.PolynomialRingsNs1618.C
open IntermediateField Set Submodule UniformPoints2.C
open UniformBounds (Box)
open Fintype (card)

theorem abelian_heights_le_lem_14 {n d m B t : ℕ} (constantZero : 0 < B) (t0 : 0 < t) (h : d ≤ n) (h' : m ≤ (d + 3) * B) : 2 * (1 + (n + 1) * (2 * (t + (2 * t + 1) * m * d + 1) + 1)) ≤ 32 * (n + 3) ^ 3 * B * t := by
  obtain ⟨X, hX⟩ : ∃ X, X = (n + 3) * B * (n + 3) * t := ⟨_, rfl⟩
  have a : t ≤ X := hX ▸ Nat.le_mul_of_pos_left t (by positivity)
  have b : (2 * t + 1) * m * d ≤ 3 * X := (Nat.mul_le_mul (Nat.mul_le_mul (show 2 * t + 1 ≤ 3 * t by omega) (h'.trans (Nat.mul_le_mul_right B (Nat.add_le_add_right h 3))))
    (show d ≤ n + 3 by omega)).trans_eq (by rw [hX]; ring)
  have c : (n + 1) * (2 * (t + (2 * t + 1) * m * d + 1) + 1) ≤ (n + 3) * (11 * X) := Nat.mul_le_mul (by omega) (by omega)
  have e : 0 < (n + 3) * X := Nat.mul_pos (by omega) (by omega)
  rw [show 32 * (n + 3) ^ 3 * B * t = 32 * ((n + 3) * X) by rw [hX]; ring]
  rw [show (n + 3) * (11 * X) = 11 * ((n + 3) * X) by ring] at c
  omega

theorem mvpoly_poly_eq_lem (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (matrix_linear_mem_lem_244 : UniformBounds.IsSumExistsPred40) (convex_measure_eq_lem_7024 : UniformPoints2.C.IsConvexMeasureExistsPred56) (artin_galois_prop_lem_2672 : UniformPoints2.C.IsSurjExistsPred4) (fib : UniformPoints2.C.MvpolyPolyIdealStruct148) (matrix_linear_mem_lem_1406 : UniformPoints2.C.MvpolyPolyStruct196) (convexMeasureDef_606 : UniformPoints2.C.CoeffSumStruct2) : UniformPoints2.C.IsMatrixLinearNeZeroPred4 := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E abelianHeightsDef_16 ty artinGaloisDef_1418 _ μ l F _ _ _ _ matrixMatrixDef_222 mvpoly_poly_eq_zero_of_prime_val_lem m0 artin_galois_mem_lem_526 lw d B t w N diffOnDiffProdDef mvpolyPolyIdealDef_142 deriv_norm_integral_le_lem_2 constantZero hp polynomial_rings_lt_lem_158 wt artin_galois_eq_lem_2998
  have mul := fun c c' => ((convex_measure_eq_lem_7024 k K M σ z D y E abelianHeightsDef_16 ty artinGaloisDef_1418 μ l artin_galois_mem_lem_526 lw).1 c c').2
  replace artin_galois_prop_lem_2672 := fun (F : Type) [Field F] [Algebra k F] [Algebra F M] [IsScalarTower k F M] => artin_galois_prop_lem_2672 k K M σ z D y E abelianHeightsDef_16 ty artinGaloisDef_1418 μ l F matrixMatrixDef_222 mvpoly_poly_eq_zero_of_prime_val_lem m0 artin_galois_mem_lem_526 lw
  have mono : ∀ c c', c ≤ c' → CoreArithmeticAttributeNs D μ y c ≤ CoreArithmeticAttributeNs D μ y c' := fun c c' h => span_mono fun f ⟨a, p, q⟩ => ⟨a, p.trans h, q⟩
  have tensorPower : ∀ c j, CoreArithmeticAttributeNs D μ y c ^ (j + 1) ≤ CoreArithmeticAttributeNs D μ y ((j + 1) * c) := fun c j => by
    induction j with
    | zero => rw [zero_add, pow_one, one_mul]
    | succ j ih =>
      rw [pow_succ, add_one_mul (j + 1)]
      exact (mul_le_mul' ih le_rfl).trans (mul _ _)
  have up : ∀ (F : Type) [Field F] [Algebra k F] [Algebra F M] [IsScalarTower k F M] (U U' : Submodule k M) N, U ≤ U' → Box k F (U : Set M) N → Box k F (U' : Set M) N :=
    fun F _ _ _ _ U U' N h b => ((matrix_linear_mem_lem_244 k F M U N).2 b).2.1 1 one_ne_zero _ fun u m => (one_mul u).symm ▸ h m
  have sc : ∀ (F : Type) [Field F] [Algebra k F] [Algebra F M] [IsScalarTower k F M] (c c' N N' j : ℕ), 0 < j → N' ≤ j * N → j * c ≤ c' → Box k F (CoreArithmeticAttributeNs D μ y c : Set M) N →
      Box k F (CoreArithmeticAttributeNs D μ y c' : Set M) N' := fun F _ _ _ _ c c' N N' j ideal_zmod_eventually_lem h h' b => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ideal_zmod_eventually_lem.ne'
    exact up F _ _ N' ((tensorPower c j).trans (mono _ _ h')) (((matrix_linear_mem_lem_244 k F M _ N).2 b).1 _ N' h)
  have t0 : 0 < t := Nat.pos_of_ne_zero fun e => by rw [e, zero_mul] at wt; omega
  obtain ⟨c1, c2⟩ := artin_galois_prop_lem_2672 F (2 * t) w polynomial_rings_lt_lem_158 (sc F w _ N _ (2 * t) (by omega) (by rw [mul_assoc]; omega) le_rfl artin_galois_eq_lem_2998)
  rcases d with _ | d
  · have : Algebra.IsAlgebraic F M := trdeg_eq_zero_iff.1 (mvpolyPolyIdealDef_142.trans Nat.cast_zero)
    obtain ⟨m, a, b⟩ := matrix_linear_mem_lem_1406 k K M σ z D y E abelianHeightsDef_16 ty artinGaloisDef_1418 μ _ m0 (c1 fun a => IntermediateField.mem_bot.1 (diffOnDiffProdDef a (this.isAlgebraic a)))
    exact ⟨m, a.trans (le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) 1)) (abelian_heights_le_lem_14 (d := 0) (m := 0) constantZero t0 deriv_norm_integral_le_lem_2 (Nat.zero_le _))), b⟩
  obtain ⟨w₀, q, b, f, m, p0, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := fib k K M σ z D y E abelianHeightsDef_16 ty artinGaloisDef_1418 μ l F matrixMatrixDef_222 mvpoly_poly_eq_zero_of_prime_val_lem m0 artin_galois_mem_lem_526 lw d B (hp d rfl) deriv_norm_integral_le_lem_2 mvpolyPolyIdealDef_142
  obtain ⟨w', c2⟩ := c2 _ _ b f w₀ m p0 p2 matrix_linear_le_lem_512
  obtain ⟨θ, core_arithmetic_exists_lem_50, c2⟩ := c2 ((d + 1) * (w' + 1))
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have fg : UniformBounds.ArtinGaloisNs F M := artinGaloisDef_1418.fg.imp fun S h => adjoin_eq_top_of_adjoin_eq_top k h
  obtain ⟨D', mvpolyPolyDerivDef_68, -⟩ := (matrixLinearDef_1116 F M fg _ f core_arithmetic_ne_zero_lem_70).1
  have mvpoly_poly_eq_lem_1986 := convexMeasureDef_606 F M fg _ f D' mvpolyPolyDerivDef_68 (w * (w' + 1)) _ θ core_arithmetic_exists_lem_50 (by rwa [Fintype.card_fin, mul_left_comm])
  have polynomial_rings_eq_lem_4406 := sc F w (t * (w' + 1) * w) N (w * (w' + 1)) (t * (w' + 1)) (by positivity) ((Nat.mul_le_mul_right _ wt).trans_eq (mul_right_comm _ _ _)) le_rfl artin_galois_eq_lem_2998
  have polynomial_rings_eq_lem_3516 := up M _ _ _ (mul _ _) (((matrix_linear_mem_lem_244 k F M _ _).2 polynomial_rings_eq_lem_4406).2.2 M _ mvpoly_poly_eq_lem_1986)
  have e : w' ≤ w * (w' + 1) := (Nat.le_succ w').trans (Nat.le_mul_of_pos_left _ polynomial_rings_lt_lem_158)
  obtain ⟨m', a, c⟩ := matrix_linear_mem_lem_1406 k K M σ z D y E abelianHeightsDef_16 ty artinGaloisDef_1418 μ _ m0 ((artin_galois_prop_lem_2672 M (2 * (t + (2 * t + 1) * m * (d + 1) + 1)) (w * (w' + 1)) (by positivity)
    (sc M _ _ _ _ 2 two_pos le_rfl ((Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.add_le_add_left e _) _)).trans_eq (by ring)) polynomial_rings_eq_lem_3516)).1 Function.surjective_id)
  exact ⟨m', a.trans (abelian_heights_le_lem_14 constantZero t0 deriv_norm_integral_le_lem_2 p1), c⟩
end UniformPoints2.PolynomialRingsNs1618.C
