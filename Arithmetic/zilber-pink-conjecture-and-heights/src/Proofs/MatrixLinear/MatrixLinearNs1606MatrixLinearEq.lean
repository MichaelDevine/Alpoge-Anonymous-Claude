import Proofs.LinearRecurrence.BAbsLe1792
import Proofs.MatrixLinear.MatrixLinearNs1756NormLePred22

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.MatrixLinearNs1606
open Polynomial Matrix PureShimura.L
open PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878)
variable {n : ℕ} {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ}
theorem matrix_linear_eq_lem_5628 : PureShimuraBounds.PolynomialRingsNs78.artinGaloisDef_426 := by
  intro D submoduleAbsDef_18 abs_lt_lem_418 sz ⟨c, _, E⟩
  have := sz.1
  obtain ⟨s, _, hs⟩ : ∃ s ≤ submoduleAbsDef_18, ∀ p : Fin D.n × Fin D.n × Fin D.n, (D.L.c p.1 p.2.1 p.2.2).natAbs ≤ s := ⟨submoduleAbsDef_18, le_rfl, fun p => sz.2 _ _ _⟩
  obtain ⟨c', matrixLinearDef_486, b⟩ := PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_5628 (C (c + 1) * ((C D.n * (C D.n * (X * C s)) + 2) ^ c * (C D.n * (C D.n * (X * C s)) + 1) ^ c) +
    (C (c + 1) * ((C D.n * (X + 1) + 2) ^ c * C ((c + 1) ^ c))) ^ 2)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at b matrixLinearDef_486
  refine ⟨c', matrixLinearDef_486.trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418), fun x hx a B H => ?_⟩
  have witt_subspace_eq_lem_336 : ad D.L ℚ (submoduleDef_248 a) = matrixMatrixDef_106 (ad D.L ℤ a) := (MatrixLinearNs826.ArtinGaloisNs2478.matrix_sum_eq_lem_132 (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (submoduleDef_248 a)).map (Rat.cast : ℚ → ℂ) = (ad D.L ℤ a).map (Int.castRingHom ℂ) :=
    witt_subspace_eq_lem_336 ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := coreArithmeticDef_62 (ad D.L ℤ a)
  replace E := fun (t : ℕ) (k : ∀ (μ : ℂ) v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v = μ • v → v ≠ 0 → ‖μ‖ ≤ t) =>
    E _ t s1 s2 fun μ m => ⟨(witt_subspace_eq_lem_2272 μ m).1, by
      obtain rfl | ⟨v, z, e | e⟩ := m
      exacts [by simp, k μ v e z, norm_neg μ ▸ k _ v (by rw [neg_smul, ← e, neg_mulVec, neg_neg]) z], (witt_subspace_eq_lem_2272 μ m).2⟩
  have I := fun {t P q m z₀} (u : MatrixLinearNs2538 c t (IsMultiplicativeSpectrumPoint ((ad D.L ℤ a).map (Int.castRingHom ℂ))) P q m z₀) (w : ℚ) (n : aeval w q ≠ 0) =>
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 n
    have k : aeval (0 : ℂ) (core_arithmetic_eq_lem_4396 P q w) = 1 := by rw [(polynomial_rings_eq_lem_6110 P q w 0).1, u.zero (.inl rfl), ← (polynomial_rings_eq_lem_6110 P q w 0).2, inv_mul_cancel₀ n']
    And.intro k (prime_spectrum_ideal_norm_ideal_le_lem_2 hx H hA k fun μ m ν m' l => by
      have := congrArg (eval (w : ℂ)) (u.mul μ m ν m' l)
      rw [eval_mul, eval_mul, ← (polynomial_rings_eq_lem_6110 P q w 0).2] at this
      rw [(polynomial_rings_eq_lem_6110 P q w _).1, (polynomial_rings_eq_lem_6110 P q w _).1, (polynomial_rings_eq_lem_6110 P q w _).1, mul_mul_mul_comm, ← this]
      field_simp)
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have t : ∀ i j, |ad D.L ℤ a i j| ≤ (D.n * (B * s) : ℕ) := fun i j => by
      rw [ad, Matrix.sum_apply]
      exact MatrixLinearNs806.MatrixLinearNs1450.IsMvpolyPolyCardExistsPred10 k fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (l, i, j)))
    obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (D.n * (B * s))) fun μ v e z => (norm_le_lem_992 (fun i j => (Complex.norm_intCast _).trans_le
      (by exact_mod_cast t i j)) e z).trans_eq (Nat.cast_mul _ _).symm
    obtain ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, -, h_lt_hyp_1872, -⟩ := u.sz
    have l := le_self_add.trans (b B)
    have l1 := (Nat.le_succ c).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans l)
    have J : ∀ (l : ℕ) (M : CoreArithmeticNs1920 D.n ℤ), (∀ μ ∈ IsMultiplicativeSpectrumPoint ((ad D.L ℤ a).map (Int.castRingHom ℂ)), ∀ v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v =
        μ • v → (ev P μ).coeff l • v = M.map (Int.castRingHom ℂ) *ᵥ v) → (aeval ((ad D.L ℤ a).map C) P).map (·.coeff l) = M :=
      fun l M e => map_injective (Int.castRingHom ℂ).injective_int (ex hx H hA fun μ m _ v k => (coeff_eq_lem_556 P l k).trans (e μ m v k))
    refine ⟨aeval ((ad D.L ℤ a).map C) P, q, m, ⟨u4, h_lt_hyp_1872, ?_⟩, ⟨J 0 _ fun μ m v k => ?_, J 1 _ fun μ m v k => ?_⟩, fun w n => ?_⟩
    · rintro _ (rfl | ⟨i, rfl⟩)
      · exact ⟨wittMvpolyPolyDef_84.1.trans l1, fun i => (wittMvpolyPolyDef_84.2 i).trans (Int.ofNat_le.2 (((Nat.le_mul_of_pos_right _ (by positivity)).trans
          (Nat.le_mul_of_pos_left _ c.succ_pos)).trans l))⟩
      · exact (coeff_nat_deg_abs_le_lem_12 u1 core_arithmetic_eq_lem_20322 t i.1 i.2).imp l1.trans' fun e i => (e i).trans (Int.ofNat_le.2 l)
    · rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.mvpoly_poly_ideal_eq_zero_lem_10 μ m).1,
        Int.cast_smul_eq_zsmul]
    · rw [← RingHom.mapMatrix_apply, map_add, map_zsmul, map_zsmul, RingHom.map_one, add_mulVec, smul_mulVec, smul_mulVec,
        one_mulVec, RingHom.mapMatrix_apply, k, (u.mvpoly_poly_ideal_eq_zero_lem_10 μ m).2]
      module
    · rw [← linearRecurrenceDef_156, ← witt_subspace_eq_lem_336]
      exact ⟨(I u w n).2.1, aeval_mem_adjoin_singleton ℚ _, (I u w n).2.2.2⟩
  obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (B + 1)) fun μ v e z => (norm_le_of_abs_lem_18 (t := B) (matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 hx)) (sum_eq_lem_62 hx H) (by
    rw [← matrix_linear_eq_lem_12614, show matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) = (a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ a : ℤ) by
      simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248, matrix_linear_mem_lem_2370, mulVec, dotProduct]]
    exact_mod_cast k) (by
      rw [matrix_eq_lem_2154, ← e, ← hA]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _)) z).trans_eq (by push_cast; rfl)
  obtain ⟨-, -, wittMvpolyPolyDef_84, -, u4, -, h_lt_hyp_1872⟩ := u.sz
  have e : ∀ p : ℤ[X], aeval (z₀ : ℚ) p = (p.eval (z₀ : ℤ) : ℤ) := fun p => aeval_algebraMap_apply_eq_algebraMap_eval (z₀ : ℤ) p
  have n : aeval (z₀ : ℚ) q ≠ 0 := e q ▸ Int.cast_ne_zero.2 h_lt_hyp_1872
  obtain ⟨i0, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670⟩ := I u _ n
  have d : ∀ M : CoreArithmeticNs1920 D.n ℤ, matrixMatrixDef_106 (q.eval (z₀ : ℤ) • (aeval (M.map C) P).map (eval (z₀ : ℤ))) =
      (((q.eval (z₀ : ℤ)).natAbs ^ 2 : ℕ) : ℚ) • aeval (matrixMatrixDef_106 M) (core_arithmetic_eq_lem_4396 P q z₀) := fun M => by
    rw [linearRecurrenceDef_156, smul_smul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, ← e, sq, mul_inv_cancel_right₀ n]
    exact Matrix.ext fun i j => by simp only [matrixMatrixDef_106, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, e]
  refine ⟨_, (q.eval (z₀ : ℤ)).natAbs ^ 2, (Nat.pow_le_pow_left (Int.ofNat_le.1 ?_) 2).trans (le_add_self.trans (b B)), core_arithmetic_le_lem_4728.2.2,
    ⟨pow_pos (Int.natAbs_pos.2 h_lt_hyp_1872) 2, (isUnit_det_of_right_inverse core_arithmetic_le_lem_2850).ne_zero, _, _, witt_subspace_eq_lem_336 ▸ d _, (d (-ad D.L ℤ a)).trans (by
      rw [inv_eq_right_inv core_arithmetic_le_lem_2850, witt_subspace_eq_lem_336, matrixMatrixDef_106, Matrix.map_neg _ Int.cast_neg]; rfl)⟩, aeval_mem_adjoin_singleton ℚ _,
    fun v => ⟨fun t => ?_, core_arithmetic_le_lem_3670 v⟩⟩
  · rw [Int.natCast_natAbs, eval_eq_sum_range' (Nat.lt_succ_of_le wittMvpolyPolyDef_84.1), Finset.sum_range]
    exact MatrixLinearNs806.MatrixLinearNs1450.IsMvpolyPolyCardExistsPred10 (fun i => wittMvpolyPolyDef_84.2 i) fun i => by
      exact_mod_cast (Nat.pow_le_pow_left (u4.trans c.le_succ) _).trans (Nat.pow_le_pow_right c.succ_pos i.is_le)
  have := s1.to_subtype
  obtain ⟨p, hp⟩ := (exists_eval_eq_iff (fun μ : IsMultiplicativeSpectrumPoint _ => aeval μ.1 (core_arithmetic_eq_lem_4396 P q z₀)) fun μ => μ.1).2 fun μ ν t => u.inj μ.2 ν.2 (by
    simp only [(polynomial_rings_eq_lem_6110 P q z₀ _).1] at t
    exact mul_left_cancel₀ (inv_ne_zero (Rat.cast_ne_zero.2 n)) t)
  have w := matrix_linear_eq_lem_5474 ((MatrixLinearNs826.ArtinGaloisNs2478.matrix_linear_eq_lem_120 (Rat.castHom ℂ) _ v).symm.trans ((congrArg _ t).trans (one_smul ℂ _).symm)) p
  rw [← i0, hp ⟨0, .inl rfl⟩, zero_smul, ex hx H hA (M := aeval ((aeval (ad D.L ℚ (submoduleDef_248 a)) (core_arithmetic_eq_lem_4396 P q z₀)).map
    (Rat.castHom ℂ)) p) (M' := (ad D.L ℚ (submoduleDef_248 a)).map (Rat.castHom ℂ))
    fun μ m _ v k => (matrix_linear_eq_lem_5474 (MatrixLinearNs806.LinearRecurrenceNs98.ev (hA.symm ▸ k) _) p).trans (by rw [hp ⟨μ, m⟩, ← k, ← hA]; rfl), ← MatrixLinearNs826.ArtinGaloisNs2478.matrix_linear_eq_lem_120] at w
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun w i)
end PureShimura.PolynomialRingsNs606.MatrixLinearNs1606
namespace PureShimura.PolynomialRingsNs606.MatrixLinearNs1756
open Matrix Polynomial PureShimura.L PureShimura.PolynomialRingsNs606.MatrixLinearNs1606
open CoreArithmeticNs2568 (MatrixLinearNs932)
open CoreArithmeticNs2568.MatrixLinearNs1282 (matrix_linear_eq_lem_120 val_eq_lem_8 artin_galois_mem_lem_416 artin_galois_eq_zero_lem submodule_iff_lem_192 submodule_le_lem_38 convex_measure_le_lem_1734 matrix_linear_eq_lem_12932)
open PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878)
variable {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ}
theorem matrix_linear_exists_lem_790 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (D : PolynomialRingsNs280) (_ : D.n ≤ submoduleAbsDef_18) (el : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_2108 (1 + D.n + D.n) c) : ∃ c ≤ PureShimuraBounds.A 12 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 (fun h => abs_exists_lem_342 h D) c := by
  obtain ⟨c, _, E⟩ := el
  obtain ⟨c', matrixLinearDef_486, b⟩ := PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_5628 ((C (c + 1) * ((C D.n * (X + 1) + 2) ^ c * C ((c + 1) ^ c))) ^ 2)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at b matrixLinearDef_486
  refine ⟨c', matrixLinearDef_486.trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418), fun x hx a B H k => ?_⟩
  have witt_subspace_eq_lem_336 : ad D.L ℚ (submoduleDef_248 a) = matrixMatrixDef_106 (ad D.L ℤ a) := (MatrixLinearNs826.ArtinGaloisNs2478.matrix_sum_eq_lem_132 (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (submoduleDef_248 a)).map (Rat.cast : ℚ → ℂ) = (ad D.L ℤ a).map (Int.castRingHom ℂ) :=
    witt_subspace_eq_lem_336 ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := MatrixLinearNs1606.coreArithmeticDef_62 (ad D.L ℤ a)
  replace E := fun (t : ℕ) (k : ∀ (μ : ℂ) v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v = μ • v → v ≠ 0 → ‖μ‖ ≤ t) =>
    E _ t s1 s2 fun μ m => ⟨(witt_subspace_eq_lem_2272 μ m).1, by
      obtain rfl | ⟨v, z, e | e⟩ := m
      exacts [by simp, k μ v e z, norm_neg μ ▸ k _ v (by rw [neg_smul, ← e, neg_mulVec, neg_neg]) z], (witt_subspace_eq_lem_2272 μ m).2⟩
  obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (B + 1)) fun μ v e z => (norm_le_of_abs_lem_18 (t := B) (matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 hx)) (sum_eq_lem_62 hx H) (by
    rw [← matrix_linear_eq_lem_12614, show matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) = (a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ a : ℤ) by
      simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248, matrix_linear_mem_lem_2370, mulVec, dotProduct]]
    exact_mod_cast k) (by
      rw [matrix_eq_lem_2154, ← e, ← hA]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _)) z).trans_eq (by push_cast; rfl)
  obtain ⟨-, -, wittMvpolyPolyDef_84, -, u4, -, h_lt_hyp_1872⟩ := u.sz
  have e : ∀ p : ℤ[X], aeval (z₀ : ℚ) p = (p.eval (z₀ : ℤ) : ℤ) := fun p => aeval_algebraMap_apply_eq_algebraMap_eval (z₀ : ℤ) p
  have n : aeval (z₀ : ℚ) q ≠ 0 := e q ▸ Int.cast_ne_zero.2 h_lt_hyp_1872
  have n' := (Rat.cast_ne_zero (α := ℂ)).2 n
  have i0 : aeval (0 : ℂ) (core_arithmetic_eq_lem_4396 P q z₀) = 1 := by rw [(polynomial_rings_eq_lem_6110 P q z₀ 0).1, u.zero (.inl rfl), ← (polynomial_rings_eq_lem_6110 P q z₀ 0).2, inv_mul_cancel₀ n']
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, -⟩ := prime_spectrum_ideal_norm_ideal_le_lem_2 hx H hA i0 fun μ m ν m' l => by
    have := congrArg (eval ((z₀ : ℚ) : ℂ)) (u.mul μ m ν m' l)
    rw [eval_mul, eval_mul, ← (polynomial_rings_eq_lem_6110 P q z₀ 0).2] at this
    rw [(polynomial_rings_eq_lem_6110 P q z₀ _).1, (polynomial_rings_eq_lem_6110 P q z₀ _).1, (polynomial_rings_eq_lem_6110 P q z₀ _).1, mul_mul_mul_comm, ← this]
    field_simp
  have d : ∀ M : CoreArithmeticNs1920 D.n ℤ, matrixMatrixDef_106 (q.eval (z₀ : ℤ) • (aeval (M.map C) P).map (eval (z₀ : ℤ))) =
      (((q.eval (z₀ : ℤ)).natAbs ^ 2 : ℕ) : ℚ) • aeval (matrixMatrixDef_106 M) (core_arithmetic_eq_lem_4396 P q z₀) := fun M => by
    rw [linearRecurrenceDef_156, smul_smul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, ← e, sq, mul_inv_cancel_right₀ n]
    exact Matrix.ext fun i j => by simp only [matrixMatrixDef_106, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, e]
  refine ⟨_, (q.eval (z₀ : ℤ)).natAbs ^ 2, (Nat.pow_le_pow_left (Int.ofNat_le.1 ?_) 2).trans (b B), core_arithmetic_le_lem_4728.2.2,
    ⟨pow_pos (Int.natAbs_pos.2 h_lt_hyp_1872) 2, (isUnit_det_of_right_inverse core_arithmetic_le_lem_2850).ne_zero, _, _, witt_subspace_eq_lem_336 ▸ d _, (d (-ad D.L ℤ a)).trans (by
      rw [inv_eq_right_inv core_arithmetic_le_lem_2850, witt_subspace_eq_lem_336, matrixMatrixDef_106, Matrix.map_neg _ Int.cast_neg]; rfl)⟩, i0, hA ▸ fun μ m ν m' t => u.inj m m' (by
    simp only [(polynomial_rings_eq_lem_6110 P q z₀ _).1] at t
    exact mul_left_cancel₀ (inv_ne_zero n') t)⟩
  rw [Int.natCast_natAbs, eval_eq_sum_range' (Nat.lt_succ_of_le wittMvpolyPolyDef_84.1), Finset.sum_range]
  exact MatrixLinearNs806.MatrixLinearNs1450.IsMvpolyPolyCardExistsPred10 (fun i => wittMvpolyPolyDef_84.2 i) fun i => by
    exact_mod_cast (Nat.pow_le_pow_left (u4.trans c.le_succ) _).trans (Nat.pow_le_pow_right c.succ_pos i.is_le)
theorem matrix_linear_exists_lem_1060 (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (matrixDef_726 : PureShimuraBounds.MatrixLinearNs2236.IsCoreArithmeticEqPred1726) (D : PolynomialRingsNs280) {submoduleAbsDef_18 : ℕ} (mvpoly_poly_tot_deg_le_lem_236 : PureShimuraBounds.PolynomialRingsNs78.CombinatoricsGraphNs140 D submoduleAbsDef_18) :
    ∃ c ≤ PureShimuraBounds.A 20 submoduleAbsDef_18, ∀ y U (B : ℕ), D.ArtinGaloisNs1668 U y → D.SchemesCurvesNs30 U B → CombinatoricsGraphNs978 D U → ArtinGaloisNs636 D U y ((B + 2) ^ c) := by
  have abs_lt_lem_418 := mvpoly_poly_tot_deg_le_lem_236.matrix_linear_mem_of_mvpoly_poly_lem_134
  have := mvpoly_poly_tot_deg_le_lem_236.sz.1
  have : submoduleAbsDef_18 ≤ submoduleAbsDef_18 := le_rfl
  obtain ⟨c, PP, re, -, artin_galois_le_lem_820, -⟩ := PureShimuraBounds.PolynomialRingsNs78.B.zmodZmodDef mvpoly_poly_tot_deg_le_lem_236.red
  obtain ⟨c1, _, suppCoeffSumDef_2⟩ := mvpoly_poly_tot_deg_le_lem_236.abs_exists_lem_410
  obtain ⟨κ, _, matrixDef_726⟩ : ∃ κ ≤ PureShimuraBounds.A 3 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 (fun h => mvpoly_poly_tot_deg_ne_zero_lem_20 h D) κ := ⟨_, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, matrixDef_726 D⟩
  obtain ⟨s, _, hs⟩ := PureShimuraBounds.PolynomialRingsNs78.B.abs_le_lem_1792 abs_lt_lem_418 mvpoly_poly_tot_deg_le_lem_236.sz
  obtain ⟨e, el, he⟩ := PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_5628 (C D.n * ((C submoduleAbsDef_18 * X ^ 2 + C (D.n + κ) + 2) ^ c1 * (C D.n * (C s *
    (C submoduleAbsDef_18 * X ^ 2 + C (D.n + κ) + 2) ^ c1))))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he el
  refine ⟨e, el.trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418), fun y U B o de IsMatrixLinearLePred76 => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 hγ
  refine abs_le_of_sum_lem lv complex_analytic_eq_lem_634 g o ?_
  replace o := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 g o).1
  replace de := WittSubspaceNs26.matrix_linear_eq_lem_7278 g de
  replace IsMatrixLinearLePred76 : CombinatoricsGraphNs978 D (U.map (submoduleDef_162 γ).mulVecLin) := IsMatrixLinearLePred76.elim fun a h => ⟨_, ⟨a, h.1, rfl⟩, fun b k => by
    have e : artinGaloisDef_1108 ℚ γ *ᵥ artinGaloisDef_1108 ℚ γ⁻¹ *ᵥ b = b := by rw [mulVec_mulVec, (matrix_linear_eq_lem_8980 γ).1, one_mulVec]
    refine ⟨_, h.2 _ ?_, e⟩
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← (matrix_linear_eq_lem_8980 γ).2, ← mulVec_mulVec, MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (matrix_linear_eq_lem_11240 g), e]
    exact (congrArg _ k).trans (mulVec_zero _)⟩
  generalize U.map (submoduleDef_162 γ).mulVecLin = U at o de IsMatrixLinearLePred76
  generalize arithmeticAction γ y = y at o hr
  obtain ⟨G, g1, g2, coreArithmeticDef_2204⟩ := gen core_arithmetic_le_lem_6338 o (IsMatrixLinearLePred76.imp fun a h => ⟨h.1, fun b k => Submodule.mem_sup_left (h.2 b k)⟩)
  rw [sup_of_le_left (IsMatrixLinearLePred76.elim fun a h b k => h.2 b (matrix_linear_iff_lem_1120.1 k a h.1))] at coreArithmeticDef_2204
  obtain ⟨_, ⟨a, m, rfl⟩, h_step_hyp_57066⟩ := BddAbove.exists_isGreatest_of_nonempty (S := (fun a => poly_exists_lem_4 (ad D.L ℂ (IsNormLePred22 a))) '' (U : Set _))
    ⟨D.n, by rintro _ ⟨a, -, rfl⟩; exact ncard_le_of_matrix_lem_4 _⟩ ⟨_, 0, U.zero_mem, rfl⟩
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := matrixDef_726 a
  obtain ⟨t, x, m, p, n, b⟩ := suppCoeffSumDef_2 U y _ _ _ o (artin_galois_le_lem_820 P hP U y B hr o de).1
    ((MvPolynomial.totalDegree_mul G Q).trans (Nat.add_le_add g1 witt_subspace_eq_lem_336)) (IsCoreArithmeticEqPred2 g2 ⟨a, m, core_arithmetic_exists_lem_182⟩)
  rw [map_mul, mul_ne_zero_iff] at n
  replace b : ∀ i, |t i| ≤ ((submoduleAbsDef_18 * B ^ 2 + (D.n + κ) + 2) ^ c1 : ℕ) := fun i => by exact_mod_cast b i
  exact ⟨t, x, m, p, (MatrixLinearNs806.MatrixLinearNs1450.IsMvpolyPolyCardExistsPred10 b fun i => MatrixLinearNs806.MatrixLinearNs1450.IsMvpolyPolyCardExistsPred10 (fun j => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b).trans
    (Int.ofNat_le.2 (he B)), coreArithmeticDef_2204 _ p.1 n.1, fun a' m' => (h_step_hyp_57066 ⟨a', m', rfl⟩).trans (matrix_linear_ne_zero_lem_334 _ n.2)⟩
theorem matrix_linear_eq_lem_11940 (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (polynomial_rings_eq_lem_3886 : ArtinGaloisNs896.IsArtinGaloisEqZeroPred) : PureShimuraBounds.PolynomialRingsNs78.IsMatrixLinearExistsPred306 := by
  intro matrixDef_726 D submoduleAbsDef_18 mvpoly_poly_tot_deg_le_lem_236 sum_eq_lem_1098
  have abs_lt_lem_418 := mvpoly_poly_tot_deg_le_lem_236.matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨c, _, h⟩ := matrix_linear_exists_lem_1060 lv core_arithmetic_le_lem_6338 complex_analytic_eq_lem_634 matrixDef_726 D mvpoly_poly_tot_deg_le_lem_236
  obtain ⟨c', _, el⟩ := matrix_linear_exists_lem_790 abs_lt_lem_418 D mvpoly_poly_tot_deg_le_lem_236.sz.1 sum_eq_lem_1098
  refine ⟨(c + 2) * c', by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun y U B am de IsMatrixLinearLePred76 => ?_⟩
  obtain ⟨t, x, m, p, b, k, l⟩ := h y U B (abelian_heights_eq_lem_404 am) de IsMatrixLinearLePred76
  obtain ⟨P, N, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := el x m.1 t _ (MatrixLinearNs806.MatrixLinearNs160.mvpoly_poly_coeff_ne_zero_lem_2 p) b
  rw [MatrixLinearNs806.MatrixLinearNs946] at p
  generalize submoduleDef_248 t = t at *
  obtain ⟨𝔱, e, h_step_hyp_8114⟩ : ∃ 𝔱 : MatrixLinearNs1520 D.n, 𝔱 = LinearMap.ker (ad D.L ℚ t).mulVecLin ∧ ∀ a, a ∈ 𝔱 ↔ ad D.L ℚ t *ᵥ a = 0 := ⟨_, rfl, fun _ => Iff.rfl⟩
  have A (a) : (ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) = ad D.L ℂ (IsNormLePred22 a) := val_eq_lem_8 (Rat.castHom ℂ) a
  have tt : t ∈ 𝔱 := (h_step_hyp_8114 t).2 (matrix_linear_eq_zero_lem_986 t)
  have hd (a) (q : a ∈ 𝔱) : MatrixLinearNs806.CoreArithmeticNs3214 D x a := p.2 a (k a ((h_step_hyp_8114 a).1 q)) (by rw [matrix_eq_lem_1910, (h_step_hyp_8114 a).1 q, neg_zero])
  have matrix_linear_ne_zero_lem_350 (s) : s ∈ core_arithmetic_le_lem 𝔱 ↔ ad D.L ℂ (IsNormLePred22 t) *ᵥ s = 0 := ⟨fun q => submodule_le_lem_38 (V := LinearMap.ker (ad D.L ℂ (IsNormLePred22 t)).mulVecLin) (fun a q =>
    show ad D.L ℂ (IsNormLePred22 t) *ᵥ IsNormLePred22 a = 0 by rw [← val_eq_lem_8, ← matrix_linear_eq_lem_120, (h_step_hyp_8114 a).1 q, artin_galois_eq_zero_lem]) q, fun q => convex_measure_iff_lem_52.2 fun φ => (h_step_hyp_8114 _).2 (funext fun i => by
      simpa [← A, mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun q i))⟩
  have dg (a) (q : a ∈ 𝔱) := matrix_linear_eq_zero_of_det_lem (B := ad D.L ℂ (IsNormLePred22 a)) fun M z => ex m.1 (hd a q) (A a) fun μ _ _ v w => (z μ v w).trans (zero_mulVec v).symm
  have cm (a) (q : a ∈ 𝔱) : ad D.L ℂ (IsNormLePred22 t) * ad D.L ℂ (IsNormLePred22 a) = ad D.L ℂ (IsNormLePred22 a) * ad D.L ℂ (IsNormLePred22 t) :=
    sub_eq_zero.1 (by rw [← matrix_linear_eq_lem_4996, (matrix_linear_ne_zero_lem_350 _).1 (submodule_iff_lem_192.2 q), sum_eq_zero_lem_176])
  have on (a) (q : a ∈ 𝔱) := mvpoly_poly_eq_lem (cm a q) fun s => by
    rw [← matrix_linear_eq_zero_lem_1314, ← matrix_linear_eq_lem_7480, show IsNormLePred22 t + (s : ℂ) • IsNormLePred22 a = IsNormLePred22 (t + s • a) from funext fun i => by simp]
    exact l _ (add_mem p.1 (U.smul_mem s (k a ((h_step_hyp_8114 a).1 q))))
  have matrixLinearDef_184 (a) (q : a ∈ 𝔱) : ∀ s ∈ core_arithmetic_le_lem 𝔱, ad D.L ℂ (IsNormLePred22 a) *ᵥ s = 0 := dg a q _ (fun s w => (matrix_linear_ne_zero_lem_350 _).2 (by
      rw [mulVec_mulVec, cm a q, ← mulVec_mulVec, (matrix_linear_ne_zero_lem_350 s).1 w, mulVec_zero])) fun ν v w z r => by
    by_cases a0 : IsNormLePred22 a = 0
    · rw [a0, sum_eq_zero_lem_176, zero_mulVec] at r; exact (smul_eq_zero_iff_left z).1 r.symm
    · exact congrArg Prod.snd (on a q (x₁ := (0, ν)) (x₂ := (0, 0)) ⟨v, z, ((matrix_linear_ne_zero_lem_350 v).1 w).trans (zero_smul ℂ v).symm, r⟩
        ⟨_, a0, ((matrix_linear_ne_zero_lem_350 _).1 (submodule_iff_lem_192.2 q)).trans (zero_smul ℂ _).symm, (matrix_linear_eq_zero_lem_986 _).trans (zero_smul ℂ _).symm⟩ rfl)
  obtain ⟨R⟩ := polynomial_rings_eq_lem_3886 _ D.L ℂ (core_arithmetic_le_lem 𝔱) ⟨_, D.mem⟩ (fun s w => submodule_le_lem_38 (V := LinearMap.ker (ad D.L ℂ s).mulVecLin) fun a q =>
    show ad D.L ℂ s *ᵥ IsNormLePred22 a = 0 by rw [matrix_eq_lem_1910, matrixLinearDef_184 a q s w, neg_zero]) fun s w => (matrix_linear_ne_zero_lem_350 s).2 (dg t tt ((core_arithmetic_le_lem 𝔱).comap (ad D.L ℂ (IsNormLePred22 t)).mulVecLin)
      (fun u r => show ad D.L ℂ (IsNormLePred22 t) *ᵥ ad D.L ℂ (IsNormLePred22 t) *ᵥ u ∈ core_arithmetic_le_lem 𝔱 by rw [(matrix_linear_ne_zero_lem_350 (ad D.L ℂ (IsNormLePred22 t) *ᵥ u)).1 r]; exact zero_mem _) (fun ν v r z q => by
        have := (matrix_linear_ne_zero_lem_350 (ad D.L ℂ (IsNormLePred22 t) *ᵥ v)).1 r
        rw [q, mulVec_smul, q, smul_smul] at this
        exact mul_self_eq_zero.1 ((smul_eq_zero_iff_left z).1 this)) s
      ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 w _) (submodule_iff_lem_192.2 tt)))
  have complexAnalyticDef_58 (a) (q : a ∈ 𝔱) (j) := ((R.norm_le_of_matrix_abs_lem_2 _ (submodule_iff_lem_192.2 q)).2 j).1
  have bi : Function.Injective fun o : Option (Fin R.m) => aeval (o.elim 0 (R.α · (IsNormLePred22 t))) P := by
    have z (j) : R.α j (IsNormLePred22 t) ≠ 0 := fun z => (R.matrix_linear_iff_of_submodule_lem_24 j).1 ((R.matrix_linear_iff_of_submodule_lem_24 j).2.1.symm.trans ((R.matrix_linear_iff_of_submodule_lem_24 j).2.2.2 _ ((matrix_linear_ne_zero_lem_350 _).2 (by
      rw [complexAnalyticDef_58 t tt, z, zero_smul]))))
    have s (o : Option (Fin R.m)) : o.elim 0 (R.α · (IsNormLePred22 t)) ∈ IsMultiplicativeSpectrumPoint ((ad D.L ℚ t).map (Rat.cast : ℚ → ℂ)) := by
      cases o with
      | none => exact .inl rfl
      | some j => exact .inr ⟨_, (R.matrix_linear_iff_of_submodule_lem_24 j).1, .inl (A t ▸ complexAnalyticDef_58 t tt j)⟩
    rintro (_ | i) (_ | j) q <;> replace q := polynomial_rings_le_lem_1756 (s _) (s _) q
    exacts [rfl, absurd q.symm (z j), absurd q (z i), congrArg some (R.inj i j (submodule_le_lem_38 (V := LinearMap.eqLocus (R.α i) (R.α j)) fun a w =>
      congrArg Prod.snd (on a w (x₁ := (_, _)) (x₂ := (_, _)) ⟨_, (R.matrix_linear_iff_of_submodule_lem_24 i).1, complexAnalyticDef_58 t tt i, complexAnalyticDef_58 a w i⟩ ⟨_, (R.matrix_linear_iff_of_submodule_lem_24 j).1, complexAnalyticDef_58 t tt j, complexAnalyticDef_58 a w j⟩ q)))]
  have d0 (s) (w : s ∈ core_arithmetic_le_lem 𝔱) := MatrixLinearNs806.LinearRecurrenceNs98.ev (A := ad D.L ℚ t) (μ := 0) (A t ▸ ((matrix_linear_ne_zero_lem_350 s).1 w).trans (zero_smul ℂ s).symm) P
  have d1 (j) := MatrixLinearNs806.LinearRecurrenceNs98.ev (A := ad D.L ℚ t) (A t ▸ complexAnalyticDef_58 t tt j) P
  generalize aeval (ad D.L ℚ t) P = δ at *
  have IsMvpolyPolyCoeffNeZeroPred {μ : ℂ} {v} (z : v ≠ 0) (q : δ.map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v) : aeval μ (minpoly ℚ δ) = 0 := by
    have := MatrixLinearNs806.LinearRecurrenceNs98.ev q (minpoly ℚ δ)
    rw [minpoly.aeval, Matrix.map_zero _ Rat.cast_zero, zero_mulVec] at this
    exact (smul_eq_zero_iff_left z).1 this.symm
  have us : U ≤ coreArithmeticDef_62 D U := fun a q => Submodule.subset_span ⟨1, fun z => Commute.one_left _, a, q, (one_mulVec a).symm⟩
  have h_mem_hyp_1832 : 𝔱 ≤ U := fun a q => k a ((h_step_hyp_8114 a).1 q)
  refine ⟨x, 𝔱, δ, ⟨⟨⟨m.1, e ▸ MatrixLinearNs826.ArtinGaloisNs2478.card_eq_lem_12.1, e ▸ MatrixLinearNs826.ArtinGaloisNs2478.card_eq_lem_12.2 x (hd t tt)⟩, le_antisymm (fun a q => (h_step_hyp_8114 a).2 (matrix_linear_iff_lem_1120.1 q t tt))
    fun a q => matrix_linear_iff_lem_1120.2 fun s w => artin_galois_mem_lem_416 (Rat.castHom ℂ) (by rw [matrix_linear_eq_lem_120, val_eq_lem_8, matrixLinearDef_184 s w _ (submodule_iff_lem_192.2 q), artin_galois_eq_zero_lem]), fun a => ⟨fun q =>
      artin_galois_mem_lem_416 (Rat.castHom ℂ) ((matrix_linear_eq_lem_120 _ _ _).trans ((d0 _ (submodule_iff_lem_192.2 q)).trans (by rw [polynomial_rings_le_lem_1608, one_smul]))), fun q => submodule_iff_lem_192.1 (convex_measure_le_lem_1734 R le_rfl fun j =>
        .inl ?_)⟩⟩, ⟨polynomial_rings_not_lem_24, ⟨N, CoreArithmeticNs2568.MatrixLinearNs1282.tensorPower le_rfl n1, convexMeasureDef_106⟩, sum_exists_lem_6 fun r q => CoreArithmeticNs2568.MatrixLinearNs1282.matrix_iff_lem_90 (Rat.castHom ℂ) ?_, (artinGaloisDef_56 R).trans (Nat.add_le_add_right ?_ _)⟩,
    ⟨m.1, matrix_linear_iff_lem_238.2 us m.2⟩, h_mem_hyp_1832.trans (us.trans le_sup_left)⟩, h_mem_hyp_1832⟩
  · have s : R.π j * δ.map (Rat.cast : ℚ → ℂ) = aeval (R.α j (IsNormLePred22 t)) P • R.π j := matrix_linear_eq_lem_12932 R (fun s w => by
      rw [← mulVec_mulVec, d0 s w, mulVec_smul, smul_mulVec, (R.matrix_linear_iff_of_submodule_lem_24 j).2.2.2 s w, smul_zero, smul_zero]) fun i => by
        rw [← mulVec_mulVec, d1, mulVec_smul, smul_mulVec]
        by_cases w : j = i
        · rw [w]
        · rw [(R.matrix_linear_iff_of_submodule_lem_24 i).2.2.1 j w, smul_zero, smul_zero]
    have := congrArg (R.π j *ᵥ Rat.castHom ℂ ∘ ·) q
    simp only [matrix_linear_eq_lem_120, mulVec_mulVec] at this
    rw [Rat.coe_castHom, s, smul_mulVec] at this
    exact by_contra fun z => Option.some_ne_none j (bi ((smul_left_injective ℂ z (this.trans (one_smul _ _).symm)).trans polynomial_rings_le_lem_1608.symm))
  · have w {μ : ℂ} {v} (s : δ.map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v) : (aeval δ r).map (Rat.cast : ℚ → ℂ) *ᵥ v = (0 : CoreArithmeticNs1920 D.n ℂ) *ᵥ v := by
      rw [MatrixLinearNs806.LinearRecurrenceNs98.ev s, zero_mulVec]; exact smul_eq_zero.2 (or_iff_not_imp_right.2 fun z => q _ (IsMvpolyPolyCoeffNeZeroPred z s))
    rw [CoreArithmeticNs2568.MatrixLinearNs1282.matrix_abs_lt_lem_2]
    exact matrix_linear_eq_lem_12932 R (fun s u => w (d0 s u)) fun j => w (d1 j)
  · refine (Nat.eq_zero_or_pos _).elim (fun z => z.trans_le (Nat.zero_le _)) fun z => Nat.le_sub_one_of_lt ?_
    simpa using deg_ne_lem (minpoly.ne_zero_of_finite ℚ δ) bi fun o => by
      cases o with
      | none => exact IsMvpolyPolyCoeffNeZeroPred (fun q => by simpa [q, (R.co _).2.1] using ((R.co ⟨0, z⟩).2.2 ⟨0, z⟩).1) (d0 _ (R.co ⟨0, z⟩).1)
      | some j => exact IsMvpolyPolyCoeffNeZeroPred (R.matrix_linear_iff_of_submodule_lem_24 j).1 (d1 j)
end PureShimura.PolynomialRingsNs606.MatrixLinearNs1756
