import Proofs.CoreArithmetic.CoreArithmeticNs1734Mul
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734DetAbsIff
import Proofs.ArtinGalois.CoreArithmeticNs1734ArtinGaloisMem
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280 PureShimura.L
open PolynomialRingsNs1684 (ConvexMeasureSitesNs CoreArithmeticNs3878 matrixMatrixDef_106)
section
variable {p n N N' : ℕ} {Lt : MatrixMatrixSumStruct n} {q : primeDef_186 p} {c c' : ℤ} {h : IsPolynomialRingsEqPred490 n ℚ_[q.1.1]} {τ τ' g : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)}
end
theorem core_arithmetic_le_lem_4484 (A mvpoly_poly_eq_lem_1628 n : ℕ) : PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 A).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 mvpoly_poly_eq_lem_1628).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 n))) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun c => ∀ Z i j k : ℕ, 3 ≤ Z → i ≤ (3 * Z) ^ mvpoly_poly_eq_lem_1628 → j ≤ (3 * Z) ^ mvpoly_poly_eq_lem_1628 → k ≤ n →
    Le Z (A * (i + j) + k : ℕ) c :=
  ⟨_, fun Z i j k z a b d =>
    have matrix_linear_ne_zero_lem_38 : (2 : ℝ) ≤ Z := by exact_mod_cast (by omega : 2 ≤ Z)
    have t := ((Le.c matrix_linear_ne_zero_lem_38 3).val_iff_lem_8 (j := 1) ⟨matrix_linear_ne_zero_lem_38, Z.cast_nonneg, (pow_one _).ge⟩).polynomial_rings_exists_of_coeff_lem_6 mvpoly_poly_eq_lem_1628
    ((Le.c matrix_linear_ne_zero_lem_38 A).val_iff_lem_8 ((t.polynomial_rings_eq_lem_2 a).sum_le_lem_288 (t.polynomial_rings_eq_lem_2 b))).sum_le_lem_288 ((Le.c matrix_linear_ne_zero_lem_38 n).polynomial_rings_eq_lem_2 d)⟩
variable {D : PolynomialRingsNs280}
theorem core_arithmetic_prop_lem_482 (grp : IsPrimeCoprimeAbsExistsPred2) (sum_eq_lem_2258 : IsArtinGaloisMemPred10) (red : IsCoreArithmeticExistsPred260) (rat : IsArtinGaloisIffPred130) (sum_le_of_card_lem_18 : IsCardExistsPred70) (core_arithmetic_eq_lem_9378 : IsArtinGaloisEqPred1062) (keep : IsMatrixLinearEqPred856) (sum_iff_lem_44 : IsMatrixLinearEqPred1402) (matrixLinearDef_900 : IsPrimeNormIffPred) (finrank_le_of_nat_deg_lem_4 : IsMatrixLinearEqZeroPred48)
    (h_step_hyp_21122 : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) : IsPrimeCoprimeExistsPred := fun D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨cG, hG, grp⟩ := grp D C g IsCoreArithmeticExistsPred526
  obtain ⟨artinGaloisDef_324, hI, sum_eq_lem_2258⟩ := sum_eq_lem_2258 D C g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12938, -, red⟩ := red D C g IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_634, -, rat⟩ := rat D C g IsCoreArithmeticExistsPred526
  obtain ⟨mvpoly_poly_eq_lem_1628, -, sum_le_of_card_lem_18⟩ := sum_le_of_card_lem_18 D C g IsCoreArithmeticExistsPred526
  obtain ⟨polynomial_rings_prop_lem_1164, -, core_arithmetic_eq_lem_9378⟩ := core_arithmetic_eq_lem_9378 D C g IsCoreArithmeticExistsPred526
  obtain ⟨artinGaloisDef_92, IsMvpolyPolyCardExistsPred10⟩ := det_abs_iff_lem_2 D.n
  obtain ⟨matrix_linear_prop_lem_1382, polynomial_rings_exists_lem_690⟩ := core_arithmetic_le_lem_4484 (cG * artinGaloisDef_92) mvpoly_poly_eq_lem_1628 (artinGaloisDef_324 * D.n)
  refine ⟨cG + artinGaloisDef_324 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + mvpoly_poly_eq_lem_1628 + polynomial_rings_prop_lem_1164 + matrix_linear_prop_lem_1382 + 3, by omega, fun p hp e eg hc q P b γ u h2 bs m0 IsSubmoduleAbsExistsPred58 ⟨U₀, a0, matrix_linear_mem_of_mvpoly_poly_lem_134⟩ cg => ?_⟩
  obtain ⟨gp, sub, -, -, tau⟩ := grp p e eg (by omega)
  have gi := gp _ (.inl (.inr rfl))
  obtain ⟨h_mem_hyp_2600, core_arithmetic_eq_lem_20892⟩ := sum_eq_lem_2258 p e eg (by omega)
  obtain ⟨r1, r2, -⟩ := red p e eg (by omega)
  have core_arithmetic_ne_zero_lem_70 : 3 < p := by omega
  have h_zmod_eq_hyp_30 := bs.2.2.2.1
  have u0 : (matrix_linear_mem_lem_2370 D.L ℚ).det ≠ 0 := det_ne_zero_lem_14 D.mem
  have lq : ∀ M, ∀ k ∈ matrix_linear_exists_lem_1216 D p M, MatrixLinearNs1248 ‖(q.1.1 : ℚ_[q.1.1])‖ (polynomial_rings_prop_lem_284 q k - 1) → ∃ a, ad D.L _ a ∈ Algebra.adjoin ℚ_[q.1.1] {polynomial_rings_prop_lem_284 q k} ∧
      ∀ z, ad D.L _ a *ᵥ z = 0 ↔ polynomial_rings_prop_lem_284 q k *ᵥ z = z := fun M k m a => matrixLinearDef_900 D _ _ h2 (core_arithmetic_eq_lem_16864 (core_arithmetic_eq_lem_20892 k m.1).1 q) fun i j => ⟨a i j, by
    rw [inv_eq_right_inv (B := polynomial_rings_prop_lem_284 q k⁻¹) (by rw [← map_mul, K.core_arithmetic_mem_lem_406 core_arithmetic_ne_zero_lem_70 m.1, map_one])]
    exact matrix_linear_iff_lem_100.1 m.2.2 q i j⟩
  have matrix_linear_eq_lem_6312 : ∀ M, ∀ k ∈ matrix_linear_exists_lem_1216 D p M, MatrixLinearNs1248 ‖(M : ℚ_[q.1.1])‖ (polynomial_rings_prop_lem_284 q k - 1) := fun M k m => by
    have := core_arithmetic_iff_lem_1024.1 (norm_le_lem_270.1 m.2.1 q)
    rwa [map_sub, map_one] at this
  obtain ⟨a, a1, a2⟩ := lq 3 γ h_zmod_eq_hyp_30 (core_arithmetic_iff_lem_728 IsSubmoduleAbsExistsPred58 q cg)
  obtain ⟨h, h', z, z', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 a ((core_arithmetic_eq_lem_9378 p e eg (by omega) P b γ bs q).matrix_linear_eventually_lem_2 a1)
    fun x m => abs_mem_lem_300 (matrix_linear_mem_lem_1958 (keep D C _ _ u U₀ m0 a0) IsSubmoduleAbsExistsPred58 q) a1 _ (submodule_mem_lem_30 m)
  have logSuppCoeffDef : ∀ M N, ConvexMeasureSitesNs p M → ∀ θ ∈ MatrixLinearNs806 D p, PolynomialRingsNs6 P (P.core_arithmetic_eq_lem_134 θ) → CoreArithmeticNs2324 N θ → ∀ τ ∈ e.IsAbsExistsPred234, Commute τ γ → Commute τ θ →
      ∃ i ≤ (M * N * p) ^ mvpoly_poly_eq_lem_1628, ∃ j ≤ (M * N * p) ^ mvpoly_poly_eq_lem_1628, i ≠ j ∧ ∃ κ ∈ matrix_linear_exists_lem_1216 D p M, ∃ η ∈ e.IsAbsExistsPred234, η = τ ^ i * κ * τ⁻¹ ^ j ∧ Commute η γ ∧
        Commute η θ ∧ PolynomialRingsNs6 P (P.core_arithmetic_eq_lem_134 η) := fun M N l θ m r d τ m' k k' => by
    have t : ∀ (i : ℕ) {x}, Commute τ x → (τ ^ i)⁻¹ * x * τ ^ i = x := fun i x k => by
      rw [Matrix.mul_assoc, ← (k.pow_left i).eq, ← Matrix.mul_assoc, K.core_arithmetic_mem_lem_1310 core_arithmetic_ne_zero_lem_70 (abs_exists_lem_514 (sub m') i), Matrix.one_mul]
    obtain ⟨i, core_arithmetic_le_lem_4728, j, mvpolyPolyDef_950, ne, κ, h_mem_hyp_2270, h_norm_le_hyp_56, h_norm_le_hyp_86, h_le_hyp_8664, val_fld_1200⟩ := sum_le_of_card_lem_18 p e eg (by omega) M N γ θ ℕ (Finset.range ((M * N * p) ^ mvpoly_poly_eq_lem_1628 + 1))
      (fun _ => P) (τ ^ ·) l (by simp) m fun i _ => ⟨(rat p e eg (by omega) P b γ bs).1, r, abs_exists_lem_514 (sub m') i,
        by rw [t i k]; exact core_arithmetic_exists_lem_1052 core_arithmetic_ne_zero_lem_70 h_zmod_eq_hyp_30, by rwa [t i k']⟩
    exact ⟨i, Finset.mem_range_succ_iff.1 core_arithmetic_le_lem_4728, j, Finset.mem_range_succ_iff.1 mvpolyPolyDef_950, ne, κ, h_mem_hyp_2270, _, h_norm_le_hyp_56, by rw [inv_pow'], h_norm_le_hyp_86, h_le_hyp_8664,
      ((r2 _ _).2 val_fld_1200).1⟩
  have lv : ∀ m, ConvexMeasureSitesNs p (3 * q.1.1 ^ m) := fun m => ⟨Nat.mul_pos three_pos (pow_pos q.1.2.pos m), dvd_mul_right _ _,
    (K.matrix_linear_eq_lem_12938 core_arithmetic_ne_zero_lem_70).mul_left (K.core_arithmetic_eq_of_prime_lem_4 hp.out q m)⟩
  have convexMeasureDef_860 : ∀ x ∈ e.IsAbsExistsPred234, ∀ k : ℕ, x ^ k ∈ e.IsAbsExistsPred234 := fun x m k =>
    Nat.rec (pow_zero x ▸ gi.1) (fun k ih => pow_succ x k ▸ (gi.2 _ ih).2.2 _ m) k
  have core_arithmetic_iff_lem_206 : ∀ τ ∈ e.IsAbsExistsPred234, ∀ j : ℕ, τ⁻¹ ^ j * τ ^ j = 1 := fun τ m j => by rw [inv_pow', K.core_arithmetic_mem_lem_1310 core_arithmetic_ne_zero_lem_70 (abs_exists_lem_514 (sub m) j)]
  have artin_galois_exists_lem_382 : ∀ {i j : ℕ}, i ≠ j → j * (-cG : ℤ) + i * cG ≠ 0 := fun {i j} ne f => ne (by
    have : (cG : ℤ) * i = cG * j := by linarith
    exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.2 hG.ne') this)
  constructor
  · obtain ⟨τ, h_le_hyp_8912, (h_le_hyp_5996 : CoreArithmeticNs1216 D.L q cG h τ)⟩ := tau q h z
    obtain ⟨P₀, w, h_le_hyp_10246, coreArithmeticDef_660⟩ := MatrixLinearNs1434.MatrixLinearStruct10 z
    obtain ⟨r, abelianHeightsDef_526, matrix_linear_le_of_matrix_lem_2⟩ := norm_sum_exists_lem_8 P₀
    obtain ⟨s, s0, bs'⟩ := norm_sum_exists_lem_8 P₀⁻¹
    obtain ⟨m, hm⟩ := small q.1.1 (s * r)
    have norm_sum_eq_lem_28 : ∀ k ∈ matrix_linear_exists_lem_1216 D p (3 * q.1.1 ^ (m + 1)), MatrixLinearNs1248 ‖(q.1.1 : ℚ_[q.1.1])‖ (val_lt_lem_128 (matrix_det_eq_zero_lem_8 h_le_hyp_10246).2 (matrix_det_eq_zero_lem_8 h_le_hyp_10246).1 (polynomial_rings_prop_lem_284 q k) - 1) := fun k f => by
      rw [matrix_linear_eq_lem_10184]
      refine fun i j => ((bs'.mul (fun i j => (matrix_linear_eq_lem_6312 _ k f i j).trans (ideal_dvd_lem_2 q (dvd_mul_left _ _))) s0.le (norm_nonneg _)).mul matrix_linear_le_of_matrix_lem_2
        (by positivity) abelianHeightsDef_526.le i j).trans ?_
      rw [pow_succ, Nat.cast_mul, norm_mul]
      nlinarith [norm_nonneg (q.1.1 : ℚ_[q.1.1])]
    obtain ⟨i, -, j, -, ne, κ, h_mem_hyp_2270, η, h_norm_le_hyp_56, h_norm_le_hyp_86, h_le_hyp_8664, -, val_fld_1200⟩ := logSuppCoeffDef _ 1 (lv (m + 1)) 1 (sub gi.1) (by rw [core_arithmetic_eq_lem_14808]; exact (r1 P bs.IsAnalyticLtPred).1)
      (core_arithmetic_lt_lem_224 one_pos) τ h_le_hyp_8912 (h_le_hyp_5996.matrix_linear_mem_lem_14 z (core_arithmetic_eq_lem_20892 γ h_zmod_eq_hyp_30.1).1 ((a2 h).1 (by rw [matrix_eq_lem_1910, mvpoly_poly_eq_lem_1986, neg_zero]))) (.one_right _)
    have e1 : P₀⁻¹ * polynomial_rings_prop_lem_284 q (τ⁻¹ ^ j) * (polynomial_rings_prop_lem_284 q (τ ^ j) * P₀) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ P₀, ← map_mul, core_arithmetic_iff_lem_206 τ h_le_hyp_8912, map_one, Matrix.one_mul, (matrix_det_eq_zero_lem_8 h_le_hyp_10246).2]
    have e2 : val_lt_lem_128 e1 (mul_eq_one_comm.1 e1) (polynomial_rings_prop_lem_284 q η) = (diagonal fun a => (q.1.1 : ℚ_[q.1.1]) ^ ((j * (-cG : ℤ) + i * cG) * w a)) *
        val_lt_lem_128 (matrix_det_eq_zero_lem_8 h_le_hyp_10246).2 (matrix_det_eq_zero_lem_8 h_le_hyp_10246).1 (polynomial_rings_prop_lem_284 q κ) := by
      simp only [val_lt_lem_128, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [← Matrix.one_mul (diagonal _), ← (matrix_det_eq_zero_lem_8 h_le_hyp_10246).2, Matrix.mul_assoc _ P₀, ← matrix_eq_lem_2162 fun a =>
        (((h_le_hyp_5996.core_arithmetic_eq_lem_90 (K.core_arithmetic_mem_lem_1310 core_arithmetic_ne_zero_lem_70 (sub h_le_hyp_8912))).pow j).mul (h_le_hyp_5996.pow i)).2 _ _ (coreArithmeticDef_660 a), h_norm_le_hyp_86]
      simp only [map_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P₀, (matrix_det_eq_zero_lem_8 h_le_hyp_10246).1, Matrix.one_mul, ← Matrix.mul_assoc _ (polynomial_rings_prop_lem_284 q (τ ^ j)), ← map_mul, core_arithmetic_iff_lem_206 τ h_le_hyp_8912, map_one,
        Matrix.one_mul]
    refine ⟨η, h_norm_le_hyp_56, val_fld_1200, h_le_hyp_8664, fun k linear_recurrence_eq_lem_476 => finrank_le_of_nat_deg_lem_4 D _ _ (P₀ * (diagonal fun a => if w a = 0 then 1 else 0) * (P₀⁻¹ * polynomial_rings_prop_lem_284 q (τ⁻¹ ^ j))) h
      (h_mem_hyp_2600 _ (convexMeasureDef_860 η h_norm_le_hyp_56 k) q) (MatrixLinearNs1434.matrixLinearDef_1370 z) polynomial_rings_eq_lem_4406 ?_ fun v f f' => ?_⟩
    · rw [← Matrix.mul_assoc (ad D.L _ h), ← Matrix.mul_assoc (ad D.L _ h), matrix_eq_lem_2162 coreArithmeticDef_660, Matrix.mul_assoc P₀, diagonal_mul_diagonal,
        show (diagonal _ : CoreArithmeticNs1920 D.n ℚ_[q.1.1]) = 0 from diagonal_eq_zero.2 (funext fun a => by split_ifs <;> simp [*]),
        Matrix.mul_zero, Matrix.zero_mul]
    · rw [← one_mulVec v, ← mul_eq_one_comm.1 e1, ← mulVec_mulVec, hyp (norm_sum_eq_lem_28 κ h_mem_hyp_2270) (norm_sum_eq_lem_28 _ (K.coprime_exists_lem_14 core_arithmetic_ne_zero_lem_70 h_mem_hyp_2270)) (by
        rw [← map_mul, ← map_mul, K.core_arithmetic_mem_lem_1310 core_arithmetic_ne_zero_lem_70 h_mem_hyp_2270.1, map_one, map_one]) linear_recurrence_eq_lem_476 (j := D.n) (v := (P₀⁻¹ * polynomial_rings_prop_lem_284 q (τ⁻¹ ^ j)) *ᵥ v) (by
          rw [← e2, ← map_pow, ← map_pow, matrix_linear_eq_lem_10184, ← map_pow, show val_lt_lem_128 e1 _ _ = _ * _ * _ from rfl, mulVec_mulVec,
            Matrix.mul_assoc _ (polynomial_rings_prop_lem_284 q (τ ^ j) * P₀), mul_eq_one_comm.1 e1, Matrix.mul_one, ← mulVec_mulVec]
          exact by rw [show (polynomial_rings_prop_lem_284 q (η ^ k) - 1) ^ D.n *ᵥ v = 0 from f, mulVec_zero]) fun a o => ?_, mulVec_zero]
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_zero P₀, (mulVec_injective_iff_isUnit.2 h_le_hyp_10246).eq_iff] at f'
      have := congrFun f' a
      rwa [mulVec_diagonal, if_pos ((mul_eq_zero.1 o).resolve_left (artin_galois_exists_lem_382 ne)), one_mul] at this
  · intro t θ N cN mvpolyPolyDef_720 convex_measure_eq_lem_4552 polynomial_rings_eq_lem_3886
    obtain ⟨h, z, hb, h_le_hyp_8628⟩ := IsMvpolyPolyCardExistsPred10 D.L _ h' u0 z'
    have core_arithmetic_le_lem_4402 : ∀ x, ad D.L _ h *ᵥ x = 0 ↔ polynomial_rings_prop_lem_284 q γ *ᵥ x = x := fun x => ((h_le_hyp_8628 x).symm.trans (polynomial_rings_eq_lem_3516 x).symm).trans (a2 x)
    obtain ⟨τ, h_le_hyp_8912, (h_le_hyp_5996 : CoreArithmeticNs1216 D.L q cG h τ)⟩ := tau q h z
    have h_eq_hyp_1000 := h_le_hyp_5996.core_arithmetic_eq_lem_90 (K.core_arithmetic_mem_lem_1310 core_arithmetic_ne_zero_lem_70 (sub h_le_hyp_8912))
    have h_eq_hyp_9012 := matrix_linear_eq_of_prime_lem_2 hp.out core_arithmetic_ne_zero_lem_70 IsSubmoduleAbsExistsPred58 (sum_iff_lem_44 D C _ _ u m0 t convex_measure_eq_lem_4552)
    have h_mvpoly_poly_hyp_146 : matrix_linear_prop_lem_860 p θ ∈ MatrixLinearNs806 D p := K.prime_mem_lem_40 mvpolyPolyDef_720.1
    have h_step_hyp_19974 : polynomial_rings_prop_lem_284 q (matrix_linear_prop_lem_860 p θ) *ᵥ h = h := (pow_one (θ.map Rat.cast : CoreArithmeticNs1920 D.n ℚ_[q.1.1]) ▸ (mvpolyPolyDef_720.card_eq_lem_12 one_pos h).2 (by
      rw [matrix_eq_lem_1910, (core_arithmetic_le_lem_4402 _).2 (combinatorics_graph_iff_lem_428.1 h_eq_hyp_9012 q), neg_zero]) :)
    have h_step_hyp_37818 : ∀ i : ℕ, PolynomialRingsNs6 P (P.core_arithmetic_eq_lem_134 (matrix_linear_prop_lem_860 p θ ^ i)) := fun i => by
      induction i with
      | zero => rw [pow_zero, core_arithmetic_eq_lem_14808]; exact (r1 P bs.IsAnalyticLtPred).1
      | succ i ih => exact (((r2 _ _).2 ih).2.1 ⟨P.y, _, P.E * CoreArithmeticNs3762.coeff_deg_sum_mem_lem θ⁻¹⟩ (.inr ⟨N, cN, θ, mvpolyPolyDef_720.1, (mvpolyPolyDef_720.y convex_measure_eq_lem_4552).symm,
          by simp [ArtinGaloisNs1088.core_arithmetic_eq_lem_134, bs.1, pow_succ'], by rw [Matrix.mul_assoc, ← matrix_eq_lem_2252, K.core_arithmetic_eq_lem_21856 mvpolyPolyDef_720.1, matrix_mem_lem_142, Matrix.mul_one]; rfl⟩)).matrixDef_10 P.E
    have h_eq_hyp_8254 := h_le_hyp_5996.matrix_linear_mem_lem_14 z (core_arithmetic_eq_lem_20892 γ h_zmod_eq_hyp_30.1).1 ((core_arithmetic_le_lem_4402 h).1 (matrix_linear_eq_zero_lem_986 h))
    have h_eq_hyp_7830 := h_le_hyp_5996.matrix_linear_mem_lem_14 z (core_arithmetic_eq_lem_20892 _ h_mvpoly_poly_hyp_146).1 h_step_hyp_19974
    have prop_fld_2294 : CoreArithmeticNs2324 N (matrix_linear_prop_lem_860 p θ) := core_arithmetic_eq_lem_10356 (artin_galois_eq_lem_7850 mvpolyPolyDef_720.1)
    obtain ⟨i, core_arithmetic_le_lem_4728, j, mvpolyPolyDef_950, ne, κ, h_mem_hyp_2270, η, h_norm_le_hyp_56, h_norm_le_hyp_86, h_le_hyp_8664, val_fld_1200, h_step_hyp_27194⟩ := logSuppCoeffDef _ N (lv 1) _ h_mvpoly_poly_hyp_146 (pow_one (matrix_linear_prop_lem_860 p θ) ▸ h_step_hyp_37818 1) prop_fld_2294 τ h_le_hyp_8912 h_eq_hyp_8254 h_eq_hyp_7830
    have h_step_hyp_18928 : Commute κ γ := by
      have := (((matrix_eq_lem_2070 (gi.2 _ h_le_hyp_8912).1 h_eq_hyp_8254).pow_left i).mul_left h_le_hyp_8664).mul_left (h_eq_hyp_8254.pow_left j)
      rwa [h_norm_le_hyp_86, Matrix.mul_assoc, Matrix.mul_assoc, core_arithmetic_iff_lem_206 τ h_le_hyp_8912, Matrix.mul_one, ← Matrix.mul_assoc, core_arithmetic_iff_lem_206 τ h_le_hyp_8912, Matrix.one_mul] at this
    have h_eq_hyp_5694 := (core_arithmetic_eq_lem_20892 κ h_mem_hyp_2270.1).1
    have h_step_hyp_21352 : polynomial_rings_prop_lem_284 q κ *ᵥ h = h := by
      obtain ⟨x, -, core_arithmetic_le_lem_5742⟩ := lq _ κ h_mem_hyp_2270 fun i j => (matrix_linear_eq_lem_6312 _ κ h_mem_hyp_2270 i j).trans (ideal_dvd_lem_2 q ((dvd_pow_self _ one_ne_zero).mul_left _))
      have := (core_arithmetic_le_lem_5742 a).2 (artin_galois_prop_lem_1174 u0 (core_arithmetic_eq_lem_16864 h_eq_hyp_5694 q) (Algebra.commute_of_mem_adjoin_singleton_of_commute a1 (h_step_hyp_18928.map (polynomial_rings_prop_lem_284 q))))
      exact (core_arithmetic_le_lem_5742 h).1 (by rw [matrix_eq_lem_1910, (h_le_hyp_8628 x).1 ((polynomial_rings_eq_lem_3516 x).1 (by rw [matrix_eq_lem_1910, this, neg_zero])), neg_zero])
    have T := (h_eq_hyp_1000.pow j).mul (h_le_hyp_5996.pow i)
    have h_step_hyp_55488 : η = τ⁻¹ ^ j * τ ^ i * κ := by
      rw [h_norm_le_hyp_86, ← ((h_eq_hyp_1000.pow j).matrix_linear_mem_lem_14 z ⟨((gi.2 _ (convexMeasureDef_860 τ h_le_hyp_8912 i)).1).mul h_eq_hyp_5694.1, MatrixLinearNs2814.mul (core_arithmetic_eq_lem_20892 _ (abs_exists_lem_514 (sub h_le_hyp_8912) i)).1.2 h_eq_hyp_5694.2⟩ (by
        rw [map_mul, ← mulVec_mulVec, h_step_hyp_21352, (h_le_hyp_5996.pow i).2 h 0 (by simp [matrix_linear_eq_zero_lem_986])]; simp)).eq, Matrix.mul_assoc]
    have h_matrix_hyp_58 := T.matrix_linear_mem_lem_14 z h_eq_hyp_5694 h_step_hyp_21352
    have h_le_hyp_266 : κ ∈ matrix_linear_exists_lem_1216 D p 3 := ⟨h_mem_hyp_2270.1, fun i j q' => (h_mem_hyp_2270.2.1 i j q').trans (ideal_dvd_lem_2 q' (dvd_mul_right _ _)), h_mem_hyp_2270.2.2⟩
    obtain ⟨_, hy, -⟩ := bs.IsAnalyticLtPred.1
    obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := mvpolyPolyDef_720.mvpoly_poly_eq_lem_28 h_step_hyp_21122 hy convex_measure_eq_lem_4552 hI (val_fld_1200.map (polynomial_rings_prop_lem_284 q))
    have h_step_hyp_26556 : matrix_linear_prop_lem_860 p θ ^ (artinGaloisDef_324 * k) ∈ e.IsAbsExistsPred234 := pow_mul (matrix_linear_prop_lem_860 p θ) artinGaloisDef_324 k ▸ convexMeasureDef_860 _ (core_arithmetic_eq_lem_20892 _ h_mvpoly_poly_hyp_146).2 k
    have h_eq_hyp_9144 := (gi.2 _ h_norm_le_hyp_56).2.2 _ h_step_hyp_26556
    have MatrixLinearNs996 : 0 < q.1.1 * N := Nat.mul_pos q.1.2.pos mvpolyPolyDef_720.1.1
    have val_iff_lem_160 : ∀ a b c, a + b ≤ c → q.1.1 ^ a * 1 * N ^ b ∣ (q.1.1 * N) ^ c := fun a b c f => by
      rw [mul_one, mul_pow]
      exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
    have fx : ∀ m, 0 < m → ∀ v, polynomial_rings_prop_lem_284 q η ^ m *ᵥ v = v → polynomial_rings_prop_lem_284 q γ *ᵥ v = v := fun m m1 v f => by
      have h_eq_hyp_9032 := core_arithmetic_eq_lem_16864 (core_arithmetic_eq_lem_20892 _ (abs_exists_lem_514 (sub h_norm_le_hyp_56) m)).1 q
      have h_step_hyp_56618 : polynomial_rings_prop_lem_284 q (η ^ m) *ᵥ h = h := map_pow (polynomial_rings_prop_lem_284 q) η m ▸ artin_galois_eq_lem_246 (by
        rw [h_step_hyp_55488, map_mul, ← mulVec_mulVec, h_step_hyp_21352, T.2 h 0 (by simp [matrix_linear_eq_zero_lem_986])]; simp) m
      refine (core_arithmetic_le_lem_4402 v).1 (z.card_eq_lem_12 (W := LinearMap.eqLocus (polynomial_rings_prop_lem_284 q (η ^ m)).mulVecLin .id) (fun v (f : polynomial_rings_prop_lem_284 q (η ^ m) *ᵥ v = v) =>
        (MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 h_eq_hyp_9032.2 h v).trans (by rw [h_step_hyp_56618, f]; rfl)) (fun l convexMeasureDef_642 v (f : polynomial_rings_prop_lem_284 q (η ^ m) *ᵥ v = v) o => by_contra fun v0 => ?_) v (map_pow (polynomial_rings_prop_lem_284 q) η m ▸ f :))
      replace f := congrArg norm f
      rw [h_step_hyp_55488, h_matrix_hyp_58.eq, h_matrix_hyp_58.symm.mul_pow, map_mul, ← mulVec_mulVec, MatrixLinearNs1248.prime_spectrum_ideal_norm_ideal_le_lem_2 (core_arithmetic_iff_lem_1024.1 ((core_arithmetic_mem_lem_518 h_le_hyp_266 q).1.pow m))
        (core_arithmetic_iff_lem_1024.1 ((core_arithmetic_mem_lem_518 h_le_hyp_266 q).2.pow m)) (by rw [← map_mul, core_arithmetic_iff_lem_206 κ (matrix_mem_lem_252 h_le_hyp_266), map_one]), (T.pow m).2 v l o, norm_smul,
        mul_eq_right₀ (norm_ne_zero_iff.2 v0), norm_zpow, zpow_eq_one_iff_right₀ (norm_nonneg _) Padic.norm_p_lt_one.ne] at f
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 m1.ne') (artin_galois_exists_lem_382 ne)) convexMeasureDef_642 f
    refine ⟨_, h_eq_hyp_9144, ((r2 _ _).2 (h_step_hyp_37818 _)).2.1 _ (.inl (core_arithmetic_eq_lem_19172 (P := P) _ _ ▸ ((r2 _ _).2 h_step_hyp_27194).2.2 _ (sub h_step_hyp_26556))),
      h_le_hyp_8664.mul_left (Commute.pow_left (matrix_linear_eq_lem_12422 mvpolyPolyDef_720.2.1 (core_arithmetic_eq_lem_20892 γ h_zmod_eq_hyp_30.1).1 h_eq_hyp_9012).symm _), fun m m1 v v' f f' => ?_,
      combinatorics_graph_iff_lem_428.2 fun q' => mvpolyPolyDef_720.polynomial_rings_exists_lem (core_arithmetic_eq_lem_16864 (core_arithmetic_eq_lem_20892 _ (sub h_eq_hyp_9144)).1 q') one_pos (pow_one (θ.map Rat.cast : CoreArithmeticNs1920 D.n ℚ_[q'.1.1]) |>.symm ▸
        (val_fld_1200.mul_left ((Commute.refl _).pow_left _)).map (polynomial_rings_prop_lem_284 q')), ?_, ?_⟩
    · have t : ∀ v, polynomial_rings_prop_lem_284 q ((η * matrix_linear_prop_lem_860 p θ ^ (artinGaloisDef_324 * k)) ^ m) *ᵥ v = v → _ := fun v f => linear_recurrence_eq_lem_500 m m1 v (by
        rwa [map_pow, map_mul, map_pow] at f)
      exact matrix_linear_eq_zero_of_prime_lem_6 q IsSubmoduleAbsExistsPred58 polynomial_rings_eq_lem_3886 (t v f).1 (t v' f').1 (fx m m1 v (t v f).2) (fx m m1 v' (t v' f').2)
    · refine ((h_step_hyp_55488 ▸ (T.abs_mem_lem_212 z (A := cG * artinGaloisDef_92 * (i + j)) fun l x x0 o => ?_).mul (core_arithmetic_exists_lem_1052 core_arithmetic_ne_zero_lem_70 h_le_hyp_266).abs_mem_lem_212 h_matrix_hyp_58).mul (prop_fld_2294.pow _).abs_mem_lem_212
        (val_fld_1200.pow_right _)).discr_finrank_dvd_lem (val_iff_lem_160 _ _ _ ?_) (pow_pos MatrixLinearNs996 _)
      · have := abs_le.1 (hb l x x0 o)
        have a1 := mul_nonneg (mul_nonneg cG.cast_nonneg i.cast_nonneg) (neg_le_iff_add_nonneg'.1 this.1)
        have a2 := mul_nonneg (mul_nonneg cG.cast_nonneg j.cast_nonneg) (sub_nonneg.2 this.2)
        push_cast
        linarith
      · rw [pow_one, mul_assoc 3, mul_assoc 3] at core_arithmetic_le_lem_4728 mvpolyPolyDef_950
        exact_mod_cast (polynomial_rings_exists_lem_690 _ i j _ (h2.trans_le ((Nat.le_mul_of_pos_right _ mvpolyPolyDef_720.1.1).trans (Nat.le_mul_of_pos_right _ hp.out.pos)))
          core_arithmetic_le_lem_4728 mvpolyPolyDef_950 (Nat.mul_le_mul_left _ linear_recurrence_eq_lem_486)).up (j := cG + artinGaloisDef_324 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + mvpoly_poly_eq_lem_1628 + polynomial_rings_prop_lem_1164 + matrix_linear_prop_lem_1382 + 3) (by omega)
    · obtain ⟨m, d⟩ := T.core_arithmetic_exists_lem_118 (K.core_arithmetic_mem_lem_406 core_arithmetic_ne_zero_lem_70 (K.core_arithmetic_mem_lem_1212 (abs_exists_lem_514 (K.core_arithmetic_mem_lem_938 core_arithmetic_ne_zero_lem_70 (sub h_le_hyp_8912)).2 j) (abs_exists_lem_514 (sub h_le_hyp_8912) i)))
      exact ⟨_, ((h_step_hyp_55488 ▸ d.mul (core_arithmetic_exists_lem_1052 core_arithmetic_ne_zero_lem_70 h_le_hyp_266)).mul (prop_fld_2294.pow _)).discr_finrank_dvd_lem (val_iff_lem_160 _ _ _ le_rfl) (pow_pos MatrixLinearNs996 _)⟩
end PureShimura.CoreArithmeticNs1734
