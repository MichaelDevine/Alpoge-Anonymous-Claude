import Proofs.MatrixLinear.CoreArithmeticNs1734MatrixLinearNs1434
import Proofs.ArtinGalois.TensorLiouvilleNs180CoreArithmeticNs82

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280 PureShimura.L
open PolynomialRingsNs1684 (ConvexMeasureSitesNs CoreArithmeticNs3878 matrixMatrixDef_106)
section
variable {p n N N' : ℕ} {Lt : MatrixMatrixSumStruct n} {q : primeDef_186 p} {c c' : ℤ} {h : IsPolynomialRingsEqPred490 n ℚ_[q.1.1]} {τ τ' g : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)}
theorem CoreArithmeticNs2324.mul (a : CoreArithmeticNs2324 N τ) (b : CoreArithmeticNs2324 N' τ') : CoreArithmeticNs2324 (N * N') (τ * τ') := ⟨Nat.mul_pos a.1 b.1, a.2.1.mul b.2.1,
  matrix_linear_iff_lem_100.2 fun q => by rw [Nat.cast_mul, ← smul_mul_smul_comm]; exact (matrix_linear_iff_lem_100.1 a.2.2.1 q).polynomial_rings_eq_of_matrix_lem_20 (matrix_linear_iff_lem_100.1 b.2.2.1 q),
  matrix_linear_iff_lem_100.2 fun q => by
    rw [Matrix.mul_inv_rev, mul_comm, Nat.cast_mul, ← smul_mul_smul_comm]; exact (matrix_linear_iff_lem_100.1 b.2.2.2 q).polynomial_rings_eq_of_matrix_lem_20 (matrix_linear_iff_lem_100.1 a.2.2.2 q)⟩
theorem core_arithmetic_lt_lem_224 (h0 : 0 < N) : CoreArithmeticNs2324 N (1 : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)) := core_arithmetic_prop_lem_1744 h0 (mul_one _) fun _ => ⟨prime_mem_lem_4 matrix_linear_mem_lem_1998 _, prime_mem_lem_4 matrix_linear_mem_lem_1998 _⟩
theorem CoreArithmeticNs2324.discr_finrank_dvd_lem (a : CoreArithmeticNs2324 N τ) (d : N ∣ N') (h0 : 0 < N') : CoreArithmeticNs2324 N' τ := by
  obtain ⟨k, rfl⟩ := d
  exact Matrix.mul_one τ ▸ a.mul (core_arithmetic_lt_lem_224 (Nat.pos_of_mul_pos_left h0))
theorem CoreArithmeticNs2324.abs_mem_lem_212 (a : CoreArithmeticNs2324 N τ) : CoreArithmeticNs1372 N τ := ⟨a.1, 1, one_pos, fun k => matrix_linear_iff_lem_100.2 fun q => by
  rw [Nat.cast_one, one_smul]; exact (matrix_linear_iff_lem_100.1 a.2.2.1 q).pow k⟩
theorem CoreArithmeticNs1372.mul (a : CoreArithmeticNs1372 N τ) (b : CoreArithmeticNs1372 N' τ') (k : Commute τ τ') : CoreArithmeticNs1372 (N * N') (τ * τ') := by
  obtain ⟨a0, d, d0, a⟩ := a
  obtain ⟨matrix_linear_eq_lem_4104, d', d1, b⟩ := b
  refine ⟨Nat.mul_pos a0 matrix_linear_eq_lem_4104, d * d', Nat.mul_pos d0 d1, fun m => matrix_linear_iff_lem_100.2 fun q => ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, ← smul_mul_smul_comm, ((k.smul_left _).smul_right _).mul_pow, ← smul_mul_smul_comm]
  exact (matrix_linear_iff_lem_100.1 (a m) q).polynomial_rings_eq_of_matrix_lem_20 (matrix_linear_iff_lem_100.1 (b m) q)
theorem CoreArithmeticNs1372.discr_finrank_dvd_lem (a : CoreArithmeticNs1372 N τ) (d : N ∣ N') (h0 : 0 < N') : CoreArithmeticNs1372 N' τ := by
  obtain ⟨k, rfl⟩ := d
  exact Matrix.mul_one τ ▸ a.mul (core_arithmetic_lt_lem_224 (Nat.pos_of_mul_pos_left h0)).abs_mem_lem_212 (.one_right _)
theorem core_arithmetic_eq_lem_10356 {θ : CoreArithmeticNs1920 n ℚ} (a : CoreArithmeticNs3878 N θ) : CoreArithmeticNs2324 N (matrix_linear_prop_lem_860 p θ) := by
  obtain ⟨h0, h1, A, B, a, b⟩ := a
  have e : matrix_linear_prop_lem_860 p θ * matrix_linear_prop_lem_860 p θ⁻¹ = 1 := by rw [← matrix_eq_lem_1392, mul_nonsing_inv _ h1.isUnit, convex_measure_eq_lem_3208]
  exact ⟨h0, .of_mul_eq_one _ e, matrix_linear_iff_lem_100.2 fun q => by rw [← matrix_iff_lem_102, ← a]; exact core_arithmetic_eq_lem_18032 A,
    matrix_linear_iff_lem_100.2 fun q => by rw [inv_eq_right_inv e, ← matrix_iff_lem_102, ← b]; exact core_arithmetic_eq_lem_18032 B⟩
variable (Lt q c h τ) in
def CoreArithmeticNs1216 : Prop := (∀ q', q' ≠ q → polynomial_rings_prop_lem_284 q' τ = 1) ∧ ∀ (x : IsPolynomialRingsEqPred490 n ℚ_[q.1.1]) (i : ℤ), ad Lt _ h *ᵥ x = (i : ℚ_[q.1.1]) • x →
  polynomial_rings_prop_lem_284 q τ *ᵥ x = (q.1.1 : ℚ_[q.1.1]) ^ (c * i) • x
theorem matrix_eq_zero_lem_4 (q : primeDef_186 p) : (q.1.1 : ℚ_[q.1.1]) ≠ 0 := Nat.cast_ne_zero.2 q.1.2.ne_zero
theorem CoreArithmeticNs1216.mul (a : CoreArithmeticNs1216 Lt q c h τ) (b : CoreArithmeticNs1216 Lt q c' h τ') : CoreArithmeticNs1216 Lt q (c + c') h (τ * τ') :=
  ⟨fun q' e => by rw [map_mul, a.1 q' e, b.1 q' e, mul_one], fun x i e => by
    rw [map_mul, ← mulVec_mulVec, b.2 x i e, mulVec_smul, a.2 x i e, smul_smul, add_mul, zpow_add₀ (matrix_eq_zero_lem_4 q), mul_comm]⟩
theorem CoreArithmeticNs1216.pow (a : CoreArithmeticNs1216 Lt q c h τ) (k : ℕ) : CoreArithmeticNs1216 Lt q (k * c) h (τ ^ k) := by
  induction k with
  | zero => exact ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul a
theorem CoreArithmeticNs1216.core_arithmetic_eq_lem_90 (a : CoreArithmeticNs1216 Lt q c h τ) (e : τ' * τ = 1) : CoreArithmeticNs1216 Lt q (-c) h τ' :=
  ⟨fun q' b => by rw [← Matrix.mul_one (polynomial_rings_prop_lem_284 q' τ'), ← a.1 q' b, ← map_mul, e, map_one, a.1 q' b], fun x i b => by
    rw [neg_mul, _root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ (matrix_eq_zero_lem_4 q)), ← mulVec_smul, ← a.2 x i b, mulVec_mulVec, ← map_mul, e,
      map_one, one_mulVec]⟩
theorem CoreArithmeticNs1216.matrix_linear_mem_lem_14 (a : CoreArithmeticNs1216 Lt q c h τ) (z : MatrixLinearNs1434 Lt h) (b : Lie.MatrixLinearNs34 Lt g) (f : polynomial_rings_prop_lem_284 q g *ᵥ h = h) : Commute τ g := polynomial_rings_eq_of_mvpoly_poly_lem_898 fun q' => by
  rw [map_mul, map_mul]
  by_cases e : q' = q
  · subst e
    refine matrix_linear_eq_of_matrix_abs_lem_2 z fun i x k => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, a.2 x i k, mulVec_smul, a.2 _ i (by rw [← mulVec_smul, ← k, MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (core_arithmetic_eq_lem_16864 b q').2, f])]
  · rw [a.1 q' e, Matrix.mul_one, Matrix.one_mul]
theorem core_arithmetic_prop_of_norm_lem_20 {r : ℝ} {m : ℕ} (hm : ‖((q.1.1 ^ m : ℕ) : ℚ_[q.1.1])‖ * r ≤ 1) (a : MatrixLinearNs1248 r (polynomial_rings_prop_lem_284 q g)) (b : ∀ q', q' ≠ q → MatrixLinearNs1248 1 (polynomial_rings_prop_lem_284 q' g))
    (q' : primeDef_186 p) : MatrixLinearNs1248 1 (((q.1.1 ^ m : ℕ) : ℚ_[q'.1.1]) • polynomial_rings_prop_lem_284 q' g) := by
  by_cases e : q' = q
  · subst e
    exact fun i j => (a.smul _ i j).trans hm
  · exact prime_mem_lem_4 (b q' e) _
theorem CoreArithmeticNs1216.core_arithmetic_exists_lem_118 (a : CoreArithmeticNs1216 Lt q c h τ) (e : τ * τ' = 1) : ∃ m, CoreArithmeticNs2324 (q.1.1 ^ m) τ := by
  obtain ⟨r, -, b⟩ := norm_sum_exists_lem_8 (polynomial_rings_prop_lem_284 q τ)
  obtain ⟨s, -, b'⟩ := norm_sum_exists_lem_8 (polynomial_rings_prop_lem_284 q τ')
  obtain ⟨m, hm⟩ := small q.1.1 (max r s)
  exact ⟨m, core_arithmetic_prop_lem_1744 (pow_pos q.1.2.pos m) e fun q' =>
    ⟨core_arithmetic_prop_of_norm_lem_20 hm (fun i j => (b i j).trans (le_max_left _ _)) (fun q' f => a.1 q' f ▸ matrix_lt_lem_160) q',
      core_arithmetic_prop_of_norm_lem_20 hm (fun i j => (b' i j).trans (le_max_right _ _)) (fun q' f => (a.core_arithmetic_eq_lem_90 (mul_eq_one_comm.1 e)).1 q' f ▸ matrix_lt_lem_160) q'⟩⟩
theorem CoreArithmeticNs1216.abs_mem_lem_212 (a : CoreArithmeticNs1216 Lt q c h τ) (z : MatrixLinearNs1434 Lt h) {A : ℕ}
    (b : ∀ (i : ℤ) x, x ≠ 0 → ad Lt _ h *ᵥ x = (i : ℚ_[q.1.1]) • x → 0 ≤ A + c * i) : CoreArithmeticNs1372 (q.1.1 ^ A) τ := by
  obtain ⟨r, -, hr⟩ := z.IsMvpolyPolyCardExistsPred10
  obtain ⟨m, hm⟩ := small q.1.1 r
  refine ⟨pow_pos q.1.2.pos A, _, pow_pos q.1.2.pos m, fun k => matrix_linear_iff_lem_100.2 (core_arithmetic_prop_of_norm_lem_20
    (g := (((q.1.1 ^ A : ℕ) : PolynomialRingsNs402 p) • τ) ^ k) hm (hr _ fun i x x0 e =>
    ⟨((q.1.1 : ℚ_[q.1.1]) ^ (A + c * i)) ^ k, ?_, ?_⟩) fun q' e => CoreArithmeticNs816.pow (q := q')
      (a := ((q.1.1 ^ A : ℕ) : PolynomialRingsNs402 p) • τ) (prime_mem_lem_4 (a.1 q' e ▸ matrix_lt_lem_160 : MatrixLinearNs1248 1 (polynomial_rings_prop_lem_284 q' τ)) _) k)⟩
  · rw [norm_pow, norm_zpow]
    exact pow_le_one₀ (by positivity) (zpow_le_one₀ (norm_pos_iff.2 (matrix_eq_zero_lem_4 q)) (norm_le_lem_1184 q _) (b i x x0 e))
  · rw [smul_pow, ← Nat.cast_pow, show polynomial_rings_prop_lem_284 q (_ • τ ^ k) = (((q.1.1 ^ A) ^ k : ℕ) : ℚ_[q.1.1]) • polynomial_rings_prop_lem_284 q (τ ^ k) from rfl, smul_mulVec,
      (a.pow k).2 x i e, smul_smul, zpow_add₀ (matrix_eq_zero_lem_4 q), mul_pow, mul_assoc, mul_comm (k : ℤ), _root_.zpow_mul]
    simp
end
theorem core_arithmetic_le_lem_4048 (A mvpoly_poly_eq_lem_1628 n : ℕ) : ∃ c, ∀ Z i j k : ℕ, 3 ≤ Z → i ≤ (3 * Z) ^ mvpoly_poly_eq_lem_1628 → j ≤ (3 * Z) ^ mvpoly_poly_eq_lem_1628 → k ≤ n →
    Le Z (A * (i + j) + k : ℕ) c :=
  ⟨_, fun Z i j k z a b d =>
    have matrix_linear_ne_zero_lem_38 : (2 : ℝ) ≤ Z := by exact_mod_cast (by omega : 2 ≤ Z)
    have t := ((Le.c matrix_linear_ne_zero_lem_38 3).val_iff_lem_8 (j := 1) ⟨matrix_linear_ne_zero_lem_38, Z.cast_nonneg, (pow_one _).ge⟩).polynomial_rings_exists_of_coeff_lem_6 mvpoly_poly_eq_lem_1628
    ((Le.c matrix_linear_ne_zero_lem_38 A).val_iff_lem_8 ((t.polynomial_rings_eq_lem_2 a).sum_le_lem_288 (t.polynomial_rings_eq_lem_2 b))).sum_le_lem_288 ((Le.c matrix_linear_ne_zero_lem_38 n).polynomial_rings_eq_lem_2 d)⟩
variable {D : PolynomialRingsNs280}
theorem CoreArithmeticNs1748.card_eq_lem_12 {t θ N} (mvpolyPolyDef_720 : CoreArithmeticNs1748 D t θ N) {F : Type} [Field F] [CharZero F] {m : ℕ} (h0 : 0 < m) (v : IsPolynomialRingsEqPred490 D.n F) :
    θ.map Rat.cast ^ m *ᵥ v = v ↔ ad D.L F (artinGaloisDef_34 F (submoduleDef_248 t)) *ᵥ v = 0 := by
  have e : ((θ ^ m - 1).map Rat.cast : CoreArithmeticNs1920 D.n F) = θ.map Rat.cast ^ m - 1 :=
    (map_sub (Rat.castHom F).mapMatrix _ _).trans (by rw [map_pow, map_one]; rfl)
  have k : ∀ x, (θ ^ m - 1) *ᵥ x = 0 ↔ ad D.L ℚ (submoduleDef_248 t) *ᵥ x = 0 := fun x => by
    rw [sub_mulVec, one_mulVec, sub_eq_zero, (mvpolyPolyDef_720.2.2 m h0).2]
  rw [matrix_eq_lem_1722, ← sub_eq_zero, show θ.map Rat.cast ^ m *ᵥ v - v = (θ ^ m - 1).map Rat.cast *ᵥ v by rw [e, sub_mulVec, one_mulVec]]
  exact ⟨matrix_linear_eq_zero_lem_980 fun x => (k x).1, matrix_linear_eq_zero_lem_980 fun x => (k x).2⟩
theorem CoreArithmeticNs1748.y {t θ N y} (mvpolyPolyDef_720 : CoreArithmeticNs1748 D t θ N) (convex_measure_eq_lem_4552 : ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = 0) : CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 θ y = y :=
  (pow_one (θ.map Rat.cast : CoreArithmeticNs1920 D.n ℝ) ▸ (mvpolyPolyDef_720.card_eq_lem_12 one_pos y).2 (by rw [matrix_eq_lem_1910, neg_eq_zero]; exact convex_measure_eq_lem_4552) :)
theorem CoreArithmeticNs1748.mvpoly_poly_eq_lem_28 (h_step_hyp_21122 : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) {t θ N y} (mvpolyPolyDef_720 : CoreArithmeticNs1748 D t θ N) (hy : y ∈ D.X) (convex_measure_eq_lem_4552 : ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = 0) {F : Type} [Field F]
    [CharZero F] {m : ℕ} (h0 : 0 < m) {A : CoreArithmeticNs1920 D.n F} (c : Commute A (θ.map Rat.cast)) : ∃ i ≤ D.n, ∀ k, 0 < k → ∀ v,
      (A * θ.map Rat.cast ^ (m * i)) ^ k *ᵥ v = v → ad D.L F (artinGaloisDef_34 F (submoduleDef_248 t)) *ᵥ v = 0 ∧ A ^ k *ᵥ v = v := by
  have s : CoreArithmeticNs3092 (θ.map Rat.cast ^ m : CoreArithmeticNs1920 D.n F) := (CoreArithmeticNs3092.map (Rat.castHom F)
    (h_step_hyp_21122 D y hy θ mvpolyPolyDef_720.1.2.1.1 (artin_galois_eq_lem_7850 mvpolyPolyDef_720.1).2.1 (mvpolyPolyDef_720.y convex_measure_eq_lem_4552)).2.1).matrix_linear_eventually_lem_2 (pow_mem (Algebra.self_mem_adjoin_singleton _ _) m)
  obtain ⟨i, a, b⟩ := matrix_linear_exists_lem_700 (c.pow_right m) (fun k linear_recurrence_eq_lem_476 v e => by
    rw [sub_mulVec, one_mulVec, (mvpolyPolyDef_720.card_eq_lem_12 h0 v).2 ((mvpolyPolyDef_720.card_eq_lem_12 (Nat.mul_pos h0 linear_recurrence_eq_lem_476) v).1 (by rwa [pow_mul])), sub_self]) fun v e => by
    simp only [sub_mulVec, one_mulVec, sub_eq_zero] at e ⊢
    simpa using s.IsCoreArithmeticEqPred2 1 (by simpa using e)
  refine ⟨i, a, fun k linear_recurrence_eq_lem_476 v e => ?_⟩
  rw [pow_mul] at e
  have := b k linear_recurrence_eq_lem_476 v e
  rw [((c.pow_right m).pow_right i).mul_pow, ← mulVec_mulVec, artin_galois_eq_lem_246 (artin_galois_eq_lem_246 this i)] at e
  exact ⟨(mvpolyPolyDef_720.card_eq_lem_12 h0 v).1 this, e⟩
theorem CoreArithmeticNs1748.polynomial_rings_exists_lem {t θ N} (mvpolyPolyDef_720 : CoreArithmeticNs1748 D t θ N) {F : Type} [Field F] [CharZero F] {g : CoreArithmeticNs1920 D.n F} (a : Lie.MatrixLinearNs34 D.L g) {m : ℕ} (h0 : 0 < m)
    (c : Commute g (θ.map Rat.cast ^ m)) : g *ᵥ artinGaloisDef_34 F (submoduleDef_248 t) = artinGaloisDef_34 F (submoduleDef_248 t) := by
  refine artin_galois_prop_lem_1174 (det_ne_zero_lem_14 D.mem) a (matrix_eq_lem_1722 (F := F) (submoduleDef_248 t) ▸ Algebra.commute_of_mem_adjoin_singleton_of_commute (R := ℚ) ?_ c)
  have := Subalgebra.mem_map.2 ⟨_, (mvpolyPolyDef_720.2.2 m h0).1, (rfl : (Rat.castHom F).mapMatrix.toRatAlgHom _ = _)⟩
  rwa [AlgHom.map_adjoin, Set.image_singleton, map_pow] at this

theorem core_arithmetic_le_lem_1400 (grp : IsMatrixLinearExistsPred648) (sum_eq_lem_2258 : IsCoprimeMemPred4) (red : IsArtinGaloisExistsPred504) (rat : MvpolyPolyAnalyticStruct4) (sum_le_of_card_lem_18 : IsCardNcardAbsExistsPred) (core_arithmetic_eq_lem_9378 : IsArtinGaloisEqPred930) (keep : IsMatrixLinearEqPred856) (sum_iff_lem_44 : IsMatrixLinearEqPred1402) (matrixLinearDef_900 : IsPrimeNormIffPred) (finrank_le_of_nat_deg_lem_4 : IsMatrixLinearEqZeroPred48)
    (h_step_hyp_21122 : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) : CoreArithmeticNs1448 := fun D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨cG, hG, grp⟩ := grp D C g IsCoreArithmeticExistsPred526
  obtain ⟨artinGaloisDef_324, hI, sum_eq_lem_2258⟩ := sum_eq_lem_2258 D C g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12938, -, red⟩ := red D C g IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_634, -, rat⟩ := rat D C g IsCoreArithmeticExistsPred526
  obtain ⟨mvpoly_poly_eq_lem_1628, -, sum_le_of_card_lem_18⟩ := sum_le_of_card_lem_18 D C g IsCoreArithmeticExistsPred526
  obtain ⟨polynomial_rings_prop_lem_1164, -, core_arithmetic_eq_lem_9378⟩ := core_arithmetic_eq_lem_9378 D C g IsCoreArithmeticExistsPred526
  obtain ⟨artinGaloisDef_92, IsMvpolyPolyCardExistsPred10⟩ := det_abs_iff_lem D.n
  obtain ⟨matrix_linear_prop_lem_1382, polynomial_rings_exists_lem_690⟩ := core_arithmetic_le_lem_4048 (cG * artinGaloisDef_92) mvpoly_poly_eq_lem_1628 (artinGaloisDef_324 * D.n)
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
