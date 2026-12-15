import Proofs.AbelianHeights.CanonicalHeightsConvexMeasureLe
import Proofs.CoreArithmetic.CoreArithmeticNs2398PolynomialRings528
import Proofs.CombinatoricsGraph.CoreArithmeticNs3266MatrixLinearLe
import Proofs.CoreArithmetic.CoreArithmeticNs4014CoreArithmeticEq
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.CoreArithmeticNs1154
open ArtinGaloisNs790 SchemesCurvesNs36 CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 Module Matrix
variable {K M : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g l h : ℕ}

theorem tensorPower (hε : ∀ t, e (ε t) = ex t) (t : ℚ) (n : ℕ) : ε (n * t) = ε t ^ n := e.injective (by
  rw [map_pow, hε, hε, ex, ex, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring)

theorem polynomialRingsDef_528 [NumberField K] (hε : ∀ t, e (ε t) = ex t) (d : SchemesCurvesNs36.dim A = g) {n : ℕ} (n0 : n ≠ 0) : ∃ (k : AlgClosureLoc10) (_ : NumberField k) (le : K ≤ k),
    finrank ℚ k ≤ (8 ^ (2 * g)).factorial * (finrank ℚ K * (16 * n)) ∧ (∀ γ : CoreArithmeticNs92 k, CoreArithmeticNs1650.CoreArithmeticNs2796.SchemesCurvesNs450 A ε (ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ)) ∧ ε (1 / n) ∈ k ∧
      ∀ γ : CoreArithmeticNs92 K, (∀ P : SchemesCurvesNs36.CoreArithmeticNs1034 A, 8 • P = 0 → γ • P = P) → (∀ ζ : AlgebraicNumbers, ζ ^ (16 * n) = 1 → γ.1 ζ = ζ) → ∀ y ∈ k, γ.1 y = y := by
  have n1 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n0
  have one : ε (1 / (8 * n)) ^ (16 * n) = 1 := by
    rw [← tensorPower hε, show ((16 * n : ℕ) : ℚ) * (1 / (8 * n)) = 2 by push_cast; field_simp; norm_num]
    refine e.injective ?_
    rw [hε, map_one, ex, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring
  obtain ⟨K₁, _, le₁, hζ, logDef_28, h_step_hyp_52016⟩ := ArtinGaloisNs2628.artin_galois_mem_of_finrank_lem (K := K) (mul_ne_zero (by norm_num) n0) one
  have h_dvd_hyp_98 : 8 ≠ 0 := by norm_num
  have fin := PolynomialRingsNs606.core_arithmetic_finite_lem_4 PolynomialRingsNs410.sumDef_10 A h_dvd_hyp_98
  obtain ⟨K₂, i, le₂, logDef_44, h_step_hyp_42250⟩ := ArtinGaloisNs2628.artin_galois_iff_of_finrank_ncard_lem
    ((DistribMulAction.toAddMonoidEnd (CoreArithmeticNs92 K) (SchemesCurvesNs36.CoreArithmeticNs1034 A)).comp (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₁)) fin (d ▸ (PolynomialRingsNs410.sumDef_10 _ A _ h_dvd_hyp_98).2.le)
    ((PolynomialRingsNs606.core_arithmetic_mem_lem_1274 fin).imp fun S k γ => k (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₁ γ))
  have val_fld_5732 : ε (1 / 8) ∈ K₂ := by
    rw [show (1 / 8 : ℚ) = n * (1 / (8 * n)) by field_simp, tensorPower hε]
    exact pow_mem (le₂ hζ) n
  have mvpolyPolySumDef_62 : ε (1 / n) ∈ K₂ := by
    rw [show (1 / n : ℚ) = (8 : ℕ) * (1 / (8 * n)) by push_cast; field_simp, tensorPower hε]
    exact pow_mem (le₂ hζ) 8
  exact ⟨K₂, i, le₁.trans le₂, logDef_44.trans (Nat.mul_le_mul_left _ logDef_28), fun γ => ⟨(h_step_hyp_42250 (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₂ γ)).1 γ.2, γ.2 _ val_fld_5732⟩, mvpolyPolySumDef_62,
    fun γ a b => (h_step_hyp_42250 ⟨γ.1, h_step_hyp_52016 γ (b _ one)⟩).2 a⟩

theorem core_arithmetic_eq_of_matrix_lem_476 {X : _root_.CoreArithmeticNs1650.Ab M e ε (Fin g)} {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A} {W : Matrix (Fin h) (Fin h) ℂ}
    {φ : Fin 8 → PolynomialRingsStruct384 (Fin h) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)} (z : CoreArithmeticNs1252 X π W φ l) {k : AlgClosureLoc10} [NumberField k] (le : K ≤ k)
    (H : ∀ (γ : CoreArithmeticNs92 k) a, ∃ a', (∀ i, ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ • π (φ i a) = π (φ i a')) ∧ (a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ → a' ∈ PolynomialRingsNs410.MatrixLinearNs2444 _)) {N : ℕ} (MatrixLinearNs996 : N ≠ 0) :
    ∃ (k' : AlgClosureLoc10) (_ : NumberField k') (le' : k ≤ k'), finrank ℚ k' ≤ (N ^ (2 * h)).factorial * finrank ℚ k ∧
      (∀ (γ : CoreArithmeticNs92 k') a a', N • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ → (∀ i, ArtinGaloisNs790.tensor_liouville_le_lem_2 (le.trans le') γ • π (φ i a) = π (φ i a')) → a' - a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _) ∧
      ∀ (γ : CoreArithmeticNs92 k) (p : ℕ), p.Prime → ¬ p ∣ N → (∀ (n : ℕ) (P : SchemesCurvesNs36.CoreArithmeticNs1034 A), ¬ p ∣ n → n • P = 0 → ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ • P = P) → ∀ y ∈ k', γ.1 y = y := by
  obtain ⟨w, hw⟩ := CoreArithmeticNs468.arithmeticAction ((DistribMulAction.toAddMonoidEnd (CoreArithmeticNs92 K) (Fin 8 → SchemesCurvesNs36.CoreArithmeticNs1034 A)).comp (ArtinGaloisNs790.tensor_liouville_le_lem_2 le))
    (AddMonoidHom.mk' (fun a i => π (φ i a)) fun a b => funext fun i => by rw [map_add, map_add]; rfl) (PolynomialRingsNs410.MatrixLinearNs2444 _)
    (fun a o => z.low a fun i => congrFun o i) fun γ a => (H γ a).imp fun a' q => ⟨funext q.1, q.2⟩
  have fin := PolynomialRingsNs606.core_arithmetic_finite_lem_4 PolynomialRingsNs410.sumDef_10 A (mul_ne_zero z.iso.ne MatrixLinearNs996)
  have kill : ∀ a, N • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ → ∀ i, (l * N) • π (φ i a) = 0 := fun a m i => by
    have := z.up _ m i
    rwa [map_nsmul, map_nsmul, map_nsmul, ← mul_smul] at this
  obtain ⟨S, hS⟩ := PolynomialRingsNs606.core_arithmetic_mem_lem_1274 (X := A) (s := {P | (l * N) • P = 0}) fin
  obtain ⟨k', i, le', deg, fx⟩ := ArtinGaloisNs2628.artin_galois_iff_of_finrank_ncard_lem w (ncard_abs_eq_zero_lem_18 MatrixLinearNs996).1 (ncard_abs_eq_zero_lem_18 MatrixLinearNs996).2 ⟨S, fun γ f y o => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact hw γ a a (funext fun i => hS (ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ) f (π (φ i a)) (kill a ((QuotientAddGroup.eq_zero_iff (N • a)).1 o) i))⟩
  refine ⟨k', i, le', deg, fun γ a a' m q => QuotientAddGroup.eq_iff_sub_mem.1 ?_, fun γ p hp n f => (fx γ).2 fun y o => ?_⟩
  · exact (hw (ArtinGaloisNs790.tensor_liouville_le_lem_2 le' γ) a a' (funext q)).symm.trans ((fx (ArtinGaloisNs790.tensor_liouville_le_lem_2 le' γ)).1 γ.2 a ((QuotientAddGroup.eq_zero_iff (N • a)).2 m))
  · obtain ⟨r, l', d, q⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p hp.ne_one
    obtain ⟨t, ht⟩ := CoreArithmeticNs4014.core_arithmetic_eq_of_prime_lem_4 hp n r o
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    have u : w γ (p ^ r • (a : PolynomialRingsStruct384 (Fin h) ⧸ PolynomialRingsNs410.MatrixLinearNs2444 (Fin h))) = p ^ r • (a : PolynomialRingsStruct384 (Fin h) ⧸ PolynomialRingsNs410.MatrixLinearNs2444 (Fin h)) := hw γ (p ^ r • a) (p ^ r • a) (funext fun i =>
      f (l' * N) (π (φ i (p ^ r • a))) (fun v => ((Nat.Prime.dvd_mul hp).1 v).elim d n) (by
        rw [map_nsmul, map_nsmul, ← mul_smul, show l' * N * p ^ r = l * N by rw [q]; ring]
        exact kill a ((QuotientAddGroup.eq_zero_iff (N • a)).1 o) i))
    exact (congrArg (w γ) ht).symm.trans ((map_zsmul (w γ) t _).trans ((congrArg (t • ·) u).trans ht))

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_124 {n k : Type} [Fintype n] [DecidableEq n] [Field k] {r m : ℕ} {E : ℚ → k} {θ : PolynomialRingsStruct384 n → k} (T : PolynomialRingsNs1700 r E θ) (m0 : m ≠ 0) {U : PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n}
    (f : ∀ a, (32 * m ^ 2) • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 n → U a - a ∈ PolynomialRingsNs410.MatrixLinearNs2444 n) (b : MatrixLinearNs1568 n m) : θ (U (polynomialRingsDef_1072 b)) = θ (polynomialRingsDef_1072 b) := by
  have m1 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0
  obtain ⟨a, ha⟩ : ∃ a : PolynomialRingsStruct384 n, 2 • m • a = polynomialRingsDef_1072 b := ⟨(2 * m : ℚ)⁻¹ • polynomialRingsDef_1072 b, by
    rw [← mul_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_mul, Nat.cast_two, mul_inv_cancel₀ (mul_ne_zero two_ne_zero m1), one_smul]⟩
  have pm := PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_242 m0 b
  have lm := f a (by
    rw [show 32 * m ^ 2 = 16 * (m * (2 * m)) by ring, mul_smul, mul_smul, mul_smul, ha]
    exact nsmul_mem pm 16)
  obtain ⟨z, hz⟩ := PolynomialRingsNs2200.polynomial_rings_eq_lem_2782 (PolynomialRingsNs2200.convex_measure_mem_lem_12.1 (nsmul_mem lm m)).1 (PolynomialRingsNs2200.convex_measure_mem_lem_12.1 (nsmul_mem lm m)).2
  obtain ⟨y, hy⟩ := PolynomialRingsNs2200.polynomial_rings_eq_lem_4696 pm lm
  have q : U (polynomialRingsDef_1072 b) = polynomialRingsDef_1072 b + 2 • m • (U a - a) := by rw [smul_sub, smul_sub, ha, ← map_nsmul, ← map_nsmul, ha, add_sub_cancel]
  have s : IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (m • (U a - a)) = y := by
    rw [← hy]
    simp only [PolynomialRingsNs458.polynomial_rings_eq_lem_4414, map_nsmul, LinearMap.smul_apply]
  rw [q, T.convex_measure_exists_lem_240 _ _ (nsmul_mem (nsmul_mem lm m) 2), CoreArithmeticNs3266.ev T (t := 0) (2 * z + y) ?_, PolynomialRingsNs458.supp_coeff_eq_zero_of_mvpoly_poly_lem T, one_mul]
  generalize m • (U a - a) = v at hz s
  simp only [PolynomialRingsNs458.polynomial_rings_eq_lem_4414, map_nsmul, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul] at s ⊢
  push_cast
  linear_combination 4 * hz + 2 * s
end CanonicalHeights.P.CoreArithmeticNs1154

open ArtinGaloisNs790 Module PolynomialRingsNs410 in
theorem CanonicalHeights.P.core_arithmetic_eq_lem_8572 (t : CanonicalHeights.IsMatrixLinearLePred100) (schemes_curves_eq_lem_420 : CanonicalHeights.IsAbelianHeightsExistsPred80) (abs_lt_lem_418 : CanonicalHeights.IsMatrixLinearExistsPred238) (sh : Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs632) : CanonicalHeights.IsPrimeExistsPred98 := by
  intro K _ A m c
  have e : CanonicalHeights.Q →+* ℂ := (IsAlgClosed.lift : CanonicalHeights.Q →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := CoreArithmeticNs1650.K.core_arithmetic_eq_lem_7780 e
  obtain ⟨y, Ω, j, Λ, u, em⟩ := schemes_curves_eq_lem_420 K A m c e
  obtain ⟨M, i, X, π, rfl, b, matrix_linear_eq_lem_6810⟩ := abs_lt_lem_418 K (CanonicalHeights.IsIntegralExistsPred A) e ε _ Ω j hε em.tr
  obtain ⟨W, φ, l, z, mvpoly_poly_le_of_submodule_lem, s⟩ := sh K M _ e ε _ X π b
  obtain ⟨κ, θ, finrankDef_12, lw⟩ := z.schemes_curves_eq_lem_2
  have q := (CoreArithmeticNs4014.matrix_linear_mem_of_mvpoly_poly_lem_134 A.dim _ _ (t.2.1 0 A.dim) rfl).trans (t.2.2.1 0 A.dim _ le_rfl)
  have v0 : CanonicalHeights.convex_measure_le_lem_54 (8 * A.dim) ≠ 0 := mul_ne_zero (by norm_num) (Nat.factorial_ne_zero _)
  have nd : ∀ p : ℕ, p.Prime → ¬ p ∣ CanonicalHeights.convex_measure_le_lem_54 (8 * A.dim) → ∀ a b, ¬ p ∣ 2 ^ a * CanonicalHeights.convex_measure_le_lem_54 (8 * A.dim) ^ b := fun p hp h => CoreArithmeticNs4014.prime_le_lem_88 hp h
  replace q : ((32 * CanonicalHeights.convex_measure_le_lem_54 (8 * A.dim) ^ 2) ^ (2 * (8 * A.dim))).factorial * ((8 ^ (2 * A.dim)).factorial * (16 * CanonicalHeights.convex_measure_le_lem_54 (8 * A.dim) ^ 2)) ≤ CanonicalHeights.absDef_436 1 A.dim := q
  generalize CanonicalHeights.convex_measure_le_lem_54 (8 * A.dim) = v at q v0 nd ⊢
  have MatrixLinearNs996 : 32 * v ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 v0)
  obtain ⟨k, _, le, deg, fx, IsMvpolyPolyCoeffNeZeroPred, matrixLinearDef_962⟩ := CoreArithmeticNs1154.polynomialRingsDef_528 hε em.tr.dim (pow_ne_zero 2 v0)
  obtain ⟨k', _, le', deg_tot_deg_le_lem_6, fx', h_step_hyp_18216⟩ := CoreArithmeticNs1154.core_arithmetic_eq_of_matrix_lem_476 z le (fun γ a => by
    obtain ⟨N, MatrixLinearNs996, hN⟩ := PolynomialRingsNs410.CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
    obtain ⟨U, ac, hU⟩ := lw _ (mvpoly_poly_le_of_submodule_lem _ (fx γ)) N MatrixLinearNs996
    exact ⟨U a, hU a hN, ac.1 a⟩) MatrixLinearNs996
  have c0 : κ ≠ 0 := fun z => finrankDef_12.sg.abelian_heights_ne_zero_lem_360 (m := 4) (by decide) (by norm_num) (linear_recurrence_eq_of_computable_lem 0) (funext fun b => by rw [CoreArithmeticNs1650.CoreArithmeticNs896.core_arithmetic_eq_lem_1276 finrankDef_12, z, zero_mul]; rfl)
  have T : PolynomialRingsNs1700 2 ε θ := PolynomialRingsNs1700.matrix_linear_prop_of_mvpoly_poly_lem e.injective (RingHom.id _) c0 (by simpa only [finrankDef_12.ex, ← finrankDef_12.mvpolyPolyDef_720] using polynomial_rings_eq_lem_4538 finrankDef_12.sg two_ne_zero)
  have mem : ∀ b : CoreArithmeticNs1168.K.MatrixLinearNs1568 (Fin (8 * A.dim)) v, ∃ x : k', algebraMap k' CanonicalHeights.Q x = θ (polynomialRingsDef_1072 b) := fun b =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k') (θ (polynomialRingsDef_1072 b))).2 fun σ => by
      obtain ⟨U, ac, hU⟩ := lw _ (mvpoly_poly_le_of_submodule_lem _ (fx (CanonicalHeights.galois_mem_lem_4 le' σ))) _ MatrixLinearNs996
      exact (ac.2 _ (PolynomialRingsNs2200.up ((dvd_pow_self v two_ne_zero).mul_left 32) (PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_242 v0 b))).1.trans
        (CoreArithmeticNs1154.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 T v0 (fun a o => fx' (CanonicalHeights.galois_mem_lem_4 le_rfl σ) a _ o (hU a o)) b)
  choose x hx using mem
  refine ⟨{ e := e, ε := ε, M := M, k := k', X := X, y := y, j := j, Λ := Λ, u := u, π := π, W := W, φ := φ, l := l, κ := κ,
            θ := θ, sum_exists_of_lin_indep_lem := i, emb := em, matrix_linear_eq_lem_6810 := matrix_linear_eq_lem_6810, un := z, wittSubspaceDef_454 := s, finrankDef_12 := finrankDef_12, le := le.trans le',
            fd := ⟨inferInstance, ?_⟩, fix := fun σ P o => (fx (CanonicalHeights.galois_mem_lem_4 le' σ)).1 P o, law := fun σ N MatrixLinearNs996 => ?_ },
    ⟨W, e.comp (algebraMap k' CanonicalHeights.Q), x, finrankDef_12.sg, ⟨⟨_, le' IsMvpolyPolyCoeffNeZeroPred⟩, (hε _).trans (by push_cast; rfl)⟩, κ, c0, funext fun b => ?_⟩, rfl, rfl,
    fun γ p hp n f g => h_step_hyp_18216 ⟨γ.1, matrixLinearDef_962 γ (fun P => f 8 P (by simpa using nd p hp n 3 0)) fun ζ => g _ ζ (nd p hp n 4 2)⟩ p hp (nd p hp n 5 2) f⟩
  · refine deg_tot_deg_le_lem_6.trans ((Nat.mul_le_mul_left _ deg).trans (le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ q)))
    rw [mul_comm _ (16 * v ^ 2), ← mul_assoc _ (16 * v ^ 2), ← mul_assoc]
  · obtain ⟨U, ac, hU⟩ := lw _ (mvpoly_poly_le_of_submodule_lem _ (fx (CanonicalHeights.galois_mem_lem_4 le' σ))) (32 * N) (mul_ne_zero (by norm_num) MatrixLinearNs996)
    exact ⟨U, ac, fun a o => fx' (CanonicalHeights.galois_mem_lem_4 le_rfl σ) a _ (PolynomialRingsNs2200.up (dvd_mul_right 32 _) o) (hU a (PolynomialRingsNs2200.up (dvd_mul_right 32 N) o)),
      fun a o => hU a (PolynomialRingsNs2200.up (dvd_mul_left N 32) o)⟩
  · have r : CoreArithmeticNs1168.K.IsConvexMeasureExistsPred2 b = linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b) := by ext <;> simp [CoreArithmeticNs1168.K.IsConvexMeasureExistsPred2, linear_recurrence_eq_of_computable_lem, polynomialRingsDef_1072]
    show CoreArithmeticNs1168.K.CoreArithmeticNs1748 W (CoreArithmeticNs1168.K.IsConvexMeasureExistsPred2 b) = κ * e (algebraMap k' CanonicalHeights.Q (x b))
    rw [r, finrankDef_12.mvpolyPolyDef_720, hx]
