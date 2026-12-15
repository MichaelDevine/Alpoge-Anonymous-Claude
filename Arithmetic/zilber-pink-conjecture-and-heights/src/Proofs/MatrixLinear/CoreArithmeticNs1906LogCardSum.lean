import Proofs.ArtinGalois.ArtinGaloisNs2080CoreArithmeticNs2466
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe
import Proofs.MatrixLinear.KMatrixLinearEqPart6
import Proofs.ArtinGalois.CoreArithmeticNs1486FinrankExistsCard
import Proofs.CoreArithmetic.LCoreArithmeticEqPart4
import Proofs.CoreArithmetic.PMatrixEq1374

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.ArtinGaloisNs2080.CoreArithmeticNs1906
open PureShimura Matrix Complex PureShimura.L PureShimura.H.CoreArithmeticNs1486 K Module

theorem log_card_sum_le_lem {G M : Type} [Group G] [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (ρ : G → M →ₗ[ℂ] M)
    (m : ∀ a b u, ρ (a * b) u = ρ b (ρ a u)) (o : ∀ u, ρ 1 u = u) (N : Submodule ℂ M) {T : ℕ → Set G} (t : Monotone T) (t1 : 1 ∈ T 0)
    {S : Set G} (s : ∀ a ∈ S, ∀ k, ∀ b ∈ T k, a * b ∈ T (k + 1) ∧ a⁻¹ * b ∈ T (k + 1)) {u : M} (h : ∀ b ∈ T (finrank ℂ M), ρ b u ∈ N) :
    ∀ a ∈ Subgroup.closure S, ρ a u ∈ N := by
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Submodule ℂ M, ∀ k u, u ∈ V k ↔ ∀ b ∈ T k, ρ b u ∈ N :=
    ⟨fun k => ⨅ b ∈ T k, N.comap (ρ b), fun k u => by simp [Submodule.mem_iInf]⟩
  obtain ⟨k, l, e⟩ : ∃ k ≤ finrank ℂ M, V k ≤ V (k + 1) := by
    by_contra! c
    have : ∀ k ≤ finrank ℂ M + 1, finrank ℂ (V k) + k ≤ finrank ℂ M := fun k => by
      induction k with
      | zero => exact fun _ => (V 0).finrank_le
      | succ k i =>
        intro l
        have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge
          (fun u a => (hV k u).2 fun b q => (hV (k + 1) u).1 a b (t k.le_succ q)) (c k (by omega)))
        have := i (by omega)
        omega
    have := this _ le_rfl
    omega
  have : ∀ a ∈ Subgroup.closure S, ∀ u ∈ V k, ρ a u ∈ V k ∧ ρ a⁻¹ u ∈ V k := fun a q => by
    induction q using Subgroup.closure_induction with
    | mem a q =>
      exact fun u c => ⟨(hV _ _).2 fun b r => by rw [← m]; exact (hV _ _).1 (e c) _ (s a q k b r).1,
        (hV _ _).2 fun b r => by rw [← m]; exact (hV _ _).1 (e c) _ (s a q k b r).2⟩
    | one => exact fun u c => by rw [inv_one, o]; exact ⟨c, c⟩
    | mul a b _ _ p q => exact fun u c => by rw [_root_.mul_inv_rev, m, m]; exact ⟨(q _ (p u c).1).1, (p _ (q u c).2).2⟩
    | inv a _ p => exact fun u c => by rw [inv_inv]; exact (p u c).symm
  intro a q
  rw [← o (ρ a u)]
  exact (hV _ _).1 (this a q u ((hV _ _).2 fun b r => h b (t l r))).1 1 (t k.zero_le t1)

variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} {R : ℕ}
theorem complex_analytic_mem_lem {δ : matrixLinearDef_768 D.n} (g : IsMatrixLinearEqPred634 D.L D.y₀ δ) (u : CoreArithmeticNs1920 D.n ℂ) :
    (1 - D.mvpoly_poly_coeff_ne_zero_lem (arithmeticAction δ y)) * u * D.mvpoly_poly_coeff_ne_zero_lem (arithmeticAction δ y) = 0 ↔ (1 - D.mvpoly_poly_coeff_ne_zero_lem y) * (artinGaloisDef_1108 ℂ δ⁻¹ * u * artinGaloisDef_1108 ℂ δ) * D.mvpoly_poly_coeff_ne_zero_lem y = 0 := by
  rw [← (IsUnit.of_mul_eq_one _ (matrix_linear_eq_lem_8980 (R := ℂ) δ).1).mul_right_eq_zero (b := (1 - D.mvpoly_poly_coeff_ne_zero_lem y) * _ * _),
    ← (IsUnit.of_mul_eq_one _ (matrix_linear_eq_lem_8980 (R := ℂ) δ).2).mul_left_eq_zero (a := artinGaloisDef_1108 ℂ δ * _), core_arithmetic_iff_lem_1020,
    show mvpoly_poly_eq_lem_10 (arithmeticAction δ y) = artinGaloisDef_1108 ℂ δ *ᵥ mvpoly_poly_eq_lem_10 y from (matrix_linear_eq_of_matrix_lem_1158 _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun i j => ofReal_intCast _)),
    MatrixLinearNs2814.IsPolyCoeffNatDegNeZeroPred (matrix_linear_eq_lem_11240 g) (matrix_linear_eq_lem_8980 _).1, core_arithmetic_eq_lem_17558 (matrix_linear_eq_lem_8980 _).2, ← core_arithmetic_iff_lem_1020]
  simp only [mul_sub, sub_mul, one_mul, mul_assoc]
  rw [← mul_assoc (artinGaloisDef_1108 ℂ δ) (artinGaloisDef_1108 ℂ δ⁻¹), (matrix_linear_eq_lem_8980 δ).1, one_mul]
instance mvpolyPolySumDef_2 {s : Sc} {n j : ℕ} [CoreArithmeticNs1070 s n j] {b : Bool} : CoreArithmeticNs226 ℂ s (fun x : MatrixLinearNs1568 n → ℂ => core_arithmetic_eq_lem_9530 x b) (j + 4) :=
  have h : CoreArithmeticNs226 ℂ s (fun a : MatrixLinearNs1568 n → ℂ => a) (j + 4) := CoreArithmeticNs226.id'.up'
  .matrixDef h.c fun x y => CoreArithmeticNs226.matrix_linear_exists_lem_20 (x := (b, x, y)) (h := h)

theorem matrix_linear_le_lem_32 {n k : ℕ} {a b : CoreArithmeticNs1920 n ℤ} (p : ∀ i j, |a i j| ≤ R) (q : ∀ i j, |b i j| ≤ ((n * R + 1) ^ k : ℕ)) (i j) :
    |(a * b) i j| ≤ ((n * R + 1) ^ (k + 1) : ℕ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ =>
    (abs_mul _ _).trans_le (mul_le_mul (p i l) (q l j) (abs_nonneg _) R.cast_nonneg)).trans ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, pow_succ']
  exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_succ _)

variable (lv : PureShimura.F.CanonicalHeights) (bs : PureShimura.IsConvexMeasureEqPred2) (abelianHeightsDef_16 : PureShimura.H.IsMvpolyPolyExistsPred248)
include lv bs abelianHeightsDef_16
theorem card_le_lem_444 (ge : IsAbsExistsPred132 D 3 R) (m : y ∈ D.X) {u : CoreArithmeticNs1920 D.n ℂ} (h : ∀ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, (∀ i j, |δ.1 i j| ≤ ((D.n * R + 1) ^ (D.n * D.n) : ℕ)) →
    (1 - D.mvpoly_poly_coeff_ne_zero_lem (arithmeticAction δ y)) * u * D.mvpoly_poly_coeff_ne_zero_lem (arithmeticAction δ y) = 0) : tensorLiouvilleDef_74 D u := by
  obtain ⟨r, θ, 𝒯, b⟩ := bs D 3 three_pos dvd_rfl
  have g := fun δ (c : δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) => (((lv D 3).1 _).1 c).1
  refine matrix_linear_prop_of_mvpoly_poly_lem_538 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478 (S := Set.range fun δ : D.core_arithmetic_eq_of_matrix_lem_476 3 => arithmeticAction δ.1 y)
    (Set.range_subset_iff.2 fun δ => (g _ δ.2).2.le ⟨y, m, rfl⟩)
    (fun P k => (abelianHeightsDef_16 D 3 _ θ 𝒯 three_pos dvd_rfl b).1 y m P fun γ c => k _ ⟨⟨γ, c⟩, rfl⟩)
    (Set.forall_mem_range.2 fun δ => (complex_analytic_mem_lem (g _ δ.2) u).2 ?_)
  have := log_card_sum_le_lem (fun δ : matrixLinearDef_768 D.n => LinearMap.mulLeftRight ℂ (artinGaloisDef_1108 ℂ δ⁻¹, artinGaloisDef_1108 ℂ δ))
    (fun a b u => by simp only [LinearMap.mulLeftRight_apply, _root_.mul_inv_rev, matrix_eq_lem_940, mul_assoc])
    (fun u => by simp only [LinearMap.mulLeftRight_apply, inv_one, matrix_eq_lem_1670, one_mul, mul_one])
    (LinearMap.ker (LinearMap.mulLeftRight ℂ (1 - D.mvpoly_poly_coeff_ne_zero_lem y, D.mvpoly_poly_coeff_ne_zero_lem y)))
    (T := fun k => {δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 | ∀ i j, |δ.1 i j| ≤ ((D.n * R + 1) ^ k : ℕ)})
    (fun k l e δ q => ⟨q.1, fun i j => (q.2 i j).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.succ_pos _) e))⟩)
    ⟨one_mem _, fun i j => by rw [Units.val_one, one_apply]; split_ifs <;> simp⟩
    (S := {γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 | MatrixLinearNs1282 R γ}) (fun a p k b q => ⟨⟨mul_mem p.1 q.1, matrix_linear_le_lem_32 (fun i j => (p.2 i j).1) q.2⟩, mul_mem (inv_mem p.1) q.1,
      matrix_linear_le_lem_32 (fun i j => (p.2 i j).2) q.2⟩) (u := u) (fun b q => by
        rw [finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at q
        simpa only [LinearMap.mem_ker, LinearMap.mulLeftRight_apply] using (complex_analytic_mem_lem (g b q.1) u).1 (h b q.1 q.2)) δ (ge.1 δ.2)
  simpa only [LinearMap.mem_ker, LinearMap.mulLeftRight_apply] using this

theorem matrix_linear_prop_of_matrix_lem (artinGaloisDef_260 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (deriv_norm_integral_le_lem : MvpolyPolyCardStruct74) : IsPolynomialRingsLePred174 := fun D R y m h ge ay => by
  have B := h.1
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 B) D 0 := ⟨h⟩
  have : LinearRecurrenceNs138 ℝ (coreArithmeticDef_2880 B) y 0 := ⟨ay⟩
  have card_le_lem_444 := fun u => card_le_lem_444 lv bs abelianHeightsDef_16 ge m (u := u)
  have IsCoreArithmeticLtPred24 := absDef (coreArithmeticDef_2880 B) ((D.n * R + 1) ^ (D.n * D.n)) 4
  generalize (D.n * R + 1) ^ (D.n * D.n) = c at card_le_lem_444 IsCoreArithmeticLtPred24
  have fin : {δ : D.core_arithmetic_eq_of_matrix_lem_476 3 | ∀ i j, |δ.1.1 i j| ≤ c}.Finite :=
    ((Set.Finite.pi' fun i => Set.Finite.pi' fun j => Set.finite_Icc (-c : ℤ) c).preimage (f := fun δ : D.core_arithmetic_eq_of_matrix_lem_476 3 => δ.1.1)
      (Units.val_injective.comp Subtype.val_injective).injOn).subset fun δ q i j => abs_le.1 (q i j)
  have matrix_linear_le_lem_2338 : ∀ δ : matrixLinearDef_768 D.n, (∀ i j, |δ.1 i j| ≤ c) → LinearRecurrenceNs138 ℝ (coreArithmeticDef_2880 B) (arithmeticAction δ y) 8 := fun δ q =>
    have : ∀ i j, CoreArithmeticNs1070 (coreArithmeticDef_2880 B) (δ.1 i j).natAbs 4 := fun i j => .exp_abs_eq_lem ((q i j).trans (Nat.cast_le.2 IsCoreArithmeticLtPred24))
    ⟨core_arithmetic_le_lem _ 8⟩
  have sc : ∀ {M : CoreArithmeticNs1920 D.n ℂ}, IsArtinGaloisEqPred1018 ℝ ((coreArithmeticDef_2880 B).convex_measure_le_lem_54 20) M → ∀ i j, PolynomialRingsNs410 (A 21 R) (M i j) := fun q i j =>
    PolynomialRingsNs274.polynomial_rings_le_lem_1476 ((CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.2.2 (A 20 R) _ (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B)).2 fun t => q (i, j, t)) ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le
  refine ⟨(A 9 (A 40 R)).factorial, ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B (ArtinGaloisNs2270.up ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le), fin.toFinset, Nat.factorial_pos _, fun O w c0 c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 i j => ?_⟩
  obtain ⟨pt, p0, p1, p2⟩ := matrix_mem_of_det_val_lem O w c1
  have mv : ∀ (W : CoreArithmeticNs1920 D.n ℤ) a, (Int.castRingHom ℂ).mapMatrix W *ᵥ artinGaloisDef_98 ℂ a = artinGaloisDef_98 ℂ (W *ᵥ a) := fun W a =>
    funext fun i => ((Int.castRingHom ℂ).map_mulVec W a i).symm
  have az : ∀ a, ad D.L ℂ (artinGaloisDef_98 ℂ a) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ a) := fun a =>
    (PureShimura.H.MatrixLinearNs1606.matrix_sum_eq_lem_132 (Int.castRingHom ℂ) a).symm
  have := deriv_norm_integral_le_lem (MatrixLinearNs1568 D.n) {f | MatrixLinearNs2040 ℂ ((coreArithmeticDef_2880 B).convex_measure_le_lem_54 40) f ∧ O.valuation (f pt) < 1} (fun x => (core_arithmetic_eq_lem_9530 x true - 1 : CoreArithmeticNs1920 D.n ℂ) i j) (A 40 R) (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B)
    (absDef (coreArithmeticDef_2880 B) _ 40) (Set.forall_mem_insert.2 ⟨mvpoly_poly_coeff_ne_zero_lem (coreArithmeticDef_2880 B) 40, fun f q => q.1⟩) (fun x x1 u0 => ?_) O c0 pt p0 fun f q => q.2
  · beta_reduce at this
    rwa [p1, ← map_one (Int.castRingHom ℂ).mapMatrix, ← map_sub] at this
  have us : ∀ F : (MatrixLinearNs1568 D.n → ℂ) → CoreArithmeticNs1920 D.n ℂ, MatrixLinearNs2040 ℂ ((coreArithmeticDef_2880 B).convex_measure_le_lem_54 40) F → (∀ i j, O.valuation (F pt i j) < 1) → F x = 0 := fun F p q =>
    Matrix.ext fun i j => u0 (F · i j) ⟨fun t => p (i, j, t), q i j⟩
  refine congrFun (congrFun (sub_eq_zero.2 (mvpoly_poly_eq_lem artinGaloisDef_260 (w := core_arithmetic_eq_lem_9530 x true) (w' := core_arithmetic_eq_lem_9530 x false) (fun i j => (x1 _).isIntegral)
    (sub_eq_zero.1 (us (fun x => core_arithmetic_eq_lem_9530 x true * core_arithmetic_eq_lem_9530 x false - 1) (mvpoly_poly_coeff_ne_zero_lem _ 40) fun i j => ?_)) (fun z => ?_) (fun a k => ?_)
      fun σ => card_le_lem_444 _ fun δ k q => ?_)) i) j
  · simp only [p2, sub_self, Matrix.zero_apply, map_zero, zero_lt_one]
  · have s : ∀ i, (Pi.single i 1 : IsPolynomialRingsEqPred490 D.n ℂ) = artinGaloisDef_98 ℂ (Pi.single i 1) := fun i => funext fun k => by
      simp only [artinGaloisDef_98, Pi.single_apply]; split_ifs <;> simp
    have core_arithmetic_eq_lem_20322 : ∀ l, core_arithmetic_eq_lem_9530 x true * ad D.L ℂ (Pi.single l 1) = ad D.L ℂ (core_arithmetic_eq_lem_9530 x true *ᵥ Pi.single l 1) * core_arithmetic_eq_lem_9530 x true := fun l =>
      sub_eq_zero.1 (us (fun x => core_arithmetic_eq_lem_9530 x true * ad D.L ℂ (Pi.single l 1) - ad D.L ℂ (core_arithmetic_eq_lem_9530 x true *ᵥ Pi.single l 1) * core_arithmetic_eq_lem_9530 x true) (mvpoly_poly_coeff_ne_zero_lem _ 40)
        fun i j => by
          simp only [p1, s, mv, az]
          rw [← map_mul, ← map_mul, ← map_sub]
          exact c2 _ i j)
    rw [pi_eq_sum_univ' z]
    simp only [sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314, mulVec_sum, mulVec_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    simp only [core_arithmetic_eq_lem_20322]
  · have complexAnalyticDef_58 : ∀ a : IsPolynomialRingsEqPred490 D.n ℤ, mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a)) = artinGaloisDef_98 ℂ a := fun a => funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, submoduleDef_248]
    have mvpolyPolyDef_976 := (CoreArithmeticNs186.core_arithmetic_eq_lem_4304 (Fin D.n) (A 21 R)
        {l | ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, (∀ i j, |δ.1 i j| ≤ c) ∧ ∃ i, l = D.artinGaloisDef_152 (arithmeticAction δ y) i} (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134       B) (absDef (coreArithmeticDef_2880 B) _ 21)
        fun l ⟨δ, _, q, i, e⟩ t => by have := matrix_linear_le_lem_2338 δ q; rw [e]; exact sc (M := D.artinGaloisDef_152 (arithmeticAction                δ y)) (core_arithmetic_le_lem _ 20) i t.1).1 (submoduleDef_248 a) (fun l ⟨δ, g, _, i, e⟩ => by
          rw [e]
          exact (congrFun (matrix_linear_mem_lem_1208 _ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a))) i).trans (by
            rw [k _ ((((lv D 3).1 _).1 g).1.2.le ⟨y, m, rfl⟩)]; exact ofReal_zero)) fun                             i => Rat.den_intCast _
    have := (AddSubgroup.closure_le ((core_arithmetic_eq_lem_9530 x true - 1).mulVecLin.toAddMonoidHom.comp
      ((Rat.castHom ℂ).compLeft (Fin D.n)).toAddMonoidHom).ker).2 ?_ mvpolyPolyDef_976
    · replace this : (core_arithmetic_eq_lem_9530 x true - 1) *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a)) = 0 := this
      rwa [complexAnalyticDef_58, sub_mulVec, one_mulVec, sub_eq_zero] at this
    rintro z ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩
    obtain ⟨a, rfl⟩ : ∃ a, z = submoduleDef_248 a := ⟨fun i => (z i).num, funext fun i => (Rat.coe_int_num_of_den_eq_one (matrix_linear_ne_zero_lem_38 i).1).symm⟩
    have : ∀ i, CoreArithmeticNs1070 (coreArithmeticDef_2880 B) (a i).natAbs 22 := fun i => .exp_abs_eq_lem (by
      have := (matrix_linear_ne_zero_lem_38 i).2
      rw [ArtinGaloisNs2270.core_arithmetic_le_lem_2860, submoduleDef_248] at this
      exact_mod_cast this)
    show (core_arithmetic_eq_lem_9530 x true - 1) *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a)) = 0
    rw [complexAnalyticDef_58, sub_mulVec, one_mulVec]
    refine funext fun i => u0 (fun x => (core_arithmetic_eq_lem_9530 x true *ᵥ artinGaloisDef_98 ℂ a - artinGaloisDef_98 ℂ a) i) ⟨mvpoly_poly_coeff_ne_zero_lem _ 40, ?_⟩
    beta_reduce
    rw [p1, mv, Pi.sub_apply, ← Int.cast_sub]
    refine matrix_linear_eq_lem_12938 a (fun v core_arithmetic_eq_lem_15176 => funext fun l => ofReal_injective ((congrFun (matrix_linear_mem_lem_1208 v _) l).symm.trans (congrFun (matrix_linear_eq_zero_of_det_lem
      (card_le_lem_444 _ fun δ g q => ?_) core_arithmetic_eq_lem_15176) l))) i
    have e : Commute (ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a)))) (D.artinGaloisDef_152 (arithmeticAction δ y)) := (sub_eq_zero.1 ((matrix_linear_eq_lem_4996 _ _).symm.trans
      ((congrArg _ (funext fun l => matrix_linear_mem_lem_1776 _ ⟨δ, g, q, l, rfl⟩)).trans sum_eq_zero_lem_176))).symm
    rw [mul_assoc, (show Commute _ (D.mvpoly_poly_coeff_ne_zero_lem (arithmeticAction δ y)) from (((e.smul_right I).add_right (e.pow_right 2)).smul_right _).neg_right).eq,
      ← mul_assoc, sub_mul, one_mul, CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_7698 ((((lv D 3).1 _).1 g).1.2.le ⟨y, m, rfl⟩), sub_self, zero_mul]
  · have := matrix_linear_le_lem_2338 δ q
    have : LinearRecurrenceNs138 ℂ (coreArithmeticDef_2880 B) ((D.mvpoly_poly_coeff_ne_zero_lem (arithmeticAction δ y)).map σ.symm) 21 := ⟨fun t => (CoreArithmeticNs186.norm_le_lem_130 _ _ (sc (core_arithmetic_le_lem _ 20) t.1 t.2.1)).2.2.2.1 σ.symm⟩
    have := congrArg σ.mapMatrix (us (fun x => (1 - (D.mvpoly_poly_coeff_ne_zero_lem (arithmeticAction δ y)).map σ.symm) * core_arithmetic_eq_lem_9530 x true * (D.mvpoly_poly_coeff_ne_zero_lem (arithmeticAction δ y)).map σ.symm) (mvpoly_poly_coeff_ne_zero_lem _ 40)
      fun i j => by
        simp only [p1]
        exact combinatoricsGraphDef_634 ⟨δ, k⟩ (fin.mem_toFinset.2 q) σ.symm i j)
    simp only [map_mul, map_sub, map_one, map_zero] at this
    rwa [show σ.mapMatrix ((D.mvpoly_poly_coeff_ne_zero_lem (arithmeticAction δ y)).map σ.symm) = D.mvpoly_poly_coeff_ne_zero_lem (arithmeticAction δ y) from σ.mapMatrix.apply_symm_apply _] at this

end PureShimuraBounds.ArtinGaloisNs2080.CoreArithmeticNs1906
