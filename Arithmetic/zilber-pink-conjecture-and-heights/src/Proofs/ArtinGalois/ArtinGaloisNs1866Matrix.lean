import Proofs.PolynomialRings.ArtinGaloisNs2080MatrixLinearNs1698
import Proofs.ArtinGalois.MatrixLinearNs1606MatrixSumEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs2080.ArtinGaloisNs1866
open Matrix Complex Polynomial PureShimura.L PureShimura.H PureShimura.H.MatrixLinearNs1606
variable {n : ℕ} {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ}

def matrixDef (n : ℕ) (S : Subring ℂ) : Subring (CoreArithmeticNs1920 n ℂ) := S.subtype.mapMatrix.range
theorem artin_galois_iff_lem_762 {S : Subring ℂ} {M : CoreArithmeticNs1920 n ℂ} : M ∈ matrixDef n S ↔ ∀ i j, M i j ∈ S :=
  ⟨fun ⟨M, e⟩ i j => e ▸ (M i j).2, fun h => ⟨of fun i j => ⟨_, h i j⟩, rfl⟩⟩
theorem artin_galois_mem_lem_184 {S : Subring ℂ} {a : ℂ} {M : CoreArithmeticNs1920 n ℂ} (h : a ∈ S) (k : M ∈ matrixDef n S) : a • M ∈ matrixDef n S :=
  artin_galois_iff_lem_762.2 fun i j => mul_mem h (artin_galois_iff_lem_762.1 k i j)
theorem artin_galois_mem_lem_1258 {S : Subring ℂ} {a : ℂ} (h : a ∈ S) (h' : a⁻¹ ∈ S) (p : D.mvpoly_poly_coeff_ne_zero_lem y ∈ matrixDef _ S) (q : D.pm y ∈ matrixDef _ S) :
    core_arithmetic_le_lem_90 D y a ∈ matrixDef _ S := add_mem (add_mem (artin_galois_mem_lem_184 h p) (artin_galois_mem_lem_184 h' q)) (sub_mem (sub_mem (one_mem _) p) q)
theorem matrix_linear_le_lem_226 (c : ℕ) (f : ℤ[X]) : ∃ e : ℕ, ∀ Z : ℤ, 2 ≤ Z → ∀ a, |a| ≤ Z ^ c → |f.eval a| ≤ Z ^ e := by
  induction f using Polynomial.induction_on with
  | C b => exact ⟨b.natAbs, fun Z h a _ => by
      rw [eval_C, ← Int.natCast_natAbs]
      exact (by exact_mod_cast Nat.lt_two_pow_self.le : _ ≤ (2 : ℤ) ^ b.natAbs).trans (by gcongr)⟩
  | add p q a b =>
    obtain ⟨⟨e, a⟩, e', b⟩ := a, b
    exact ⟨e + e' + 1, fun Z h x k => by
      have h1 := (a Z h x k).trans (pow_le_pow_right₀ (one_le_two.trans h) (e.le_add_right e'))
      have h2 := (b Z h x k).trans (pow_le_pow_right₀ (one_le_two.trans h) (e'.le_add_left e))
      rw [eval_add, pow_succ]
      nlinarith [abs_add_le (p.eval x) (q.eval x), abs_nonneg (p.eval x)]⟩
  | monomial k b a => exact a.elim fun e a => ⟨e + c, fun Z h x k => by
      rw [pow_succ, ← mul_assoc, eval_mul, eval_X, abs_mul, pow_add]
      exact mul_le_mul (a Z h x k) k (abs_nonneg _) (by positivity)⟩
theorem matrix_linear_eq_zero_lem_982 {A ι : Type} [Monoid A] {F G : ι → A} (c : ∀ i j, Commute (F i) (G j)) (e : ∀ i, F i * G i = 1) (s : List ι) :
    (s.map F).prod * (s.map G).prod = 1 := by
  induction s with
  | nil => exact mul_one 1
  | cons i s ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc,
      (Commute.list_prod_left _ _ (List.forall_mem_map.2 fun j _ => c j i)).left_comm, ih, mul_one, e]
theorem norm_lt_of_prime_lem {l : ℕ} (h : l.Prime) : ∃ O : ValuationSubring ℂ, O.valuation l < 1 ∧
    (∀ N : ℕ, ¬ l ∣ N → O.valuation N = 1) ∧ ∀ z, IsIntegral ℤ z → z ∈ O := by
  obtain ⟨O, -, k⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (Int.castRingHom ℂ).range)
    (Ideal.span {(l : (Int.castRingHom ℂ).range)}) fun e => by
      obtain ⟨⟨_, z, rfl⟩, e⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
      exact (Nat.prime_iff_prime_int.1 h).not_unit (IsUnit.of_mul_eq_one z (Int.cast_injective (α := ℂ) (by
        simpa using congrArg Subtype.val e)))
  replace k : O.valuation l < 1 := k ⟨_, Ideal.mem_span_singleton_self _, rfl⟩
  have i : ∀ z : ℤ, O.valuation z ≤ 1 := fun z => (O.valuation_le_one_iff _).2 (intCast_mem _ z)
  refine ⟨O, k, fun N d => (i N).eq_of_not_lt fun b => ?_, fun z a => ?_⟩
  · obtain ⟨u, w, e⟩ := (Nat.isCoprime_iff_coprime.2 (h.coprime_iff_not_dvd.2 d)).map (Int.castRingHom ℤ)
    have := congrArg (fun z : ℤ => O.valuation z) e
    simp only [eq_intCast, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, map_one] at this
    exact this.not_lt (O.valuation.map_add_lt ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' (i u)).trans_lt k))
      ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' (i w)).trans_lt b)))
  · obtain ⟨b, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := ℂ)).1 a.tower_top
    exact b.2
theorem den {ι : Type} [Fintype ι] {x : ι → ℂ} (h : ∀ i, IsAlgebraic ℚ (x i)) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, IsIntegral ℤ (N * x i) := by
  choose d d0 k using fun i => ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (h i)).exists_integral_multiple
  refine ⟨_, Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => d0 i), fun i => ?_⟩
  obtain ⟨c, e⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
  rw [← Int.cast_natCast, e, mul_comm (d i), ← zsmul_eq_mul, mul_smul]
  exact (k i).smul c
theorem artin_galois_eq_lem_4246 (h : y ∈ D.X) (a : ℂ) : core_arithmetic_le_lem_90 D y a * D.mvpoly_poly_coeff_ne_zero_lem y = a • D.mvpoly_poly_coeff_ne_zero_lem y ∧ core_arithmetic_le_lem_90 D y a * D.pm y = a⁻¹ • D.pm y ∧
    (1 - D.mvpoly_poly_coeff_ne_zero_lem y) * core_arithmetic_le_lem_90 D y a = a⁻¹ • D.pm y + (1 - D.mvpoly_poly_coeff_ne_zero_lem y - D.pm y) := by
  have c : CoreArithmeticNs158 D.L (mvpoly_poly_eq_lem_10 y) := core_arithmetic_eq_lem_23454 (connectedComponentIn_subset _ _ h)
  refine ⟨?_, ?_, ?_⟩ <;> refine matrix_linear_eq_lem_4300 c fun s m x e => ?_ <;>
    simp only [← mulVec_mulVec, core_arithmetic_iff_lem_1020, core_arithmetic_eq_lem_25652, coreArithmeticDef_2384, coreArithmeticDef_1290, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, e, mulVec_smul,
      mulVec_sub, mulVec_add, artin_galois_eq_lem_2280 a e, complex_analytic_eq_lem_4] <;> rcases m with rfl | rfl | rfl <;> module
theorem artin_galois_eq_lem_7248 (h : y ∈ D.X) (a : ℂ) (σ : ℂ ≃+* ℂ) : Module.End.IsSemisimple (toLinAlgEquiv' ((core_arithmetic_le_lem_90 D y a).map σ)) := by
  have c := congrArg (fun M => toLinAlgEquiv' (σ.mapMatrix M)) (core_arithmetic_eq_lem_23454 (connectedComponentIn_subset _ _ h) : CoreArithmeticNs158 D.L (mvpoly_poly_eq_lem_10 y))
  have matrix_linear_le_lem_2338 : ∀ (b : ℂ) (M : CoreArithmeticNs1920 D.n ℂ), σ.mapMatrix (b • M) = σ b • σ.mapMatrix M := fun b M =>
    Matrix.ext fun i j => map_mul σ _ _
  change Module.End.IsSemisimple (toLinAlgEquiv' (σ.mapMatrix _))
  simp only [core_arithmetic_le_lem_90, core_arithmetic_iff_lem_1020, core_arithmetic_eq_lem_25652, coreArithmeticDef_2384, coreArithmeticDef_1290, map_add, map_sub, map_mul, map_one, matrix_linear_le_lem_2338, map_smul] at c ⊢
  generalize toLinAlgEquiv' (σ.mapMatrix (IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 y))) = T at c ⊢
  have t := Algebra.self_mem_adjoin_singleton ℂ T
  have p := fun b : ℂ => Subalgebra.smul_mem _ (sub_mem (mul_mem t t) t) b
  have q := fun b : ℂ => Subalgebra.smul_mem _ (add_mem t (mul_mem t t)) b
  refine (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := X * X * X - X) (Separable.squarefree
    ⟨C 2⁻¹ * (-9 * X), C 2⁻¹ * (3 * X ^ 2 - 2), ?_⟩) (by simp only [map_sub, map_mul, aeval_X, c, sub_self])).of_mem_adjoin_singleton
    (add_mem (add_mem (Subalgebra.smul_mem _ (p _) _) (Subalgebra.smul_mem _ (q _) _))
      (sub_mem (sub_mem (one_mem _) (p _)) (q _)))
  have e : (C 2⁻¹ : ℂ[X]) * 2 = 1 := (C_mul (b := 2)).symm.trans (by rw [inv_mul_cancel₀ two_ne_zero, C_1])
  simp only [derivative_sub, derivative_mul, derivative_X]
  linear_combination e

set_option maxHeartbeats 600000 in
theorem ideal_exists_of_prime_lem (tor : IsFinrankNcardAbsLePred8) (mvpoly_poly_ideal_eq_zero_lem_18 : IsPolyPrimeSeparableExistsPred) (c : D.CombinatoricsGraphNs366 y) : (∀ i j, PolynomialRingsNs410 (D.mvpoly_poly_coeff_ne_zero_lem y i j)) ∧ ∀ N₀ : ℕ, 0 < N₀ → ∃ c : ℕ, ∀ Z N : ℕ, 2 ≤ Z →
    0 < N → N ≤ 2 ^ Z → ∃ (l q : ℕ) (O : ValuationSubring ℂ), l.Prime ∧ Z < l ∧ ¬ l ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧
      O.valuation (l : ℂ) < 1 ∧ O.valuation (N₀ : ℂ) = 1 ∧ ∀ σ : ℂ ≃+* ℂ, ∃ g, complexAnalyticDef_62 D q g ∧ matrix_linear_eq_lem_120 D g y = y ∧
        Module.End.IsSemisimple (toLinAlgEquiv' (coeff_deg_sum_mem_lem g)) ∧ ∃ π, ∃ H ∈ matrixDef _ O.toSubring, ∃ H' ∈ matrixDef _ O.toSubring, π ≠ 0 ∧
          O.valuation (σ π) < 1 ∧ H * H' = 1 ∧ coeff_deg_sum_mem_lem g = H * (core_arithmetic_le_lem_90 D y π).map σ ∧ coeff_deg_sum_mem_lem g⁻¹ = (core_arithmetic_le_lem_90 D y π⁻¹).map σ * H' ∧
          (D.mvpoly_poly_coeff_ne_zero_lem y).map σ ∈ matrixDef _ O.toSubring ∧ (D.pm y).map σ ∈ matrixDef _ O.toSubring := by
  obtain ⟨K, s, _, _, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, cm, linear_recurrence_eq_lem_320⟩ := tor D y c
  have al : ∀ a ∈ K, IsAlgebraic ℚ a := fun a h =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨a, h⟩ : K)).algebraMap
  refine ⟨fun i j => al _ (linear_recurrence_eq_lem_486 i j).1, fun N₀ MatrixLinearNs996 => ?_⟩
  have matrixLinearDef_666 : ∀ σ : ℂ ≃+* ℂ, ∃ τ : K ≃ₐ[ℚ] K, ∀ a : K, σ a = τ a := fun σ =>
    ⟨σ.toRingHom.toRatAlgHom.restrictNormal' K, fun a => (σ.toRingHom.toRatAlgHom.restrictNormal_commutes K a).symm⟩
  obtain ⟨θ, t1, t2⟩ : ∃ θ : K, IsIntegral ℤ θ ∧ Function.Injective fun τ : K ≃ₐ[ℚ] K => (τ θ : ℂ) := by
    obtain ⟨d, d0, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic
      (IsGalois.normalBasis ℚ K 1))).exists_integral_multiple
    exact ⟨_, h, fun τ τ' e => (IsGalois.normalBasis ℚ K).injective (smul_right_injective K d0 (by
      simpa only [map_zsmul, ← IsGalois.normalBasis_apply] using Subtype.ext e))⟩
  have mvpolyPolyMvpolyDef_106 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ t1
  obtain ⟨c₁, h1⟩ := mvpoly_poly_ideal_eq_zero_lem_18 _ (minpoly.monic t1) (minpoly.natDegree_pos t1)
    ((congrArg Separable mvpolyPolyMvpolyDef_106).mp (Algebra.IsSeparable.isSeparable ℚ θ))
  have abelianHeightsDef_526 : ∀ τ : K ≃ₐ[ℚ] K, IsIntegral ℤ (τ θ : ℂ) ∧ aeval (τ θ : ℂ) (minpoly ℤ θ) = 0 := fun τ =>
    ⟨t1.map ((K.val.comp (τ : K →ₐ[ℚ] K)).restrictScalars ℤ), (aeval_algHom_apply
      ((K.val.comp (τ : K →ₐ[ℚ] K)).restrictScalars ℤ) θ _).trans (by rw [minpoly.aeval, map_zero])⟩
  have r1 : ∀ (O : ValuationSubring ℂ) (a : ℤ), O.valuation ((minpoly ℤ θ).eval a : ℤ) < 1 →
      ∃ τ : K ≃ₐ[ℚ] K, O.valuation (a - τ θ) < 1 := fun O a h => by
    by_contra! k
    have e := congrArg (fun z : K => O.valuation z) ((Normal.splits inferInstance θ).eval_eq_prod_roots_of_monic
      ((minpoly.monic (t1.tower_top (A := ℚ))).map (algebraMap ℚ K)) a)
    refine h.not_ge (le_of_le_of_eq ?_ (e.symm.trans (congrArg O.valuation ?_)))
    · refine Multiset.prod_induction (fun z : K => 1 ≤ O.valuation z) _ (fun a b p q => (one_le_mul p q).trans_eq
        (map_mul _ _ _).symm) (map_one _).ge (Multiset.forall_mem_map_iff.2 fun r m => ?_)
      obtain ⟨τ, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic θ)
        ((eval_map_algebraMap _ r).symm.trans (isRoot_of_mem_roots m))
      exact k τ
    · rw [mvpolyPolyMvpolyDef_106, Polynomial.map_map, eval_intCast_map, eq_intCast]
      rfl
  generalize minpoly ℤ θ = f at h1 abelianHeightsDef_526 r1
  obtain ⟨N₁, WittSubspaceWeightNs10, h2⟩ := den (x := Sum.elim (fun p : (K ≃ₐ[ℚ] K) × (K ≃ₐ[ℚ] K) => ((p.1 θ : ℂ) - p.2 θ)⁻¹)
    fun p : Bool × Fin D.n × Fin D.n => cond p.1 (D.mvpoly_poly_coeff_ne_zero_lem y) (D.pm y) p.2.1 p.2.2) fun i => al _ (by
      obtain p | ⟨_ | _, i, j⟩ := i
      exacts [inv_mem (sub_mem (p.1 θ).2 (p.2 θ).2), (linear_recurrence_eq_lem_486 i j).2, (linear_recurrence_eq_lem_486 i j).1])
  obtain ⟨c₂, h3⟩ := matrix_linear_le_lem_226 ((N₀ * N₁ + 1) * c₁) ((C (N₁ : ℤ) * f) ^ s.length)
  refine ⟨c₂, fun Z N z n0 n1 => ?_⟩
  have mvpoly_poly_eq_lem_1986 : N₀ * N₁ < 2 ^ (N₀ * N₁) := Nat.lt_two_pow_self
  obtain ⟨l, a, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, a1, a2, a3⟩ := h1 (Z + N₀ * N₁) (N * (N₀ * N₁) : ℕ) (by omega) (by positivity) (by
    rw [Nat.abs_cast, pow_add]; exact_mod_cast Nat.mul_le_mul n1 mvpoly_poly_eq_lem_1986.le)
  rw [Int.natCast_dvd_natCast] at core_arithmetic_le_lem_1308
  obtain ⟨O, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := norm_lt_of_prime_lem l1
  have v1 := polynomial_rings_le_lem_1078 N₁ fun d => core_arithmetic_le_lem_1308 ((d.mul_left _).mul_left _)
  have io : ∀ (σ : ℂ ≃+* ℂ) (x : ℂ), IsIntegral ℤ (N₁ * x) → σ x ∈ O := fun σ x h => (O.valuation_le_one_iff _).1 (by
    simpa [v1] using (O.valuation_le_one_iff _).2 (core_arithmetic_le_lem_1400 _ (h.map σ.toRingHom.toIntAlgHom)))
  have mvpolyPolyIdealDef_138 : ∀ σ : ℂ ≃+* ℂ, D.mvpoly_poly_coeff_ne_zero_lem y ∈ matrixDef _ (O.toSubring.comap σ.toRingHom) ∧ D.pm y ∈ matrixDef _ (O.toSubring.comap σ.toRingHom) :=
    fun σ => ⟨artin_galois_iff_lem_762.2 fun i j => io σ _ (h2 (.inr (true, i, j))), artin_galois_iff_lem_762.2 fun i j => io σ _ (h2 (.inr (false, i, j)))⟩
  obtain ⟨τ₀, h0⟩ := r1 O a (by
    obtain ⟨b, e⟩ := a3
    rw [e, Int.cast_mul, map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (intCast_mem _ b))).trans_lt matrix_linear_le_lem_2040)
  have q0 : 0 < N₁ * (f.eval a).natAbs := mul_pos WittSubspaceWeightNs10 (Int.natAbs_pos.2 a2)
  refine ⟨l, (N₁ * (f.eval a).natAbs) ^ s.length, O, l1, by have := mul_pos MatrixLinearNs996 WittSubspaceWeightNs10; omega, fun d => core_arithmetic_le_lem_1308 (d.mul_right _),
    dvd_pow ((Int.natCast_dvd.1 a3).mul_left _) (linear_recurrence_eq_lem_500 1).exists.choose.pos.ne', pow_pos q0 _, ?_, matrix_linear_le_lem_2040,
    polynomial_rings_le_lem_1078 _ fun d => core_arithmetic_le_lem_1308 ((d.mul_right _).mul_left _), fun σ => ?_⟩
  · have := h3 Z (by exact_mod_cast z) a (a1.trans (by
      rw [pow_mul]
      exact_mod_cast Nat.pow_le_pow_left (show Z + N₀ * N₁ ≤ Z ^ (N₀ * N₁ + 1) by
        have := Nat.mul_le_mul_right Z (mvpoly_poly_eq_lem_1986.trans_le (Nat.pow_le_pow_left z (N₀ * N₁)))
        have := Nat.le_mul_of_pos_right (N₀ * N₁) (two_pos.trans_le z)
        rw [pow_succ]
        rw [Nat.succ_mul] at *
        omega) c₁))
    rw [eval_pow, eval_mul, eval_C, abs_pow, abs_mul, Nat.abs_cast, ← Int.natCast_natAbs] at this
    exact_mod_cast this
  obtain ⟨τ, hτ⟩ := matrixLinearDef_666 σ
  obtain ⟨i₀, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := linear_recurrence_eq_lem_500 τ
  obtain ⟨π, hπ⟩ : ∃ π : ℂ, π = a - (τ⁻¹ * τ₀) θ := ⟨_, rfl⟩
  have p1 : π ∈ K := hπ ▸ sub_mem (intCast_mem _ a) (SetLike.coe_mem _)
  have p2 : IsIntegral ℤ π := hπ ▸ (isIntegral_intCast a).sub (abelianHeightsDef_526 _).1
  obtain ⟨ρ, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ : ∃ ρ : ℂ, IsIntegral ℤ ρ ∧ ((f.eval a).natAbs : ℂ) = π * ρ := by
    obtain ⟨ρ, e⟩ := sub_dvd_eval_sub (a : integralClosure ℤ ℂ) ⟨_, (abelianHeightsDef_526 (τ⁻¹ * τ₀)).1⟩ (f.map (Int.castRingHom _))
    obtain ⟨u, hu⟩ := Int.dvd_natAbs.2 (dvd_refl (f.eval a))
    have z : eval (⟨_, (abelianHeightsDef_526 (τ⁻¹ * τ₀)).1⟩ : integralClosure ℤ ℂ) (f.map (Int.castRingHom _)) = 0 :=
      (eval_map_algebraMap f _).trans (Subtype.ext ((aeval_algHom_apply (integralClosure ℤ ℂ).val _ f).symm.trans (abelianHeightsDef_526 _).2))
    rw [eval_intCast_map, z, sub_zero] at e
    exact ⟨ρ * u, ρ.2.mul (isIntegral_intCast u), by
      rw [← Int.cast_natCast, hu, Int.cast_mul, ← mul_assoc, hπ]; exact congrArg (· * _) (congrArg Subtype.val e)⟩
  have h_eq_hyp_8246 : π ≠ 0 := left_ne_zero_of_mul (matrix_linear_le_lem_512 ▸ Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 a2))
  have val_lt_lem_128 : ∀ (σ' : ℂ ≃+* ℂ) (τ' : K ≃ₐ[ℚ] K), (∀ a : K, σ' a = τ' a) → σ' π = a - (τ' * (τ⁻¹ * τ₀)) θ := fun σ' τ' h => by
    rw [hπ, map_sub, map_intCast, h]; rfl
  have cc' : ∀ a b (σ σ' : ℂ ≃+* ℂ), Commute ((core_arithmetic_le_lem_90 D y a).map σ) ((core_arithmetic_le_lem_90 D y b).map σ') := fun a b σ σ' =>
    (congrArg (Commute · _) (Matrix.ext fun i j => σ'.apply_symm_apply _)).mp
      ((cm (σ.trans σ'.symm) a b).map σ'.mapMatrix)
  have core_arithmetic_iff_lem_206 := matrix_linear_eq_zero_lem_982 (cc' π π⁻¹) fun σ => (map_mul σ.mapMatrix _ _).symm.trans (by rw [(linear_recurrence_eq_lem_222 c.1 h_eq_hyp_8246).2, map_one])
  have matrix_linear_eventually_of_submodule_lem_4 : ∀ b, b = π ∨ b = π⁻¹ → ∃ g, MatrixLinearNs2350 D ((N₁ * (f.eval a).natAbs) ^ s.length) g ∧ matrix_linear_eq_lem_120 D g y = y ∧
      coeff_deg_sum_mem_lem g = (s.map fun σ : ℂ ≃+* ℂ => (core_arithmetic_le_lem_90 D y b).map σ).prod ∧ ∀ H, H = ((s.eraseIdx i₀).map fun σ : ℂ ≃+* ℂ =>
        (core_arithmetic_le_lem_90 D y b).map σ).prod → H ∈ matrixDef _ O.toSubring ∧ coeff_deg_sum_mem_lem g = (core_arithmetic_le_lem_90 D y b).map σ * H := fun b hb => by
    have IsMatrixSumEqPred2 : ∀ P : ℂ → Prop, P π → P π⁻¹ → P b ∧ P b⁻¹ := fun P p q => by
      obtain rfl | rfl := hb
      exacts [⟨p, q⟩, ⟨q, (inv_inv π).symm ▸ p⟩]
    have wittSumDef_2 := IsMatrixSumEqPred2 (· ∈ K) p1 (inv_mem p1)
    obtain ⟨g, g1, g2, coreArithmeticDef_2204⟩ := linear_recurrence_eq_lem_320 b wittSumDef_2.1 (IsMatrixSumEqPred2 (· ≠ 0) h_eq_hyp_8246 (inv_ne_zero h_eq_hyp_8246)).1
    have m1 : ((N₁ * (f.eval a).natAbs : ℕ) : ℂ) • core_arithmetic_le_lem_90 D y b ∈ matrixDef _ (integralClosure ℤ ℂ).toSubring := by
      have u := IsMatrixSumEqPred2 (fun b => IsIntegral ℤ (π * ρ * b)) ((p2.mul core_arithmetic_ne_zero_lem_70).mul p2) (by rwa [mul_right_comm, mul_inv_cancel₀ h_eq_hyp_8246, one_mul])
      have w : ∀ t, (N₁ : ℂ) • cond t (D.mvpoly_poly_coeff_ne_zero_lem y) (D.pm y) ∈ matrixDef _ (integralClosure ℤ ℂ).toSubring :=
        fun t => artin_galois_iff_lem_762.2 fun i j => h2 (.inr (t, i, j))
      rw [Nat.cast_mul, matrix_linear_le_lem_512]
      convert add_mem (add_mem (artin_galois_mem_lem_184 u.1 (w true)) (artin_galois_mem_lem_184 u.2 (w false))) (artin_galois_mem_lem_184 (p2.mul core_arithmetic_ne_zero_lem_70)
        (sub_mem (sub_mem (artin_galois_mem_lem_184 (natCast_mem _ N₁) (one_mem _)) (w true)) (w false))) using 1
      simp only [core_arithmetic_le_lem_90, cond]
      module
    refine ⟨g, ⟨g1, fun i j => ?_⟩, g2, coreArithmeticDef_2204, fun H e => ⟨e ▸ list_prod_mem (List.forall_mem_map.2 fun σ' m => ?_), ?_⟩⟩
    · generalize N₁ * (f.eval a).natAbs = m at m1 q0
      have : ∀ s : List (ℂ ≃+* ℂ), ((m ^ s.length : ℕ) : ℂ) • (s.map fun σ : ℂ ≃+* ℂ => (core_arithmetic_le_lem_90 D y b).map σ).prod ∈
          matrixDef _ (integralClosure ℤ ℂ).toSubring := fun s => by
        induction s with
        | nil => simpa using one_mem _
        | cons σ s ih =>
          rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ', Nat.cast_mul, ← smul_mul_smul_comm]
          exact mul_mem (artin_galois_iff_lem_762.2 fun i j => (congrArg (IsIntegral ℤ) ((map_mul σ _ _).trans (by
            rw [map_natCast]; rfl))).mp (IsIntegral.map σ.toRingHom.toIntAlgHom (artin_galois_iff_lem_762.1 m1 i j))) ih
      obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ)
        (x := (m ^ s.length : ℕ) * g i j)).1 ((congrArg _ (Rat.cast_mul _ _)).mpr (artin_galois_iff_lem_762.1 (coreArithmeticDef_2204 ▸ this s) i j)))
      rw [show g i j = Rat.divInt w (m ^ s.length : ℕ) by
        rw [Rat.divInt_eq_div, show (w : ℚ) = _ from e, Int.cast_natCast, mul_div_cancel_left₀ _ (by positivity)]]
      exact Int.natCast_dvd_natCast.1 (Rat.den_dvd _ _)
    · obtain ⟨i, p, ne, rfl⟩ := List.mem_eraseIdx_iff_getElem.1 m
      obtain ⟨τ', h'⟩ := matrixLinearDef_666 s[i]
      have d : (τ₀ θ : ℂ) - (τ' * (τ⁻¹ * τ₀)) θ ≠ 0 := fun e => ne (congrArg Fin.val (core_arithmetic_le_lem_2850 ⟨i, p⟩ (by
        rwa [show τ = τ' from mul_right_cancel ((mul_inv_cancel_left τ τ₀).trans (t2 (sub_eq_zero.1 e)))])))
      have u : O.valuation (s[i] π) = 1 := by
        have u1 := (O.valuation_le_one_iff _).2 (io (.refl ℂ) _ (h2 (.inl (τ₀, τ' * (τ⁻¹ * τ₀)))))
        have core_arithmetic_eq_lem_20322 := ((O.valuation_le_one_iff _).2 (core_arithmetic_le_lem_1400 _ ((abelianHeightsDef_526 τ₀).1.sub (abelianHeightsDef_526 (τ' * (τ⁻¹ * τ₀))).1))).antisymm
          ((inv_le_one₀ (O.valuation.pos_iff.2 d)).1 ((map_inv₀ _ _).symm.trans_le u1))
        rw [val_lt_lem_128 _ _ h', ← sub_add_sub_cancel _ (τ₀ θ : ℂ), O.valuation.map_add_eq_of_lt_right (h0.trans_eq core_arithmetic_eq_lem_20322.symm), core_arithmetic_eq_lem_20322]
      have w := IsMatrixSumEqPred2 (· ∈ O.toSubring.comap s[i].toRingHom) ((O.valuation_le_one_iff _).1 u.le)
        ((O.valuation_le_one_iff _).1 ((congrArg _ (map_inv₀ s[i] π)).trans_le (by rw [map_inv₀, u, inv_one])))
      exact artin_galois_iff_lem_762.2 fun i j => (artin_galois_iff_lem_762.1 (artin_galois_mem_lem_1258 w.1 w.2 (mvpolyPolyIdealDef_138 _).1 (mvpolyPolyIdealDef_138 _).2) i j :)
    · rw [coeff_deg_sum_mem_lem, coreArithmeticDef_2204, e, ← (((List.getElem_cons_eraseIdx_perm i₀.2).map _).prod_eq' (List.pairwise_map.2
        (List.pairwise_of_forall (cc' b b)))), List.map_cons, List.prod_cons]
      exact congrArg (· * _) (Matrix.ext fun i j => (core_arithmetic_le_lem_4728 ⟨_, artin_galois_iff_lem_762.1 (artin_galois_mem_lem_1258 (S := K.toSubring) wittSumDef_2.1 wittSumDef_2.2
        (artin_galois_iff_lem_762.2 fun i j => (linear_recurrence_eq_lem_486 i j).1) (artin_galois_iff_lem_762.2 fun i j => (linear_recurrence_eq_lem_486 i j).2)) i j⟩).trans (hτ _).symm)
  obtain ⟨g, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := matrix_linear_eventually_of_submodule_lem_4 π (.inl rfl)
  obtain ⟨g', f1, -, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := matrix_linear_eventually_of_submodule_lem_4 π⁻¹ (.inr rfl)
  obtain rfl : g⁻¹ = g' := inv_eq_right_inv (map_injective (Rat.cast_injective (α := ℂ)) (((map_mul
    (Rat.castHom ℂ).mapMatrix g g').trans ((congrArg₂ _ coreArithmeticDef_2204 linear_recurrence_eq_lem_228).trans (core_arithmetic_iff_lem_206 s))).trans (map_one (Rat.castHom ℂ).mapMatrix).symm))
  refine ⟨g, ⟨g1, f1, fun t h => funext fun i => Rat.cast_injective (α := ℂ) (((Rat.castHom ℂ).map_mulVec g t i).trans
    (congrFun (?_ : coeff_deg_sum_mem_lem g *ᵥ _ = Rat.castHom ℂ ∘ t) i))⟩, g2, ?_, π, _, (artin_galois_eq_lem_10278 _ rfl).1, _, (linear_recurrence_eq_lem_836 _ rfl).1, h_eq_hyp_8246, by
      rwa [val_lt_lem_128 σ τ hτ, mul_inv_cancel_left], core_arithmetic_iff_lem_206 _, (artin_galois_eq_lem_10278 _ rfl).2.trans (Commute.list_prod_right _ _
        (List.forall_mem_map.2 fun σ' _ => cc' π π σ σ')).eq, (linear_recurrence_eq_lem_836 _ rfl).2, artin_galois_iff_lem_762.2 fun i j => (artin_galois_iff_lem_762.1 (mvpolyPolyIdealDef_138 σ).1 i j :),
          artin_galois_iff_lem_762.2 fun i j => (artin_galois_iff_lem_762.1 (mvpolyPolyIdealDef_138 σ).2 i j :)⟩
  · have z : core_arithmetic_le_lem_90 D y π *ᵥ (Rat.castHom ℂ ∘ t) = Rat.castHom ℂ ∘ t := by
      rw [artin_galois_eq_lem_2280 π (s := 0) (by
        rw [IsPolyCoeffNatDegNeZeroPred, smul_mulVec, show Rat.castHom ℂ ∘ t = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 t) from funext fun i => (ofReal_ratCast _).symm, matrix_eq_lem_400,
          ← matrix_linear_eq_of_matrix_lem_1158, h y c.1, zero_smul]
        exact funext fun _ => mul_zero _)]
      simp [complex_analytic_eq_lem_4]
    rw [coreArithmeticDef_2204]
    refine List.prod_induction (fun M => M *ᵥ _ = Rat.castHom ℂ ∘ t) (fun M M' p q => by rw [← mulVec_mulVec, q, p])
      (one_mulVec _) (List.forall_mem_map.2 fun σ _ => funext fun i => ?_)
    have := σ.toRingHom.map_mulVec (core_arithmetic_le_lem_90 D y π) (Rat.castHom ℂ ∘ t) i
    rw [z, show σ.toRingHom ∘ Rat.castHom ℂ ∘ t = Rat.castHom ℂ ∘ t from funext fun j => map_ratCast σ _] at this
    exact this.symm.trans (map_ratCast σ _)
  · rw [coreArithmeticDef_2204]
    generalize s = s'
    induction s' with
    | nil => exact (congrArg _ (map_one _)).mpr Module.End.isSemisimple_id
    | cons σ s' ih =>
      rw [List.map_cons, List.prod_cons, map_mul]
      exact .mul_of_commute ((Commute.list_prod_right _ _ (List.forall_mem_map.2 fun σ' _ => cc' π π σ σ')).map _)
        (artin_galois_eq_lem_7248 c.1 π σ) ih

theorem polynomial_rings_le_lem_176 (tor : IsFinrankNcardAbsLePred8) (mvpoly_poly_ideal_eq_zero_lem_18 : IsPolyPrimeSeparableExistsPred) : IsSumLtPred2 := fun D y c => (ideal_exists_of_prime_lem tor mvpoly_poly_ideal_eq_zero_lem_18 c).imp_right fun h N₀ MatrixLinearNs996 =>
  (h N₀ MatrixLinearNs996).imp fun _ h Z N z n0 n1 => by
    obtain ⟨l, q, O, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7, core_arithmetic_le_lem_6554, h⟩ := h Z N z n0 n1
    refine ⟨l, q, O, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7, core_arithmetic_le_lem_6554, fun σ => ?_⟩
    obtain ⟨g, g1, g2, -, π, H, h1, H', h2, -, p1, -, e1, e2, p, q⟩ := h σ
    have matrix_linear_le_lem_2338 : ∀ (b : ℂ) (M : CoreArithmeticNs1920 D.n ℂ), σ.mapMatrix (b • M) = σ b • σ.mapMatrix M := fun b M =>
      Matrix.ext fun i j => map_mul σ _ _
    have linear_recurrence_eq_lem_486 := congrArg σ.mapMatrix (artin_galois_eq_lem_4246 c.1 π).1
    have linear_recurrence_eq_lem_500 := congrArg σ.mapMatrix (artin_galois_eq_lem_4246 c.1 π⁻¹).2.2
    simp only [map_mul, map_add, map_sub, map_one, matrix_linear_le_lem_2338, inv_inv] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
    simp only [RingEquiv.mapMatrix_apply] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
    refine ⟨g, g1, g2, fun i j => ⟨?_, ?_⟩⟩
    · rw [e1, mul_assoc, linear_recurrence_eq_lem_486, mul_smul_comm, Matrix.smul_apply, smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (artin_galois_iff_lem_762.1 (mul_mem h1 p) i j))).trans_lt p1
    · rw [e2, ← mul_assoc, linear_recurrence_eq_lem_500]
      exact artin_galois_iff_lem_762.1 (mul_mem (add_mem (artin_galois_mem_lem_184 ((O.valuation_le_one_iff _).1 p1.le) q)
        (sub_mem (sub_mem (one_mem _) p) q)) h2) i j

theorem artin_galois_eq_lem_7750 (tor : IsFinrankNcardAbsLePred8) (mvpoly_poly_ideal_eq_zero_lem_18 : IsPolyPrimeSeparableExistsPred) : IsValExistsPred24 := fun D y c => by
  obtain ⟨_, h⟩ := (ideal_exists_of_prime_lem tor mvpoly_poly_ideal_eq_zero_lem_18 c).2 1 one_pos
  obtain ⟨-, q, O, -, -, -, -, -, -, -, -, h⟩ := h 2 1 le_rfl one_pos (by norm_num)
  obtain ⟨g, g1, g2, s, π, H, h1, H', h2, h_eq_hyp_8246, p1 : O.valuation π < 1, i, e : _ = H * core_arithmetic_le_lem_90 D y π, -⟩ := h (.refl ℂ)
  have p0 := O.valuation.pos_iff.2 h_eq_hyp_8246
  refine ⟨g, g1.1.1, g2, s.iSup_eigenspace_eq_top, O, (O.valuation π)⁻¹, (one_lt_inv₀ p0).2 p1, fun v μ v0 a b => ?_⟩
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 v0).nonempty
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => O.valuation (v j)
  have ideal_zmod_eventually_lem : 0 < O.valuation (v j) := (Function.ne_iff.1 v0).elim fun i e => (O.valuation.pos_iff.2 e).trans_le (hj i)
  have k : ∀ M ∈ matrixDef _ O.toSubring, O.valuation ((M *ᵥ v) j) ≤ O.valuation (v j) := fun M m => by
    rw [mulVec, dotProduct]
    exact O.valuation.map_sum_le fun i _ => (map_mul _ _ _).trans_le ((mul_le_of_le_one_left'
      ((O.valuation_le_one_iff _).2 (artin_galois_iff_lem_762.1 m j i))).trans (hj i))
  have e1 : H *ᵥ v = (π * μ) • v := by
    rw [mul_smul, ← b, e, ← mulVec_mulVec, ← congrArg (core_arithmetic_le_lem_90 D y π *ᵥ ·) a, mulVec_mulVec v (core_arithmetic_le_lem_90 D y π), (artin_galois_eq_lem_4246 c.1 π).2.1,
      smul_mulVec, a, mulVec_smul, smul_inv_smul₀ h_eq_hyp_8246]
  have e2 : v = (π * μ) • H' *ᵥ v := by rw [← mulVec_smul, ← e1, mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec]
  have linear_recurrence_eq_lem_486 := k H h1
  rw [e1, Pi.smul_apply, smul_eq_mul, map_mul, mul_le_iff_le_one_left ideal_zmod_eventually_lem] at linear_recurrence_eq_lem_486
  refine eq_inv_of_mul_eq_one_right ((map_mul _ _ _).symm.trans (linear_recurrence_eq_lem_486.antisymm ((le_mul_iff_one_le_left ideal_zmod_eventually_lem).1 ?_)))
  exact ((congrArg O.valuation (congrFun e2 j)).trans (map_mul _ _ _)).trans_le (mul_le_mul_right (k H' h2) _)

end PureShimura.ArtinGaloisNs2080.ArtinGaloisNs1866
