import Proofs.MatrixLinear.CMvpolyPoly182

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.C
open Matrix Complex MatrixLinearNs2372 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
open Finsupp (degree mapDomain)

def matrixLinearDef_1480 (r : ℕ) : MatrixLinearNs1734 r ℚ →ₗ[ℚ] complexAnalyticDef_96 r → ℚ where
  toFun := matrix_linear_prop_of_prime_lem_26
  map_add' S S' := funext fun o => by simp [matrix_linear_prop_of_prime_lem_26, add_mulVec]
  map_smul' a S := funext fun o => by simp [matrix_linear_prop_of_prime_lem_26, smul_mulVec]
def matrixLinearDef_1020 (β : tensorLiouvilleDef_74 g r M →₀ ℕ) : MatrixLinearNs1734 r ℚ →ₗ[ℚ] ℚ := Fintype.linearCombination ℚ (fun o => (IsMvpolyPolyCardExistsPred10 β o : ℚ)) ∘ₗ matrixLinearDef_1480 r
theorem deg_iff_lem_10 (β : tensorLiouvilleDef_74 g r M →₀ ℕ) (S : MatrixLinearNs1734 r ℚ) : matrixLinearDef_1020 β S = wt (matrix_linear_prop_of_prime_lem_26 S) β := by
  rw [matrixLinearDef_1020, LinearMap.comp_apply, Fintype.linearCombination_apply, sum_eq_lem_1496]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
theorem finrank_deg_sum_iff_lem {β β' : tensorLiouvilleDef_74 g r M →₀ ℕ} : IsDegMemPred 𝔲 β β' ↔ degree β = degree β' ∧ ∀ S ∈ 𝔲, matrixLinearDef_1020 β S = matrixLinearDef_1020 β' S :=
  and_congr_right' (forall₂_congr fun S _ => by rw [deg_iff_lem_10, deg_iff_lem_10, ← sum_eq_lem_1000, ← sum_eq_lem_1000]; rfl)
theorem finrank_sum_mem_lem_4 (Z : CoreArithmeticStepNs2 g r M 𝔲) : ∃ S : Fin (Module.finrank ℚ 𝔲) → MatrixLinearNs1734 r ℚ, (∀ j, S j ∈ 𝔲) ∧
    (∀ i j, matrixLinearDef_1020 (Z.β i) (S j) - matrixLinearDef_1020 (Z.β' i) (S j) = if i = j then 1 else 0) ∧
    ∀ A ∈ 𝔲, A = ∑ j, (matrixLinearDef_1020 (Z.β j) A - matrixLinearDef_1020 (Z.β' j) A) • S j := by
  let e := (LinearMap.pi fun i => (matrixLinearDef_1020 (Z.β i) - matrixLinearDef_1020 (Z.β' i)) ∘ₗ 𝔲.subtype).linearEquivOfInjective
    ((injective_iff_map_eq_zero _).2 fun A h => Subtype.ext (Z.ind A A.2 fun i => finrank_deg_sum_iff_lem.2 ⟨Z.deg i, fun S m =>
      LinearMap.eqOn_span (by rintro _ rfl; exact sub_eq_zero.1 (congrFun h i)) m⟩)) (by simp)
  refine ⟨fun j => e.symm (Pi.single j 1), fun j => (e.symm _).2, fun i j =>
    (congrFun (e.apply_symm_apply (Pi.single j 1)) i).trans (Pi.single_apply _ _ _), fun A h => ?_⟩
  have := congrArg (fun x => 𝔲.subtype (e.symm x)) (pi_eq_sum_univ' (e ⟨A, h⟩))
  simp only [map_sum, map_smul, LinearEquiv.symm_apply_apply] at this
  exact this
theorem finrank_sum_iff_lem_2 (Z : CoreArithmeticStepNs2 g r M 𝔲) : ∃ S : Fin (Module.finrank ℚ 𝔲) → ArtinGaloisNs1088 r, (∀ A, A ∈ submoduleMatrixSubmoduleDef ℂ 𝔲 ↔ ∃ a : _ → ℂ, ∑ j, a j • S j = A) ∧
    ∀ (a : _ → ℂ) i, core_arithmetic_le_lem_114 (Z.β i) (∑ j, a j • S j) = a i + core_arithmetic_le_lem_114 (Z.β' i) (∑ j, a j • S j) := by
  obtain ⟨S, h1, h2, h3⟩ := finrank_sum_mem_lem_4 Z
  refine ⟨fun j => (2 : ℂ) • (S j).map Rat.cast, fun A => ⟨fun h => ?_, ?_⟩, fun a i => ?_⟩
  · refine (Submodule.mem_span_range_iff_exists_fun ℂ).1 (Submodule.span_le.2 ?_ h)
    rintro _ ⟨B, hB, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun j => (matrixLinearDef_1020 (Z.β j) B - matrixLinearDef_1020 (Z.β' j) B : ℚ) / 2, ?_⟩
    conv_rhs => rw [h3 B hB]
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rintro ⟨a, rfl⟩
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h1 j, rfl⟩))
  · simp only [map_sum, map_smul, matrix_linear_mem_lem_554, ← deg_iff_lem_10, sub_eq_iff_eq_add.1 (h2 _ _), smul_eq_mul]
    simp [add_div, mul_add, Finset.sum_add_distrib, apply_ite (Rat.cast : ℚ → ℂ), ite_div]
theorem matrix_linear_mem_lem_1298 (D : TensorLiouvilleNs16 g r M 𝔲) (K : Subfield ℂ) {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) {β β' : tensorLiouvilleDef_74 g r M →₀ ℕ}
    (k : IsDegMemPred 𝔲 β β') : mvpolyPolyDef_182 (co M T) β / mvpolyPolyDef_182 (co M T) β' ∈ polynomialRingsDef_528 K (D.θ T) := by
  obtain ⟨γ, e, j, j', n0, k⟩ := IsAbsExistsPred358 (D.gen T h) k
  rw [← mul_div_mul_right _ _ n0, (k _).1, (k _).2, ← Finset.prod_div_distrib]
  exact prod_mem fun i _ => polynomial_rings_le_lem_372 K (D.θ T) _ _
theorem matrix_linear_prop_lem_1522 (D : TensorLiouvilleNs16 g r M 𝔲) (Z : CoreArithmeticStepNs2 g r M 𝔲) {K E : Subfield ℂ} {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ Z.CoreArithmeticNs16)
    (le : polynomialRingsDef_528 K (D.θ T) ≤ E) (m : ∀ i, mvpolyPolyDef_182 (co M T) (Z.β i) / mvpolyPolyDef_182 (co M T) (Z.β' i) ∈ E) (k₀ k : tensorLiouvilleDef_74 g r M) :
    IsAlgebraic E (co M T k / co M T k₀) := by
  obtain ⟨S, -, -, h3⟩ := finrank_sum_mem_lem_4 Z
  obtain ⟨N, MatrixLinearNs996, a, ha⟩ := prod_exists_lem_4 fun j => matrix_linear_prop_of_prime_lem_26 (S j) k.1 - matrix_linear_prop_of_prime_lem_26 (S j) k₀.1
  have := le (matrix_linear_mem_lem_1298 D K h.1
    (β := Finsupp.single k N + ∑ i, ((a i).toNat • Z.β' i + (-a i).toNat • Z.β i))
    (β' := Finsupp.single k₀ N + ∑ i, ((a i).toNat • Z.β i + (-a i).toNat • Z.β' i)) (finrank_deg_sum_iff_lem.2 ⟨by
      simp only [map_add, map_sum, map_nsmul, Finsupp.degree_single, Z.deg], fun A hA => by
      have e : ∀ o, matrix_linear_prop_of_prime_lem_26 A o = ∑ j, (matrixLinearDef_1020 (Z.β j) A - matrixLinearDef_1020 (Z.β' j) A) * matrix_linear_prop_of_prime_lem_26 (S j) o := fun o => by
        have := congrFun (congrArg (matrixLinearDef_1480 r) (h3 A hA)) o
        simp only [map_sum, map_smul, Finset.sum_apply] at this
        exact this
      simp only [deg_iff_lem_10, map_add, map_sum, map_nsmul, polynomial_rings_eq_zero_lem_274, nsmul_eq_mul] at e ⊢
      rw [e k.1, e k₀.1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : ((a j).toNat : ℚ) - (-a j).toNat = a j := by exact_mod_cast Int.toNat_sub_toNat_neg (a j)
      linear_combination (wt (matrix_linear_prop_of_prime_lem_26 A) (Z.β' j) - wt (matrix_linear_prop_of_prime_lem_26 A) (Z.β j)) * (this.trans (ha j))⟩))
  simp only [matrix_linear_eq_lem_2014, abs_sum_prod_mem_lem_2, matrix_linear_eq_lem_8246, matrix_linear_eq_lem_1586] at this
  rw [mul_div_mul_comm, ← div_pow, ← Finset.prod_div_distrib] at this
  refine .of_pow MatrixLinearNs996 (polynomial_rings_iff_lem_504 ?_)
  have n0 := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => div_ne_zero
    (mul_ne_zero (pow_ne_zero (a i).toNat (h.2 i).2) (pow_ne_zero (-a i).toNat (h.2 i).1))
    (mul_ne_zero (pow_ne_zero (a i).toNat (h.2 i).1) (pow_ne_zero (-a i).toNat (h.2 i).2))
  rw [← mul_div_cancel_right₀ (_ ^ N) n0]
  refine div_mem this (prod_mem fun i _ => ?_)
  rw [mul_div_mul_comm, ← div_pow, ← div_pow, ← inv_div (prod_eq_lem_2 _ _ _) (prod_eq_lem_2 Z.β' _ _)]
  exact mul_mem (pow_mem (inv_mem (m i)) _) (pow_mem (m i) _)
theorem matrix_linear_exists_of_surj_lem_2 (IsMatrixSumEqPred2 : ∀ S ∈ 𝔲, S.IsSymm) (c : complexAnalyticDef_96 r → MatrixLinearNs1568 g M) : ∃ Z : CoreArithmeticStepNs2 g r M 𝔲, ∀ T ∈ absDef_574 g r,
    (∀ o, co M T (o, c o) ≠ 0) → T ∈ Z.CoreArithmeticNs16 := by
  obtain ⟨ψ, hψ⟩ := (matrixLinearDef_1480 r ∘ₗ 𝔲.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun A h => Subtype.ext (matrix_inj_eq_lem_8 (IsMatrixSumEqPred2 _ A.2) h))
  let e := (Module.finBasis ℚ 𝔲).equivFun
  obtain ⟨N, MatrixLinearNs996, a, ha⟩ := prod_exists_lem_4 fun p : _ × complexAnalyticDef_96 r => e (ψ (Pi.single p.2 1)) p.1
  refine ⟨⟨fun i => matrix_det_eq_lem c (fun o => (a (i, o)).toNat) + Finsupp.single (none, c none) (∑ o, (-a (i, o)).toNat),
    fun i => matrix_det_eq_lem c (fun o => (-a (i, o)).toNat) + Finsupp.single (none, c none) (∑ o, (a (i, o)).toNat),
    fun i => by simp only [sum_eq_lem_464, map_add, map_sum, Finsupp.degree_single, add_comm], fun S m h => ?_⟩, fun T hT h => ⟨hT, fun i => ?_⟩⟩
  · refine congrArg Subtype.val ((e.map_eq_zero_iff (x := ⟨S, m⟩)).1 (funext fun i => ?_))
    have := (finrank_deg_sum_iff_lem.1 (h i)).2 S (Submodule.mem_span_singleton_self S)
    rw [deg_iff_lem_10, deg_iff_lem_10, map_add, map_add, polynomial_rings_eq_zero_lem_274, polynomial_rings_eq_zero_lem_274, show matrix_linear_prop_of_prime_lem_26 S none = 0 by simp [matrix_linear_prop_of_prime_lem_26, suppCoeffDef, dotProduct],
      mul_zero, mul_zero, add_zero, add_zero, sum_eq_lem_1496, sum_eq_lem_1496, prod_eq_lem_68, prod_eq_lem_68, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at this
    rw [← show ψ (matrix_linear_prop_of_prime_lem_26 S) = ⟨S, m⟩ from LinearMap.congr_fun hψ ⟨S, m⟩, pi_eq_sum_univ' (matrix_linear_prop_of_prime_lem_26 S), map_sum, map_sum,
      Finset.sum_apply]
    refine (mul_eq_zero.1 (Eq.trans ?_ this)).resolve_left (Nat.cast_ne_zero.2 MatrixLinearNs996.ne')
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    have : ((a (i, o)).toNat : ℚ) - (-a (i, o)).toNat = a (i, o) := by exact_mod_cast Int.toNat_sub_toNat_neg _
    rw [← sub_mul, this, ha, map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · constructor <;> exact (matrix_linear_eq_lem_2014 _ _ _).trans_ne (mul_ne_zero
      (prod_eq_lem_58 _ _ _ ▸ Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)) (matrix_linear_eq_lem_1586 _ _ _ ▸ pow_ne_zero _ (h _)))
theorem matrix_eq_lem_2576 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) (β : tensorLiouvilleDef_74 g r M →₀ ℕ) :
    AnalyticAt ℂ (fun x : Fin (g + r) → Fin (g + r) → ℂ => mvpolyPolyDef_182 (co M (Matrix.of x)) β) T := by
  simpa only [supp_iff_lem_56, one_mul] using mvpoly_poly_eq_lem_680 (f := fun x : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of x))
    (fun k => ((mvpoly_poly_eq_lem_1986 g r).1 T h).2.2.1 _) (monomial β 1)

theorem matrix_linear_eq_lem_2972 (l : coreArithmeticDef_1042) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (coreArithmeticDef_2492 : ConvexMeasureNs1604) : IsMatrixEventuallyPred2 := by
  intro g r M c 𝒯 hg 𝔲 D
  refine ⟨?_, fun Z T hT => ?_⟩
  · choose Z IsConvexMeasureExistsPred82 using matrix_linear_exists_of_surj_lem_2 (g := g) (M := M) D.symm
    refine ⟨_, Set.finite_range Z, fun T hT => ?_⟩
    choose c hc using ((coreArithmeticDef_2492 g r M c 𝒯 hg).off T hT).2
    exact ⟨_, ⟨c, rfl⟩, IsConvexMeasureExistsPred82 c T hT hc⟩
  obtain ⟨S, h1, h2⟩ := finrank_sum_iff_lem_2 Z
  have IsMatrixSumEqPred2 := fun a => submodule_abs_eq_lem_4 D.symm ((h1 _).2 ⟨a, rfl⟩)
  have key : ∀ x ∈ Z.CoreArithmeticNs16, ∀ a : _ → ℂ, x + IsMatrixCoeffMatrixEqZeroPred g (∑ j, a j • S j) ∈ Z.Z ↔
      ∀ i, ex (a i) = mvpolyPolyDef_182 (co M x) (Z.β' i) / mvpolyPolyDef_182 (co M x) (Z.β i) := fun x h a =>
    (and_iff_right (matrix_linear_mem_lem_2646 l mvpoly_poly_eq_lem_1986 h.1 (IsMatrixSumEqPred2 a)).1).trans (funext_iff.trans (forall_congr' fun i => by
      change mvpolyPolyDef_182 _ _ = mvpolyPolyDef_182 _ _ ↔ _
      rw [matrix_linear_eq_lem_7250 l mvpoly_poly_eq_lem_1986 h.1 (IsMatrixSumEqPred2 a), matrix_linear_eq_lem_7250 l mvpoly_poly_eq_lem_1986 h.1 (IsMatrixSumEqPred2 a), h2, add_comm, artin_galois_eq_lem_10166, mul_assoc,
        mul_right_inj' (torus_fourier_ne_zero_lem_4 _)]
      exact (eq_div_iff (h.2 i).1).symm))
  rw [abs_exists_lem_138 l D.symm hT.1]
  refine ⟨?_, ?_, fun z => matrix_linear_prop_lem_1522 D Z hT le_rfl fun i => ?_, ?_⟩
  · rintro _ ⟨A, m, rfl⟩
    have s := submodule_abs_eq_lem_4 D.symm m
    exact ⟨(matrix_linear_mem_lem_2646 l mvpoly_poly_eq_lem_1986 hT.1 s).1, fun i => ⟨(matrix_linear_eq_lem_7250 l mvpoly_poly_eq_lem_1986 hT.1 s _).trans_ne (mul_ne_zero (torus_fourier_ne_zero_lem_4 _) (hT.2 i).1),
      (matrix_linear_eq_lem_7250 l mvpoly_poly_eq_lem_1986 hT.1 s _).trans_ne (mul_ne_zero (torus_fourier_ne_zero_lem_4 _) (hT.2 i).2)⟩⟩
  · refine (Set.countable_range fun n : _ → ℤ => T + IsMatrixCoeffMatrixEqZeroPred g (∑ j, (n j + log (mvpolyPolyDef_182 (co M T) (Z.β' j) /
      mvpolyPolyDef_182 (co M T) (Z.β j)) / (2 * Real.pi * I)) • S j)).mono ?_
    rintro _ ⟨⟨A, m, rfl⟩, z⟩
    obtain ⟨a, rfl⟩ := (h1 A).1 m
    choose n hn using fun i => complex_analytic_eq_lem_660 (((key T hT a).1 z i).trans (polynomial_rings_exists_lem_828 (div_ne_zero (hT.2 i).2 (hT.2 i).1)).symm)
    exact ⟨n, by simp only [sub_eq_iff_eq_add.1 (hn _)]; rfl⟩
  · rw [show mvpolyPolyDef_182 _ _ / mvpolyPolyDef_182 _ _ = 1 from (div_eq_one_iff_eq (hT.2 i).2).2 (congrFun z.2 i)]
    exact one_mem _
  · let ρ := fun (x : Fin (g + r) → Fin (g + r) → ℂ) i =>
      mvpolyPolyDef_182 (co M (Matrix.of x)) (Z.β' i) / mvpolyPolyDef_182 (co M (Matrix.of x)) (Z.β i)
    have IsCoreArithmeticExistsPred468 : ∀ x ∈ Z.CoreArithmeticNs16, ∀ i, ρ x i ≠ 0 := fun x h i => div_ne_zero (h.2 i).2 (h.2 i).1
    refine ⟨fun x => ∑ j, (log (ρ x j / ρ T j) / (2 * Real.pi * I) + log (ρ T j) / (2 * Real.pi * I)) •
      Matrix.of.symm (S j), Finset.analyticAt_fun_sum _ fun j _ => AnalyticAt.fun_smul (.add (.div_const (.clog
        (.div_const ((matrix_eq_lem_2576 mvpoly_poly_eq_lem_1986 hT.1 _).div (matrix_eq_lem_2576 mvpoly_poly_eq_lem_1986 hT.1 _) (hT.2 j).1))
        (show ρ T j / ρ T j ∈ _ by rw [div_self (IsCoreArithmeticExistsPred468 T hT j)]; exact one_mem_slitPlane))) analyticAt_const) analyticAt_const, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_all.2 fun i =>
      ((matrix_eq_lem_2576 mvpoly_poly_eq_lem_1986 hT.1 _).continuousAt.eventually_ne (hT.2 i).1).and
        ((matrix_eq_lem_2576 mvpoly_poly_eq_lem_1986 hT.1 _).continuousAt.eventually_ne (hT.2 i).2))] with x h h'
    exact ⟨(h1 _).2 ⟨_, rfl⟩, (key x ⟨h, h'⟩ _).2 fun i => by
      rw [artin_galois_eq_lem_10166, polynomial_rings_exists_lem_828 (div_ne_zero (IsCoreArithmeticExistsPred468 x ⟨h, h'⟩ i) (IsCoreArithmeticExistsPred468 T hT i)), polynomial_rings_exists_lem_828 (IsCoreArithmeticExistsPred468 T hT i), div_mul_cancel₀ _ (IsCoreArithmeticExistsPred468 T hT i)]
      rfl⟩

end OptimalSubvarieties.C
