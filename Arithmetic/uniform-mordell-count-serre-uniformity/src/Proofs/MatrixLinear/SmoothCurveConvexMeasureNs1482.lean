import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace MatrixLinearNs1800

open IsLocalRing

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

abbrev ConvexMeasureNs1482 : Type := AdicCompletion (maximalIdeal O) O

lemma ideal_inj_eq_lem_6 : maximalIdeal (ConvexMeasureNs1482 O) = (maximalIdeal O).map (algebraMap O (ConvexMeasureNs1482 O)) :=
  AdicCompletion.maximalIdeal_eq_map

lemma inj : Function.Injective (algebraMap O (ConvexMeasureNs1482 O)) := by
  intro a b h
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply] at h
  simpa using AdicCompletion.of_injective (maximalIdeal O) O h

lemma tendsto_prime_ne_zero_lem {ϖ : O} (hϖ : Irreducible ϖ) (k : ℕ) : algebraMap O (ConvexMeasureNs1482 O) ϖ ^ k ≠ 0 := by
  rw [← map_pow, ← map_zero (algebraMap O (ConvexMeasureNs1482 O))]
  exact (inj O).ne (pow_ne_zero _ hϖ.ne_zero)

lemma ideal_eq_of_irred_lem_2 {ϖ : O} (hϖ : Irreducible ϖ) :
    maximalIdeal (ConvexMeasureNs1482 O) = Ideal.span {algebraMap O (ConvexMeasureNs1482 O) ϖ} := by
  have e : (Ideal.span {ϖ}).map (algebraMap O (ConvexMeasureNs1482 O)) =
      Ideal.span {algebraMap O (ConvexMeasureNs1482 O) ϖ} := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [← e, ← hϖ.maximalIdeal_eq, ideal_inj_eq_lem_6]

lemma mvpolyPolyDef_6 {ϖ : O} (hϖ : Irreducible ϖ) (x : ConvexMeasureNs1482 O) (hx : x ≠ 0) :
    ∃ (k : ℕ) (u : ConvexMeasureNs1482 O), IsUnit u ∧ x = u * algebraMap O (ConvexMeasureNs1482 O) ϖ ^ k := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k, maximalIdeal (ConvexMeasureNs1482 O) ^ k = Ideal.span {algebraMap O (ConvexMeasureNs1482 O) ϖ ^ k} := by
    intro k; rw [ideal_eq_of_irred_lem_2 O hϖ, Ideal.span_singleton_pow]
  have hex : ∃ n, x ∉ maximalIdeal (ConvexMeasureNs1482 O) ^ n := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hx
    apply IsHausdorff.haus (I := maximalIdeal (ConvexMeasureNs1482 O)) inferInstance x
    intro n
    rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]
    exact h n
  classical
  obtain ⟨n, hn, artin_galois_exists_of_submodule_matrix_lem⟩ : ∃ n, x ∉ maximalIdeal (ConvexMeasureNs1482 O) ^ n ∧
      ∀ m < n, x ∈ maximalIdeal (ConvexMeasureNs1482 O) ^ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_not.mp (Nat.find_min hex hm)⟩
  have core_arithmetic_le_lem_1142 : n ≠ 0 := by
    rintro rfl; apply hn; rw [pow_zero, Ideal.one_eq_top]; trivial
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero core_arithmetic_le_lem_1142
  have hxk := artin_galois_exists_of_submodule_matrix_lem k (Nat.lt_succ_self k)
  rw [deriv_coeff_nat_deg_le_lem_6, Ideal.mem_span_singleton'] at hxk
  obtain ⟨u, rfl⟩ := hxk
  refine ⟨k, u, ?_, rfl⟩
  rw [← IsLocalRing.notMem_maximalIdeal]
  intro hu
  apply hn
  rw [deriv_coeff_nat_deg_le_lem_6, pow_succ, Ideal.mem_span_singleton]
  rw [ideal_eq_of_irred_lem_2 O hϖ, Ideal.mem_span_singleton] at hu
  obtain ⟨c, rfl⟩ := hu
  exact ⟨c, by ring⟩

lemma matrix_linear_prop_of_convex_lem : IsDomain (ConvexMeasureNs1482 O) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have : NoZeroDivisors (ConvexMeasureNs1482 O) := ⟨fun {a b} hab => by
    by_contra h
    obtain ⟨ha, hb⟩ := not_or.mp h
    obtain ⟨i, u, hu, rfl⟩ := mvpolyPolyDef_6 O hϖ a ha
    obtain ⟨j, w, hw, rfl⟩ := mvpolyPolyDef_6 O hϖ b hb
    have : (u * w) * (algebraMap O (ConvexMeasureNs1482 O) ϖ ^ (i + j)) = 0 := by rw [← hab]; ring
    exact tendsto_prime_ne_zero_lem O hϖ (i + j) ((hu.mul hw).mul_right_eq_zero.mp this)⟩
  exact NoZeroDivisors.to_isDomain _

lemma matrix_linear_eq_lem_2910 [IsDomain (ConvexMeasureNs1482 O)] : IsDiscreteValuationRing (ConvexMeasureNs1482 O) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨algebraMap O (ConvexMeasureNs1482 O) ϖ, ?_, fun {x} hx => ?_⟩
  · have h0 : algebraMap O (ConvexMeasureNs1482 O) ϖ ≠ 0 := by simpa using tendsto_prime_ne_zero_lem O hϖ 1
    have hp : Prime (algebraMap O (ConvexMeasureNs1482 O) ϖ) := by
      rw [← Ideal.span_singleton_prime h0, ← ideal_eq_of_irred_lem_2 O hϖ]
      exact (maximalIdeal.isMaximal _).isPrime
    exact hp.irreducible
  · obtain ⟨k, u, hu, rfl⟩ := mvpolyPolyDef_6 O hϖ x hx
    exact ⟨k, hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩

lemma approx (n : ℕ) (y : ConvexMeasureNs1482 O) :
    ∃ x, y - algebraMap O (ConvexMeasureNs1482 O) x ∈ maximalIdeal (ConvexMeasureNs1482 O) ^ n := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (maximalIdeal O) O n y)
  refine ⟨x, ?_⟩
  have hfg : (maximalIdeal O).FG := IsNoetherian.noetherian _
  have h : y - algebraMap O (ConvexMeasureNs1482 O) x ∈ (maximalIdeal O ^ n • ⊤ : Submodule O (ConvexMeasureNs1482 O)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hfg, LinearMap.mem_ker, map_sub, ← hx,
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.eval_of, Submodule.mkQ_apply, sub_self]
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow, ← ideal_inj_eq_lem_6] at h
  exact h

end MatrixLinearNs1800

theorem MatrixLinearNs1800 : IdealStruct := by
  intro O _ _ _
  have := MatrixLinearNs1800.matrix_linear_prop_of_convex_lem O
  have := AdicCompletion.flat_of_isNoetherian (IsLocalRing.maximalIdeal O)
  refine ⟨MatrixLinearNs1800.ConvexMeasureNs1482 O, inferInstance, inferInstance, MatrixLinearNs1800.matrix_linear_eq_lem_2910 O,
    inferInstance, inferInstance, (MatrixLinearNs1800.ideal_inj_eq_lem_6 O).symm,
    Module.FaithfullyFlat.of_flat_of_isLocalHom, MatrixLinearNs1800.approx O⟩

end Arithmetic2.SmoothCurve
