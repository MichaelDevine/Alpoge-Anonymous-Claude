import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart8

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

noncomputable section

open Polynomial in
theorem ideal_not_of_galois_prime_lem {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {Q : ℕ} (hQ : Q.Prime) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (_ : Algebra K L')
      (_ : IsScalarTower K L L') (_ : IsGalois K L') (ζ : 𝓞 L'), IsPrimitiveRoot ζ Q ∧
      (∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
        g = 1) ∧
      ∀ p : Ideal (𝓞 K), p.IsMaximal → (Q : 𝓞 K) ∉ p → ¬ IsInfPlaceIdealIdealExistsPred K L p →
        ¬ IsInfPlaceIdealIdealExistsPred K L' p := by
  classical
  have h_ne_zero_hyp_604 : Q ≠ 0 := hQ.ne_zero
  have h_lt_hyp_742 : 0 < Q := hQ.pos
  have : Fact Q.Prime := ⟨hQ⟩
  have : NeZero Q := ⟨h_ne_zero_hyp_604⟩
  obtain ⟨f, h_separable_hyp_12, h_step_hyp_35322⟩ := IsGalois.is_separable_splitting_field K L
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := h_separable_hyp_12.ne_zero
  have infPlaceFinPlaceDiscrDef : (cyclotomic Q K) ≠ 0 := cyclotomic_ne_zero Q K
  let L' := SplittingField ((cyclotomic Q K).map (algebraMap K L))
  have : FiniteDimensional K L' := Module.Finite.trans L L'
  have : NumberField L' := NumberField.of_module_finite L L'
  have : IsSplittingField K L' (f * cyclotomic Q K) :=
    IsSplittingField.mul (F := K) (K := L) (L := L') f (cyclotomic Q K) core_arithmetic_eq_zero_lem_46 infPlaceFinPlaceDiscrDef
  have : Normal K L' := Normal.of_isSplittingField (f * cyclotomic Q K)
  have h_eq_hyp_8870 : IsGalois K L' := { to_normal := inferInstance }
  have : NeZero (Q : L') := ⟨Nat.cast_ne_zero.mpr h_ne_zero_hyp_604⟩
  have h_step_hyp_47738 : Splits (cyclotomic Q L') := by
    have := SplittingField.splits ((cyclotomic Q K).map (algebraMap K L))
    simpa only [map_cyclotomic] using this
  obtain ⟨μ, hμ0⟩ := h_step_hyp_47738.exists_eval_eq_zero (degree_cyclotomic_pos Q L' h_lt_hyp_742).ne'
  have hμ : IsPrimitiveRoot μ Q := (isRoot_cyclotomic_iff (R := L')).mp hμ0
  have h_step_hyp_23158 : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) →
      g μ = μ → g = 1 := by
    intro g h_ideal_mem_hyp_64 h_le_hyp_4682
    let g' : L' →ₐ[L] L' := { g.toRingEquiv.toRingHom with commutes' := fun r => h_ideal_mem_hyp_64 r }
    have hg' : g' = AlgHom.id L L' := by
      refine AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet _) ?_
      intro x hx
      rw [mem_rootSet] at hx
      have hxr : (cyclotomic Q L').IsRoot x := by
        have h2 := hx.2
        simpa only [aeval_def, eval₂_eq_eval_map, map_cyclotomic, IsRoot.def] using h2
      have hxp : IsPrimitiveRoot x Q := (isRoot_cyclotomic_iff (R := L')).mp hxr
      obtain ⟨i, -, rfl⟩ := hμ.eq_pow_of_pow_eq_one hxp.pow_eq_one
      change g (μ ^ i) = μ ^ i
      rw [map_pow, h_le_hyp_4682]
    ext x
    exact DFunLike.congr_fun hg' x
  refine ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, h_eq_hyp_8870,
    hμ.toInteger, hμ.toInteger_isPrimitiveRoot, ?_, ?_⟩
  · intro g h_ideal_mem_hyp_64 h_step_hyp_51982
    exact h_step_hyp_23158 g h_ideal_mem_hyp_64 (congrArg Subtype.val h_step_hyp_51982)
  · intro P h_step_hyp_2918 hQP h_step_hyp_47804 h_sum_eq_zero_hyp
    obtain ⟨P', h_step_hyp_56786, h_step_hyp_17052, coeff_ne_zero_of_val_lem⟩ := h_sum_eq_zero_hyp
    apply coeff_ne_zero_of_val_lem
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    rw [Ideal.mem_inertia] at hg
    have : P'.IsMaximal := h_step_hyp_56786
    have h_ideal_eq_hyp_40 : (P'.under (𝓞 L)).under (𝓞 K) = P := by rw [Ideal.under_under]; exact h_step_hyp_17052
    have : (P'.under (𝓞 L)).IsMaximal := Ideal.IsMaximal.under (𝓞 L) P'
    have hbot := artin_galois_eq_of_galois_ideal_lem_10 h_step_hyp_47804 (P'.under (𝓞 L)) h_ideal_eq_hyp_40
    have hres : g.restrictNormal L ∈ (P'.under (𝓞 L)).inertia Gal(L/K) := by
      rw [Ideal.mem_inertia]
      intro y
      have hy : algebraMap (𝓞 L) (𝓞 L') (g.restrictNormal L • y) =
          g • algebraMap (𝓞 L) (𝓞 L') y := by
        apply Subtype.ext
        exact AlgEquiv.restrictNormal_commutes g L (y : L)
      change algebraMap (𝓞 L) (𝓞 L') _ ∈ P'
      rw [map_sub, hy]
      exact hg _
    rw [hbot, Subgroup.mem_bot] at hres
    have h_ideal_mem_hyp_64 : ∀ x : L, g (algebraMap L L' x) = algebraMap L L' x := by
      intro x
      rw [← AlgEquiv.restrictNormal_commutes, hres]
      rfl
    apply h_step_hyp_23158 g h_ideal_mem_hyp_64
    set ζ : 𝓞 L' := hμ.toInteger with h_step_hyp_40152
    have hζ : IsPrimitiveRoot ζ Q := hμ.toInteger_isPrimitiveRoot
    have h_step_hyp_51982 : g • ζ - ζ ∈ P' := hg ζ
    suffices heq : g • ζ = ζ from congrArg Subtype.val heq
    by_contra hne'
    have h_step_hyp_25500 : ζ ^ Q = 1 := hζ.pow_eq_one
    have h_eq_hyp_7326 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', h_step_hyp_25500, smul_one]
    have matrix_linear_le_lem_796 : ζ ^ (Q - 1) * ζ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hQ.one_lt.le, h_step_hyp_25500]
    set ν : 𝓞 L' := ζ ^ (Q - 1) * g • ζ with h_step_hyp_8420
    have h_step_hyp_47486 : ν ^ Q = 1 := by
      rw [h_step_hyp_8420, mul_pow, h_eq_hyp_7326, mul_one, ← pow_mul, mul_comm (Q - 1) Q, pow_mul, h_step_hyp_25500, one_pow]
    have h_le_hyp_8874 : ν ≠ 1 := by
      intro h1
      apply hne'
      calc g • ζ = (ζ ^ (Q - 1) * ζ) * g • ζ := by rw [matrix_linear_le_lem_796, one_mul]
        _ = ζ * ν := by rw [h_step_hyp_8420]; ring
        _ = ζ := by rw [h1, mul_one]
    have hν : IsPrimitiveRoot ν Q := by
      rw [IsPrimitiveRoot.iff_orderOf]
      rcases hQ.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one h_step_hyp_47486) with h | h
      · exact absurd (orderOf_eq_one_iff.mp h) h_le_hyp_8874
      · exact h
    have h_mem_hyp_3044 : 1 - ν ∈ P' := by
      have : (1 : 𝓞 L') - ν = -(ζ ^ (Q - 1)) * (g • ζ - ζ) := by
        rw [h_step_hyp_8420]
        linear_combination (-1 : 𝓞 L') * matrix_linear_le_lem_796
      rw [this]
      exact P'.mul_mem_left _ h_step_hyp_51982
    have mvpoly_poly_tot_deg_le_lem_206 : (Q : 𝓞 L') = ∏ a ∈ primitiveRoots Q (𝓞 L'), (1 - a) := by
      rw [← eval_one_cyclotomic_prime (R := 𝓞 L') (p := Q),
        cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod]
      simp
    have h_ideal_prime_le_hyp_4 : (Q : 𝓞 L') ∈ P' := by
      rw [mvpoly_poly_tot_deg_le_lem_206]
      exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ ((mem_primitiveRoots h_lt_hyp_742).2 hν)) h_mem_hyp_3044
    apply hQP
    rw [← h_step_hyp_17052]
    change algebraMap (𝓞 K) (𝓞 L') (Q : 𝓞 K) ∈ P'
    rw [map_natCast]
    exact h_ideal_prime_le_hyp_4

end

end ArtinGaloisNs1706

end Deduction
