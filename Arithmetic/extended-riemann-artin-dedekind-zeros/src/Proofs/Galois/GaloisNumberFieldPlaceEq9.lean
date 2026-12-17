import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlaceEq30

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

noncomputable section

open Polynomial in
theorem galois_number_field_eq_of_prime_lem {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {Q : ℕ} (hQ : Q.Prime) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (_ : Algebra K L')
      (_ : IsScalarTower K L L') (_ : IsGalois K L') (ζ : 𝓞 L'), IsPrimitiveRoot ζ Q ∧
      (∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
        g = 1) ∧
      ∀ p : Ideal (𝓞 K), p.IsMaximal → (Q : 𝓞 K) ∉ p → ¬ idealDef_114 K L p →
        ¬ idealDef_114 K L' p := by
  classical
  have h_step_17208 : Q ≠ 0 := hQ.ne_zero
  have h_step_18664 : 0 < Q := hQ.pos
  have : Fact Q.Prime := ⟨hQ⟩
  have : NeZero Q := ⟨h_step_17208⟩
  obtain ⟨f, h_step_25818, h_step_31136⟩ := IsGalois.is_separable_splitting_field K L
  have aux_sym_706 : f ≠ 0 := h_step_25818.ne_zero
  have aux_sym_8602 : (cyclotomic Q K) ≠ 0 := cyclotomic_ne_zero Q K
  let L' := SplittingField ((cyclotomic Q K).map (algebraMap K L))
  have : FiniteDimensional K L' := Module.Finite.trans L L'
  have : NumberField L' := NumberField.of_module_finite L L'
  have : IsSplittingField K L' (f * cyclotomic Q K) :=
    IsSplittingField.mul (F := K) (K := L) (L := L') f (cyclotomic Q K) aux_sym_706 aux_sym_8602
  have : Normal K L' := Normal.of_isSplittingField (f * cyclotomic Q K)
  have h_step_50758 : IsGalois K L' := { to_normal := inferInstance }
  have : NeZero (Q : L') := ⟨Nat.cast_ne_zero.mpr h_step_17208⟩
  have h_step_42239 : Splits (cyclotomic Q L') := by
    have := SplittingField.splits ((cyclotomic Q K).map (algebraMap K L))
    simpa only [map_cyclotomic] using this
  obtain ⟨μ, hμ0⟩ := h_step_42239.exists_eval_eq_zero (degree_cyclotomic_pos Q L' h_step_18664).ne'
  have hμ : IsPrimitiveRoot μ Q := (isRoot_cyclotomic_iff (R := L')).mp hμ0
  have h_step_20500 : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) →
      g μ = μ → g = 1 := by
    intro g h_step_54951 h_step_16997
    let g' : L' →ₐ[L] L' := { g.toRingEquiv.toRingHom with commutes' := fun r => h_step_54951 r }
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
      rw [map_pow, h_step_16997]
    ext x
    exact DFunLike.congr_fun hg' x
  refine ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, h_step_50758,
    hμ.toInteger, hμ.toInteger_isPrimitiveRoot, ?_, ?_⟩
  · intro g h_step_54951 h_step_46028
    exact h_step_20500 g h_step_54951 (congrArg Subtype.val h_step_46028)
  · intro P h_step_2512 hQP h_step_42294 h_step_5122
    obtain ⟨P', h_step_50271, h_step_15047, aux_sym_8036⟩ := h_step_5122
    apply aux_sym_8036
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    rw [Ideal.mem_inertia] at hg
    have : P'.IsMaximal := h_step_50271
    have h_step_48918 : (P'.under (𝓞 L)).under (𝓞 K) = P := by rw [Ideal.under_under]; exact h_step_15047
    have : (P'.under (𝓞 L)).IsMaximal := Ideal.IsMaximal.under (𝓞 L) P'
    have hbot := eq_of_galois_number_field_lem_9 h_step_42294 (P'.under (𝓞 L)) h_step_48918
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
    have h_step_54951 : ∀ x : L, g (algebraMap L L' x) = algebraMap L L' x := by
      intro x
      rw [← AlgEquiv.restrictNormal_commutes, hres]
      rfl
    apply h_step_20500 g h_step_54951
    set ζ : 𝓞 L' := hμ.toInteger with h_step_35449
    have hζ : IsPrimitiveRoot ζ Q := hμ.toInteger_isPrimitiveRoot
    have h_step_46028 : g • ζ - ζ ∈ P' := hg ζ
    suffices heq : g • ζ = ζ from congrArg Subtype.val heq
    by_contra hne'
    have h_step_22549 : ζ ^ Q = 1 := hζ.pow_eq_one
    have h_step_41966 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', h_step_22549, smul_one]
    have aux_sym_3753 : ζ ^ (Q - 1) * ζ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hQ.one_lt.le, h_step_22549]
    set ν : 𝓞 L' := ζ ^ (Q - 1) * g • ζ with h_step_7405
    have h_step_41985 : ν ^ Q = 1 := by
      rw [h_step_7405, mul_pow, h_step_41966, mul_one, ← pow_mul, mul_comm (Q - 1) Q, pow_mul, h_step_22549, one_pow]
    have h_step_31800 : ν ≠ 1 := by
      intro h1
      apply hne'
      calc g • ζ = (ζ ^ (Q - 1) * ζ) * g • ζ := by rw [aux_sym_3753, one_mul]
        _ = ζ * ν := by rw [h_step_7405]; ring
        _ = ζ := by rw [h1, mul_one]
    have hν : IsPrimitiveRoot ν Q := by
      rw [IsPrimitiveRoot.iff_orderOf]
      rcases hQ.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one h_step_41985) with h | h
      · exact absurd (orderOf_eq_one_iff.mp h) h_step_31800
      · exact h
    have h_step_39205 : 1 - ν ∈ P' := by
      have : (1 : 𝓞 L') - ν = -(ζ ^ (Q - 1)) * (g • ζ - ζ) := by
        rw [h_step_7405]
        linear_combination (-1 : 𝓞 L') * aux_sym_3753
      rw [this]
      exact P'.mul_mem_left _ h_step_46028
    have aux_sym_8200 : (Q : 𝓞 L') = ∏ a ∈ primitiveRoots Q (𝓞 L'), (1 - a) := by
      rw [← eval_one_cyclotomic_prime (R := 𝓞 L') (p := Q),
        cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod]
      simp
    have h_step_49421 : (Q : 𝓞 L') ∈ P' := by
      rw [aux_sym_8200]
      exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ ((mem_primitiveRoots h_step_18664).2 hν)) h_step_39205
    apply hQP
    rw [← h_step_15047]
    change algebraMap (𝓞 K) (𝓞 L') (Q : 𝓞 K) ∈ P'
    rw [map_natCast]
    exact h_step_49421

end

end AuxNs3766

end AuxNs288
