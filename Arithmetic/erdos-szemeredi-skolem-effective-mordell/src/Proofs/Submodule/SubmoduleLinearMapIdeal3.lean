import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs4470

open IsLocalRing

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

abbrev aux_sym_7357 : Type := AdicCompletion (maximalIdeal O) O

lemma alg_hom_eq_lem_167 : maximalIdeal (aux_sym_7357 O) = (maximalIdeal O).map (algebraMap O (aux_sym_7357 O)) :=
  AdicCompletion.maximalIdeal_eq_map

lemma inj : Function.Injective (algebraMap O (aux_sym_7357 O)) := by
  intro a b h
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply] at h
  simpa using AdicCompletion.of_injective (maximalIdeal O) O h

lemma aux_ne_zero_lem_371 {ϖ : O} (hϖ : Irreducible ϖ) (k : ℕ) : algebraMap O (aux_sym_7357 O) ϖ ^ k ≠ 0 := by
  rw [← map_pow, ← map_zero (algebraMap O (aux_sym_7357 O))]
  exact (inj O).ne (pow_ne_zero _ hϖ.ne_zero)

lemma aux_sym_894 {ϖ : O} (hϖ : Irreducible ϖ) :
    maximalIdeal (aux_sym_7357 O) = Ideal.span {algebraMap O (aux_sym_7357 O) ϖ} := by
  have e : (Ideal.span {ϖ}).map (algebraMap O (aux_sym_7357 O)) =
      Ideal.span {algebraMap O (aux_sym_7357 O) ϖ} := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [← e, ← hϖ.maximalIdeal_eq, alg_hom_eq_lem_167]

lemma aux_sym_37 {ϖ : O} (hϖ : Irreducible ϖ) (x : aux_sym_7357 O) (hx : x ≠ 0) :
    ∃ (k : ℕ) (u : aux_sym_7357 O), IsUnit u ∧ x = u * algebraMap O (aux_sym_7357 O) ϖ ^ k := by
  have aux_sym_5406 : ∀ k, maximalIdeal (aux_sym_7357 O) ^ k = Ideal.span {algebraMap O (aux_sym_7357 O) ϖ ^ k} := by
    intro k; rw [aux_sym_894 O hϖ, Ideal.span_singleton_pow]
  have hex : ∃ n, x ∉ maximalIdeal (aux_sym_7357 O) ^ n := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hx
    apply IsHausdorff.haus (I := maximalIdeal (aux_sym_7357 O)) inferInstance x
    intro n
    rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]
    exact h n
  classical
  obtain ⟨n, hn, aux_sym_2099⟩ : ∃ n, x ∉ maximalIdeal (aux_sym_7357 O) ^ n ∧
      ∀ m < n, x ∈ maximalIdeal (aux_sym_7357 O) ^ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_not.mp (Nat.find_min hex hm)⟩
  have aux_sym_1930 : n ≠ 0 := by
    rintro rfl; apply hn; rw [pow_zero, Ideal.one_eq_top]; trivial
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero aux_sym_1930
  have hxk := aux_sym_2099 k (Nat.lt_succ_self k)
  rw [aux_sym_5406, Ideal.mem_span_singleton'] at hxk
  obtain ⟨u, rfl⟩ := hxk
  refine ⟨k, u, ?_, rfl⟩
  rw [← IsLocalRing.notMem_maximalIdeal]
  intro hu
  apply hn
  rw [aux_sym_5406, pow_succ, Ideal.mem_span_singleton]
  rw [aux_sym_894 O hϖ, Ideal.mem_span_singleton] at hu
  obtain ⟨c, rfl⟩ := hu
  exact ⟨c, by ring⟩

lemma aux_lem_594 : IsDomain (aux_sym_7357 O) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have : NoZeroDivisors (aux_sym_7357 O) := ⟨fun {a b} hab => by
    by_contra h
    obtain ⟨ha, hb⟩ := not_or.mp h
    obtain ⟨i, u, hu, rfl⟩ := aux_sym_37 O hϖ a ha
    obtain ⟨j, w, hw, rfl⟩ := aux_sym_37 O hϖ b hb
    have : (u * w) * (algebraMap O (aux_sym_7357 O) ϖ ^ (i + j)) = 0 := by rw [← hab]; ring
    exact aux_ne_zero_lem_371 O hϖ (i + j) ((hu.mul hw).mul_right_eq_zero.mp this)⟩
  exact NoZeroDivisors.to_isDomain _

lemma aux_lem_6978 [IsDomain (aux_sym_7357 O)] : IsDiscreteValuationRing (aux_sym_7357 O) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨algebraMap O (aux_sym_7357 O) ϖ, ?_, fun {x} hx => ?_⟩
  · have h0 : algebraMap O (aux_sym_7357 O) ϖ ≠ 0 := by simpa using aux_ne_zero_lem_371 O hϖ 1
    have hp : Prime (algebraMap O (aux_sym_7357 O) ϖ) := by
      rw [← Ideal.span_singleton_prime h0, ← aux_sym_894 O hϖ]
      exact (maximalIdeal.isMaximal _).isPrime
    exact hp.irreducible
  · obtain ⟨k, u, hu, rfl⟩ := aux_sym_37 O hϖ x hx
    exact ⟨k, hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩

lemma approx (n : ℕ) (y : aux_sym_7357 O) :
    ∃ x, y - algebraMap O (aux_sym_7357 O) x ∈ maximalIdeal (aux_sym_7357 O) ^ n := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (maximalIdeal O) O n y)
  refine ⟨x, ?_⟩
  have hfg : (maximalIdeal O).FG := IsNoetherian.noetherian _
  have h : y - algebraMap O (aux_sym_7357 O) x ∈ (maximalIdeal O ^ n • ⊤ : Submodule O (aux_sym_7357 O)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hfg, LinearMap.mem_ker, map_sub, ← hx,
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.eval_of, Submodule.mkQ_apply, sub_self]
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow, ← alg_hom_eq_lem_167] at h
  exact h

end AuxNs4470

theorem AuxNs4470 : algHomDef := by
  intro O _ _ _
  have := AuxNs4470.aux_lem_594 O
  have := AdicCompletion.flat_of_isNoetherian (IsLocalRing.maximalIdeal O)
  refine ⟨AuxNs4470.aux_sym_7357 O, inferInstance, inferInstance, AuxNs4470.aux_lem_6978 O,
    inferInstance, inferInstance, (AuxNs4470.alg_hom_eq_lem_167 O).symm,
    Module.FaithfullyFlat.of_flat_of_isLocalHom, AuxNs4470.approx O⟩

end aux_sym_5167.AuxNs2369
