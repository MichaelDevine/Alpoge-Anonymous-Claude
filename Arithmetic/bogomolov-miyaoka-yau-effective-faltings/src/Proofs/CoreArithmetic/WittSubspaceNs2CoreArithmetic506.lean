import Proofs.WittSubspace.WittSubspaceNs2FinPlaceStruct2

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module NumberField DynamicalSetting
open scoped Classical

def coreArithmeticDef_506 {F E : Type} [Field F] [Field E] [Algebra F ArtinGaloisStruct462] [Algebra E ArtinGaloisStruct462]
    (h : ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E) (a : F) : E :=
  Classical.choose (h (up a) ⟨a, rfl⟩)

theorem core_arithmetic_eq_lem_17294 {F E : Type} [Field F] [Field E] [Algebra F ArtinGaloisStruct462] [Algebra E ArtinGaloisStruct462]
    (h : ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E) (a : F) : algebraMap E ArtinGaloisStruct462 (coreArithmeticDef_506 h a) = algebraMap F ArtinGaloisStruct462 a :=
  Classical.choose_spec (h (up a) ⟨a, rfl⟩)

def coreArithmeticDef_2826 {F E : Type} [Field F] [Field E] [Algebra F ArtinGaloisStruct462] [Algebra E ArtinGaloisStruct462]
    (h : ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E) : F →+* E where
  toFun := coreArithmeticDef_506 h
  map_one' := (algebraMap E ArtinGaloisStruct462).injective (by rw [core_arithmetic_eq_lem_17294, map_one, map_one])
  map_mul' a b := (algebraMap E ArtinGaloisStruct462).injective (by
    rw [core_arithmetic_eq_lem_17294, map_mul, map_mul, core_arithmetic_eq_lem_17294, core_arithmetic_eq_lem_17294])
  map_zero' := (algebraMap E ArtinGaloisStruct462).injective (by rw [core_arithmetic_eq_lem_17294, map_zero, map_zero])
  map_add' a b := (algebraMap E ArtinGaloisStruct462).injective (by
    rw [core_arithmetic_eq_lem_17294, map_add, map_add, core_arithmetic_eq_lem_17294, core_arithmetic_eq_lem_17294])

theorem core_arithmetic_eq_lem_11722 : IsWittSubspaceEqPred1318 := by
  intro convexMeasureDef_844 cardDef_78 F _ _ _ E _ _ _ T h
  let : Algebra F E := (coreArithmeticDef_2826 h).toAlgebra
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have mvpoly_poly_ideal_exists_lem_42 : ∀ a : F, algebraMap E ArtinGaloisStruct462 (algebraMap F E a) = algebraMap F ArtinGaloisStruct462 a :=
    core_arithmetic_eq_lem_17294 h
  have hrank : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  obtain ⟨f, t, ht, hft, hS⟩ := cardDef_78 F E
  choose S hS h_log_sum_mem_hyp_26 using hS
  refine ⟨fun v => v.comap (algebraMap F E), f, fun v => (t v : ℝ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact_mod_cast ht v
  · intro v a
    show T.inf v (algebraMap F ArtinGaloisStruct462 a) = _
    rw [← mvpoly_poly_ideal_exists_lem_42, T.inf_eq]
    rfl
  · intro v a
    show T.fin v (algebraMap F ArtinGaloisStruct462 a) = _
    rw [← mvpoly_poly_ideal_exists_lem_42, T.mvpoly_poly_exists_lem_152, hft, Real.rpow_natCast]
  · intro l
    exact (S l).finite_toSet.subset (fun v core_arithmetic_eq_lem_15176 => (hS l v).2 core_arithmetic_eq_lem_15176)
  · intro φ
    rw [convexMeasureDef_844 F E φ, hrank]
    ring
  · intro φ hφ
    have hsupp :
        Function.support (fun v => (t v : ℝ) * φ (f v)) ⊆ ↑(hφ.toFinset.biUnion S) := by
      intro v core_arithmetic_eq_lem_15176
      have coeff_ne_zero_of_val_lem : φ (f v) ≠ 0 := right_ne_zero_of_mul core_arithmetic_eq_lem_15176
      simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset,
        Function.mem_support]
      exact ⟨f v, coeff_ne_zero_of_val_lem, (hS _ v).2 rfl⟩
    rw [finsum_eq_sum_of_support_subset _ hsupp,
      finsum_eq_sum_of_support_subset φ (hφ.coe_toFinset.symm.subset), Finset.sum_biUnion]
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hl : ∀ v ∈ S l, (t v : ℝ) * φ (f v) = t v * φ l := fun v core_arithmetic_eq_lem_15176 => by
        rw [(hS l v).1 core_arithmetic_eq_lem_15176]
      rw [Finset.sum_congr rfl hl, ← Finset.sum_mul, ← Nat.cast_sum, h_log_sum_mem_hyp_26 l, hrank]
      ring
    · intro l _ l' _ coeff_ne_zero_of_val_lem
      rw [Function.onFun, Finset.disjoint_left]
      intro v h1 h2
      exact coeff_ne_zero_of_val_lem (((hS l v).1 h1).symm.trans ((hS l' v).1 h2))

end Arithmetic2.Parshin.WittSubspaceNs2
