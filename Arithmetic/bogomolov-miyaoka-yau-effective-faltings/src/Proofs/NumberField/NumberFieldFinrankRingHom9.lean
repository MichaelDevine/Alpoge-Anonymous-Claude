import Proofs.NumberField.NumberFieldPlaceFinrank28

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module NumberField AuxNs5946
open scoped Classical

def auxDef_2318 {F E : Type} [Field F] [Field E] [Algebra F aux_sym_7787] [Algebra E aux_sym_7787]
    (h : AuxStruct101 F ≤ AuxStruct101 E) (a : F) : E :=
  Classical.choose (h (up a) ⟨a, rfl⟩)

theorem alg_hom_eq_lem_268 {F E : Type} [Field F] [Field E] [Algebra F aux_sym_7787] [Algebra E aux_sym_7787]
    (h : AuxStruct101 F ≤ AuxStruct101 E) (a : F) : algebraMap E aux_sym_7787 (auxDef_2318 h a) = algebraMap F aux_sym_7787 a :=
  Classical.choose_spec (h (up a) ⟨a, rfl⟩)

def ringHomAlgHomDef_70 {F E : Type} [Field F] [Field E] [Algebra F aux_sym_7787] [Algebra E aux_sym_7787]
    (h : AuxStruct101 F ≤ AuxStruct101 E) : F →+* E where
  toFun := auxDef_2318 h
  map_one' := (algebraMap E aux_sym_7787).injective (by rw [alg_hom_eq_lem_268, map_one, map_one])
  map_mul' a b := (algebraMap E aux_sym_7787).injective (by
    rw [alg_hom_eq_lem_268, map_mul, map_mul, alg_hom_eq_lem_268, alg_hom_eq_lem_268])
  map_zero' := (algebraMap E aux_sym_7787).injective (by rw [alg_hom_eq_lem_268, map_zero, map_zero])
  map_add' a b := (algebraMap E aux_sym_7787).injective (by
    rw [alg_hom_eq_lem_268, map_add, map_add, alg_hom_eq_lem_268, alg_hom_eq_lem_268])

theorem aux_lem_15160 : auxDef_11718 := by
  intro aux_sym_10283 aux_sym_7634 F _ _ _ E _ _ _ T h
  let : Algebra F E := (ringHomAlgHomDef_70 h).toAlgebra
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have aux_sym_10764 : ∀ a : F, algebraMap E aux_sym_7787 (algebraMap F E a) = algebraMap F aux_sym_7787 a :=
    alg_hom_eq_lem_268 h
  have hrank : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  obtain ⟨f, t, ht, hft, hS⟩ := aux_sym_7634 F E
  choose S hS h_step_53826 using hS
  refine ⟨fun v => v.comap (algebraMap F E), f, fun v => (t v : ℝ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact_mod_cast ht v
  · intro v a
    show T.inf v (algebraMap F aux_sym_7787 a) = _
    rw [← aux_sym_10764, T.inf_eq]
    rfl
  · intro v a
    show T.fin v (algebraMap F aux_sym_7787 a) = _
    rw [← aux_sym_10764, T.aux_sym_5051, hft, Real.rpow_natCast]
  · intro l
    exact (S l).finite_toSet.subset (fun v aux_sym_6589 => (hS l v).2 aux_sym_6589)
  · intro φ
    rw [aux_sym_10283 F E φ, hrank]
    ring
  · intro φ hφ
    have hsupp :
        Function.support (fun v => (t v : ℝ) * φ (f v)) ⊆ ↑(hφ.toFinset.biUnion S) := by
      intro v aux_sym_6589
      have aux_sym_8036 : φ (f v) ≠ 0 := right_ne_zero_of_mul aux_sym_6589
      simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset,
        Function.mem_support]
      exact ⟨f v, aux_sym_8036, (hS _ v).2 rfl⟩
    rw [finsum_eq_sum_of_support_subset _ hsupp,
      finsum_eq_sum_of_support_subset φ (hφ.coe_toFinset.symm.subset), Finset.sum_biUnion]
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hl : ∀ v ∈ S l, (t v : ℝ) * φ (f v) = t v * φ l := fun v aux_sym_6589 => by
        rw [(hS l v).1 aux_sym_6589]
      rw [Finset.sum_congr rfl hl, ← Finset.sum_mul, ← Nat.cast_sum, h_step_53826 l, hrank]
      ring
    · intro l _ l' _ aux_sym_8036
      rw [Function.onFun, Finset.disjoint_left]
      intro v h1 h2
      exact aux_sym_8036 (((hS l v).1 h1).symm.trans ((hS l' v).1 h2))

end aux_sym_5167.AuxNs6225.AuxNs9
