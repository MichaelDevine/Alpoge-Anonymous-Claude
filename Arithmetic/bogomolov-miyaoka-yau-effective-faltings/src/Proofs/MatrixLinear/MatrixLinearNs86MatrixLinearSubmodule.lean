import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearStruct368

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open Module
open scoped Classical

namespace MatrixLinearNs772

variable {k X Y : Type} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

theorem matrix_linear_prop_of_submodule_lem_54 (E : X →ₗ[k] Y) (W : Submodule k Y) [FiniteDimensional k W]
    (h : LinearMap.range E ≤ W) : IsMatrixLinearEqPred2022 E :=
  Submodule.finiteDimensional_of_le h

theorem submodule_iff_lem_68 (E : X →ₗ[k] Y) : IsMatrixLinearEqPred2022 E ↔ FiniteDimensional k (LinearMap.range E) := Iff.rfl

theorem matrix_linear_eq_of_submodule_lem_36 (E : End k X) (W : Submodule k X) [FiniteDimensional k W] (h : LinearMap.range E ≤ W) :
    matrixLinearDef_904 E = LinearMap.trace k W (E.restrict fun x _ => h (LinearMap.mem_range_self E x)) := by
  have : FiniteDimensional k (LinearMap.range E) := Submodule.finiteDimensional_of_le h
  let ι : LinearMap.range E →ₗ[k] W := Submodule.inclusion h
  let π : W →ₗ[k] LinearMap.range E := E.rangeRestrict ∘ₗ W.subtype
  have h1 : (E.restrict fun x _ => LinearMap.mem_range_self E x) = π ∘ₗ ι := by
    ext x; rfl
  have h2 : (E.restrict fun x _ => h (LinearMap.mem_range_self E x)) = ι ∘ₗ π := by
    ext x; rfl
  unfold matrixLinearDef_904
  rw [h1, h2, LinearMap.trace_comp_comm']

theorem matrix_linear_eq_lem_10680 {R : Type} [AddCommGroup R] [Module k R] [FiniteDimensional k R]
    (f : R →ₗ[k] X) (g : X →ₗ[k] R) : matrixLinearDef_904 (f ∘ₗ g) = LinearMap.trace k R (g ∘ₗ f) := by
  have hle : LinearMap.range (f ∘ₗ g) ≤ LinearMap.range f := LinearMap.range_comp_le_range g f
  rw [matrix_linear_eq_of_submodule_lem_36 _ (LinearMap.range f) hle]
  let f' : R →ₗ[k] LinearMap.range f := f.rangeRestrict
  let g' : LinearMap.range f →ₗ[k] R := g ∘ₗ (LinearMap.range f).subtype
  have h1 : ((f ∘ₗ g).restrict fun x _ => hle (LinearMap.mem_range_self (f ∘ₗ g) x)) = f' ∘ₗ g' := by
    ext x; rfl
  rw [h1, LinearMap.trace_comp_comm']
  rfl


theorem sum_eq_of_lin_indep_submodule_lem {ι : Type} [Fintype ι] (q : ι → X) (m : ι → ι → k) (E : End k X)
    (hq : LinearIndependent k q) (hE : ∀ f, E f ∈ Submodule.span k (Set.range q))
    (hm : ∀ i, E (q i) = ∑ j, m i j • q j) : IsMatrixLinearEqPred2022 E ∧ matrixLinearDef_904 E = ∑ i, m i i := by
  have : FiniteDimensional k (Submodule.span k (Set.range q)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range q)
  have h : LinearMap.range E ≤ Submodule.span k (Set.range q) := by
    rintro _ ⟨f, rfl⟩; exact hE f
  refine ⟨matrix_linear_prop_of_submodule_lem_54 E _ h, ?_⟩
  rw [matrix_linear_eq_of_submodule_lem_36 E _ h]
  let b := Basis.span hq
  rw [LinearMap.trace_eq_matrix_trace k b]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag, LinearMap.toMatrix_apply]
  have : (E.restrict fun x _ => h (LinearMap.mem_range_self E x)) (b i) = ∑ j, m i j • b j := by
    apply Subtype.ext
    simp [b, hm]
  rw [this, b.repr_sum_self]

end MatrixLinearNs772

open MatrixLinearNs772 in
theorem matrix_linear_eq_lem_7300 : IsMatrixLinearEqPred1724 := by
  intro k A V _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E E' hE h_exp_le_hyp_114
    have : FiniteDimensional k (LinearMap.range E) := hE
    have : FiniteDimensional k (LinearMap.range E') := h_exp_le_hyp_114
    refine ⟨matrix_linear_prop_of_submodule_lem_54 _ (LinearMap.range E ⊔ LinearMap.range E') ?_,
      matrix_linear_prop_of_submodule_lem_54 _ (LinearMap.range E ⊔ LinearMap.range E') ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact Submodule.add_mem_sup (LinearMap.mem_range_self E x) (LinearMap.mem_range_self E' x)
    · rintro _ ⟨x, rfl⟩
      exact Submodule.sub_mem_sup (LinearMap.mem_range_self E x) (LinearMap.mem_range_self E' x)
  · intro W _ _ E E' h
    rcases h with h | h
    · have : FiniteDimensional k (LinearMap.range E) := h
      refine matrix_linear_prop_of_submodule_lem_54 _ (LinearMap.range (E' ∘ₗ (LinearMap.range E).subtype)) ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨E x, LinearMap.mem_range_self E x⟩, rfl⟩
    · have : FiniteDimensional k (LinearMap.range E') := h
      exact matrix_linear_prop_of_submodule_lem_54 _ (LinearMap.range E') (LinearMap.range_comp_le_range E E')
  · intro E E' a hE h_exp_le_hyp_114
    have : FiniteDimensional k (LinearMap.range E) := hE
    have : FiniteDimensional k (LinearMap.range E') := h_exp_le_hyp_114
    have h1 : LinearMap.range E ≤ LinearMap.range E ⊔ LinearMap.range E' := le_sup_left
    have h2 : LinearMap.range E' ≤ LinearMap.range E ⊔ LinearMap.range E' := le_sup_right
    have h3 : LinearMap.range (E + E') ≤ LinearMap.range E ⊔ LinearMap.range E' := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.add_mem_sup (LinearMap.mem_range_self E x) (LinearMap.mem_range_self E' x)
    have h4 : LinearMap.range (E - E') ≤ LinearMap.range E ⊔ LinearMap.range E' := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.sub_mem_sup (LinearMap.mem_range_self E x) (LinearMap.mem_range_self E' x)
    have h5 : LinearMap.range (a • E) ≤ LinearMap.range E := by
      rintro _ ⟨x, rfl⟩
      exact ⟨a • x, by simp⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [matrix_linear_eq_of_submodule_lem_36 _ _ h3, matrix_linear_eq_of_submodule_lem_36 E _ h1, matrix_linear_eq_of_submodule_lem_36 E' _ h2, ← map_add]
      congr 1
    · rw [matrix_linear_eq_of_submodule_lem_36 _ _ h4, matrix_linear_eq_of_submodule_lem_36 E _ h1, matrix_linear_eq_of_submodule_lem_36 E' _ h2, ← map_sub]
      congr 1
    · rw [matrix_linear_eq_of_submodule_lem_36 _ _ h5, matrix_linear_eq_of_submodule_lem_36 E _ le_rfl, ← smul_eq_mul, ← map_smul]
      congr 1
  · intro u v hu
    have : FiniteDimensional k (LinearMap.range u) := hu
    have e1 : u ∘ₗ v = (LinearMap.range u).subtype ∘ₗ (u.rangeRestrict ∘ₗ v) := by ext; rfl
    have e2 : v ∘ₗ u = (v ∘ₗ (LinearMap.range u).subtype) ∘ₗ u.rangeRestrict := by ext; rfl
    rw [e1, e2, matrix_linear_eq_lem_10680, matrix_linear_eq_lem_10680]
    rfl
  · intro r q m E hq hE hm
    obtain ⟨h1, h2⟩ := sum_eq_of_lin_indep_submodule_lem q m E hq hE hm
    exact ⟨h1, h2⟩
  · intro I s E hE
    let q : s → (I →₀ k) := fun x => Finsupp.single x.1 1
    have hq : LinearIndependent k q :=
      (Finsupp.linearIndependent_single_one k I).comp _ Subtype.val_injective
    have mvpoly_poly_submodule_exists_lem_6 : ∀ f : I →₀ k, f.support ⊆ s → f ∈ Submodule.span k (Set.range q) := by
      intro f hf
      rw [← Finsupp.sum_single f, Finsupp.sum_of_support_subset f hf _ (by simp)]
      refine Submodule.sum_mem _ fun x hx => ?_
      rw [← Finsupp.smul_single_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
    have matrix_linear_eq_lem_5150 : ∀ f : I →₀ k, f.support ⊆ s → f = ∑ y : s, f y • q y := by
      intro f hf
      conv_lhs => rw [← Finsupp.sum_single f, Finsupp.sum_of_support_subset f hf _ (by simp)]
      rw [← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [q]
    obtain ⟨h1, h2⟩ := sum_eq_of_lin_indep_submodule_lem q (fun x y => E (q x) y) E hq (fun f => mvpoly_poly_submodule_exists_lem_6 _ (hE f))
      (fun x => matrix_linear_eq_lem_5150 _ (hE _))
    refine ⟨h1, ?_⟩
    rw [h2, ← Finset.sum_coe_sort s]

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
