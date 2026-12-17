import Proofs.NumberField.NumberFieldPlaceFinrank28

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module NumberField AuxNs5946
open scoped Classical

namespace AuxNs1644

theorem place_sum_lem_2 (K : Type) [Field K] [NumberField K] (g : InfinitePlace K → ℝ) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * g w =
      ∑ σ : K →+* ℂ, g (InfinitePlace.mk σ) := by
  rw [← Finset.univ.sum_fiberwise (fun σ : K →+* ℂ => InfinitePlace.mk σ)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g w) (fun σ hσ => by
    rw [(Finset.mem_filter.mp hσ).2]), Finset.sum_const, InfinitePlace.card_filter_mk_eq,
    nsmul_eq_mul]

def ringHomAlgHomComplexDef_23 (F E : Type) [Field F] [Field E] [Algebra F E] (τ : F →+* ℂ) :
    letI := τ.toAlgebra
    (E →ₐ[F] ℂ) ≃ {σ : E →+* ℂ // σ.comp (algebraMap F E) = τ} :=
  letI := τ.toAlgebra
  { toFun := fun f => ⟨f.toRingHom, by
      ext x
      exact f.commutes x⟩
    invFun := fun σ =>
      { σ.1 with
        commutes' := fun x => by
          exact congrArg (fun h : F →+* ℂ => h x) σ.2 }
    left_inv := fun f => by ext; rfl
    right_inv := fun σ => by ext; rfl }

theorem finrank_ring_hom_eq_of_number_field_lem_3 (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (τ : F →+* ℂ) :
    (Finset.univ.filter fun σ : E →+* ℂ => σ.comp (algebraMap F E) = τ).card =
      Module.finrank F E := by
  let _ := τ.toAlgebra
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  rw [← Fintype.card_subtype, ← Fintype.card_congr (ringHomAlgHomComplexDef_23 F E τ)]
  exact AlgHom.card F E ℂ

end AuxNs1644

theorem AuxNs1644 : auxDef_9152 := by
  intro F E _ _ _ _ _ φ
  rw [AuxNs1644.place_sum_lem_2 E, AuxNs1644.place_sum_lem_2 F, Finset.mul_sum]
  simp_rw [InfinitePlace.comap_mk]
  rw [← Finset.univ.sum_fiberwise (fun σ : E →+* ℂ => σ.comp (algebraMap F E))]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => φ (InfinitePlace.mk τ)) (fun σ hσ => by
    rw [(Finset.mem_filter.mp hσ).2]), Finset.sum_const, AuxNs1644.finrank_ring_hom_eq_of_number_field_lem_3, nsmul_eq_mul]

end aux_sym_5167.AuxNs6225.AuxNs9
