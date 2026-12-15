import Proofs.MatrixLinear.FieldSumExists
import Proofs.ArtinGalois.FieldPrimeSpectrumFin
import Proofs.ArtinGalois.FieldCoeffMem174

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Field

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : MatrixLinearNs112 F K g)

theorem MatrixLinearNs112.witt_subspace_iff_lem (f : K) :
    IsIntegral (Algebra.adjoin D.O {D.φ.1}) f ↔ f ∈ D.V ∧ IsIntegral (Algebra.adjoin F {D.φ.1}) f := by
  have le : Algebra.adjoin D.O {D.φ.1} ≤ (Algebra.adjoin F {D.φ.1}).restrictScalars D.O :=
    Algebra.adjoin_le Algebra.subset_adjoin
  refine ⟨fun h => ⟨D.artin_galois_mem_lem_1300 h, h.map_of_comp_eq
    ((Algebra.adjoin D.O {D.φ.1}).val.toRingHom.codRestrict (Algebra.adjoin F {D.φ.1}) fun x => le x.2)
    (RingHom.id K) (RingHom.ext fun _ => rfl)⟩, fun ⟨hV, h⟩ => ?_⟩
  have := D.artin_galois_eq_lem_6188.2
  obtain ⟨p, hp, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (f := algebraMap (Algebra.adjoin D.O {D.φ.1}) K) (p := (minpoly F⟮D.φ.1⟯ f).map (algebraMap _ K))
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, D.core_arithmetic_mem_lem_10
      (coeff_mem_lem_174 D.artin_galois_eq_lem_6188.1 h i) (D.coeff_mem_lem_118 hV i)⟩,
        by rw [Polynomial.coeff_map]; rfl⟩)
    ((minpoly.monic (Algebra.IsIntegral.isIntegral f)).map _)
  exact ⟨p, hm, by rw [← Polynomial.eval_map, hp, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]⟩

theorem MatrixLinearNs112.convex_measure_le_lem_2748 :
    Module.Finite (Algebra.adjoin D.O {D.φ.1}) (integralClosure (Algebra.adjoin D.O {D.φ.1}) K) :=
  have := D.artin_galois_eq_lem_6188.2
  have := artin_galois_eq_lem_9118 fun a => (D.mem a).1
  have := artin_galois_eq_lem_5866 fun a => (D.mem a).1
  artin_galois_finite_lem_6 D.artin_galois_eq_lem_6188.1 D.O

theorem ConvexMeasureNs646 : Regular2 := by
  intro F K _ _ _ _ g D
  obtain ⟨τ, hτ, -⟩ := D.abelian_heights_prop_of_mvpoly_poly_lem_34
  refine ⟨artin_galois_eq_of_surj_lem_22 (fun a => (D.mem a).1) τ hτ, D.val_iff_lem_168, D.witt_subspace_prop_lem_4, ?_⟩
  rintro ψ (rfl | rfl)
  exacts [⟨D.convex_measure_le_lem_2748, D.witt_subspace_iff_lem⟩, ⟨D.swap.convex_measure_le_lem_2748, D.swap.witt_subspace_iff_lem⟩]

end Arithmetic2.MilnorWood.Field
