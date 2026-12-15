module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966
public import Proofs.ArtinGalois.DualArtinGaloisExists
public import Proofs.CoreArithmetic.CoreArithmeticNs2408Mono

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual
open scoped NNReal ENNReal
open IntermediateField

public theorem artin_galois_eq_lem_480 : IsCoreArithmeticEqPred2870 := by
  classical
  intro K _ F _ _ s v
  refine ⟨schemes_curves_eq_zero_lem_150, fun g ⟨T, h⟩ => ?_⟩
  obtain ⟨y, hy⟩ := h.etale
  let E := adjoin ArtinGaloisStruct462 (Set.range T)
  let t : Fin g → E := fun i => ⟨T i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have top : adjoin ArtinGaloisStruct462 (Set.range t) = ⊤ := by
    apply lift_injective
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl
  have ev (P : MvPolynomial (Fin g) ArtinGaloisStruct462) : algebraMap E F (MvPolynomial.aeval t P) = MvPolynomial.aeval T P :=
    (MvPolynomial.aeval_algebraMap_apply F t P).symm
  obtain ⟨pl, fr⟩ := K.core_arithmetic_eq_lem_764 ArtinGaloisStruct462 E g t s s.v (v.comap (algebraMap E F)) (K.core_arithmetic_eq_lem_4972 s).1 top fun P => by
    rw [← h.matrix_linear_dvd_of_ideal_prime_lem P, Valuation.comap_apply, ev]
  refine ⟨insert y (Finset.univ.image T), fun x hx => ?_, fun x _ hx => ?_⟩
  · obtain rfl | hx := Finset.mem_insert.1 hx
    · exact MatrixLinearNs2070.artin_galois_le_of_coeff_lem_10 v (minpoly.monic hy.1) hy.2.2.1 (minpoly.aeval _ _)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact h.frame.mem i
  obtain ⟨a, b, hab, hb, e⟩ := (K.core_arithmetic_eq_lem_1584 E F s v y pl hy).2 x hx
  refine MatrixLinearNs2070.artin_galois_exists_of_coeff_lem_2 v _ (fun z hz => ?_) (Subring.subset_closure (.inl (by simp)))
    (fun i => (hab i).1) (fun i => (hab i).2) hb e
  have mem : ∀ P : MvPolynomial (Fin g) ArtinGaloisStruct462, (∀ d, s.v (P.coeff d) ≤ 1) → MvPolynomial.aeval T P ∈ Subring.closure
      ((insert y (Finset.univ.image T) : Finset F) ∪ algebraMap ArtinGaloisStruct462 F '' {c | s.v c ≤ 1}) := fun P hP => by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    exact sum_mem fun d _ => mul_mem (Subring.subset_closure (.inr ⟨_, hP d, rfl⟩))
      (prod_mem fun i _ => pow_mem (Subring.subset_closure (.inl (by simp))) _)
  obtain ⟨P, Q, c, u, e'⟩ := fr z hz
  exact ⟨_, mem P fun d => (c d).1, _, mem Q fun d => (c d).2, ev Q ▸ u, by rw [← ev, ← ev, ← map_mul, e']⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
