module
public import Proofs.AbelianHeights.MatrixLinearNs12ZmodMatrixPrime
public import Proofs.ArtinGalois.MatrixLinearNs12CoreArithmeticEq

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open AbcStatement Corollaries Matrix
open scoped MatrixGroups Classical

namespace ArtinGaloisNs684

variable {p : ℕ} [Fact p.Prime]

theorem sum_mem_of_matrix_zmod_lem_6 {M : Type*} [AddCommMonoid M] {H : Subgroup SL(2, ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ H) (h : SL(2, ZMod p) → M) :
    ∑ n ∈ Finset.univ.filter (· ∈ H), h (n * g) = ∑ n ∈ Finset.univ.filter (· ∈ H), h n :=
  Finset.sum_nbij' (fun n => n * g) (fun n => n * g⁻¹)
    (fun _ hn => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
                    exact H.mul_mem hn hg)
    (fun _ hn => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
                    exact H.mul_mem hn (H.inv_mem hg))
    (fun n _ => by simp [mul_assoc]) (fun n _ => by simp [mul_assoc]) (fun _ _ => rfl)

end ArtinGaloisNs684

open ArtinGaloisNs1398 ArtinGaloisNs684 in
theorem artin_galois_eq_lem_4012 : Arithmetic2.Variants.MatrixLinearNs12.ArtinGaloisNs684 := by
  intro F _ _ p _ ρ H ι f ζ hW hζ hσ
  have hprim : IsPrimitiveRoot ζ p := artin_galois_prop_of_zmod_lem_10 ι ζ hζ
  set K := IntermediateField.adjoin F {ζ} with h_step_hyp_26958
  choose c h_le_hyp_15204 hc using abelian_heights_exists_of_prime_spectrum_lem_2 (F := F) ι ζ hζ ρ hW
  let Z : ((Fin 3 → ZMod p) → AlgebraicClosure F) → (Fin 3 → ZMod p) → AlgebraicClosure F :=
    fun h x => ∑ m ∈ Finset.univ.filter (· ∈ H), ∑ y, (∏ i, c m (x i) (y i)) * h y
  have IsConvexMeasureExistsPred82 : ∀ h x, ι (Z h x) =
      ∑ m ∈ Finset.univ.filter (· ∈ H), matrixZmodDef_28 ρ m (fun y => ι (h y)) x := by
    intro h x
    simp only [Z, matrixZmodDef_28, map_sum, map_mul, map_prod, hc]
  have hfix : ∀ σ ∈ K.fixingSubgroup, ∀ x, σ (Z f x) = Z f x := by
    intro σ h_eq_hyp_7896 x
    have h_cont_hyp_160 : ∀ a ∈ K, σ a = a := fun a ha =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp h_eq_hyp_7896 a ha
    obtain ⟨g, h_le_hyp_6738, hfg⟩ := hσ σ (h_cont_hyp_160 ζ (IntermediateField.mem_adjoin_simple_self F ζ))
    have h_step_hyp_32206 : σ (Z f x) = Z (fun y => σ (f y)) x := by
      simp only [Z, map_sum, map_mul, map_prod]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => ?_
      congr 1
      exact Finset.prod_congr rfl fun i _ => h_cont_hyp_160 _ (h_le_hyp_15204 _ _ _)
    apply ι.injective
    rw [h_step_hyp_32206, IsConvexMeasureExistsPred82, IsConvexMeasureExistsPred82]
    simp_rw [hfg]
    rw [show (fun y => matrixZmodDef_28 ρ g (fun y => ι (f y)) y) = matrixZmodDef_28 ρ g (fun y => ι (f y)) from rfl]
    simp_rw [core_arithmetic_eq_of_matrix_prime_lem_20]
    exact sum_mem_of_matrix_zmod_lem_6 h_le_hyp_6738 (fun m => matrixZmodDef_28 ρ m (fun y => ι (f y)) x)
  have hmem : ∀ x, Z f x ∈ K := by
    intro x
    rw [← InfiniteGalois.fixedField_fixingSubgroup K]
    exact (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ' => hfix σ hσ' x
  have : FiniteDimensional F K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  refine ⟨K, inferInstance, NumberField.of_module_finite F K, inferInstance,
    ι.comp (algebraMap K (AlgebraicClosure F)), fun x => ⟨Z f x, hmem x⟩,
    hprim.intermediateField_adjoin_isCyclotomicExtension F, fun a => rfl, fun x => ?_⟩
  show ι (Z f x) = _
  rw [IsConvexMeasureExistsPred82]
  simp only [zmodMatrixPrimeDef, Finset.sum_apply]

end Arithmetic2.Variants.MatrixLinearNs12
