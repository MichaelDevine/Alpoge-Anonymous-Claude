module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix39
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq17

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open aux_sym_4157 AuxNs3019 Matrix
open scoped MatrixGroups Classical

namespace AuxNs1669

variable {p : ℕ} [Fact p.Prime]

theorem sum_eq_of_zmod_lem_8 {M : Type*} [AddCommMonoid M] {H : Subgroup SL(2, ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ H) (h : SL(2, ZMod p) → M) :
    ∑ n ∈ Finset.univ.filter (· ∈ H), h (n * g) = ∑ n ∈ Finset.univ.filter (· ∈ H), h n :=
  Finset.sum_nbij' (fun n => n * g) (fun n => n * g⁻¹)
    (fun _ hn => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
                    exact H.mul_mem hn hg)
    (fun _ hn => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
                    exact H.mul_mem hn (H.inv_mem hg))
    (fun n _ => by simp [mul_assoc]) (fun n _ => by simp [mul_assoc]) (fun _ _ => rfl)

end AuxNs1669

open AuxNs3184 AuxNs1669 in
theorem aux_lem_12921 : aux_sym_5167.AuxNs105.aux_sym_66.AuxNs1669 := by
  intro F _ _ p _ ρ H ι f ζ hW hζ hσ
  have hprim : IsPrimitiveRoot ζ p := of_ring_hom_zmod_lem_6 ι ζ hζ
  set K := IntermediateField.adjoin F {ζ} with h_step_23840
  choose c h_step_55273 hc using aux_lem_25460 (F := F) ι ζ hζ ρ hW
  let Z : ((Fin 3 → ZMod p) → AlgebraicClosure F) → (Fin 3 → ZMod p) → AlgebraicClosure F :=
    fun h x => ∑ m ∈ Finset.univ.filter (· ∈ H), ∑ y, (∏ i, c m (x i) (y i)) * h y
  have aux_sym_5944 : ∀ h x, ι (Z h x) =
      ∑ m ∈ Finset.univ.filter (· ∈ H), aux_sym_9481 ρ m (fun y => ι (h y)) x := by
    intro h x
    simp only [Z, aux_sym_9481, map_sum, map_mul, map_prod, hc]
  have hfix : ∀ σ ∈ K.fixingSubgroup, ∀ x, σ (Z f x) = Z f x := by
    intro σ h_step_45491 x
    have h_step_34771 : ∀ a ∈ K, σ a = a := fun a ha =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp h_step_45491 a ha
    obtain ⟨g, h_step_24178, hfg⟩ := hσ σ (h_step_34771 ζ (IntermediateField.mem_adjoin_simple_self F ζ))
    have h_step_28405 : σ (Z f x) = Z (fun y => σ (f y)) x := by
      simp only [Z, map_sum, map_mul, map_prod]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => ?_
      congr 1
      exact Finset.prod_congr rfl fun i _ => h_step_34771 _ (h_step_55273 _ _ _)
    apply ι.injective
    rw [h_step_28405, aux_sym_5944, aux_sym_5944]
    simp_rw [hfg]
    rw [show (fun y => aux_sym_9481 ρ g (fun y => ι (f y)) y) = aux_sym_9481 ρ g (fun y => ι (f y)) from rfl]
    simp_rw [eq_of_matrix_zmod_lem_83]
    exact sum_eq_of_zmod_lem_8 h_step_24178 (fun m => aux_sym_9481 ρ m (fun y => ι (f y)) x)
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
  rw [aux_sym_5944]
  simp only [matrixZmodPrimeDef_4, Finset.sum_apply]

end aux_sym_5167.AuxNs105.aux_sym_66
