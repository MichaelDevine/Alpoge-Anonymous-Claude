module

public import Proofs.Galois.GaloisNumberFieldPlace33
public import Proofs.Galois.GaloisNumberFieldIdeal6

@[expose] public section

namespace aux_sym_10207.AuxNs135

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem alg_hom_eq_of_galois_number_field_lem_2 {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] [IsGalois K L] [IsGalois K M] (φ : Gal(L/K) → ℂ)
    (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) (hj : 1 ≤ j) :
    complexSumDef_3 (L := M) (fun g => φ (AlgEquiv.restrictNormalHom L g)) v j = complexSumDef_3 φ v j := by
  classical
  obtain ⟨c, hc, h_step_23817⟩ := AuxNs1499.lt_of_galois_lem (L := L) (M := M) v j
  have hA := AuxNs1499.aux_lem_20533 (L := M) v j
  have hB := AuxNs1499.aux_lem_20533 (L := L) v j
  have hmaps : ∀ x ∈ hA.toFinset, AuxNs1499.galoisIdealAlgHomDef L x ∈ hB.toFinset := fun x hx => by
    rw [Set.Finite.mem_toFinset] at hx ⊢
    exact AuxNs1499.mem_of_galois_ideal_lem_2 hx
  have hcard : ∀ y ∈ hB.toFinset,
      (hA.toFinset.filter (fun x => AuxNs1499.galoisIdealAlgHomDef L x = y)).card = c := by
    intro y hy
    rw [Set.Finite.mem_toFinset] at hy
    rw [← h_step_23817 y hy, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [AuxNs1499.galoisIdealDef]
  have hsum : ∀ y ∈ hB.toFinset, ∑ x ∈ hA.toFinset with AuxNs1499.galoisIdealAlgHomDef L x = y,
      φ (AlgEquiv.restrictNormalHom L x.2) = (c : ℂ) * φ y.2 := by
    intro y hy
    rw [Finset.sum_congr rfl (g := fun _ => φ y.2) (fun x hx => by
      rw [← (Finset.mem_filter.1 hx).2]; rfl), Finset.sum_const, hcard y hy, nsmul_eq_mul]
  unfold complexSumDef_3
  rw [finsum_mem_eq_finite_toFinset_sum _ hA, finsum_mem_eq_finite_toFinset_sum _ hB,
    Set.ncard_eq_toFinset_card _ hA, Set.ncard_eq_toFinset_card _ hB,
    ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.card_eq_sum_card_fiberwise hmaps,
    Finset.sum_congr rfl hsum, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
    ← Finset.mul_sum, Nat.cast_mul]
  rw [mul_comm (hB.toFinset.card : ℂ)]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hc.ne' : (c : ℂ) ≠ 0)

end aux_sym_10207.AuxNs135
