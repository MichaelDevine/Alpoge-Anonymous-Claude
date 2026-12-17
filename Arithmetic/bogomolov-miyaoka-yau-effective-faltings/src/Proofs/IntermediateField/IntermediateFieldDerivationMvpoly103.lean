module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs1690
open Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace AuxNs6881

def aux_sym_113 (ω : AuxNs3590 ρ) {E K : Type} [Field E] [Field K] [Algebra k K] [Algebra E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (lam : Fin ω.g → E) : Derivation E K K →ₗ[K] K where
  toFun D := ∑ a, lam a • ω.aux_sym_42 a o ξ D
  map_add' D D' := by
    simp only [AuxNs3590.aux_sym_42, Derivation.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, smul_add]
  map_smul' c D := by
    simp only [AuxNs3590.aux_sym_42, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
      mul_smul_comm, mul_left_comm]

theorem sum_eq_lem_791 (ω : AuxNs3590 ρ) {E K : Type} [Field E] [Field K] [Algebra k K] [Algebra E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (lam : Fin ω.g → E) (D : Derivation E K K) :
    aux_sym_113 ω o ξ lam D = ∑ a, lam a • ω.aux_sym_42 a o ξ D := rfl

end AuxNs6881

open AuxNs6881 in
theorem AuxNs6881 [CharZero k] (ω : AuxNs3590 ρ) (hω : ω.aux_sym_223)
    {E C K : Type} [Field E] [Field C] [Field K] [Algebra k E] [Algebra k C] [Algebra k K] [Algebra E C]
    [Algebra E K] [Algebra C K] [IsScalarTower k E C] [IsScalarTower k E K] [IsScalarTower E C K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (hξ : ω.auxDef_5983 o ξ)
    (hK : IntermediateField.adjoin E (Set.range ξ) = ⊤)
    (hC : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range)
    {p : ℕ} (lam : Fin p → Fin ω.g → E) (aux_sym_6910 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.aux_sym_42 a o ξ v = 0) :
    ∃ (m : ℕ) (y : Fin m → C) (t : Fin p → Fin m → C), ∀ (D : Derivation E K K) i,
      ∑ a, lam i a • ω.aux_sym_42 a o ξ D = ∑ j, algebraMap C K (t i j) * D (algebraMap C K (y j)) := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k E C x, IsScalarTower.algebraMap_apply k E K x,
      IsScalarTower.algebraMap_apply E C K]
  obtain ⟨m, y, hy⟩ := IntermediateFieldDerivationNs38.exists_of_intermediate_field_lem_6 (C := C) hK
  have h_step_15471 : AlgebraicIndependent E (algebraMap C K ∘ y) :=
    hy.1.map' (f := IsScalarTower.toAlgHom E C K) (algebraMap C K).injective
  choose aux_sym_7535 h_step_17915 using fun j =>
    IntermediateFieldDerivationNs38.derivation_eq_lem (C := K) (K := K) h_step_15471 fun l => if l = j then (1 : K) else 0
  have h_step_9469 : ∀ j l, aux_sym_7535 j (algebraMap C K (y l)) = if l = j then 1 else 0 := h_step_17915
  have h_step_12634 : ∀ d : Derivation E K K, (∀ l, d (algebraMap C K (y l)) = 0) → ∀ i, aux_sym_113 ω o ξ (lam i) d = 0 := by
    intro d hd i
    have h_step_21744 : ∀ f : C, d (algebraMap C K f) = 0 := fun f =>
      IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 (d.compAlgebraMap C) (S := Set.range y)
        (by rintro _ ⟨l, rfl⟩; exact hd l) (hy.isAlgebraic_field.isAlgebraic f)
    obtain ⟨v, aux_sym_6589⟩ := IntermediateFieldDerivationNs38.aux_lem_5192 d h_step_21744
    have h_step_55675 : (⇑v : K → K) = ⇑d := funext aux_sym_6589
    have h := aux_sym_6910 v i
    rw [h_step_55675] at h
    exact h
  have hconst : ∀ i j, ∃ c : C, algebraMap C K c = aux_sym_113 ω o ξ (lam i) (aux_sym_7535 j) := by
    intro i j
    refine RingHom.mem_range.mp (hC _ fun v => ?_)
    set v' : Derivation k K K := v.restrictScalars k
    set D' : Derivation k K K := (aux_sym_7535 j).restrictScalars k
    have aux_sym_446 := fun a => hω K o ξ hξ a v' D'
    obtain ⟨w, hw⟩ := IntermediateFieldDerivationNs38.aux_lem_5192 (E := k) (C := E) (K := K) ⁅v', D'⁆ fun f => by
      rw [Derivation.commutator_apply]
      simp only [v', D', Derivation.restrictScalars_apply]
      rw [(aux_sym_7535 j).map_algebraMap, map_zero, IsScalarTower.algebraMap_apply E C K, v.map_algebraMap, map_zero,
        sub_zero]
    have hw0 := h_step_12634 w (fun l => by
      rw [hw, Derivation.commutator_apply]
      simp only [v', D', Derivation.restrictScalars_apply]
      rw [h_step_9469, v.map_algebraMap, map_zero, sub_zero]
      split_ifs <;> simp) i
    have h_step_24097 : (⇑w : K → K) = ⇑(⁅v', D'⁆ : Derivation k K K) := funext hw
    have aux_sym_10642 := aux_sym_6910 v i
    calc v (aux_sym_113 ω o ξ (lam i) (aux_sym_7535 j)) = ∑ a, lam i a • v (ω.aux_sym_42 a o ξ (aux_sym_7535 j)) := by
          rw [sum_eq_lem_791, map_sum]
          exact Finset.sum_congr rfl fun a _ => v.map_smul_of_tower _ _
      _ = ∑ a, lam i a • (aux_sym_7535 j (ω.aux_sym_42 a o ξ v) + ω.aux_sym_42 a o ξ w) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [h_step_24097, ← aux_sym_446 a]
          simp only [v', D', Derivation.coe_restrictScalars]
          ring_nf
      _ = aux_sym_7535 j (∑ a, lam i a • ω.aux_sym_42 a o ξ v) + aux_sym_113 ω o ξ (lam i) w := by
          rw [sum_eq_lem_791, map_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by rw [smul_add, (aux_sym_7535 j).map_smul]
      _ = 0 := by rw [aux_sym_10642, map_zero, hw0, zero_add]
  choose t ht using hconst
  refine ⟨m, y, t, fun D i => ?_⟩
  have happ : ∀ x, (∑ j, D (algebraMap C K (y j)) • aux_sym_7535 j) x = ∑ j, D (algebraMap C K (y j)) * aux_sym_7535 j x := by
    intro x
    change Derivation.coeFnAddMonoidHom (∑ j, D (algebraMap C K (y j)) • aux_sym_7535 j) x = _
    rw [map_sum, Finset.sum_apply]
    rfl
  have hd := h_step_12634 (D - ∑ j, D (algebraMap C K (y j)) • aux_sym_7535 j) (fun l => by
    rw [Derivation.sub_apply, happ]
    simp [h_step_9469, Finset.sum_ite_eq]) i
  rw [map_sub, map_sum, sub_eq_zero] at hd
  simp only [map_smul, smul_eq_mul] at hd
  rw [← sum_eq_lem_791, hd]
  exact Finset.sum_congr rfl fun j _ => by rw [ht, mul_comm]

end AuxNs3019.AuxNs3294.AuxNs1690
