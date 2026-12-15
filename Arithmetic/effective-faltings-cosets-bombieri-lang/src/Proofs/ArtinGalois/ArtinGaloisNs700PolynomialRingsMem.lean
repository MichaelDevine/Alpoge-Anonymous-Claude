module
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs700
open Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace ArtinGaloisNs3196

def polynomial_rings_mem_lem_2 (ω : PolynomialRingsNs1216 ρ) {E K : Type} [Field E] [Field K] [Algebra k K] [Algebra E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (lam : Fin ω.g → E) : Derivation E K K →ₗ[K] K where
  toFun D := ∑ a, lam a • ω.value_2 a o ξ D
  map_add' D D' := by
    simp only [PolynomialRingsNs1216.value_2, Derivation.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, smul_add]
  map_smul' c D := by
    simp only [PolynomialRingsNs1216.value_2, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
      mul_smul_comm, mul_left_comm]

theorem sum_eq_lem_2242 (ω : PolynomialRingsNs1216 ρ) {E K : Type} [Field E] [Field K] [Algebra k K] [Algebra E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (lam : Fin ω.g → E) (D : Derivation E K K) :
    polynomial_rings_mem_lem_2 ω o ξ lam D = ∑ a, lam a • ω.value_2 a o ξ D := rfl

end ArtinGaloisNs3196

open ArtinGaloisNs3196 in
theorem ArtinGaloisNs3196 [CharZero k] (ω : PolynomialRingsNs1216 ρ) (hω : ω.Closed2)
    {E C K : Type} [Field E] [Field C] [Field K] [Algebra k E] [Algebra k C] [Algebra k K] [Algebra E C]
    [Algebra E K] [Algebra C K] [IsScalarTower k E C] [IsScalarTower k E K] [IsScalarTower E C K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (hξ : ω.IsAbelianHeightsEqZeroPred8 o ξ)
    (hK : IntermediateField.adjoin E (Set.range ξ) = ⊤)
    (hC : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range)
    {p : ℕ} (lam : Fin p → Fin ω.g → E) (val_fld_4140 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value_2 a o ξ v = 0) :
    ∃ (m : ℕ) (y : Fin m → C) (t : Fin p → Fin m → C), ∀ (D : Derivation E K K) i,
      ∑ a, lam i a • ω.value_2 a o ξ D = ∑ j, algebraMap C K (t i j) * D (algebraMap C K (y j)) := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k E C x, IsScalarTower.algebraMap_apply k E K x,
      IsScalarTower.algebraMap_apply E C K]
  obtain ⟨m, y, hy⟩ := MatrixLinearNs1930.matrix_linear_exists_lem_1146 (C := C) hK
  have h_step_hyp_17542 : AlgebraicIndependent E (algebraMap C K ∘ y) :=
    hy.1.map' (f := IsScalarTower.toAlgHom E C K) (algebraMap C K).injective
  choose MatrixLinearNs1910 h_norm_hyp_46 using fun j =>
    MatrixLinearNs1930.matrix_linear_eq_lem_168 (C := K) (K := K) h_step_hyp_17542 fun l => if l = j then (1 : K) else 0
  have h_step_hyp_10788 : ∀ j l, MatrixLinearNs1910 j (algebraMap C K (y l)) = if l = j then 1 else 0 := h_norm_hyp_46
  have h_step_hyp_14332 : ∀ d : Derivation E K K, (∀ l, d (algebraMap C K (y l)) = 0) → ∀ i, polynomial_rings_mem_lem_2 ω o ξ (lam i) d = 0 := by
    intro d hd i
    have h_mvpoly_poly_hyp_58 : ∀ f : C, d (algebraMap C K f) = 0 := fun f =>
      MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 (d.compAlgebraMap C) (S := Set.range y)
        (by rintro _ ⟨l, rfl⟩; exact hd l) (hy.isAlgebraic_field.isAlgebraic f)
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := MatrixLinearNs1930.prime_spectrum_ideal_prop_lem d h_mvpoly_poly_hyp_58
    have h_eq_hyp_9734 : (⇑v : K → K) = ⇑d := funext core_arithmetic_eq_lem_15176
    have h := val_fld_4140 v i
    rw [h_eq_hyp_9734] at h
    exact h
  have hconst : ∀ i j, ∃ c : C, algebraMap C K c = polynomial_rings_mem_lem_2 ω o ξ (lam i) (MatrixLinearNs1910 j) := by
    intro i j
    refine RingHom.mem_range.mp (hC _ fun v => ?_)
    set v' : Derivation k K K := v.restrictScalars k
    set D' : Derivation k K K := (MatrixLinearNs1910 j).restrictScalars k
    have polynomial_rings_eq_lem_148 := fun a => hω K o ξ hξ a v' D'
    obtain ⟨w, hw⟩ := MatrixLinearNs1930.prime_spectrum_ideal_prop_lem (E := k) (C := E) (K := K) ⁅v', D'⁆ fun f => by
      rw [Derivation.commutator_apply]
      simp only [v', D', Derivation.restrictScalars_apply]
      rw [(MatrixLinearNs1910 j).map_algebraMap, map_zero, IsScalarTower.algebraMap_apply E C K, v.map_algebraMap, map_zero,
        sub_zero]
    have hw0 := h_step_hyp_14332 w (fun l => by
      rw [hw, Derivation.commutator_apply]
      simp only [v', D', Derivation.restrictScalars_apply]
      rw [h_step_hyp_10788, v.map_algebraMap, map_zero, sub_zero]
      split_ifs <;> simp) i
    have h_eq_hyp_4244 : (⇑w : K → K) = ⇑(⁅v', D'⁆ : Derivation k K K) := funext hw
    have abs_sum_le_lem_246 := val_fld_4140 v i
    calc v (polynomial_rings_mem_lem_2 ω o ξ (lam i) (MatrixLinearNs1910 j)) = ∑ a, lam i a • v (ω.value_2 a o ξ (MatrixLinearNs1910 j)) := by
          rw [sum_eq_lem_2242, map_sum]
          exact Finset.sum_congr rfl fun a _ => v.map_smul_of_tower _ _
      _ = ∑ a, lam i a • (MatrixLinearNs1910 j (ω.value_2 a o ξ v) + ω.value_2 a o ξ w) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [h_eq_hyp_4244, ← polynomial_rings_eq_lem_148 a]
          simp only [v', D', Derivation.coe_restrictScalars]
          ring_nf
      _ = MatrixLinearNs1910 j (∑ a, lam i a • ω.value_2 a o ξ v) + polynomial_rings_mem_lem_2 ω o ξ (lam i) w := by
          rw [sum_eq_lem_2242, map_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by rw [smul_add, (MatrixLinearNs1910 j).map_smul]
      _ = 0 := by rw [abs_sum_le_lem_246, map_zero, hw0, zero_add]
  choose t ht using hconst
  refine ⟨m, y, t, fun D i => ?_⟩
  have happ : ∀ x, (∑ j, D (algebraMap C K (y j)) • MatrixLinearNs1910 j) x = ∑ j, D (algebraMap C K (y j)) * MatrixLinearNs1910 j x := by
    intro x
    change Derivation.coeFnAddMonoidHom (∑ j, D (algebraMap C K (y j)) • MatrixLinearNs1910 j) x = _
    rw [map_sum, Finset.sum_apply]
    rfl
  have hd := h_step_hyp_14332 (D - ∑ j, D (algebraMap C K (y j)) • MatrixLinearNs1910 j) (fun l => by
    rw [Derivation.sub_apply, happ]
    simp [h_step_hyp_10788, Finset.sum_ite_eq]) i
  rw [map_sub, map_sum, sub_eq_zero] at hd
  simp only [map_smul, smul_eq_mul] at hd
  rw [← sum_eq_lem_2242, hd]
  exact Finset.sum_congr rfl fun j _ => by rw [ht, mul_comm]

end Corollaries.LogCotangent.ArtinGaloisNs700
