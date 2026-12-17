module
public import Proofs.NumberField.NumberFieldKaehlerRingHom

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs4218

namespace AuxNs3866

private theorem aux_sym_10156 {L K : Type} [Field L] [Field K] [Algebra L K] (O : ValuationSubring K)
    (hO : ∀ c : L, algebraMap L K c ∈ O) {x : K} (hx : IsIntegral L x) : x ∈ O := by
  obtain ⟨p, h_step_16576, hp⟩ := hx
  let f : L →+* O := (algebraMap L K).codRestrict O hO
  have h_step_27837 : IsIntegral O x := ⟨p.map f, h_step_16576.map f, by
    rw [Polynomial.eval₂_map, show (algebraMap O K).comp f = algebraMap L K from RingHom.ext fun _ => rfl]
    exact hp⟩
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K)).1 h_step_27837
  exact y.2

end AuxNs3866

open AuxNs3866 in
public theorem aux_lem_2563 : AuxNs3866 := by
  intro L K L' K' _ _ _ _ _ _ _ _ _ b O hK hO z hz
  let _ : Algebra L L' := b.toAlgebra
  let _ : Algebra L K' := ((algebraMap K K').comp (algebraMap L K)).toAlgebra
  have _ : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun l => RingHom.congr_fun hK.1 l
  let _ : Algebra O K' := ((algebraMap K K').comp (algebraMap O K)).toAlgebra
  have _ : IsScalarTower O K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have _ : IsScalarTower ℚ L L' := IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ L') ((algebraMap L L').comp (algebraMap ℚ L))) q
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element L L'
  have h_step_14401 : IsIntegral L (algebraMap L' K' θ) := (IsIntegral.of_finite L θ).algebraMap
  let f : L →+* O := (algebraMap L K).codRestrict O hO
  have aux_sym_7736 : ∀ w : K', IsIntegral L w → IsIntegral O w := fun w ⟨p, h_step_16576, hp⟩ =>
    ⟨p.map f, h_step_16576.map f, by
      rw [Polynomial.eval₂_map, show (algebraMap O K').comp f = algebraMap L K' from RingHom.ext fun _ => rfl]
      exact hp⟩
  have hrange : ∀ l : L', algebraMap L' K' l ∈ IntermediateField.adjoin K {algebraMap L' K' θ} := by
    intro l
    have hl : l ∈ Algebra.adjoin L {θ} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsIntegral.of_finite L θ).isAlgebraic, hθ]
      trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hl
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hl
    rw [← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_map_algebraMap K]
    exact IntermediateField.algebra_adjoin_le_adjoin K _ (Polynomial.aeval_mem_adjoin_singleton K _)
  have hE : IntermediateField.adjoin K {algebraMap L' K' θ} = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : w ∈ Subfield.closure (Set.range (algebraMap L' K') ∪ Set.range (algebraMap K K')) :=
      hK.2.2 ▸ Subfield.mem_top w
    refine (Subfield.closure_le (t := (IntermediateField.adjoin K {algebraMap L' K' θ}).toSubfield)).2 ?_ hw
    rintro _ (⟨l, rfl⟩ | ⟨c, rfl⟩)
    · exact hrange l
    · exact IntermediateField.algebraMap_mem _ c
  let B : PowerBasis K K' := (IntermediateField.adjoin.powerBasis h_step_14401.tower_top).map
    ((IntermediateField.equivOfEq hE).trans IntermediateField.topEquiv)
  have h_step_37687 : B.gen = algebraMap L' K' θ := by
    simp [B, IntermediateField.adjoin.powerBasis_gen]
  have _ : FiniteDimensional K K' := B.finite
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin (R := O) K (B := B) (by rw [h_step_37687]; exact aux_sym_7736 _ h_step_14401)
    (show IsIntegral O z from hz)
  have aux_sym_6653 : Algebra.discr K B.basis ≠ 0 := Algebra.discr_not_zero_of_basis K B.basis
  have h_step_40507 : IsIntegral L (Algebra.discr K B.basis) :=
    Algebra.discr_isIntegral K fun i => by rw [PowerBasis.coe_basis, h_step_37687]; exact h_step_14401.pow _
  have h_step_10356 : (Algebra.discr K B.basis)⁻¹ ∈ O := aux_sym_10156 O hO h_step_40507.inv
  have h1 : Algebra.discr K B.basis • z ∈
      Subring.closure (algebraMap K K' '' O ∪ Set.range (algebraMap L' K')) := by
    rw [h_step_37687] at hmem
    have h : Algebra.discr K B.basis • z ∈ (Algebra.adjoin O {algebraMap L' K' θ}).toSubring := hmem
    rw [Algebra.adjoin_eq_ring_closure] at h
    refine Subring.closure_mono ?_ h
    rintro _ (⟨y, rfl⟩ | h)
    · exact Or.inl ⟨y, y.2, rfl⟩
    · exact Or.inr ⟨θ, (Set.mem_singleton_iff.1 h).symm⟩
  have h2 : algebraMap K K' (Algebra.discr K B.basis)⁻¹ ∈
      Subring.closure (algebraMap K K' '' O ∪ Set.range (algebraMap L' K')) :=
    Subring.subset_closure (Or.inl ⟨_, h_step_10356, rfl⟩)
  have hz' : z = algebraMap K K' (Algebra.discr K B.basis)⁻¹ * (Algebra.discr K B.basis • z) := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ aux_sym_6653, map_one, one_mul]
  rw [hz']
  exact mul_mem h2 h1

end aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs4218
