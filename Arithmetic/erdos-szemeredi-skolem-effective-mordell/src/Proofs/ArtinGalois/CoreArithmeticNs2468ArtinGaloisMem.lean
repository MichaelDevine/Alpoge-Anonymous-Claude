module
public import Proofs.SchemesCurves.CoreArithmeticNs2468CoeffExistsPred22

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408.CoreArithmeticNs2468

namespace ArtinGaloisNs1738

private theorem artin_galois_mem_lem_1300 {L K : Type} [Field L] [Field K] [Algebra L K] (O : ValuationSubring K)
    (hO : ∀ c : L, algebraMap L K c ∈ O) {x : K} (hx : IsIntegral L x) : x ∈ O := by
  obtain ⟨p, h_step_hyp_18768, hp⟩ := hx
  let f : L →+* O := (algebraMap L K).codRestrict O hO
  have h_eq_hyp_4800 : IsIntegral O x := ⟨p.map f, h_step_hyp_18768.map f, by
    rw [Polynomial.eval₂_map, show (algebraMap O K).comp f = algebraMap L K from RingHom.ext fun _ => rfl]
    exact hp⟩
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K)).1 h_eq_hyp_4800
  exact y.2

end ArtinGaloisNs1738

open ArtinGaloisNs1738 in
public theorem artin_galois_eq_lem_740 : ArtinGaloisNs1738 := by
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
  have h_mem_hyp_1158 : IsIntegral L (algebraMap L' K' θ) := (IsIntegral.of_finite L θ).algebraMap
  let f : L →+* O := (algebraMap L K).codRestrict O hO
  have polynomial_rings_mem_lem_438 : ∀ w : K', IsIntegral L w → IsIntegral O w := fun w ⟨p, h_step_hyp_18768, hp⟩ =>
    ⟨p.map f, h_step_hyp_18768.map f, by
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
  let B : PowerBasis K K' := (IntermediateField.adjoin.powerBasis h_mem_hyp_1158.tower_top).map
    ((IntermediateField.equivOfEq hE).trans IntermediateField.topEquiv)
  have h_step_hyp_42684 : B.gen = algebraMap L' K' θ := by
    simp [B, IntermediateField.adjoin.powerBasis_gen]
  have _ : FiniteDimensional K K' := B.finite
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin (R := O) K (B := B) (by rw [h_step_hyp_42684]; exact polynomial_rings_mem_lem_438 _ h_mem_hyp_1158)
    (show IsIntegral O z from hz)
  have core_arithmetic_exists_lem_828 : Algebra.discr K B.basis ≠ 0 := Algebra.discr_not_zero_of_basis K B.basis
  have h_finrank_le_hyp_120 : IsIntegral L (Algebra.discr K B.basis) :=
    Algebra.discr_isIntegral K fun i => by rw [PowerBasis.coe_basis, h_step_hyp_42684]; exact h_mem_hyp_1158.pow _
  have h_step_hyp_11768 : (Algebra.discr K B.basis)⁻¹ ∈ O := artin_galois_mem_lem_1300 O hO h_finrank_le_hyp_120.inv
  have h1 : Algebra.discr K B.basis • z ∈
      Subring.closure (algebraMap K K' '' O ∪ Set.range (algebraMap L' K')) := by
    rw [h_step_hyp_42684] at hmem
    have h : Algebra.discr K B.basis • z ∈ (Algebra.adjoin O {algebraMap L' K' θ}).toSubring := hmem
    rw [Algebra.adjoin_eq_ring_closure] at h
    refine Subring.closure_mono ?_ h
    rintro _ (⟨y, rfl⟩ | h)
    · exact Or.inl ⟨y, y.2, rfl⟩
    · exact Or.inr ⟨θ, (Set.mem_singleton_iff.1 h).symm⟩
  have h2 : algebraMap K K' (Algebra.discr K B.basis)⁻¹ ∈
      Subring.closure (algebraMap K K' '' O ∪ Set.range (algebraMap L' K')) :=
    Subring.subset_closure (Or.inl ⟨_, h_step_hyp_11768, rfl⟩)
  have hz' : z = algebraMap K K' (Algebra.discr K B.basis)⁻¹ * (Algebra.discr K B.basis • z) := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ core_arithmetic_exists_lem_828, map_one, one_mul]
  rw [hz']
  exact mul_mem h2 h1

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408.CoreArithmeticNs2468
