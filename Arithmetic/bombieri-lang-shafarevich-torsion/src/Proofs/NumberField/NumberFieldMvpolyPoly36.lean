import Proofs.NumberField.NumberFieldMvpolyPolyDefs3
import Proofs.Derivation.DerivationMvpolyMatrix43
import Proofs.NumberField.NumberFieldMatrixComplexEq
import Proofs.MvPolynomial.MvpolyMatrixComplex55
import Proofs.MvPolynomial.MvpolyMatrixDet79

namespace AuxNs4304.AuxNs108

open AuxNs2092.K aux_sym_1701 Matrix SchemeGaloisNs NumberField Height Module AuxNs3983 AuxNs98 aux_sym_5167.aux_sym_6953.AuxNs108
open scoped Polynomial AlgebraicGeometry

namespace NumberFieldMvpolyNs21

open MvPolynomial

theorem dependent [Algebra aux_sym_4014 ℂ] {G M : ℕ} {L : AuxStruct297} [NumberField L] (z : AuxNs4635 G M L) (hz : z.i = aux_sym_363 L)
    (M₀ : M ≠ 0) (hM : 4 * (auxDef_1742 G 4).factorial ∣ M) : auxDef_230 (matrixComplexDef_130 z.Ω) G := by
  intro e
  set d := auxDef_1742 G 4
  have hN : Even 4 := by decide
  obtain ⟨Q, aux_sym_9284, hQ, aux_sym_6589⟩ := AuxNs401.aux_sym_3218 z.aux_sym_5808 hN four_ne_zero e
  obtain ⟨ρ, rfl⟩ := AuxNs401.complex_sum_lem_15 d Q hQ
  obtain ⟨y, hy⟩ : ∃ y, eval y (∑ m, C (ρ m) * ∏ j, X (m j) : MvPolynomial _ ℂ) ≠ 0 := by
    by_contra! h
    exact aux_sym_9284 (MvPolynomial.funext fun y => by simpa using h y)
  choose x hx hh using aux_lem_23505 G 4 M L z M₀ (dvd_of_mul_right_dvd hM)
  have h0 := logHeight_nonneg z.y
  have value : ∀ (w : (Fin d → Option (Option (Fin G))) → ℂ) l,
      ∑ m, w m * ∏ j, aux_sym_296 4 z.Ω (aux_decl_185 M l) (e (m j)) = 0 ↔
        ∑ m, w m * z.i (∏ j, x l (e (m j))) = 0 := fun w l => by
    obtain ⟨c, c0, hc⟩ := hx l
    rw [← mul_eq_zero_iff_left (pow_ne_zero d c0) (b := ∑ m, w m * z.i _), Finset.mul_sum, hc]
    simp [Finset.prod_mul_distrib, mul_left_comm]
  obtain ⟨v, v1, v2, -, -⟩ := AuxNs401.finrank_card_ne_zero_of_ring_hom_lem z.i (fun l (m : Fin d → _) => ∏ j, x l (e (m j)))
    (mul_nonneg d.cast_nonneg h0)
    (fun l => (AuxNs401.sum_prod_le_lem_4 fun _ => x l ∘ e).trans (by
      simpa using mul_le_mul_of_nonneg_left ((logHeight_comp_le _ _).trans (hh l)) d.cast_nonneg))
    (fun m => ∏ j, y (m j)) ρ (fun l => (value ρ l).1 (by simpa using aux_sym_6589 (aux_decl_185 M l))) (by simpa using hy)
  refine ⟨∑ m, C (algebraMap L aux_sym_4014 (v m)) * ∏ j, X (m j), d, fun hP => v2 ?_, ?_, fun b => ?_⟩
  · have := congrArg (aeval y) hP
    simp only [map_sum, map_mul, aeval_C, map_prod, aeval_X, map_zero] at this
    simpa [hz, aux_sym_363] using this
  · exact IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X aux_sym_4014 (m j)) _
  · have := AuxNs401.sum_prod_eq_zero_of_complex_lem aux_lem_4284 z.aux_sym_5808 hN M₀ hM e (fun m => z.i (v m))
      (fun l => (value _ l).2 (by simpa using congrArg z.i (v1 l))) ((4 : ℝ) • b)
    simp only [map_sum, map_mul, aeval_C, map_prod, aeval_X, Function.comp_apply]
    simpa [hz, aux_sym_363, matrixComplexDef_130, matrixComplexDef_182] using this

end NumberFieldMvpolyNs21

theorem aux_sym_2513 : auxDef_3114 := by
  intro _ G M L _ z hz M₀ hM
  refine ⟨?_, NumberFieldMvpolyNs21.dependent z hz M₀ hM⟩
  exact AuxNs401.aux_lem_15347 (p := aux_sym_296 4 z.Ω) (aux_sym_288 4 z.Ω) (AuxNs401.aux_lem_1606 z.aux_sym_5808 (by decide) id)
    (fun n Q => aux_lem_20555 G 4 n z.Ω Q z.aux_sym_5808)
    fun a => Function.ne_iff.1 (aux_lem_4461 four_ne_zero (by decide) z.Ω z.aux_sym_5808 a)

end AuxNs4304.AuxNs108
