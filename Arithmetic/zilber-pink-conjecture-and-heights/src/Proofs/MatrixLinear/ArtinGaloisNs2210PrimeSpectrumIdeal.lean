import Proofs.MatrixLinear.MatrixLinearNs1090MatrixSumEq
import Proofs.MatrixLinear.ArtinGaloisNs2210CoreArithmeticCoprime

set_option autoImplicit false
namespace PureShimura.MatrixLinearNs1090.ArtinGaloisNs2210
open Matrix

open Cardinal in
theorem prime_spectrum_ideal_norm_ideal_le_lem_2 (p : ℕ) [Fact p.Prime] : Nonempty (ℂ ≃+* PadicAlgCl p) := by
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (aleph0_lt_continuum.trans_eq mk_complex.symm)
    (Cardinal.eq.1 (mk_complex.trans (le_antisymm ?_ ?_)))
  · exact (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans (mk_le_of_injective (algebraMap ℚ_[p] _).injective)
  · refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le ?_ aleph0_le_continuum)
    exact mk_quotient_le.trans ((mk_subtype_le _).trans (by simp))
theorem IsCoreArithmeticEqPred10 : ArtinGaloisStruct224 := fun ℓ _ => (prime_spectrum_ideal_norm_ideal_le_lem_2 ℓ).elim fun e => ⟨e.symm.toRingHom.comp (algebraMap _ _), fun z =>
  (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[ℓ]) (e z)).imp fun p h => ⟨h.1, by
    rw [← e.symm_apply_apply z]
    exact (p.hom_eval₂ _ e.symm.toRingHom _).symm.trans ((congrArg e.symm h.2).trans (map_zero _))⟩⟩

theorem card_le_lem_14 : SurjCardStruct := fun ℓ _ j n H h k W st => by
  obtain ⟨W', c, s⟩ := k (Submodule.span ℂ ((j ∘ ·) '' W)) (by rintro _ ⟨g, m, rfl⟩; exact core_arithmetic_prop_of_coprime_lem j (st g m.1))
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := finrank_exists_of_card_abs_lem j c
  have z : ∀ (g : H) a b, ‖g.1 a b‖ ≤ 1 := fun g a b => ((h _ g.2).1 a b).trans_eq (by simp)
  refine integrable_integral_eq_of_tendsto_lem (fun g m => (h g m).2) st witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 (fun g a b => PadicInt.toZModPow 2 (⟨_, z g a b⟩ : ℤ_[ℓ])) fun g g' e => ?_
  obtain ⟨w, m, i⟩ := (h _ g'.2).2
  rw [inv_eq_left_inv i]
  have t := H.mul_mem g.2 m
  refine matrix_linear_ne_zero_lem_334 _ (st _ t) (s _ ⟨_, ⟨t, ?_⟩, rfl⟩)
  rw [← mul_eq_one_comm.1 i, ← sub_mul]
  refine CoreArithmeticNs1746.mul (a := 2) (fun a b => ?_) (h w m).1
  exact (PadicInt.norm_le_pow_iff_mem_span_pow (⟨_, z g a b⟩ - ⟨_, z g' a b⟩) 2).2
    ((PadicInt.ker_toZModPow 2).le ((RingHom.sub_mem_ker_iff _).2 (congrFun₂ e a b)))

end PureShimura.MatrixLinearNs1090.ArtinGaloisNs2210
