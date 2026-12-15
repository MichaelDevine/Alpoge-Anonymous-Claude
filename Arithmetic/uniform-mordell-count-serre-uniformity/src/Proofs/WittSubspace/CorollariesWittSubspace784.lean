module

public import Proofs.AbelianHeights.CorollariesAbelianHeights466

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField Ideal
open scoped Valued

variable (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

private noncomputable def wittSubspaceDef_784 :
    AlgebraicClosure F →ₐ[F] AlgebraicClosure (w.adicCompletion F) :=
  IsAlgClosed.lift

private noncomputable def wittSubspaceDef_780 : AbsoluteValue (AlgebraicClosure F) ℝ where
  toFun x := spectralNorm (w.adicCompletion F) _ (wittSubspaceDef_784 F w x)
  map_mul' x y := by simp only [map_mul, ← spectralMulAlgNorm_def]
  nonneg' _ := spectralNorm_nonneg _
  eq_zero' x := by
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, spectralNorm_zero]⟩
    exact (map_eq_zero _).1 (eq_zero_of_map_spectralNorm_eq_zero h
      (Algebra.IsAlgebraic.isAlgebraic _))
  add_le' x y := by
    rw [map_add]
    exact (isNonarchimedean_spectralNorm _ _).trans
      (max_le_add_of_nonneg (spectralNorm_nonneg _) (spectralNorm_nonneg _))

theorem prime_spectrum_ideal_le_lem_2 : PrimeSpectrumStruct12 := by
  intro F _ _ w
  refine ⟨wittSubspaceDef_780 F w, absNorm w.asIdeal, fun x y ↦ ?_,
    mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w, fun x hx ↦ ?_⟩
  · change spectralNorm _ _ _ ≤ max (spectralNorm _ _ _) (spectralNorm _ _ _)
    rw [map_add]
    exact isNonarchimedean_spectralNorm _ _
  · change spectralNorm _ _ _ = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply F (w.adicCompletion F),
      spectralNorm_extends]
    have h0 : w.valuation F x ≠ 0 := by simpa using hx
    obtain ⟨n, hn⟩ : ∃ n : ℤ, w.valuation F x = WithZero.exp n :=
      ⟨_, (WithZero.exp_log h0).symm⟩
    have h_step_hyp_30152 : -valPrimeSpectrumDef_6 w x = n := by simp [valPrimeSpectrumDef_6, hn]
    rw [h_step_hyp_30152, show algebraMap F (w.adicCompletion F) x = FinitePlace.embedding w x from rfl,
      FinitePlace.norm_embedding', hn,
      WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    push_cast
    rfl

end Corollaries
