module
public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Measure.MeasureSubmoduleLinearMap17
public import Proofs.Measure.MeasurableMeasureSubmodule6

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs829.MeasurePrimeNs

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ)

theorem aux_eq_lem_12335 (D : ℕ) (s : (aux_sym_7932 p)ˣ) : (X.aux_decl_439 0).tor p D s = 1 := by
  apply Units.ext
  rw [AuxNs5727.aux_eq_lem_13575, Units.val_one]
  unfold AuxNs2134.aux_decl_439
  rw [aux_eq_lem_11322 (X.aux_lem_16681 0) ((AuxNs2534.aux_sym_1610 p D).map fun i => (s : aux_sym_7932 p) ^ i)]
  have hf : ((fun a => (s : aux_sym_7932 p) ^ auxDef_820 p D a) ∘ aux_sym_378 0) = 1 := by
    funext x
    have hl : aux_sym_4249.AuxNs4096.aux_sym_378 0 x = 0 := by
      unfold aux_sym_4249.AuxNs4096.aux_sym_378
      exact Finsupp.sum_zero_index
    have h_step_15147 : aux_sym_4249.AuxNs4096.auxDef_820 p D 0 = 0 := by
      unfold aux_sym_4249.AuxNs4096.auxDef_820
      simp
    simp only [Function.comp_apply, hl, h_step_15147, Pi.one_apply, zpow_zero]
  rw [hf, aux_eq_lem_3111]

theorem aux_lem_19940 {k : ℕ →₀ ℤ} {ι : Type} {y : ℕ → ι → Ω.F} (h : AuxNs3780 (X.aux_decl_439 k) p y) (t : ι → (aux_sym_7932 p)ˣ) :
    AuxNs2139 p (fun D i => auxDef_4375 ((X.aux_decl_439 (-k)).tor p D (t i))⁻¹ • y D i)
      fun D i => auxDef_4375 ((X.aux_decl_439 k).tor p D (t i)) • y D i := by
  have h_step_50760 : ∀ k' : ℕ →₀ ℤ, ∀ D i, (X.aux_decl_439 k').AuxNs4985 (((X.aux_decl_439 (-k)).tor p D (t i))⁻¹).1 := fun k' D i => by
    have hc : (X.aux_decl_439 k').AuxNs4985 ((X.aux_decl_439 (-k)).tor p D (t i)).1 := by
      rw [AuxNs5727.aux_eq_lem_13575]
      exact X.aux_lem_18250 k' (-k) _
    exact hc.aux_decl_130
  have aux_sym_6646 := h.aux_sym_303 (u := fun D i => ((X.aux_decl_439 (-k)).tor p D (t i))⁻¹) (h_step_50760 k)
  have hzk' := (AuxNs2134.aux_lem_18005 h).aux_sym_303 (u := fun D i => ((X.aux_decl_439 (-k)).tor p D (t i))⁻¹) (h_step_50760 (-k))
  have S := AuxNs2134.aux_lem_31312 aux_sym_6646 hzk' t
  refine (AuxNs2139.aux_lem_439 fun D i => ?_).trans (S.trans (AuxNs2139.aux_lem_439 fun D i => ?_))
  · rw [add_neg_cancel, aux_eq_lem_12335 X D (t i), map_one, one_smul]
  · rw [← mul_smul, ← map_mul, mul_inv_cancel_right]

end aux_sym_10207.AuxNs829.MeasurePrimeNs
