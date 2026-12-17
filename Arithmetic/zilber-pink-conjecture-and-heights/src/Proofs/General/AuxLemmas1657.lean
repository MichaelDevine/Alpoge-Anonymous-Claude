import Proofs.MvPolynomial.MvpolyPolyPowerSeries21
import Proofs.Derivation.DerivationMvpolySubmoduleEqZero3
import Proofs.Polynomial.PolyPowerSeriesSubmodule4
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162
open aux_sym_6671.aux_sym_4504 PolyPowerSeriesNs3

theorem aux_sym_4186 (aux_sym_7314 : auxDef_6781) : ringHomAlgHomDef_9 := fun p e m => by
  obtain ⟨-, -, pd, -, -, -, aux_sym_4713, -⟩ := aux_sym_7314.2 p e
  have hp : e.v.ν (p : e.w.V) = (p : ℝ)⁻¹ := e.v.hp.2
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 e.v.hp.1.one_lt
  have h0 := (inv_pos.2 (one_pos.trans p1)).trans_eq hp.symm
  have h1 := hp.trans_lt (inv_lt_one_of_one_lt₀ p1)
  refine ⟨aux_sym_5830 e.aux_sym_3482 pd.2 h0 h1 (fun _ _ _ _ _ _ _ c => aux_sym_5200.aux_lem_13146 c) fun _ _ _ _ _ c _ _ => aux_sym_5200.aux_eq_lem_244 c,
    aux_sym_2598 e.aux_sym_3482 pd.2 h0 h1 (fun _ _ _ _ _ _ _ c => aux_sym_5200.aux_lem_13146 c) (fun _ _ _ _ _ c _ _ => aux_sym_5200.aux_eq_lem_244 c) e.ι aux_sym_4713,
    fun G ev aux_sym_6025 A ρ B aux_sym_9577 r1 r2 d h => aux_sym_4472 e.aux_sym_3482 pd.2 h0 h1 (fun _ _ _ _ _ _ _ c => aux_sym_5200.aux_lem_13146 c) (fun _ _ _ _ _ c _ _ => aux_sym_5200.aux_eq_lem_244 c)
      e.v.aux_sym_2268 (fun _ c => aux_sym_5200.of_ideal_lem_54 c) G ev aux_sym_6025 A ρ B aux_sym_9577 (by rwa [hp]) r2 d ?_⟩
  rwa [hp, Real.inv_rpow p.cast_nonneg, ← Real.rpow_neg p.cast_nonneg]
end aux_sym_6671.aux_sym_5162
