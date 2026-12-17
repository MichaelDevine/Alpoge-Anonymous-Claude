module

public import Proofs.Measure.MeasureExpLog5
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.General.LogNnrealDefs4
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureDistNnreal16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

theorem of_nnreal_lem_377 {w : aux_sym_9833.AuxNs1686} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : aux_sym_6449 Pl h_step_43816 σ} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] {k : ℕ}
    {ν : Fin k → ℤ} (hν : Function.Injective ν) (ha : e.AuxNs1035 a q) (wi : ℤ) (hk : 0 < k)
    (aux_sym_2202 : ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) {t : ℝ≥0} {R' R'' : ℕ}
    {y y' : AuxStruct302 w (Box q)} {o' d : ℝ} (ht : 0 < t) (hR : R' ≤ R'')
    (hy : ∀ v, AuxNs5581 (e.auxDef_15 (ν v) y) (R' / t) o') (hy' : ∀ v, AuxNs5581 (e.auxDef_15 (ν v) y') (R'' / t) o')
    (hd : aux_sym_7087 y y' d) :
    aux_sym_7087 (e.nnrealDef_8 hν wi t R' ha y) (e.nnrealDef_8 hν wi t R'' ha y') (d + 4 * o' + 10 / t) := by
  have hcp : auxDef_4804 ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
    refine ⟨Int.isCoprime_iff_gcd_eq_one.1 ⟨1, -wi, by ring⟩, fun v h => aux_sym_2202 v ?_⟩
    linear_combination h
  have h1 := of_nnreal_lem_19 hν hcp hk ht hR (fun v => e.auxDef_15 (ν v) y) hy
  have aux_sym_9320 : ∀ v, aux_sym_7087 (e.auxDef_15 (ν v) y) (e.auxDef_15 (ν v) y') d := fun v =>
    (hd.aux_sym_254 (e.aux_lem_9120 (ν v))).nnreal_aux 1 (e.aux_sym_6877 (ν v))
  have h2 := aux_sym_7087.aux_sym_5632 hν hcp hk ht R'' aux_sym_9320
  have h3 : aux_sym_7087 (aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => e.auxDef_15 (ν v) y)
      (aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R'' fun v => e.auxDef_15 (ν v) y') (d + 4 * o' + 10 / t) := by
    intro X hX
    have aux_sym_9449 : (0 : ℝ) ≤ 4 / (t : ℝ) := div_nonneg (by norm_num) t.2
    have := (dist_triangle _ _ _).trans (add_le_add (h1 X hX) (h2 X hX))
    have h_step_42554 : (10 : ℝ) / t = 4 / t + 2 / t + 4 / t := by ring
    linarith
  exact ((h3.aux_sym_254 (e.aux_lem_5235 ha wi)).nnreal_aux 1 (e.aux_sym_9978 a wi)).aux_sym_314 1 e.auxDef_439 e.aux_sym_1769

end aux_sym_10207.aux_sym_5838
