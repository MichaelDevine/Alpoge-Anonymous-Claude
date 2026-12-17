module

public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureDistNnrealLe10
public import Proofs.Measure.MeasureDistNnrealEq4
public import Proofs.Measure.MeasureDistNnrealEq7
public import Proofs.Measure.MeasureDistNnreal13

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

namespace AuxNs207

section Points

variable {k : ℕ}

def auxDef_7061 {ν : Fin k → ℤ} (hν : Function.Injective ν) (y : Fin k → w.A.M.F) (R : ℕ)
    (hy : ∀ v, aux_sym_10033.AuxNs2652 (y v) R) : aux_sym_10033.AuxStruct29 w.A.M k :=
  matrixDetDef_15 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν) y R hy

theorem dist_le_lem_100 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (aux_sym_2202 : auxDef_4804 ν pt) {A : aux_sym_1797 → Γ} {X : aux_sym_1797 → Δ} (h_step_34477 : AuxNs2909 (aux_sym_352 A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, aux_sym_10033.AuxNs2652 (y v) R) (hy' : ∀ v, aux_sym_10033.AuxNs2652 (y' v) R')
    (hs : ∀ v, aux_sym_10033.AuxNs2652 (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, aux_sym_34 A (y v)) (hX : ∀ v, aux_sym_34 X (y' v)) :
    dist ((auxDef_7061 hν (fun v => y v ⊞₂ y' v) (R + R') hs).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((auxDef_7061 hν y R hy).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (auxDef_7061 hν y' R' hy').aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k :=
  AuxNs1306.dist_le_lem_98 hν aux_sym_2202 h_step_34477 hy hy' hs hA hX

end Points

section h_step_39474

variable {Γ : Type} [Fintype Γ] {k : ℕ}

theorem of_nnreal_lem_450 {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (aux_sym_2202 : auxDef_4804 ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (y : AuxStruct302 w Γ) {o : ℝ} (hR : AuxNs5581 y (R / t) o) :
    aux_sym_7087 (aux_sym_5632 hν pt t R fun _ => y) y (2 * o + 22 / t) :=
  AuxNs1306.of_nnreal_lem_299 hν aux_sym_2202 hk ht y hR

theorem of_nnreal_lem_19 {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (aux_sym_2202 : auxDef_4804 ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (h_step_10213 : R ≤ R') (z : Fin k → AuxStruct302 w Γ) {o : ℝ}
    (hz : ∀ v, AuxNs5581 (z v) (R / t) o) : aux_sym_7087 (aux_sym_5632 hν pt t R z) (aux_sym_5632 hν pt t R' z) (4 * o + 4 / t) :=
  AuxNs1306.of_nnreal_lem_102 hν aux_sym_2202 hk ht h_step_10213 z hz

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)]

theorem card_of_nnreal_lem_3 {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (aux_sym_2202 : auxDef_4804 ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (h_step_10213 : Fintype.card σ * R' ≤ R)
    (z : Fin k → ∀ α, AuxStruct302 w (Γ' α)) {o : ℝ} (hz : ∀ v α, AuxNs5581 (z v α) (R' / t) o) :
    aux_sym_7087 (aux_sym_5632 hν pt t R fun v => AuxStruct302.aux_decl_151 (z v)) (AuxStruct302.aux_decl_151 fun α => aux_sym_5632 hν pt t R' fun v => z v α)
      ((2 * o + 22 / t) * Fintype.card σ) :=
  AuxNs1306.card_of_nnreal_lem_4 hν aux_sym_2202 hk ht h_step_10213 z hz

end h_step_39474

end AuxNs207

end aux_sym_10207
