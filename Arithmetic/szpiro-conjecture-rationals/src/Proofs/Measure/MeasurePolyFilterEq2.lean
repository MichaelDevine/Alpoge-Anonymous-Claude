module

public import Proofs.Measure.MeasurePolyTendsto3
import Proofs.Measure.MeasurePolyFilterLe2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

namespace AuxNs4528
variable (ξ η : AuxNs4528 Λ M) (s : OnePoint K) (z z' : M.F)
theorem aux_eq_lem_1582 : aux_sym_281 s z (aux_sym_2745 Λ z') = aux_sym_6129 z z' := by
  rw [aux_sym_281, aux_sym_2745, aux_sym_6440.aux_eq_lem_13976, aux_sym_876, aux_sym_6440.aux_eq_lem_15238]
  exact congrArg (aux_sym_6440.integralDef_6 · z') (funext fun S => aux_sym_8690.aux_eq_lem_1582 s z S)
theorem aux_eq_zero_lem_1836 : aux_sym_281 s (0 : M.F) ξ = 0 := AuxNs768.aux_eq_zero_lem_1836 ξ s
theorem aux_eq_zero_lem_2136 : aux_sym_281 s z (0 : AuxNs4528 Λ M) = 0 := aux_sym_6440.aux_eq_zero_lem_185 (AuxNs768.aux_eq_zero_lem_596 s z)
theorem eq_of_nnreal_lem_86 (a : ℝ≥0) : aux_sym_281 s z (a • ξ) = a * aux_sym_281 s z ξ := AuxNs768.eq_of_nnreal_lem_86 s z a ξ
theorem aux_eq_lem_6298 (a : ℝ≥0) : aux_sym_235 (a • ξ) = a * ξ.aux_sym_235 :=
  aux_sym_6440.integral_eq_of_ennreal_nnreal_lem_2 (aux_sym_8690.aux_eq_lem_16445 (Λ := Λ) (M := M) ▸ aux_sym_8690.aux_sym_6204 ⊥) (aux_sym_8690.aux_eq_lem_1504 (Λ := Λ) (M := M) ▸ aux_sym_8690.aux_sym_6204 ⊤) a ξ
theorem dist_le_lem_65 : aux_sym_281 s z ξ - aux_sym_281 s z η ≤ aux_sym_2804 z * dist ξ η := AuxNs768.dist_le_lem_65 ξ η s z
theorem aux_le_lem_10053 : aux_sym_281 s z ξ + aux_sym_6129 (aux_sym_2745 Λ z') ξ ≤ aux_sym_281 s (z ⊞₂ z') ξ :=
  AuxNs768.le_of_continuous_lem (F := fun ξ => aux_sym_281 s z ξ + aux_sym_6129 (aux_sym_2745 Λ z') ξ) (by unfold aux_sym_6129 aux_sym_2804; fun_prop) (by fun_prop)
    (fun f c => AuxNs768.aux_lem_31526 c f s z z') ξ
theorem aux_le_lem_9326 : aux_sym_281 s z ξ ≤ aux_sym_6129 z (ξ.aux_sym_347 s) :=
  AuxNs768.le_of_continuous_lem (by fun_prop) (continuous_lem_125.comp (continuous_const.prodMk (AuxNs768.continuous_lem_212 s)))
    (fun f c => AuxNs768.aux_le_lem_9324 c f s z) ξ
theorem dist_le_lem_66 : (aux_sym_281 s z ξ - aux_sym_281 s z' ξ) - (aux_sym_281 s z η - aux_sym_281 s z' η) ≤ dist z z' * dist ξ η :=
  AuxNs768.le_of_continuous_lem_3 (F := fun ξ η => (aux_sym_281 s z ξ - aux_sym_281 s z' ξ) - (aux_sym_281 s z η - aux_sym_281 s z' η))
    (G := fun ξ η => dist z z' * dist ξ η) (by fun_prop) (by fun_prop) (fun f c c' => AuxNs768.dist_le_lem_237 c c' f s z z') ξ η
theorem dist_le_lem_345 : aux_sym_281 s z ξ - aux_sym_281 s z' ξ ≤ dist z z' * aux_sym_2804 ξ := by
  simpa only [aux_eq_zero_lem_2136, sub_zero, aux_sym_2804] using dist_le_lem_66 ξ 0 s z z'
theorem aux_lem_17396 : auxDef_7301 fun z => aux_sym_281 s z ξ := fun z z' t ht =>
  AuxNs768.le_of_continuous_lem (F := fun ξ => (1 - t) * aux_sym_281 s z ξ + t * aux_sym_281 s z' ξ) (by fun_prop) (by fun_prop)
    (fun f c => AuxNs768.aux_lem_7982 c f s z z' t ht) ξ
theorem dist_le_lem_173 : aux_sym_6129 ξ η - √(dist z z' ^ 2 + aux_sym_2804 ξ ^ 2 - 2 * (aux_sym_281 s z' ξ - aux_sym_281 s z ξ)) * aux_sym_2804 η ≤
    aux_sym_281 s z' η - aux_sym_281 s z η :=
  AuxNs768.le_of_continuous_lem_3
    (F := fun ξ η => aux_sym_6129 ξ η - √(dist z z' ^ 2 + aux_sym_2804 ξ ^ 2 - 2 * (aux_sym_281 s z' ξ - aux_sym_281 s z ξ)) * aux_sym_2804 η)
    (G := fun _ η => aux_sym_281 s z' η - aux_sym_281 s z η) (by unfold aux_sym_6129 aux_sym_2804; fun_prop) (by fun_prop)
    (fun f c c' => AuxNs768.dist_le_lem_242 c c' f s z z') ξ η
theorem aux_le_lem_8048 (h : dist z z' * aux_sym_2804 ξ ≤ aux_sym_281 s z' ξ - aux_sym_281 s z ξ) :
    dist z z' * aux_sym_6129 ξ η ≤ aux_sym_2804 ξ * (aux_sym_281 s z' η - aux_sym_281 s z η) := by
  rcases (aux_sym_6881 ξ).eq_or_lt with h₀ | pos
  · rw [← h₀, aux_iff_lem_479.1 h₀.symm, aux_eq_zero_lem_1076, mul_zero, zero_mul]
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, dist z z' = a * aux_sym_2804 ξ :=
    ⟨⟨dist z z' / aux_sym_2804 ξ, div_nonneg dist_nonneg pos.le⟩, (div_mul_cancel₀ _ pos.ne').symm⟩
  have err := dist_le_lem_173 (a • ξ) η s z z'
  rw [eq_of_nnreal_lem_86, eq_of_nnreal_lem_86, aux_eq_lem_14871, aux_sym_1725, ← ha, Real.sqrt_eq_zero_of_nonpos, zero_mul, sub_zero] at err
  · rw [ha, mul_comm (a : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left err pos.le
  · have := mul_le_mul_of_nonneg_left h a.coe_nonneg
    rw [mul_left_comm, ← ha] at this
    linarith
section
variable {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
  (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A)
theorem aux_eq_lem_14799 : (ξ.hom φ hφ).aux_sym_347 s = aux_sym_3844.aux_decl_926 φ hφ (ξ.aux_sym_347 s) := rfl
theorem aux_eq_lem_3652 : aux_sym_281 s (aux_sym_3844.aux_decl_926 φ hφ z) (ξ.hom φ hφ) = aux_sym_281 s z ξ := by
  rw [aux_sym_281, hom, aux_sym_6440.aux_eq_lem_13976, funext (aux_sym_8690.aux_eq_lem_3652 φ hφ s z), aux_sym_281]
end
theorem aux_eq_lem_2935 [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.aux_sym_1354 γ).aux_sym_347 s = ξ.aux_sym_347 (γ • s) := rfl
theorem aux_eq_lem_14563 [DecidableEq K] (γ : GL (Fin 2) K) : aux_sym_6129 (ξ.aux_sym_1354 γ) (η.aux_sym_1354 γ) = aux_sym_6129 ξ η ∧ (ξ.aux_sym_1354 γ).aux_sym_235 = ξ.aux_sym_235 ∧
    aux_sym_281 s z (ξ.aux_sym_1354 γ) = aux_sym_281 (γ • s) z ξ :=
  ⟨aux_sym_6440.aux_eq_lem_433 _ _ _ (aux_sym_8690.aux_sym_1354 γ).map_inf ξ η, lintegral_congr fun a => aux_sym_8690.aux_eq_lem_8462 γ (ξ.step a),
    (aux_sym_6440.aux_eq_lem_13976 ..).trans (congrArg (aux_sym_6440.integralDef_6 · ξ) (funext (aux_sym_8690.aux_eq_lem_5754 γ s z)))⟩
theorem aux_eq_lem_11114 : ξ.aux_decl_111.aux_sym_347 s = ξ.aux_sym_347 (Λ.up 1 s) := rfl
theorem nnreal_eq_lem_59 : aux_sym_6129 ξ.aux_decl_111 η.aux_decl_111 = aux_sym_6129 ξ η ∧ ξ.aux_decl_111.aux_sym_235 = Λ.q * ξ.aux_sym_235 ∧
    aux_sym_281 s ((Λ.q : ℝ≥0) • z) ξ.aux_decl_111 = Λ.q * aux_sym_281 (Λ.up 1 s) z ξ :=
  ⟨aux_sym_6440.aux_eq_lem_433 _ _ _ (aux_sym_8690.aux_decl_111 (Λ := Λ) (M := M)).map_inf ξ η,
    (lintegral_congr fun a => aux_sym_8690.aux_eq_lem_12654 (ξ.step a)).trans (lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)),
    (aux_sym_6440.aux_eq_lem_13976 ..).trans ((congrArg (aux_sym_6440.integralDef_6 · ξ) (funext (aux_sym_8690.nnreal_eq_lem_12 s z))).trans
      (aux_sym_6440.aux_eq_lem_2115 ..))⟩
theorem aux_le_lem_4075 {N : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M N) :
    aux_sym_6129 ξ η ≤ aux_sym_6129 (ξ.aux_sym_10573 d) (η.aux_sym_10573 d) ∧ aux_sym_2804 (ξ.aux_sym_10573 d) = aux_sym_2804 ξ := aux_sym_6440.aux_le_lem_396 _ _ _ ξ η
end AuxNs4528
end aux_sym_10033
end aux_sym_4249
