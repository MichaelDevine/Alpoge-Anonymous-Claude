module

public import Proofs.Measure.MeasureFilterEnnreal3
public import Proofs.Measure.MeasureIntegralFilterEq4
public import Proofs.Measure.MeasureEventuallyFilterLe4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4126
open aux_sym_10020

theorem aux_le_lem_3726 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (x y : X) : aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  simpa [aux_sym_2804] using dist_lem_19 x y 0 0

theorem dist_le_lem_343 {X : Type*} [MetricSpace X] [aux_sym_10020 X] (x y : X) : aux_sym_2804 x ≤ dist x y + aux_sym_2804 y := dist_triangle x y 0

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {hM : M.aux_sym_127 = 1} {L : AuxNs2646 M hM}
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R m ε : ℝ} {z : ι → M.F} {ξ ζ : aux_sym_6440 L.S}

abbrev aux_sym_10411 (L : AuxNs2646 M hM) (ν : ι → K) (z : ι → M.F) (ξ : aux_sym_6440 L.S) : ℝ :=
  auxDef_5545 fun i => dist (z i) (L.aux_sym_7362 (ν i) ξ)

omit [Nonempty ι] in
theorem aux_eq_lem_2675 (z : ι → M.F) (ξ : aux_sym_6440 L.S) : L.aux_decl_845 ν ϑ z ξ = aux_sym_10411 L ν z ξ ^ 2 / 2 + ϑ * (L.integralEnnrealNnrealDef ξ).toReal := by
  rw [aux_eq_lem_346, AuxNs2646.aux_decl_845]

theorem aux_le_lem_67 (h : L.AuxNs83 ν ϑ z ξ) (aux_sym_4395 : 0 ≤ ϑ) (hz : ∀ i, aux_sym_2804 (z i) ≤ m) :
    aux_sym_10411 L ν z ξ ≤ m ∧ ϑ * (L.integralEnnrealNnrealDef ξ).toReal ≤ m ^ 2 / 2 := by
  have hm : 0 ≤ m := (aux_sym_6881 _).trans (hz (Classical.arbitrary ι))
  have mean : (𝔼 i, aux_sym_2804 (z i) ^ 2) ≤ m ^ 2 :=
    Finset.expect_le Finset.univ_nonempty fun i _ => pow_le_pow_left₀ (aux_sym_6881 _) (hz i) 2
  have en := h.aux_le_lem_1123
  rw [aux_eq_lem_2675] at en
  have dg : 0 ≤ ϑ * (L.integralEnnrealNnrealDef ξ).toReal := by positivity
  exact ⟨(abs_le_of_sq_le_sq' (by linarith) hm).2, by linarith [sq_nonneg (aux_sym_10411 L ν z ξ)]⟩

theorem aux_le_lem_8736 (h : L.AuxNs83 ν ϑ z ξ) (aux_sym_4395 : 0 ≤ ϑ) (hz : ∀ i, aux_sym_2804 (z i) ≤ m) : aux_sym_2804 ξ ≤ m := by
  have hm : 0 ≤ m := (aux_sym_6881 _).trans (hz (Classical.arbitrary ι))
  have mean : (𝔼 i, aux_sym_6129 (z i) (L.aux_sym_7362 (ν i) ξ)) ≤ m * aux_sym_2804 ξ :=
    Finset.expect_le Finset.univ_nonempty fun i _ => (le_abs_self _).trans <| (aux_le_lem_2748 _ _).trans <| by
      rw [L.aux_eq_lem_11046]
      exact mul_le_mul_of_nonneg_right (hz i) (aux_sym_6881 _)
  have self := h.aux_eq_lem_5323
  have dg : 0 ≤ ϑ * (L.integralEnnrealNnrealDef ξ).toReal := by positivity
  rw [AuxNs2646.auxDef_5392] at self
  nlinarith [aux_sym_6881 ξ]

theorem dist_le_lem_308 (hν : AuxNs96 ν π) (hR : 0 ≤ R) (hξ : aux_sym_740 ξ R) (hζ : aux_sym_740 ζ R) (h₁ : L.integralEnnrealNnrealDef ξ ≠ ∞)
    (h₂ : L.integralEnnrealNnrealDef ζ ≠ ∞) (hε₀ : 0 ≤ ε) (hε : 2 * (π * (2 * R * ((L.integralEnnrealNnrealDef ξ).toReal + (L.integralEnnrealNnrealDef ζ).toReal))) ≤ ε ^ 2) :
    auxDef_5545 (fun i => dist (L.aux_sym_7362 (ν i) (ξ ⊞₂ ζ)) (L.aux_sym_7362 (ν i) ξ ⊞₂ L.aux_sym_7362 (ν i) ζ)) ≤ ε := by
  refine aux_le_lem_2893 hε₀ ((Finset.expect_le_expect fun i _ => L.dist_le_lem_80 (ν i) ξ ζ).trans ?_)
  rw [← Finset.mul_expect]
  linarith [L.aux_le_lem_10466 hν hR hξ hζ h₁ h₂]

theorem aux_le_lem_10511 (hξ : aux_sym_740 ξ R) (hζ : aux_sym_740 ζ R) (h₁ : L.integralEnnrealNnrealDef ξ ≠ ∞) (h₂ : L.integralEnnrealNnrealDef ζ ≠ ∞) :
    L.integralEnnrealNnrealDef (ξ ⊞₂ ζ) ≠ ∞ ∧ (L.integralEnnrealNnrealDef (ξ ⊞₂ ζ)).toReal ≤ (L.integralEnnrealNnrealDef ξ).toReal + (L.integralEnnrealNnrealDef ζ).toReal := by
  have fin := ENNReal.add_ne_top.2 ⟨h₁, h₂⟩
  refine ⟨ne_top_of_le_ne_top fin (L.aux_le_lem_5402 hξ hζ), ?_⟩
  rw [← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono fin (L.aux_le_lem_5402 hξ hζ)

theorem aux_sym_325 {x : ι → M.F} {χ h_step_30717 : aux_sym_6440 L.S} {β : ℝ} (hν : AuxNs96 ν π) (aux_sym_4395 : 0 ≤ ϑ) (hR : 0 ≤ R) (hβ : 0 ≤ β)
    (hz : ∀ i, aux_sym_2804 (z i) ≤ m) (hχ : aux_sym_740 χ R) (fin : L.integralEnnrealNnrealDef χ ≠ ∞) (hx : ∀ i, dist (x i) (L.aux_sym_7362 (ν i) χ) ≤ β)
    (h₀ : L.AuxNs83 ν ϑ z h_step_30717) (h_step_17685 : aux_sym_740 h_step_30717 R) (hε₀ : 0 ≤ ε)
    (hε : 2 * (π * (2 * R * ((L.integralEnnrealNnrealDef χ).toReal + (L.integralEnnrealNnrealDef h_step_30717).toReal))) ≤ ε ^ 2) :
    L.aux_decl_845 ν ϑ (fun i => x i ⊞₂ z i) (χ ⊞₂ h_step_30717) ≤
      L.aux_decl_845 ν ϑ z h_step_30717 + m * (β + ε) + (β + ε) ^ 2 / 2 + ϑ * (L.integralEnnrealNnrealDef χ).toReal := by
  have aux_sym_9805 : aux_sym_10411 L ν (fun i => x i ⊞₂ z i) (χ ⊞₂ h_step_30717) ≤ aux_sym_10411 L ν z h_step_30717 + (β + ε) := by
    refine (aux_le_lem_10492 hβ (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add_right (add_le_add_right (dist_le_lem_308 hν hR hχ h_step_17685 fin h₀.1 hε₀ hε) _) _)
    linarith [dist_triangle_right (x i ⊞₂ z i) (L.aux_sym_7362 (ν i) (χ ⊞₂ h_step_30717)) (L.aux_sym_7362 (ν i) χ ⊞₂ L.aux_sym_7362 (ν i) h_step_30717),
      dist_lem_19 (x i) (z i) (L.aux_sym_7362 (ν i) χ) (L.aux_sym_7362 (ν i) h_step_30717), hx i]
  have sq := pow_le_pow_left₀ (aux_le_lem_6035 _) aux_sym_9805 2
  have cross := mul_le_mul_of_nonneg_right (aux_le_lem_67 h₀ aux_sym_4395 hz).1 (add_nonneg hβ hε₀)
  have dg := mul_le_mul_of_nonneg_left (aux_le_lem_10511 hχ h_step_17685 fin h₀.1).2 aux_sym_4395
  rw [aux_eq_lem_2675, aux_eq_lem_2675]
  linarith

theorem dist_le_lem_68 {x : ι → M.F} {x₀ : M.F} {c₀ : K} {χ h_step_30717 : aux_sym_6440 L.S} {β : ℝ} (hν : AuxNs96 ν π) (hR : 0 ≤ R)
    (hχ : aux_sym_740 χ R) (fin : L.integralEnnrealNnrealDef χ ≠ ∞) (h_step_17685 : aux_sym_740 h_step_30717 R) (h_step_6170 : L.integralEnnrealNnrealDef h_step_30717 ≠ ∞) (hm : aux_sym_2804 h_step_30717 ≤ m)
    (hx : ∀ i, dist (L.aux_sym_7362 (ν i) χ) (x i) ≤ β) (hx₀ : dist (L.aux_sym_7362 c₀ χ) x₀ ≤ β)
    (aux_sym_8686 : ∀ i, aux_sym_6129 (L.aux_sym_7362 (ν i) h_step_30717) (x i) = 0) (h_step_47274 : aux_sym_6129 (L.aux_sym_7362 c₀ h_step_30717) x₀ = 0)
    (hε : 2 * (π * (2 * R * ((L.integralEnnrealNnrealDef χ).toReal + (L.integralEnnrealNnrealDef h_step_30717).toReal))) ≤ ε ^ 2) :
    dist (L.aux_sym_7362 c₀ (χ ⊞₂ h_step_30717)) (L.aux_sym_7362 c₀ χ ⊞₂ L.aux_sym_7362 c₀ h_step_30717) ^ 2 ≤ 4 * m * β + ε ^ 2 := by
  have small : ∀ (c : K) (y : M.F), dist (L.aux_sym_7362 c χ) y ≤ β → aux_sym_6129 (L.aux_sym_7362 c h_step_30717) y = 0 →
      |aux_sym_6129 (L.aux_sym_7362 c χ) (L.aux_sym_7362 c h_step_30717)| ≤ m * β := fun c y hy h0 => by
    have := aux_le_lem_3977 (L.aux_sym_7362 c h_step_30717) (L.aux_sym_7362 c χ) y
    rw [h0, sub_zero, aux_sym_876, L.aux_eq_lem_11046] at this
    exact this.trans (mul_le_mul hm hy dist_nonneg ((aux_sym_6881 _).trans hm))
  have drop := L.aux_le_lem_10466 hν hR hχ h_step_17685 fin h_step_6170
  have low : -(m * β) - aux_sym_6129 χ h_step_30717 ≤ 𝔼 i, (aux_sym_6129 (L.aux_sym_7362 (ν i) χ) (L.aux_sym_7362 (ν i) h_step_30717) - aux_sym_6129 χ h_step_30717) :=
    Finset.le_expect Finset.univ_nonempty fun i _ => by linarith [(abs_le.1 (small _ _ (hx i) (aux_sym_8686 i))).1]
  linarith [L.dist_le_lem_80 c₀ χ h_step_30717, (abs_le.1 (small _ _ hx₀ h_step_47274)).2]

end aux_sym_4249.aux_sym_1256.AuxNs4126
