import Proofs.MatrixLinear.CoreArithmeticNs3662Ground
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.Local2

open Module
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_11512 : IsMatrixLinearEqPred198 := by
  intro G h_eq_hyp_8192 h_step_hyp_9172 hF L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ a hreg h1
  have cl := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hV := hM.toCoreArithmeticNs1792
  have ha : a ≠ 0 := fun h => by simp [h] at h1
  obtain ⟨-, co, v1, -⟩ := h_eq_hyp_8192 L Ω F t hB X b S M hM β
  have mvpoly_poly_card_le_lem_2 := (h_step_hyp_9172 L Ω F t hB X b S M hM β).1
  obtain ⟨e, k, n, u, -, -, hn, hu, rfl, h_step_hyp_30152⟩ := hF L Ω F t hB X b S M hM β a ha
  have hx0 : M.par β ≠ 0 := fun h => by simp [h] at v1
  have pos : ∀ ξ ∈ n.support, 0 ≤ n ξ := fun ξ h => by
    obtain ⟨x, ⟨hx, rfl⟩, -⟩ := co ξ (hn ξ h)
    exact h_step_hyp_30152 x hx ▸ (x.matrix_linear_iff_lem_570 ha).1 (hreg x hx)
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := hu.2 β (Set.mem_insert _ _)
  have p1 : ∀ ξ ∈ n.support, M.v β.1 ((M.par β - algebraMap Ω F ξ) ^ n ξ) = 1 := fun ξ h => by
    rw [map_zpow₀, (mvpoly_poly_card_le_lem_2 ξ (hn ξ h)).1, one_zpow]
  have p2 : M.v β.1 (n.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = 1 := by
    rw [Finsupp.prod, map_prod, Finset.prod_eq_one p1]
  have core_arithmetic_ne_zero_lem_70 : M.v β.1 (M.par β ^ k) = 1 := by rw [map_zpow₀, v1, one_zpow]
  have he : b.1 e = 1 := by rwa [hV.core_arithmetic_le_lem_834, map_mul, map_mul, p2, core_arithmetic_ne_zero_lem_70, u1, mul_one, mul_one, mul_one] at h1
  have zp : ∀ {K : Type} [CommGroupWithZero K] (y : K), y ≠ 0 →
      ∏ ξ ∈ n.support, y ^ n ξ = y ^ ∑ ξ ∈ n.support, n ξ := by
    intro K _ y hy
    induction n.support using Finset.cons_induction with
    | empty => simp
    | cons ξ T h ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ hy]
  have hr0 : M.red β.1 (M.par β) ≠ 0 := (hV.core_arithmetic_iff_lem_1046 v1.le).1 v1
  have ord : β.2.nat_deg_exists_lem (M.red β.1 (e • (M.par β ^ k * (n.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) * u))) =
      k + ∑ ξ ∈ n.support, n ξ := by
    have matrix_linear_le_lem_512 := hV.core_arithmetic_le_lem_4136 core_arithmetic_ne_zero_lem_70.le p2.le
    obtain ⟨l, hl, -, h⟩ := hV.core_arithmetic_ne_zero_lem_562 (G.val_fld_1726.mean L Ω t hB) he (hV.core_arithmetic_le_lem_4136 matrix_linear_le_lem_512 u1.le)
    rw [h, β.2.matrix_linear_eq_lem_1704 cl.val_eq_lem_308 cl.val_fld_270 hl, hV.zmod_le_lem_74 _ _ _ matrix_linear_le_lem_512 u1.le, hV.zmod_le_lem_74 _ _ _ core_arithmetic_ne_zero_lem_70.le p2.le,
      hV.abs_eq_lem_188 v1, Finsupp.prod, (hV.prod_le_lem_10 _ _ fun ξ h => (p1 ξ h).le).1,
      Finset.prod_congr rfl fun ξ h => (hV.abs_eq_lem_188 (mvpoly_poly_card_le_lem_2 ξ (hn ξ h)).1 _).trans (by rw [(mvpoly_poly_card_le_lem_2 ξ (hn ξ h)).2.1]),
      zp _ hr0, ← zpow_add₀ hr0, cl.val_eq_lem_308 _ _ _ _ _ (zpow_ne_zero _ hr0) (β.2.abs_ne_zero_lem_268 cl core_arithmetic_eq_lem_20322),
      β.2.combinatorics_graph_eq_zero_lem_632 cl core_arithmetic_eq_lem_20322, β.2.artin_galois_eq_zero_lem_668 cl.val_eq_lem_308 hr0, (hM.par β).2.1, mul_one, add_zero]
  have main : ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b.1 c) → (∀ f ∈ M.CoreArithmeticNs16 β, w f ≤ 1) →
      (∀ ξ ∈ n.support, w (M.par β) ≤ w (M.par β - algebraMap Ω F ξ)) →
      matrixLinearDef_900 (w (e • (M.par β ^ k * (n.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) * u))) ≤
        (k + ∑ ξ ∈ n.support, n ξ : ℤ) * matrixLinearDef_900 (w (M.par β)) := by
    intro w hw hO hle
    have h0 : w (M.par β) ≠ 0 := by simpa using hx0
    have : w (M.par β) ^ (k + ∑ ξ ∈ n.support, n ξ) ≤
        w (e • (M.par β ^ k * (n.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) * u)) := by
      rw [Algebra.smul_def, map_mul, hw, he, one_mul, map_mul, hu.combinatorics_graph_eq_lem_5522 cl w hO, mul_one, map_mul, map_zpow₀,
        zpow_add₀ h0, ← zp _ h0, Finsupp.prod, map_prod]
      refine mul_le_mul_right (Finset.prod_le_prod' fun ξ h => ?_) _
      rw [map_zpow₀]
      exact zpow_le_zpow_left₀ (pos ξ h) zero_le (hle ξ h)
    have h2 := Real.log_le_log (by exact_mod_cast pos_iff_ne_zero.2 (zpow_ne_zero _ h0)) (NNReal.coe_le_coe.2 this)
    rw [NNReal.coe_zpow, Real.log_zpow] at h2
    unfold matrixLinearDef_900
    linarith
  rw [ord]
  refine ⟨main _ (hV.ext _) (fun f hf => hf.2.2) fun ξ h => ?_, fun c m hc hm => ?_⟩
  · rw [(mvpoly_poly_card_le_lem_2 ξ (hn ξ h)).2.2 hβ]
    exact ((hn ξ h).2 hβ).le
  · have hc0 : c ≠ 0 := fun h => by simpa [h] using hc.2 hβ
    have par : m (M.par β) = b.1 c := by simpa using hm.1.combinatorics_graph_eq_lem_3662 hc0 0
    rw [← par]
    exact main m hm.1.combinatorics_graph_eq_lem_1312 hm.2 fun ξ _ => by rw [par, hm.1.combinatorics_graph_eq_lem_3662 hc0]; exact le_max_left _ _

end Arithmetic2.CoreArithmeticNs3662.Local2
