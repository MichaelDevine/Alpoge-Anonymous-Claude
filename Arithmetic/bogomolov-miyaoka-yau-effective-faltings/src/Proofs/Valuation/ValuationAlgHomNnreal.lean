import Proofs.Submodule.SubmoduleAlgHomEventuallyDefs
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.aux_sym_141

open Module
open scoped NNReal Classical

theorem aux_lem_14895 : auxDef_1685 := by
  intro G h_step_46992 h_step_8071 hF L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ a hreg h1
  have cl := G.aux_sym_5632
  have hV := hM.toAuxStruct159
  have ha : a ≠ 0 := fun h => by simp [h] at h1
  obtain ⟨-, co, v1, -⟩ := h_step_46992 L Ω F t hB X b S M hM β
  have aux_sym_713 := (h_step_8071 L Ω F t hB X b S M hM β).1
  obtain ⟨e, k, n, u, -, -, hn, hu, rfl, h_step_26621⟩ := hF L Ω F t hB X b S M hM β a ha
  have hx0 : M.par β ≠ 0 := fun h => by simp [h] at v1
  have pos : ∀ ξ ∈ n.support, 0 ≤ n ξ := fun ξ h => by
    obtain ⟨x, ⟨hx, rfl⟩, -⟩ := co ξ (hn ξ h)
    exact h_step_26621 x hx ▸ (x.aux_iff_lem_967 ha).1 (hreg x hx)
  obtain ⟨u1, aux_sym_8753⟩ := hu.2 β (Set.mem_insert _ _)
  have p1 : ∀ ξ ∈ n.support, M.v β.1 ((M.par β - algebraMap Ω F ξ) ^ n ξ) = 1 := fun ξ h => by
    rw [map_zpow₀, (aux_sym_713 ξ (hn ξ h)).1, one_zpow]
  have p2 : M.v β.1 (n.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = 1 := by
    rw [Finsupp.prod, map_prod, Finset.prod_eq_one p1]
  have aux_sym_838 : M.v β.1 (M.par β ^ k) = 1 := by rw [map_zpow₀, v1, one_zpow]
  have he : b.1 e = 1 := by rwa [hV.aux_eq_lem_1998, map_mul, map_mul, p2, aux_sym_838, u1, mul_one, mul_one, mul_one] at h1
  have zp : ∀ {K : Type} [CommGroupWithZero K] (y : K), y ≠ 0 →
      ∏ ξ ∈ n.support, y ^ n ξ = y ^ ∑ ξ ∈ n.support, n ξ := by
    intro K _ y hy
    induction n.support using Finset.cons_induction with
    | empty => simp
    | cons ξ T h ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ hy]
  have hr0 : M.red β.1 (M.par β) ≠ 0 := (hV.aux_iff_lem_2068 v1.le).1 v1
  have ord : β.2.aux_sym_61 (M.red β.1 (e • (M.par β ^ k * (n.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) * u))) =
      k + ∑ ξ ∈ n.support, n ξ := by
    have aux_sym_2364 := hV.aux_le_lem_6363 aux_sym_838.le p2.le
    obtain ⟨l, hl, -, h⟩ := hV.alg_hom_ne_zero_lem_35 (G.fld_761.mean L Ω t hB) he (hV.aux_le_lem_6363 aux_sym_2364 u1.le)
    rw [h, β.2.alg_hom_eq_lem_51 cl.aux_sym_7194 cl.fld_124 hl, hV.aux_sym_6601 _ _ _ aux_sym_2364 u1.le, hV.aux_sym_6601 _ _ _ aux_sym_838.le p2.le,
      hV.aux_eq_lem_1979 v1, Finsupp.prod, (hV.prod_le_of_finset_lem_4 _ _ fun ξ h => (p1 ξ h).le).1,
      Finset.prod_congr rfl fun ξ h => (hV.aux_eq_lem_1979 (aux_sym_713 ξ (hn ξ h)).1 _).trans (by rw [(aux_sym_713 ξ (hn ξ h)).2.1]),
      zp _ hr0, ← zpow_add₀ hr0, cl.aux_sym_7194 _ _ _ _ _ (zpow_ne_zero _ hr0) (β.2.aux_ne_zero_lem_919 cl aux_sym_8753),
      β.2.aux_eq_zero_lem_2154 cl aux_sym_8753, β.2.aux_eq_lem_11419 cl.aux_sym_7194 hr0, (hM.par β).2.1, mul_one, add_zero]
  have main : ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b.1 c) → (∀ f ∈ M.AuxStruct4 β, w f ≤ 1) →
      (∀ ξ ∈ n.support, w (M.par β) ≤ w (M.par β - algebraMap Ω F ξ)) →
      aux_sym_6360 (w (e • (M.par β ^ k * (n.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) * u))) ≤
        (k + ∑ ξ ∈ n.support, n ξ : ℤ) * aux_sym_6360 (w (M.par β)) := by
    intro w hw hO hle
    have h0 : w (M.par β) ≠ 0 := by simpa using hx0
    have : w (M.par β) ^ (k + ∑ ξ ∈ n.support, n ξ) ≤
        w (e • (M.par β ^ k * (n.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) * u)) := by
      rw [Algebra.smul_def, map_mul, hw, he, one_mul, map_mul, hu.eq_of_valuation_nnreal_lem_31 cl w hO, mul_one, map_mul, map_zpow₀,
        zpow_add₀ h0, ← zp _ h0, Finsupp.prod, map_prod]
      refine mul_le_mul_right (Finset.prod_le_prod' fun ξ h => ?_) _
      rw [map_zpow₀]
      exact zpow_le_zpow_left₀ (pos ξ h) zero_le (hle ξ h)
    have h2 := Real.log_le_log (by exact_mod_cast pos_iff_ne_zero.2 (zpow_ne_zero _ h0)) (NNReal.coe_le_coe.2 this)
    rw [NNReal.coe_zpow, Real.log_zpow] at h2
    unfold aux_sym_6360
    linarith
  rw [ord]
  refine ⟨main _ (hV.ext _) (fun f hf => hf.2.2) fun ξ h => ?_, fun c m hc hm => ?_⟩
  · rw [(aux_sym_713 ξ (hn ξ h)).2.2 hβ]
    exact ((hn ξ h).2 hβ).le
  · have hc0 : c ≠ 0 := fun h => by simpa [h] using hc.2 hβ
    have par : m (M.par β) = b.1 c := by simpa using hm.1.alg_hom_eq_lem_238 hc0 0
    rw [← par]
    exact main m hm.1.alg_hom_eq_lem_94 hm.2 fun ξ _ => by rw [par, hm.1.alg_hom_eq_lem_238 hc0]; exact le_max_left _ _

end aux_sym_5167.AuxNs6291.aux_sym_141
