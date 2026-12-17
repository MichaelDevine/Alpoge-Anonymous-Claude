import Proofs.NumberField.NumberFieldPrimeLog
import Proofs.Topology.FilterLogNnrealLe6
import Proofs.General.ExpLogCard
import Proofs.Metric.PrimeDistNnrealExists
import Proofs.General.AuxEqLemmas42

namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_5167.E

theorem aux_lem_28103 (h_step_20001 : primeFinsetDef_15) :
    logFinsetCardDef_3 := by
  intro A d n J t 𝔖 hn hT hK aux_sym_5417 h𝔖 h_step_10998
  have hc := aux_sym_5167.E.AuxNs5538.aux_lem_7009 d
  have hB := AuxNs6095.of_log_lem_15 hT hK (AuxNs6095.log_le_lem_767 hn hT hK aux_sym_5417)
  have ht : (20 : ℝ) ≤ t := by linarith [hB.fld_360.2.1, Nat.cast_nonneg (α := ℝ) n]
  have aux_sym_5406 : ∀ k ≤ AuxNs6720.auxDef_154 n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hK
  have hlifts := AuxNs6720.of_log_finset_lem_5 @AuxNs6720.aux_lem_4807 d hc n J t
      (Q := fun p _ _ _ 𝒥 => zmodDistNnrealDef_5 (p := p) 𝒥)
    (fun p η Λ => h_step_20001 p (A.res p) n η Λ hn) hn hT hK aux_sym_5417
  have hη : 3 * AuxNs5582.aux_sym_36 t < 1 - 1 / 2 := by
    have : AuxNs5582.aux_sym_36 t ≤ (20 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) ht) 2
    linarith
  obtain ⟨ζ, ζ', ξ, aux_sym_7346, hζ⟩ := aux_le_lem_1410 (θ := 1 / 2) le_rfl (by norm_num)
    (by have := hB.fld_723; omega) (by linarith) hη (aux_sym_5406 _ (by unfold AuxNs6720.auxDef_154; omega))
    (by linarith [hB.aux_sym_1946]) hlifts
  let W : AuxNs5582.AuxNs1686 d n :=
    ⟨_, _, 2000, J, t, hc, hB, ζ, ζ', aux_sym_7346, fun P h h' => (hζ P h h').1⟩
  obtain ⟨S, hnum, h_step_25701, hc₀, -, hζ', -, hκ', aux_sym_6910⟩ :=
    nnreal_eq_of_finset_card_lem (aux_sym_5167.E.AuxNs1686.aux_sym_8188.aux_lem_21513 aux_sym_5167.E.AuxNs1686.aux_sym_8188.aux_lem_6472)
      (AuxNs5582.AuxNs1686.aux_lem_17485 AuxNs5582.AuxNs1686.aux_lem_33444)
      (AuxNs5582.AuxNs1686.aux_lem_27320 aux_sym_5167.E.AuxNs1686.aux_lem_24853)
      AuxNs5582.AuxNs1686.aux_lem_21140 AuxNs5582.AuxNs1686.AuxNs3910.aux_lem_3709 W 𝔖 h𝔖 h_step_10998
  refine ⟨S, hnum, by rw [hc₀]; exact hB, h_step_25701, hc₀, ξ, fun P hP => ?_⟩
  obtain ⟨hlo, hhi⟩ := hnum.aux_sym_3054 P hP
  rw [hζ', hκ', aux_sym_6910]
  exact (hζ P hlo hhi).2

theorem aux_lem_28008 : auxDef_8191 := aux_lem_28103

end aux_sym_5167.aux_sym_10058
