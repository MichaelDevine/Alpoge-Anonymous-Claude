module
public import Proofs.WittSubspace.PolynomialRingsNs1904PolynomialRingsNs958
public import Proofs.PolynomialRings.ExplicitInequalitiesPolynomialRings420
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open Arithmetic2.V.EffectiveForm

theorem core_arithmetic_le_lem_2716 (g : ℕ) : abelianHeightsDef_282 g ≤ (g + 2) ^ 2 := by
  unfold abelianHeightsDef_282
  have h := Nat.div_le_self (g * (g + 1)) 2
  nlinarith

theorem core_arithmetic_le_lem_5790 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g M : ℕ) : abelianHeightsDef_282 g ≤ G (g + M) := by
  refine (core_arithmetic_le_lem_2716 g).trans ((Nat.pow_le_pow_left (by omega : g + 2 ≤ g + M + 2) 2).trans ?_)
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)

theorem linear_recurrence_prop_lem_166 {𝒞 : Cone} {s s' : ℕ} (hs : s ≤ s') (h : 𝒞.AbelianHeightsNs38 s) : 𝒞.AbelianHeightsNs38 s' := by
  obtain ⟨complex_analytic_eq_lem_98, q, hI, hc, h_ideal_mem_hyp_38, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, h_mem_hyp_2504⟩ := h
  have hz : ((s : ℤ)) ≤ s' := by exact_mod_cast hs
  refine ⟨complex_analytic_eq_lem_98, q, hI, hc.trans hs, fun G hG => ⟨(h_ideal_mem_hyp_38 G hG).1.trans hs, fun a => ((h_ideal_mem_hyp_38 G hG).2 a).trans hz⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hs, fun k => ⟨((hq y).2.2.2 k).1.trans hs,
      fun a => (((hq y).2.2.2 k).2 a).trans hz⟩⟩, hθ.trans hs, hη.trans hs, hΦ.trans hs, hA.trans hs,
    fun y => (hwt y).trans hs, hk.trans hs, fun f => ⟨(hW f).1.trans hs, fun a => ((hW f).2 a).trans hz⟩,
    fun α => ⟨(hΔ α).1.trans hs, fun a => ((hΔ α).2 a).trans hz⟩,
    fun α i => ⟨(h_mem_hyp_2504 α i).1.trans hs, fun a => ((h_mem_hyp_2504 α i).2 a).trans hz⟩⟩

theorem core_arithmetic_eq_lem_10214 : IsWittSubspaceEqPred570 := by
  intro h_eq_hyp_2670 M₁ M₂ G G' hGG' hL hR h_eq_hyp_9734 hpres hcone h_step_hyp_7254 g hg
  have h_step_hyp_55074 : CoreArithmeticNs3170 G := hGG'.1
  refine ⟨Nat.mul_pos (hL g hg).1 (hR g).1, fun M hM hdvd => ?_⟩
  have h_step_hyp_24042 : IsWittSubspaceExistsPred62 g M := (hL g hg).2 M hM ((Dvd.intro _ rfl).trans hdvd)
  have hrel : IsIdealMatrixNormExistsPred g M (G (g + M)) := (hR g).2 M hM ((Dvd.intro_left _ rfl).trans hdvd)
  have h0 : g + M ≤ G (g + M) := (CoreArithmeticNs3170.core_arithmetic_le_lem_36 h_step_hyp_55074 _).le
  have h_eq_hyp_6796 := h_eq_hyp_9734 g M (G (g + M)) h_step_hyp_24042 h0 hrel
  obtain ⟨P, hP⟩ := hpres g M (G (G (g + M))) h_step_hyp_24042 (h0.trans (CoreArithmeticNs3170.core_arithmetic_le_lem_36 h_step_hyp_55074 _).le) h_eq_hyp_6796
  obtain ⟨T, hT⟩ := hcone g M _ P h_step_hyp_24042 hP
  obtain ⟨b, hb, hS⟩ := h_step_hyp_7254 g M _ T h_step_hyp_24042 hT
  obtain ⟨𝒞, hθ, hsize, hS'⟩ := h_eq_hyp_2670 g M _ T _ b (G^[5] (g + M)) hT (CoreArithmeticNs3170.core_arithmetic_le_lem_36 h_step_hyp_55074 _).le hS
  have h_step_hyp_29326 : 𝒞.AbelianHeightsNs38 (2 ^ (G^[4] (g + M) + abelianHeightsDef_282 g)) := hsize
  have hB : ∀ {i x : ℕ}, x ≤ G^[i] (g + M) → i ≤ 99 → x ≤ G' (g + M) := fun hx hi => hGG'.le hx hi
  have hf : abelianHeightsDef_282 g ≤ G^[4] (g + M) := h_step_hyp_55074.up (i := 1) (core_arithmetic_le_lem_5790 h_step_hyp_55074 g M) (by norm_num)
  have hsum : G^[4] (g + M) + abelianHeightsDef_282 g ≤ G^[5] (g + M) := h_step_hyp_55074.log_le_lem_14 le_rfl hf
  have deriv_coeff_nat_deg_le_lem_6 : 2 ^ (G^[4] (g + M) + abelianHeightsDef_282 g) ≤ G^[6] (g + M) := h_step_hyp_55074.core_arithmetic_le_lem_770 hsum
  have hsq : 2 ^ (G^[4] (g + M) + abelianHeightsDef_282 g) * 2 ^ (G^[4] (g + M) + abelianHeightsDef_282 g) ≤ G^[7] (g + M) :=
    h_step_hyp_55074.tensor_liouville_le_lem_8 deriv_coeff_nat_deg_le_lem_6 deriv_coeff_nat_deg_le_lem_6
  have hb' : b ≤ G' (g + M) := hB (i := 5) hb (by norm_num)
  have hp : G^[5] (g + M) ≤ G' (g + M) := hB le_rfl (by norm_num)
  have hc := hB hsq (by norm_num)
  refine ⟨𝒞, hθ, linear_recurrence_prop_lem_166 (hB deriv_coeff_nat_deg_le_lem_6 (by norm_num)) h_step_hyp_29326, ?_⟩
  refine Arithmetic2.AbelianHeights.ExplicitInequalities.linear_recurrence_prop_lem_182 (fun _ => ?_) (Arithmetic2.AbelianHeights.ExplicitInequalities.mvpoly_poly_card_exists_lem_14 𝒞 g _ b (G' (g + M)) _ _
    hS' (Arithmetic2.AbelianHeights.ExplicitInequalities.linear_recurrence_prop_lem_52 h_step_hyp_29326) hb' (.inr (.inr (Arithmetic2.AbelianHeights.ExplicitInequalities.linear_recurrence_le_lem_106 (by omega)))))
  unfold Arithmetic2.AbelianHeights.ExplicitInequalities.wittSubspaceDef_546
  omega

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
