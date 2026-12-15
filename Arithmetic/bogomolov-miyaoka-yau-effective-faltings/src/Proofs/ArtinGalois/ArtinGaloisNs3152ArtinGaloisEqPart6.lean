import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.ArtinGalois.ArtinGaloisNs3152ArtinGaloisEqPart11
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs3152AbsEq1306

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem artin_galois_eq_lem_10190 : IsCoreArithmeticEqPred1424 := by
  intro hC hK h_card_hyp_78 hS hO hB hL L Ω F _ _ _ _ _ _ b S V hb hV f β hn hβ
  have k := hK L Ω F b S V hb hV
  have ch := h_card_hyp_78 L Ω F b S V hb hV f hn.full
  have convexMeasureDef_662 := (hO L Ω F b S V hb hV f hn).2.2
  have go : V.CoreArithmeticNs3992 Ω f β (S.matrix_linear_eq_lem_3368 β) := (convexMeasureDef_662 β _ hβ).2 (Or.inr rfl)
  have slope : ∀ a, a ≠ 0 → ∑ᶠ (x) (_ : V.ConvexMeasureGenNs b f β x), x.nat_deg_exists_lem a =
      V.idealIdealDef Ω β a + if β ∈ S.convexMeasureDef_14 then V.idealIdealDef Ω (S.matrix_linear_eq_lem_3368 β) a else 0 := fun a ha => by
    rw [hS L Ω F b S V hb hV f β a hn.full hβ ha, sum_mem_lem_402 _ _ {β, S.matrix_linear_eq_lem_3368 β} fun γ h _ => by
      simpa using (convexMeasureDef_662 β γ hβ).1 h, Finset.filter_true_of_mem fun γ h => (convexMeasureDef_662 β γ hβ).2 (by simpa using h)]
    split_ifs with h
    · exact Finset.sum_pair (S.inj_iff_lem_34.1 h).symm
    · simp [S.core_arithmetic_iff_lem_156.1 h]
  have unit : ∀ s ∈ V.A Ω f, ∀ γ, V.MatrixLinearNs2330 f γ → V.ev γ s = 1 →
      s ≠ 0 ∧ V.v γ.1 s = 1 ∧ V.v γ.1 s⁻¹ ≤ 1 ∧ V.MatrixLinearNs2330 s⁻¹ γ := fun s hs γ hγ h =>
    matrix_linear_ne_zero_lem_680 hC hV ⟨hs.2 _, ch.reg s hs γ hγ⟩ fun hh => one_ne_zero (h.symm.trans ((polynomial_rings_iff_lem_258 hC).1 hh).2.2)
  refine ⟨by_contra fun h => ?_, fun a ha => ?_, fun y hy => ?_, slope⟩
  · have pos : ∀ γ, V.MatrixLinearNs2330 f γ → 1 ≤ V.idealIdealDef Ω γ (f - IsAbelianHeightsLePred24 Ω (V.ev γ f)) := fun γ hγ => by
      have h1 : V.v γ.1 (f - IsAbelianHeightsLePred24 Ω (V.ev γ f)) = 1 := (ch.matrix_linear_dvd_of_ideal_prime_lem _ _).2.trans (max_eq_left (hb.abelian_heights_le_lem_6 _))
      rw [k.matrix_linear_eq_of_ideal_lem_72 γ _ 1 (by rwa [one_smul]), one_smul]
      exact (γ.2.matrix_linear_iff_lem_570 ((hV.core_arithmetic_iff_lem_1046 h1.le).1 h1)).1 (artin_galois_prop_lem_2846 hC hb hV ⟨ch.self.2 _, hγ⟩).2
    have h1 := slope _ (sub_ne_zero.2 (ch.matrix_linear_ne_lem_12 (algebraMap L Ω (V.ev β f))))
    rw [sum_mem_lem_402 _ _ ∅ fun x hx _ => absurd ⟨x, hx⟩ h, Finset.filter_empty, Finset.sum_empty] at h1
    have h2 := pos β hβ
    have h3 := pos _ go.2.1
    rw [← go.2.2 f ch.self] at h3
    simp only [IsAbelianHeightsLePred24] at h2 h3
    split_ifs at h1 <;> omega
  · obtain ⟨s, hs, s1, hsa⟩ := hL L Ω F b S V hb hV f β hn hβ a ha
    have u := unit s hs β hβ s1
    have mvpoly_poly_tot_deg_exists_lem_18 : V.MatrixLinearNs2330 a β := by
      simpa [u.1] using (matrix_linear_prop_lem_2382 hC hV ⟨u.2.2.1, u.2.2.2⟩ ⟨hsa.2 _, ch.reg _ hsa β hβ⟩).2
    refine ⟨mvpoly_poly_tot_deg_exists_lem_18, fun x hx => ?_⟩
    have e1 : V.ev β (s * a) = V.ev β a := by
      unfold CoreArithmeticNs3360.ev at s1 ⊢
      rw [hV.zmod_le_lem_74 _ _ _ (hs.2 _) ha.2.1,
        β.2.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (ch.reg s hs β hβ) mvpoly_poly_tot_deg_exists_lem_18, s1, one_mul]
    have h1 := hx.2.2 s hs
    have h2 := hx.2.2 _ hsa
    rw [e1, x.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (hs.1 x hx.2.1) (ha.1 x hx)] at h2
    have h3 := hb.core_arithmetic_le_lem_884 h2
    rw [s1] at h1
    rw [map_mul, (hb.core_arithmetic_iff_lem_628 h1).2 one_ne_zero, one_mul] at h3
    have h4 : b ((x.val s - algebraMap L Ω 1) * x.val a) < 1 := by
      rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h1 h3
    convert b.map_sub_lt h2 h4 using 2
    rw [map_one]; ring
  · obtain ⟨s, hs, a, ha, s1, -, r1, r2⟩ := hB L Ω F b S V hb hV f β y hn hβ hy
    have u := unit s hs β hβ s1
    have u' := unit s hs _ go.2.1 (go.2.2 s hs ▸ s1)
    refine ⟨a / s, ⟨fun x hx => ?_, by simpa [u.2.1] using ha.2 _, by simpa [u'.2.1] using ha.2 _⟩, ?_, fun h => ?_⟩
    · have h1 := (x.core_arithmetic_iff_lem_16 hC u.1 (hs.1 x hx.2.1)).1 fun h => by simpa [h, s1] using hx.2.2 s hs
      simpa [div_eq_mul_inv] using x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (ha.1 x hx.2.1) (x.core_arithmetic_ne_zero_lem_790 hC u.1 h1)
    · rw [hV.core_arithmetic_eq_lem_23342 (ha.2 _) u.2.1, r1, mul_div_cancel_right₀ _ ((hV.core_arithmetic_iff_lem_1046 (hs.2 _)).1 u.2.1)]
    · rw [hV.core_arithmetic_eq_lem_23342 (ha.2 _) u'.2.1, r2 h, Algebra.smul_def,
        mul_div_cancel_right₀ _ ((hV.core_arithmetic_iff_lem_1046 (hs.2 _)).1 u'.2.1)]

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
