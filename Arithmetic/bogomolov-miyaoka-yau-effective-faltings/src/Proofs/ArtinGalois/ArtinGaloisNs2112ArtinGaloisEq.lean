import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

theorem artin_galois_eq_lem_8054 {L E : Type} [Field L] [Field E] [Algebra L E] {p p' : ℕ}
    (h : HasTrdeg L E p) (h' : HasTrdeg L E p') : p = p' := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨s', hs'⟩ := h'
  have := hs.cardinalMk_eq hs'
  simpa using this

theorem artin_galois_prop_lem_3016 {L K : Type} [Field L] [Field K] [Algebra L K]
    {E : IntermediateField L K} {p : ℕ} {τ : Fin p → E}
    (h : AlgebraicIndependent L fun a => (τ a : K)) : AlgebraicIndependent L τ :=
  (AlgHom.algebraicIndependent_iff E.val Subtype.val_injective).mp h

theorem artin_galois_iff_lem_60 (hD : WittSubspaceNs30) (h_le_hyp_8554 : PolynomialRingsStruct448) (h_step_hyp_30136 : PolynomialRingsStruct214)
    (h_step_hyp_56674 : PolynomialRingsStruct54) (h_step_hyp_44922 : IdealPrimeStruct70) (core_arithmetic_eq_lem_21894 : PolynomialRingsStruct256) (h_step_hyp_51326 : PolynomialRingsStruct442)
    {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K] (X : ArtinGaloisNs80 L K) (Δ : PolynomialRingsNs1372 X)
    (n : ℕ) (hΔ : IsIdealPrimeExistsPred22 Δ n) (E : IntermediateField L K) (p : ℕ) (hE : Nonempty (ArtinGaloisNs80 L E))
    (hp : HasTrdeg L E p) : IsArtinGaloisExistsPred246 Δ E ↔ ∃ (m : ℕ) (τ : Fin p → E)
      (f : Fin (p + 1) → E), IsFinPlaceIdealPrimeExistsPred Δ n m (fun i => (τ i : K)) fun i => (f i : K) := by
  constructor
  · rintro ⟨-, p', h_deriv_ne_zero_hyp_8, hp', h_eq_hyp_6070⟩
    obtain rfl := artin_galois_eq_lem_8054 hp hp'
    obtain ⟨Y, hY, h_step_hyp_31208⟩ := h_step_hyp_30136 L K X E hΔ.2.1 hE
    obtain ⟨m, ω, hω, matrix_linear_eq_lem_8968⟩ := h_eq_hyp_6070 Y hY
    obtain ⟨τ, hτ⟩ := hp
    have deriv_coeff_nat_deg_le_lem_6 := ((hD L E p).2.1 τ hτ).2 m
    choose f hf using fun i => deriv_coeff_nat_deg_le_lem_6 (ω i)
    have h_eq_hyp_8916 : (fun i => power_2 L m τ (f i)) = ω := funext fun i => (hf i).symm
    refine ⟨m, τ, f, h_deriv_ne_zero_hyp_8, (h_step_hyp_56674 L K E p m τ f hτ.1).1 (h_eq_hyp_8916 ▸ hω), fun i b q hq => ?_⟩
    obtain ⟨z, ι, hz⟩ := hΔ.2.2.2 b q hq
    have hi : IsArtinGaloisExistsPred28 Y (artinGaloisDef_496 X (IsValExistsPred4 Δ) E) (power_2 L m τ (f i)) := by
      rw [← hf i]; exact matrix_linear_eq_lem_8968 i
    exact ⟨z, ι, hz, h_step_hyp_44922 L K X Δ n p m E Y τ (f i) b q z ι hΔ h_step_hyp_31208 hτ hi hq hz⟩
  · rintro ⟨m, τ, f, hf⟩
    have h_step_hyp_26934 := (h_step_hyp_51326 L K X Δ n p m _ _ hΔ).1 hf
    have hind : AlgebraicIndependent L τ :=
      artin_galois_prop_lem_3016 (h_le_hyp_8554 L K X Δ p m _ _ h_step_hyp_26934).1
    exact ⟨hE, p, hf.1, hp, fun Y _ => ⟨m, fun i => power_2 L m τ (f i),
      (h_step_hyp_56674 L K E p m τ f hind).2 hf.2.1, core_arithmetic_eq_lem_21894 L K X Δ p m E Y τ f hp h_step_hyp_26934⟩⟩

theorem artin_galois_eq_lem_5914 : IsArtinGaloisEqPred1324 := by
  intro hD h_le_hyp_8554 h_step_hyp_30136 h_step_hyp_56674 h_step_hyp_44922 core_arithmetic_eq_lem_21894 h_step_hyp_62660 h_step_hyp_51326 L K _ _ _ _ X Δ n hΔ
  have two := artin_galois_iff_lem_60 hD h_le_hyp_8554 h_step_hyp_30136 h_step_hyp_56674 h_step_hyp_44922 core_arithmetic_eq_lem_21894 h_step_hyp_51326 X Δ n hΔ
  refine ⟨⟨fun hs => ?_, fun hno => ?_⟩, two⟩
  · rintro ⟨p, m, τ, f, hf⟩
    have h_step_hyp_26934 := (h_step_hyp_51326 L K X Δ n p m τ f hΔ).1 hf
    obtain ⟨E, τ₀, f₀, hE, hc, h_step_hyp_15398, hτ, hf₀⟩ := h_step_hyp_62660 L K X Δ p m τ f h_step_hyp_26934
    have e1 : (fun i => (τ₀ i : K)) = τ := funext hτ
    have e2 : (fun i => (f₀ i : K)) = f := funext hf₀
    refine hs E hc ((two E p hE ⟨τ₀, h_step_hyp_15398⟩).2 ⟨m, τ₀, f₀, ?_⟩)
    rw [e1, e2]
    exact hf
  · intro E _ hE
    obtain ⟨h_exp_le_hyp_114, p, -, hp, -⟩ := id hE
    obtain ⟨m, τ, f, h⟩ := (two E p h_exp_le_hyp_114 hp).1 hE
    exact hno ⟨p, m, _, _, h⟩

end Arithmetic2.ArtinGaloisNs2112
