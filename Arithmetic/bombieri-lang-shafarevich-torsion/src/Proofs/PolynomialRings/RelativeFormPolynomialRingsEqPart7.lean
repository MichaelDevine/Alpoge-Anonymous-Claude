module
public import Proofs.ArtinGalois.RelativeFormArtinGaloisExists

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm

public theorem polynomial_rings_eq_lem_3796 : CoreArithmeticStruct526 → IsArtinGaloisExistsPred558 → IsArtinGaloisExistsPred270 → IsArtinGaloisExistsPred414 → IsArtinGaloisExistsPred452 := by
  intro k matrix_linear_dvd_of_ideal_prime_lem basis sep
  unfold IsArtinGaloisExistsPred452 IsArtinGaloisPropPred50 IsArtinGaloisPropPred14
  intro _ K _ J _ s w T E M hT hE h_step_hyp_51080 hM F _ _ g x ζ hx hζ h_step_hyp_55724
  obtain ⟨w₀, hw₀⟩ := (k.core_arithmetic_eq_lem_21558 K (algebraMap K _)).2.1 s
  have hvc : ∀ c : K, w.comap ζ (algebraMap K F c) = s.v (algebraMap K _ c) := by
    intro c
    rw [Valuation.comap_apply, ← RingHom.comp_apply, hζ]
    exact ((matrix_linear_dvd_of_ideal_prime_lem s J).2 w T hT).2.1 _
  obtain ⟨T', h_step_hyp_6700, h_step_hyp_14372, h_step_hyp_19394⟩ := sep K J s w T E M hT hE h_step_hyp_51080 hM F g x ζ hx hζ h_step_hyp_55724
  obtain ⟨zmodDef_48, -⟩ := basis K J s w T E M hT hE h_step_hyp_51080 hM F g x ζ hx hζ h_step_hyp_55724
  have heq := (w.comap ζ).isEquiv_valuation_valuationSubring
  have h_step_hyp_43754 : IsPrimeSpectrumPropPred20 w₀ T' (w.comap ζ).valuationSubring := by
    intro P
    rw [Valuation.mem_valuationSubring_iff, h_step_hyp_14372 P, Finset.sup_le_iff]
    constructor
    · intro h d
      by_cases hd : d ∈ P.support
      · have hd' := h d hd
        rw [Valuation.comap_apply, hvc] at hd'
        exact (hw₀ _).1 hd'
      · rw [MvPolynomial.notMem_support_iff.1 hd]
        simp
    · intro h d _
      rw [Valuation.comap_apply, hvc]
      exact (hw₀ _).2 (h d)
  obtain ⟨O', h_eq_hyp_4800, h_step_hyp_260⟩ := k.core_arithmetic_eq_lem_972 K F g w₀ (w.comap ζ).valuationSubring T' h_step_hyp_6700.1
    h_step_hyp_6700.2 h_step_hyp_43754 (fun y => (zmodDef_48 y).imp fun _ hc => heq.eq_iff.1 hc) fun y hy => by
      obtain ⟨q, hq, hlt, matrix_linear_le_lem_796⟩ := (h_step_hyp_19394 y).2 hy
      exact ⟨q, fun i => ⟨(hq i).2, (hq i).1⟩, heq.lt_one_iff_lt_one.1 hlt, heq.eq_one_iff_eq_one.1 matrix_linear_le_lem_796⟩
  refine ⟨O', h_step_hyp_260.smooth, fun y hy => ?_⟩
  have hy' : y ∈ ((w.comap ζ).valuationSubring : Set F) := h_eq_hyp_4800 ▸ hy
  exact hy'

end Arithmetic2.AbelianHeights.RelativeForm
