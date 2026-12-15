import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

namespace PolynomialRingsNs1422

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem val_iff_lem_166 {E : Type} [Field E] (φ : E →+* K) (O : ValuationSubring K) (a : E) :
    (O.comap φ).valuation a = 1 ↔ O.valuation (φ a) = 1 := by
  have h1 := val_iff_lem_336 φ O a 1
  have h2 := val_iff_lem_336 φ O 1 a
  simp only [map_one] at h1 h2
  constructor
  · intro h
    exact le_antisymm (h1.1 h.le) (h2.1 h.ge)
  · intro h
    exact le_antisymm (h1.2 h.le) (h2.2 h.ge)

end PolynomialRingsNs1422

theorem PolynomialRingsNs1422 : IsArtinGaloisEqPred682 := by
  intro val_fld_1132 trdeg centre core_arithmetic_eq_lem_3246 finiteSupport restriction refine val_fld_2896 val_fld_3502
  rintro L K _ _ _ _ X E hX ⟨Y₀⟩
  classical
  obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
  obtain ⟨p, hp⟩ := trdeg L E ⟨Y₀⟩
  obtain ⟨T, h_mem_hyp_3102, hT⟩ := val_fld_3502 L K X E Y₀ n p hn hp hX
  have hS : {O : ValuationSubring K | PolynomialRingsTransportNs2 X O ∧ ∃ a ∈ T, O.valuation a ≠ 1}.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion T.finite_toSet fun a ha =>
      finiteSupport L K X a fun h0 => h_mem_hyp_3102 (h0 ▸ ha)) ?_
    rintro O ⟨hO, a, ha, core_arithmetic_eq_lem_15176⟩
    exact Set.mem_biUnion (x := a) ha ⟨hO, core_arithmetic_eq_lem_15176⟩
  let schemesCurvesDef_654 : ValuationSubring K → Fin (p - 1) → E := fun O =>
    if h : IsDivisorial L p (O.comap (algebraMap E K)) then Classical.choose h.2.2 else 0
  have hzf : ∀ O, IsDivisorial L p (O.comap (algebraMap E K)) →
      MatrixLinearNs220 L (O.comap (algebraMap E K)) (schemesCurvesDef_654 O) := by
    intro O h
    have hs := (Classical.choose_spec h.2.2).2
    have he : schemesCurvesDef_654 O = Classical.choose h.2.2 := by simp only [schemesCurvesDef_654, h, dite_true]
    rw [he]
    exact hs
  let MatrixLinearSizeNs2 : Finset E := hS.toFinset.biUnion fun O => Finset.univ.image (schemesCurvesDef_654 O)
  obtain ⟨Y₁, h_step_hyp_38702, h_eq_hyp_166⟩ := refine L E Y₀ MatrixLinearSizeNs2
  obtain ⟨Y, hY, h_step_hyp_56504⟩ := val_fld_1132 L E Y₁
  refine ⟨Y, hY, fun O hO => ?_⟩
  by_cases htop : O.comap (algebraMap E K) = ⊤
  · exact Or.inl htop
  right
  have log_height_le_lem_26 := core_arithmetic_eq_lem_3246 L K X n O hn hX hO
  have hL : ∀ a : L, algebraMap L E a ∈ O.comap (algebraMap E K) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact log_height_le_lem_26.1 a
  obtain ⟨b, q, -, hq⟩ := centre L E Y (O.comap (algebraMap E K)) hL
  have h_step_hyp_260 : ∀ a ∈ Y.artin_galois_eq_lem_7100 b, a ∈ O.comap (algebraMap E K) := fun a ha =>
    hq (ideal_prime_mem_lem_18 q ha)
  obtain ⟨b₁, hb₁⟩ := h_step_hyp_56504 b
  by_cases hgen : ∀ a ∈ T, O.valuation a = 1
  ·
    obtain ⟨hx, σ, h_supp_mem_hyp_54⟩ := hT O hO hgen
    obtain ⟨b₀, hb₀⟩ := h_step_hyp_38702 b₁
    have hunit : ∀ i, (O.comap (algebraMap E K)).valuation (Y₀.x i) = 1 := fun i =>
      (PolynomialRingsNs1422.val_iff_lem_166 (algebraMap E K) O (Y₀.x i)).2 (hx i)
    refine val_fld_2896 L E Y p b _ (fun i => Y₀.x (σ i)) hp hY htop h_step_hyp_260 ?_ ?_
    · intro P hP
      rw [PolynomialRingsNs1422.val_iff_lem_166, ← MvPolynomial.aeval_algebraMap_apply]
      exact h_supp_mem_hyp_54 P hP
    · intro i
      refine ⟨Y₀.x (σ i) / Y₀.x b₀, hb₁ (hb₀ (polynomial_rings_mem_lem_478 Y₀ b₀ _)), Y₀.x 0 / Y₀.x b₀,
        hb₁ (hb₀ (polynomial_rings_mem_lem_478 Y₀ b₀ _)), ?_, ?_⟩
      · rw [map_div₀, hunit 0, hunit b₀, div_one]
      · have := Y₀.x_ne b₀
        rw [Y₀.x_zero]
        field_simp
  ·
    simp only [not_forall] at hgen
    obtain ⟨a, ha, hva⟩ := hgen
    have h_step_hyp_34482 : O ∈ {O : ValuationSubring K | PolynomialRingsTransportNs2 X O ∧ ∃ a ∈ T, O.valuation a ≠ 1} :=
      ⟨hO, a, ha, hva⟩
    have h_supp_mem_hyp_54 := hzf O (restriction L K E n p O hn hp log_height_le_lem_26 htop)
    refine val_fld_2896 L E Y p b _ (schemesCurvesDef_654 O) hp hY htop h_step_hyp_260 h_supp_mem_hyp_54 fun i => ?_
    have hmem : schemesCurvesDef_654 O i ∈ MatrixLinearSizeNs2 := Finset.mem_biUnion.2
      ⟨O, hS.mem_toFinset.2 h_step_hyp_34482, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hunit : (O.comap (algebraMap E K)).valuation (schemesCurvesDef_654 O i) = 1 := by
      have := h_supp_mem_hyp_54 (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
      rwa [MvPolynomial.aeval_X] at this
    rcases h_eq_hyp_166 b₁ _ hmem with h | h
    · exact ⟨schemesCurvesDef_654 O i, hb₁ h, 1, one_mem _, map_one _, (div_one _).symm⟩
    · refine ⟨1, one_mem _, (schemesCurvesDef_654 O i)⁻¹, hb₁ h, ?_, ?_⟩
      · rw [map_inv₀, hunit, inv_one]
      · rw [one_div, inv_inv]

end Arithmetic2.ArtinGaloisNs2112
