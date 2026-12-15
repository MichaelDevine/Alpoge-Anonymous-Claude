import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionIdealEqGaloisPart2
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart5
import Proofs.ArtinGalois.DeductionIdealCoprimeExists

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

noncomputable section

theorem ideal_prop_of_galois_lem (hH : DiffNormStruct) (h₁ : GaloisIdealFinrankStruct6)
    (h₂ : GaloisIdealFinrankStruct8) {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra E L] [IsGalois E L] (ψ : Gal(L/E) →* ℂˣ) (hψ : Function.Injective ψ) {Q : ℕ}
    (hQ : Q.Prime) (h_le_hyp_5894 : 2 < Q) {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ Q)
    (h_step_hyp_23158 : ∀ g : Gal(L/E), g • ζ = ζ → g = 1) :
    ∃ m₀ : Ideal (𝓞 E), m₀ ≠ ⊥ ∧ (∀ p : Ideal (𝓞 E), p.IsMaximal → (m₀ ≤ p ↔ IsInfPlaceIdealIdealExistsPred E L p)) ∧
      ∀ m : Ideal (𝓞 E), m ≠ ⊥ → m ≤ m₀ → m ≤ Ideal.span {(Q : 𝓞 E)} →
        ∀ I : Ideal (𝓞 E), I ≠ ⊥ → IsCoprime I m →
          (idealIdealDef_26 E L ψ I = 1 ↔ IsIdealCoprimeIdealExistsPred E L m I ⊤) := by
  have hab : ∀ a b : Gal(L/E), a * b = b * a := fun a b =>
    hψ (by rw [map_mul, map_mul, mul_comm])
  have hc : IsCyclic Gal(L/E) := witt_subspace_prop_of_inj_lem_2 ψ hψ
  obtain ⟨m₀, hm₀, hsupp, h_step_hyp_52208⟩ := h₁ E L hc
  refine ⟨m₀, hm₀, hsupp, ?_⟩
  intro m hm h_le_hyp_2606 h_le_hyp_11174
  have hidx : cardIdealDef_2 E L m = Module.finrank E L :=
    le_antisymm (h₂ E L m hm) (h_step_hyp_52208 m hm h_le_hyp_2606)
  have h_step_hyp_58514 : ∀ p : Ideal (𝓞 E), p.IsMaximal → IsInfPlaceIdealIdealExistsPred E L p → m ≤ p :=
    fun p hp hr => h_le_hyp_2606.trans ((hsupp p hp).2 hr)
  have hsurj := ideal_coprime_exists_of_galois_lem h₁ hc m hm
  have core_arithmetic_eq_lem_7230 : ∀ v : {v : InfinitePlace E // v.IsReal}, v ∈ IsInfPlaceIdealExistsPred E L := by
    intro v
    obtain ⟨w, hw⟩ := InfinitePlace.comap_surjective (K := L) (k := E) v.1
    simp only [IsInfPlaceIdealExistsPred, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w, hw, artin_galois_prop_of_inf_place_lem_6 h_le_hyp_5894 hζ w⟩
  have h_eq_hyp_2918 : ∀ c : 𝓞 E, ArtinGaloisNs2962 E L m c → idealIdealDef_26 E L ψ (Ideal.span {c}) = 1 := by
    rintro c ⟨hc0, hc1, hcpos⟩
    have h_eq_hyp_6320 : c - 1 ∈ Ideal.span {(Q : 𝓞 E)} := h_le_hyp_11174 hc1
    have hpos : ∀ w : InfinitePlace E, ∀ hw : w.IsReal, 0 < embedding_of_isReal hw (c : E) :=
      fun w hw => hcpos ⟨w, hw⟩ (core_arithmetic_eq_lem_7230 ⟨w, hw⟩)
    have absDef_164 := ideal_norm_ideal_eq_of_inf_place_lem_2 hc0 h_eq_hyp_6320 hpos
    have hcop : IsCoprime (Ideal.span {c}) (Ideal.span {(Q : 𝓞 E)}) := by
      rw [Ideal.isCoprime_iff_add, Ideal.one_eq_top, Ideal.eq_top_iff_one]
      have h1 : (1 : 𝓞 E) = c + -(c - 1) := by ring
      rw [h1]
      exact Submodule.add_mem_sup (Ideal.subset_span rfl) (neg_mem h_eq_hyp_6320)
    have h_mem_hyp_2074 : Ideal.span {c} ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    obtain ⟨g, hg1, hg2⟩ := ideal_norm_ideal_eq_of_galois_lem_4 ψ hQ hζ.pow_eq_one h_mem_hyp_2074 hcop
    have hN : Ideal.absNorm (Ideal.span {c}) % Q = 1 := by
      have h := (ZMod.natCast_eq_natCast_iff (Ideal.absNorm (Ideal.span {c})) 1 Q).1
        (by simpa using absDef_164)
      unfold Nat.ModEq at h
      rw [h]
      exact Nat.mod_eq_of_lt (by omega)
    have deriv_coeff_nat_deg_le_lem_6 : ζ ^ Ideal.absNorm (Ideal.span {c}) = ζ := by
      calc ζ ^ Ideal.absNorm (Ideal.span {c})
          = ζ ^ (Q * (Ideal.absNorm (Ideal.span {c}) / Q) +
              Ideal.absNorm (Ideal.span {c}) % Q) := by rw [Nat.div_add_mod]
        _ = ζ := by rw [hN, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul, pow_one]
    have hg : g = 1 := h_step_hyp_23158 g (hg2.trans deriv_coeff_nat_deg_le_lem_6)
    rw [hg1, hg, map_one, Units.val_one]
  refine ideal_prop_of_finrank_lem_2 ψ hψ hm h_step_hyp_58514 hidx hsurj ?_
  intro I hI hIm hrel
  obtain ⟨a, b, A, B, ha, hb, hA, hB, h_measurable_hyp_14, val_fld_3706, heq⟩ := hrel
  rw [Ideal.mul_top] at heq
  have hsa : Ideal.span {a} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact ha.1
  have finrank_le_lem_260 : Ideal.span {b} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hb.1
  have hnA : Ideal.relNorm (𝓞 E) A ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
  have hnB : Ideal.relNorm (𝓞 E) B ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
  have key := congrArg (idealIdealDef_26 E L ψ) heq
  rw [artin_galois_eq_of_ideal_lem_72 ψ (mul_ne_zero hsa hnA) hI, artin_galois_eq_of_ideal_lem_72 ψ hsa hnA,
    artin_galois_eq_of_ideal_lem_72 ψ finrank_le_lem_260 hnB, h_eq_hyp_2918 a ha, h_eq_hyp_2918 b hb, ideal_eq_of_galois_lem_12 hab ψ h_step_hyp_58514 hA h_measurable_hyp_14,
    ideal_eq_of_galois_lem_12 hab ψ h_step_hyp_58514 hB val_fld_3706] at key
  simpa using key

end

end ArtinGaloisNs1706

end Deduction
