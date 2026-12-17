module
public import Proofs.NumberField.NumberFieldKaehlerMvpoly

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField Polynomial

variable {g M : ℕ}

private lemma aux_mem_lem_663 {R K : Type} [CommRing R] [Field K] (f : R →+* K)
    (O : ValuationSubring K) (hO : ∀ a, f a ∈ O) {x : K} (hx : f.IsIntegralElem x) : x ∈ O := by
  obtain ⟨p, hp, hpx⟩ := hx
  let φ : R →+* O := f.codRestrict O.toSubring hO
  have hφ : (algebraMap O K).comp φ = f := by ext; rfl
  have hint : IsIntegral O x := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [eval₂_map, hφ, hpx]
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact y.2

private lemma le_of_number_field_mvpoly_lem_8 {L F : Type} [Field L] [NumberField L] [Field F] [Algebra L F]
    (hM : 0 < M) (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (b : aux_sym_10374 g M)
    (O : ValuationSubring (intermediateFieldMvpolyAlgHomDef_5 hM ρ))
    (hO : ∀ a : 𝓞 L, algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) a ∈ O)
    (hb : ∀ c, auxDef_13540 hM ρ c / auxDef_13540 hM ρ b ∈ O) :
    numberFieldMvpolyAlgHomDef_5 hM ρ b ≤ O.toSubring := by
  rw [numberFieldMvpolyAlgHomDef_5, Subring.closure_le]
  rintro x (hx | ⟨c, rfl⟩)
  · exact aux_mem_lem_663 _ O hO hx
  · exact hb c

theorem aux_lem_4713 : auxDef_12708 := by
  intro hcover h_step_26873 g
  obtain ⟨M₀, h_step_7816, h⟩ := h_step_26873 g
  refine ⟨M₀, h_step_7816, fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨c, hc, hcs⟩ := h M hM hdvd τ hτ L i y hy F ρ hρ m hm
  let e := Fintype.equivFin (aux_sym_10374 g M)
  refine ⟨c, Fintype.card (aux_sym_10374 g M), fun k => numberFieldMvpolyAlgHomDef_5 hM ρ (e.symm k), hc,
    fun O hO => ?_, fun k => hcs _⟩
  obtain ⟨b, hb⟩ := hcover g M hM τ hτ L i F ρ hρ O
  refine ⟨e b, ?_⟩
  simpa only [Equiv.symm_apply_apply] using le_of_number_field_mvpoly_lem_8 hM ρ b O hO hb

end aux_sym_5167.aux_sym_6953
