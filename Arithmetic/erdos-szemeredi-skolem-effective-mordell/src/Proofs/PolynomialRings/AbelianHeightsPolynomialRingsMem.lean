module
public import Proofs.AbelianHeights.MvpolyPoly1234

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField Polynomial

variable {g M : ℕ}

private lemma polynomial_rings_mem_lem_164 {R K : Type} [CommRing R] [Field K] (f : R →+* K)
    (O : ValuationSubring K) (hO : ∀ a, f a ∈ O) {x : K} (hx : f.IsIntegralElem x) : x ∈ O := by
  obtain ⟨p, hp, hpx⟩ := hx
  let φ : R →+* O := f.codRestrict O.toSubring hO
  have hφ : (algebraMap O K).comp φ = f := by ext; rfl
  have hint : IsIntegral O x := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [eval₂_map, hφ, hpx]
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact y.2

private lemma polynomial_rings_le_of_mvpoly_poly_lem_136 {L F : Type} [Field L] [NumberField L] [Field F] [Algebra L F]
    (hM : 0 < M) (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (b : CoreArithmeticNs3768 g M)
    (O : ValuationSubring (mvpolyPolyDef_804 hM ρ))
    (hO : ∀ a : 𝓞 L, algebraMap L (mvpolyPolyDef_804 hM ρ) a ∈ O)
    (hb : ∀ c, IsDiffMatrixMatrixEventuallyPred hM ρ c / IsDiffMatrixMatrixEventuallyPred hM ρ b ∈ O) :
    mvpolyPolyDef_552 hM ρ b ≤ O.toSubring := by
  rw [mvpolyPolyDef_552, Subring.closure_le]
  rintro x (hx | ⟨c, rfl⟩)
  · exact polynomial_rings_mem_lem_164 _ O hO hx
  · exact hb c

theorem polynomial_rings_eq_lem_982 : IsAbelianHeightsEqPred1046 := by
  intro hcover h_mem_hyp_2074 g
  obtain ⟨M₀, h_step_hyp_8892, h⟩ := h_mem_hyp_2074 g
  refine ⟨M₀, h_step_hyp_8892, fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨c, hc, hcs⟩ := h M hM hdvd τ hτ L i y hy F ρ hρ m hm
  let e := Fintype.equivFin (CoreArithmeticNs3768 g M)
  refine ⟨c, Fintype.card (CoreArithmeticNs3768 g M), fun k => mvpolyPolyDef_552 hM ρ (e.symm k), hc,
    fun O hO => ?_, fun k => hcs _⟩
  obtain ⟨b, hb⟩ := hcover g M hM τ hτ L i F ρ hρ O
  refine ⟨e b, ?_⟩
  simpa only [Equiv.symm_apply_apply] using polynomial_rings_le_of_mvpoly_poly_lem_136 hM ρ b O hO hb

end Arithmetic2.AbelianHeights
