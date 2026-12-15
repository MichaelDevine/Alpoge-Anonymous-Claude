module
public import Proofs.ArtinGalois.ArtinGaloisNs2296MvpolyPolyAbs

@[expose] public section

namespace Corollaries.ArtinGaloisNs2296

private lemma mvpoly_poly_dvd_lem_30 (F : MvPolynomial (Fin 0) ℤ) (hF : F ≠ 0) (H : ℕ)
    (hH : ∀ s, |F.coeff s| ≤ (H : ℤ)) (x : Fin 0 → ℤ) (p : ℕ) (hp : p.Prime) (h_le_hyp_7664 : H < p) :
    ¬ (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F := by
  intro hdvd
  have h_step_hyp_51402 : F = MvPolynomial.C (F.coeff 0) := MvPolynomial.eq_C_of_isEmpty F
  have hc : F.coeff 0 ≠ 0 := by
    intro h0
    exact hF (by rw [h_step_hyp_51402, h0, map_zero])
  rw [h_step_hyp_51402, MvPolynomial.eval_C] at hdvd
  have hle : ((p : ℤ) ^ 2).natAbs ≤ (F.coeff 0).natAbs := Int.natAbs_le_of_dvd_ne_zero hdvd hc
  have h_le_hyp_11060 : (F.coeff 0).natAbs ≤ H := by
    have := hH 0
    rw [Int.abs_eq_natAbs] at this
    omega
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpp : p ≤ p ^ 2 := by nlinarith
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hle
  omega

theorem polynomial_rings_ne_zero_lem_128 : IsArtinGaloisEqPred520 := by
  classical
  intro C F hF e H hsize a b X _ lo hi _
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have h_card_hyp_132 : cardDef_46 F (polynomialRingsDef_120 0 e H a b) lo hi = 0 := by
    unfold cardDef_46
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x - ⟨p, hp, hpz, hdvd⟩
    exact mvpoly_poly_dvd_lem_30 F hF0 H hsize.2 x p hp (by simpa [polynomialRingsDef_120] using hpz) hdvd
  rw [h_card_hyp_132, Nat.cast_zero]
  positivity

end Corollaries.ArtinGaloisNs2296

end
