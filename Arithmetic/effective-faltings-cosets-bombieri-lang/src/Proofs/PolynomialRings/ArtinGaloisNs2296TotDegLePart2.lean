module
public import Proofs.ArtinGalois.ArtinGaloisNs2296MvpolyPolyAbs
public import Proofs.PolynomialRings.ArtinGaloisNs2296MvpolyPolyInj

@[expose] public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open MvPolynomial

private theorem tot_deg_le_of_mvpoly_poly_lem_6 {σ τ : Type*} {f : σ → τ}
    (hf : Function.Injective f) (p : MvPolynomial σ ℤ) :
    p.totalDegree ≤ (rename f p).totalDegree := by
  classical
  refine Finset.sup_le fun s hs => ?_
  have hmem : s.mapDomain f ∈ (rename f p).support := by
    rw [mem_support_iff, coeff_rename_mapDomain f hf]
    exact mem_support_iff.mp hs
  have hsum : (s.mapDomain f).sum (fun _ e => e) = s.sum (fun _ e => e) :=
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
  rw [← hsum]
  exact le_totalDegree hmem

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_256 {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f)
    {p : MvPolynomial σ ℤ} {e H : ℕ} (h : CoreArithmeticNs3446 e H (rename f p)) : CoreArithmeticNs3446 e H p := by
  refine ⟨(tot_deg_le_of_mvpoly_poly_lem_6 hf p).trans h.1, fun s => ?_⟩
  rw [← coeff_rename_mapDomain f hf p s]
  exact h.2 _

theorem polynomial_rings_eq_lem_6040 : IsArtinGaloisEqPred1864 := by
  intro hG n F e H hF hsize
  obtain ⟨c, F₁, h_exists_hyp_268, hc, hF₁, hcop, hprim⟩ := mvpoly_poly_eq_lem_1316 n F hF
  have hF0 : F ≠ 0 := by
    rintro rfl
    rw [map_zero] at hF
    exact not_squarefree_zero hF
  refine ⟨c, F₁, h_exists_hyp_268, hc, hF₁, hcop, hprim, ?_, ?_⟩
  · exact polynomial_rings_prop_of_mvpoly_poly_lem_256 (Fin.succ_injective n)
      (hG (n + 1) F (rename Fin.succ c) F₁ e H h_exists_hyp_268 hF0 hsize)
  · exact hG (n + 1) F F₁ (rename Fin.succ c) e H (h_exists_hyp_268.trans (mul_comm _ _)) hF0 hsize

end Corollaries.ArtinGaloisNs2296
