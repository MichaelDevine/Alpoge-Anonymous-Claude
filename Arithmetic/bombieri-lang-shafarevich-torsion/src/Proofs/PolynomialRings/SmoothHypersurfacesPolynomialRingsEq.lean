import Proofs.ArtinGalois.SmoothHypersurfacesMvpolyPolyExists
import Proofs.ArtinGalois.ArtinGaloisNs2512IdealPrimeExists
import Proofs.ArtinGalois.ArtinGaloisNs2546Field

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces

theorem polynomial_rings_eq_lem_7072 : IsMvpolyPolyEqPred100 → IsMvpolyPolyExistsPred208 → IsMvpolyPolyExistsPred140 := fun artin_galois_le_lem_2234 st n d d3 Ω _ _ _ T => by
  classical
  obtain ⟨F, _, _, _, T', j, fg, coreArithmeticDef_1900, hj⟩ := ArtinGaloisNs2546.field T
  obtain ⟨S, s1, s2, witt_subspace_eq_lem_2272⟩ := ArtinGaloisNs2512.SchemesCurvesNs32 (Φ := fun P u => ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ y : mvpolyPolyMatrixDef_40 n d → F,
    (∀ O : ValuationSubring F, (∀ c ∈ T', c ∈ O) → ArtinGaloisNs3078 O (mvpolyPolySumDef_66 y)) → (∀ Q ∈ P, aeval y Q = 0) → aeval y u ≠ 0 →
      ∃ h : GL (Fin n) Ω, subst h.val (map (algebraMap F Ω) (mvpolyPolySumDef_66 y)) ∈ s) fun K _ _ x t => (st n d K x d3 t).imp fun u h => ⟨h.1, h.2 F Ω T' fg⟩
  choose! s hs using s2
  refine ⟨s1.toFinset.biUnion s, fun G hG matrix_linear_le_lem_2338 => ?_⟩
  obtain ⟨y, e⟩ : ∃ y : mvpolyPolyMatrixDef_40 n d → F, mvpolyPolySumDef_66 y = map j G := ⟨_, ArtinGaloisNs2512.sum_eq_lem_32 (hG.map j)⟩
  obtain ⟨q, mvpolyPolyMvpolyDef_106, a, a'⟩ := witt_subspace_eq_lem_2272 F y
  obtain ⟨γ, h⟩ := hs q mvpolyPolyMvpolyDef_106 y (fun O hO => (hj O hO).elim fun i matrixLinearDef_166 =>
    ⟨map i G, by rw [map_map, matrixLinearDef_166, e], ((artin_galois_le_lem_2234 n _ G).2.2.2.2.2.1 _ i).2.2.2.2 matrix_linear_le_lem_2338⟩) a a'
  rw [e, map_map, coreArithmeticDef_1900] at h
  exact ⟨γ, Finset.mem_biUnion.2 ⟨q, s1.mem_toFinset.2 mvpolyPolyMvpolyDef_106, h⟩⟩

end SmoothHypersurfaces
