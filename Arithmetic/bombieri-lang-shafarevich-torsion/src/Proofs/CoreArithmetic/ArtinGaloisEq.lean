import Proofs.ArtinGalois.SmoothHypersurfacesDefsPolynomialRingsNs10
import Proofs.AbelianHeights.PolynomialRingsNs2102Fin

theorem SmoothHypersurfaces.artin_galois_eq_lem_1786 : SmoothHypersurfaces.Szpiro → SmoothHypersurfaces.ArtinGaloisNs1736 := by
  intro h n d d3 K _ _ S
  obtain ⟨c, h⟩ := h n d (Module.finrank ℚ K) d3
  exact ⟨(SmoothHypersurfaces.PolynomialRingsNs2102.fin (SmoothHypersurfaces.PolynomialRingsNs2102.matrix_linear_prop_lem_2132 _)).toFinset, fun F f r => (h K rfl S F f r).imp fun a => .imp fun g u => (Set.Finite.mem_toFinset _).2 ⟨SmoothHypersurfaces.PolynomialRingsNs2102.hom f a g.val, u⟩⟩
