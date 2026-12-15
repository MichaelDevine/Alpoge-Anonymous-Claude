import Proofs.PolynomialRings.ProjectiveVarietiesExpLePred14
import Proofs.ArtinGalois.ArtinGaloisNs2706MvpolyPolyExists
set_option autoImplicit false

open MvPolynomial

namespace ProjectiveVarieties

theorem polynomial_rings_eq_lem_866 : IsAbelianHeightsExistsPred226 → IsPolynomialRingsExistsPred216 := by
  intro z N r E L _ _ _ _ x fg hx
  obtain ⟨M, w, polynomial_rings_lt_lem_158, wn, matrixDef_798, h⟩ := ArtinGaloisNs2706.artin_galois_exists_lem_240 x fg hx
  obtain ⟨n, τ, tb⟩ := ArtinGaloisNs2706.MatrixLinearStruct10 fg
  obtain ⟨Y, H⟩ := z.val_fld_3556 E L ⟨M, w, polynomial_rings_lt_lem_158, wn, matrixDef_798⟩ n 1 1 (fun _ => X 0) ⟨τ, tb⟩ (fun _ => isHomogeneous_X _ _) ⟨0, (aeval_X w 0).trans_ne (wn 0)⟩
  refine ⟨Y.M, Y.x, fun b => ⟨Y.x_ne b, ArtinGaloisNs2706.artin_galois_eq_lem_7100 Y.adjoin_x Y.x_zero (Y.x_ne b), (H b).1, fun i => ?_⟩⟩
  obtain ⟨b₀, le, -⟩ := (H b).2
  obtain ⟨l, n, m⟩ := h b₀ i
  exact ⟨l, n, fun j => le (m j)⟩

end ProjectiveVarieties
