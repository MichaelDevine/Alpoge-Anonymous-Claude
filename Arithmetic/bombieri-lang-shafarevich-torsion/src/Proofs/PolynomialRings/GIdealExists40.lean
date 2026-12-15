import Proofs.PolynomialRings.GCoreArithmeticNs2390
import Proofs.ArtinGalois.MatrixLinearNs1292MatrixLinearEq
import Proofs.ArtinGalois.GMatrixLinearEq

noncomputable section

open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.BirationalCase ProjectiveVarieties.FieldCase ProjectiveVarieties.GeneralTypeCase MatrixLinearNs2160.MatrixLinearNs718.J

namespace ProjectiveVarieties.G

theorem ideal_exists_lem_40 : PolynomialRingsStruct178 → WittSubspaceNs224 := by
  intro _ N K _ 𝓘 T h
  classical
  have ex : ∀ J : Ideal (CombinatoricsGraphNs8 N K), ∃ J', (∃ I ∈ 𝓘, Birational K I J) → J' ∈ 𝓘 ∧ Birational K J' J := fun J => by
    by_cases q : ∃ I ∈ 𝓘, Birational K I J
    · exact q.imp fun _ k _ => k
    · exact ⟨J, fun k => (q k).elim⟩
  choose c hc using ex
  refine ⟨T.image c, Finset.card_image_le, fun I m => ?_⟩
  obtain ⟨J, t, b⟩ := h I m
  obtain ⟨k, R₂, _, _, y, y', g, g'⟩ := hc J ⟨I, m, b⟩
  obtain ⟨R, _, _, x, x', f, f'⟩ := b
  obtain ⟨φ⟩ := B.MatrixLinearNs1292.prime_spectrum_ideal_norm_ideal_le_lem_2 f' g'
  rw [ArtinGaloisNs2602.ideal_mem_of_mvpoly_poly_lem_26] at f g
  exact ⟨c J, Finset.mem_image_of_mem c t, k, R₂, _, _, _, y, ArtinGaloisNs2602.matrix_linear_eq_lem_120 φ f, g⟩

end ProjectiveVarieties.G
