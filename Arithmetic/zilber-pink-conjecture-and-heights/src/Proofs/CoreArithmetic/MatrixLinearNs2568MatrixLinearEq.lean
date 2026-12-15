import Proofs.ArtinGalois.RPolynomialRingsEq
import Proofs.ArtinGalois.E7PrimeCoprimeLe

set_option autoImplicit false
namespace PureShimura.E7.MatrixLinearNs2568
open PureShimura.MatrixLinearNs806 PureShimura.PolynomialRingsNs606

theorem matrix_linear_eq_lem_6310 (lv : F.CanonicalHeights) (c2 : F.ArtinGaloisNs674) (m0 : MatrixLinearNs14) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) : IsArtinGaloisExistsPred306 := by
  intro D C k y M h p
  obtain ⟨k₂, f, e⟩ := R.val_lt_lem_294 lv c2 m0 matrix_linear_lt_lem_352 h (M := 3 * M) (by omega) ⟨M, rfl⟩
  haveI := h.2.1
  have a : k ≤ k ⊔ k₂ := le_sup_left
  have b : k₂ ≤ k ⊔ k₂ := le_sup_right
  refine ⟨k ⊔ k₂, a, ⟨h.1, inferInstance, a h.2.2.1, fun i j => a (h.2.2.2 i j)⟩, ?_⟩
  rintro u ⟨σ, s, m⟩
  exact core_arithmetic_dvd_lem_168 ((C.wf _ _ _ _ m).2.2.2.1 M (3 * M) (by omega) ⟨3, mul_comm _ _⟩)
    (core_arithmetic_eq_lem_21510 ⟨3, mul_comm _ _⟩ (e σ (R.linear_recurrence_iff_lem_16.2 fun x hx => s x (b hx)) u m))

end PureShimura.E7.MatrixLinearNs2568
