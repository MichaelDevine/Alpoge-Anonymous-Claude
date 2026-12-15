module
public import Proofs.ArtinGalois.GeneratedCotangentPolynomialRingsNs116
public import Proofs.MatrixLinear.GeneratedCotangentMatrixLinearExists
import Proofs.PolynomialRings.IsHomogeneousArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs62PolynomialRingsEq

@[expose] public section

namespace Corollaries.GeneratedCotangent
open MvPolynomial

namespace PolynomialRingsNs116
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : PolynomialRingsNs116 k r)

theorem polynomial_rings_ne_zero_lem_480 : Z.ξ ≠ 0 := fun h => one_ne_zero (Z.one.symm.trans (congrFun h Z.o))

theorem ArtinGaloisNs2558.mono {G G' : Finset Z.K} (hG : G ⊆ G') {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} {φ : Arithmetic2.V.CoreArithmeticNs62 Z.K F} (hz : Z.ArtinGaloisNs2558 G' z φ) : Z.ArtinGaloisNs2558 G z φ :=
  ⟨hz.1, fun g hg => hz.2.1 g (hG hg), hz.2.2.1, hz.2.2.2⟩

theorem ArtinGaloisNs2558.abs_ne_zero_lem {G : Finset Z.K} {F : Type} [Field F] [Algebra k F] {z : Fin (r + 1) → F}
    {φ : Arithmetic2.V.CoreArithmeticNs62 Z.K F} (hz : Z.ArtinGaloisNs2558 G z φ) {u : Z.K} (hu : u ∈ G) (hu' : u⁻¹ ∈ G)
    (h0 : u ≠ 0) : φ.val u ≠ 0 ∧ φ.val u⁻¹ = (φ.val u)⁻¹ := by
  have h1 := φ.artin_galois_mem_lem_24 (hz.2.1 u hu) (hz.2.1 _ hu')
  rw [mul_inv_cancel₀ h0, φ.tensor_liouville_eq_zero_lem_2] at h1
  exact ⟨left_ne_zero_of_mul_eq_one h1.symm, eq_inv_of_mul_eq_one_right h1.symm⟩

theorem artin_galois_exists_lem_668 (b : Fin (r + 1)) (hb : Z.ξ b ≠ 0) (x : Z.K) :
    ∃ p ∈ Z.artin_galois_eq_lem_7100 b, ∃ q ∈ Z.artin_galois_eq_lem_7100 b, x = p / q := by
  have htop : IntermediateField.adjoin k (Set.range fun l => Z.ξ l / Z.ξ b) = ⊤ := by
    rw [eq_top_iff, ← Z.adjoin, IntermediateField.adjoin_le_iff]
    rintro _ ⟨l, rfl⟩
    have hl : Z.ξ l = (Z.ξ l / Z.ξ b) / (Z.ξ Z.o / Z.ξ b) := by
      rw [Z.one]
      field_simp
    rw [hl]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨Z.o, rfl⟩)
  have hx : x ∈ IntermediateField.adjoin k (Set.range fun l => Z.ξ l / Z.ξ b) := by
    rw [htop]
    exact IntermediateField.mem_top
  exact IntermediateField.mem_adjoin_iff_div.mp hx

theorem witt_subspace_eq_of_mvpoly_poly_lem_76 (s : MvPolynomial (Fin (r + 1)) k) {e : ℕ} (hs : s.IsHomogeneous e)
    (b : Fin (r + 1)) (hb : Z.ξ b ≠ 0) :
    aeval Z.ξ s / Z.ξ b ^ e = aeval (fun l => Z.ξ l / Z.ξ b) s ∧
      aeval Z.ξ s / Z.ξ b ^ e ∈ Z.artin_galois_eq_lem_7100 b := by
  have h : aeval Z.ξ s / Z.ξ b ^ e = aeval (fun l => Z.ξ l / Z.ξ b) s := by
    rw [div_eq_iff (pow_ne_zero _ hb), mul_comm, ← hs.artin_galois_eq_of_mvpoly_poly_lem]
    rw [show (fun i => Z.ξ b * (Z.ξ i / Z.ξ b)) = Z.ξ from funext fun i => by field_simp]
  refine ⟨h, ?_⟩
  rw [h, PolynomialRingsNs116.artin_galois_eq_lem_7100, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

theorem inf_place_fin_place_eq_zero_lem : (⊤ : IntermediateField ℚ Z.K).FG := by
  have : Algebra.EssFiniteType k Z.K := IntermediateField.fg_top_iff.mp
    (Z.adjoin ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range _))
  exact IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.comp ℚ k Z.K)

theorem artin_galois_eq_lem_6036 (hn : Z.n = 0) (x : Z.K) : IsAlgebraic ℚ x := by
  obtain ⟨m, b, hb⟩ := schemes_curves_eq_lem_1916 (K := Z.K) Z.inf_place_fin_place_eq_zero_lem
  have h1 := Module.finrank_eq_card_basis b
  have h2 := Module.finrank_eq_card_basis Z.D
  simp only [Fintype.card_fin] at h1 h2
  have := hb (by omega)
  exact Algebra.IsAlgebraic.isAlgebraic x

end PolynomialRingsNs116

end Corollaries.GeneratedCotangent
