module
public import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisStruct652

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

theorem sum_prop_lem_28 {ι T F α : Type} [Field F] [Fintype α] {x : ι → F}
    {w : ι → MvPowerSeries T F} {c g : α → MvPowerSeries T F}
    (hc : ∀ a, PolynomialRingsNs314 x w (c a)) (hg : ∀ a, PolynomialRingsNs314 x w (g a)) :
    PolynomialRingsNs314 x w (∑ a, c a * g a) :=
  polynomial_rings_iff_lem_302.1 <| Subalgebra.sum_mem _ fun a _ =>
    Subalgebra.mul_mem _ (polynomial_rings_iff_lem_302.2 (hc a)) (polynomial_rings_iff_lem_302.2 (hg a))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1126 {ι T F k σ : Type} [Field F] [Field k] [Algebra k F] {x : ι → F}
    {w : ι → MvPowerSeries T F} (v : σ → ι) (p : MvPolynomial σ k) :
    PolynomialRingsNs314 x w (aeval (fun s => w (v s)) p) := by
  have h : aeval (fun s => w (v s)) p =
      aeval w (MvPolynomial.map (algebraMap k F) (rename v p)) := by
    rw [aeval_map_algebraMap, aeval_rename]
    rfl
  rw [h]
  exact ⟨MvPolynomial.map (algebraMap k F) (rename v p), 1, by simp, by simp⟩

end Corollaries.GeneratedCotangent
