import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452
import Proofs.ArtinGalois.CoreArithmeticNs744Mono

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50
open Polynomial IntermediateField Module CoreArithmeticNs744
open scoped Polynomial.Bivariate

theorem artin_galois_mem_lem_342 (_h : CoreArithmeticStruct178) : IsDerivCoeffDegIffPred := by
  unfold IsDerivCoeffDegIffPred MatrixLinearStruct152
  intro K L _ _ _ _ _ _ m Q R c hc
  have hG : c.G ∈ T R := coeff_iff_lem_50.2 fun i j => (hc.coeff i j).1
  have hh : c.h ∈ T R := coeff_iff_lem_50.2 fun i j => (hc.coeff i j).2
  have n0 : c.G.natDegree ≠ 0 := by rw [hc.degree]; exact (finrank_lt_of_deg_lem c hc.monic hc.degree hc.root).ne'
  have hst : ({c.φ, c.z} : Set L) ⊆ {c.φ, c.z, (c.val c.h)⁻¹} :=
    Set.insert_subset_insert (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  have ht : ({c.φ, c.z, (c.val c.h)⁻¹} : Set L) ⊆ insert (c.val c.h)⁻¹ {c.φ, c.z} := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  have hinv : (c.val c.h)⁻¹ ∈ ({c.φ, c.z, (c.val c.h)⁻¹} : Set L) := by simp
  refine ⟨polynomial_rings_iff_of_mvpoly_poly_lem_2 c hc.tr hc.monic hc.degree hc.root hc.top,
    deriv_ne_zero_of_finrank_deg_lem c hc.tr hc.monic hc.degree hc.root hc.top, fun y => ⟨fun hy => ?_, ?_⟩,
    fun y => artin_galois_mem_lem_1384 hst (artin_galois_mem_lem_720 c hh) hc.ne hinv ht y, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := matrix_linear_exists_lem_970 c hy
    obtain ⟨r, hr, hd, e⟩ := reduce c hc.monic hc.root hG hp
    exact ⟨r, hd, coeff_iff_lem_50.1 hr, e⟩
  · rintro ⟨p, -, hp, rfl⟩
    exact artin_galois_mem_lem_720 c (coeff_iff_lem_50.2 hp)
  · intro R' _ _ hR
    apply matrix_linear_eq_lem_702 R R' hR
    have hA : AbelianHeightsNs216 R R' hR {c.φ, c.z} := matrix_linear_prop_of_lin_indep_sum_lem_6 R R' hR _ (mono c) (fun p => matrix_linear_eq_lem_6920 c p)
      (fun y hy => nat_deg_sum_exists_lem c hc.monic hc.root hG n0 hy) (lin_indep_prop_of_finrank_deg_lem c hc.tr hc.monic hc.degree hc.root hc.top)
    exact core_arithmetic_prop_lem_2560 R R' hR (matrix_linear_eq_lem_1564 le_rfl hst) hA (artin_galois_mem_lem_720 c hh) hc.ne (witt_subspace_mem_lem_370 hinv)
      (fun y hy => (artin_galois_mem_lem_1384 hst (artin_galois_mem_lem_720 c hh) hc.ne hinv ht y).1 hy)

end Arithmetic2.CoreArithmeticNs50
