import Proofs.WittSubspace.IntegralPointsWittSubspace888
import Proofs.WittSubspace.CombinatoricsGraphNs26WittSubspaceCarry

noncomputable section
namespace Arithmetic2.IntegralPoints
open Polynomial

namespace CombinatoricsGraphNs26

theorem sum_eq_zero_lem {R S M : Type} [Semiring R] [Semiring S] [AddCommMonoid M] (φ : R →+* S) (q : R[X])
    (F : ℕ → S → M) (hF : ∀ i, F i 0 = 0) : (q.map φ).sum F = q.sum fun i c => F i (φ c) := by
  rw [Polynomial.sum_def, Polynomial.sum_def,
    Finset.sum_subset (Polynomial.support_map_subset φ q) (fun i _ hi => by rw [notMem_support_iff.mp hi, hF])]
  exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_map]

theorem mvpoly_poly_eq_lem_2626 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a N : ℕ) (G : R[X][X]) :
    MvPolynomial.map f (mvpolyPolyDef_1266 a N G) = mvpolyPolyDef_1266 a N (G.map (mapRingHom f)) := by
  simp (disch := simp) only [mvpolyPolyDef_1266, sum_eq_zero_lem, Polynomial.coe_mapRingHom]
  simp only [Polynomial.sum_def, map_sum, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]

theorem weighted_homog_prop_lem_12 {R : Type} [CommRing R] {a N : ℕ} {G : R[X][X]} (hG : WittSubspaceNs8 a N G) :
    (mvpolyPolyDef_1266 a N G).IsWeightedHomogeneous (wittSubspaceDef_888 a N) (2 * N * (a * N)) := by
  unfold mvpolyPolyDef_1266
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have convexMeasureDef_912 : i ≤ N := hG.deg ▸ le_natDegree_of_mem_supp i hi
  have hj' : j ≤ a * (N - i) := (le_natDegree_of_mem_supp j hj).trans (hG.wt i)
  have hle : j + a * i ≤ a * N := by
    calc j + a * i ≤ a * (N - i) + a * i := Nat.add_le_add_right hj' _
      _ = a * N := by rw [← mul_add, Nat.sub_add_cancel convexMeasureDef_912]
  have h := (((MvPolynomial.isWeightedHomogeneous_C (wittSubspaceDef_888 a N) ((G.coeff i).coeff j)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (wittSubspaceDef_888 a N) 0).pow j)).mul
      ((MvPolynomial.isWeightedHomogeneous_X R (wittSubspaceDef_888 a N) 1).pow i)).mul
        ((MvPolynomial.isWeightedHomogeneous_X R (wittSubspaceDef_888 a N) 2).pow (2 * N * (a * N - a * i - j)))
  convert h using 1
  have polynomial_rings_lt_lem_158 : wittSubspaceDef_888 a N 0 = 2 * N := rfl
  have abelianHeightsDef_260 : wittSubspaceDef_888 a N 1 = 2 * N * a := rfl
  have complexAnalyticDef_38 : wittSubspaceDef_888 a N 2 = 1 := rfl
  rw [polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, show j + a * i + k - a * i - j = k by omega]
  ring

end CombinatoricsGraphNs26

theorem ArtinGaloisNs676 : CombinatoricsGraphNs26 := by
  intro p _ K _ _ a N G hG
  obtain ⟨-, C0, h0, h1, h2, h3⟩ :=
    CombinatoricsGraphNs26.witt_subspace_prop_of_witt_mvpoly_lem_26 (p := p) (K := K) (CombinatoricsGraphNs26.weighted_homog_prop_lem_12 hG)
  rw [CombinatoricsGraphNs26.mvpoly_poly_eq_lem_2626] at h1 h2 h3
  exact ⟨C0, ⟨h0, h3⟩, h1, h2⟩

end Arithmetic2.IntegralPoints
