import Proofs.WittVector.WittMvpolyPoly53
import Proofs.WittVector.WittDerivationMvpoly8

noncomputable section
namespace aux_sym_5167.AuxNs4750
open Polynomial

namespace AuxNs339

theorem sum_lem {R S M : Type} [Semiring R] [Semiring S] [AddCommMonoid M] (φ : R →+* S) (q : R[X])
    (F : ℕ → S → M) (hF : ∀ i, F i 0 = 0) : (q.map φ).sum F = q.sum fun i c => F i (φ c) := by
  rw [Polynomial.sum_def, Polynomial.sum_def,
    Finset.sum_subset (Polynomial.support_map_subset φ q) (fun i _ hi => by rw [notMem_support_iff.mp hi, hF])]
  exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_map]

theorem mvpoly_eq_of_poly_ring_hom_lem_5 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a N : ℕ) (G : R[X][X]) :
    MvPolynomial.map f (mvpolyPolySumDef_9 a N G) = mvpolyPolySumDef_9 a N (G.map (mapRingHom f)) := by
  simp (disch := simp) only [mvpolyPolySumDef_9, sum_lem, Polynomial.coe_mapRingHom]
  simp only [Polynomial.sum_def, map_sum, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]

theorem of_poly_lem_135 {R : Type} [CommRing R] {a N : ℕ} {G : R[X][X]} (hG : AuxNs38 a N G) :
    (mvpolyPolySumDef_9 a N G).IsWeightedHomogeneous (auxDef_11965 a N) (2 * N * (a * N)) := by
  unfold mvpolyPolySumDef_9
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have aux_sym_11024 : i ≤ N := hG.deg ▸ le_natDegree_of_mem_supp i hi
  have hj' : j ≤ a * (N - i) := (le_natDegree_of_mem_supp j hj).trans (hG.wt i)
  have hle : j + a * i ≤ a * N := by
    calc j + a * i ≤ a * (N - i) + a * i := Nat.add_le_add_right hj' _
      _ = a * N := by rw [← mul_add, Nat.sub_add_cancel aux_sym_11024]
  have h := (((MvPolynomial.isWeightedHomogeneous_C (auxDef_11965 a N) ((G.coeff i).coeff j)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (auxDef_11965 a N) 0).pow j)).mul
      ((MvPolynomial.isWeightedHomogeneous_X R (auxDef_11965 a N) 1).pow i)).mul
        ((MvPolynomial.isWeightedHomogeneous_X R (auxDef_11965 a N) 2).pow (2 * N * (a * N - a * i - j)))
  convert h using 1
  have aux_sym_6643 : auxDef_11965 a N 0 = 2 * N := rfl
  have aux_sym_3055 : auxDef_11965 a N 1 = 2 * N * a := rfl
  have aux_sym_2416 : auxDef_11965 a N 2 = 1 := rfl
  rw [aux_sym_6643, aux_sym_3055, aux_sym_2416, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, show j + a * i + k - a * i - j = k by omega]
  ring

end AuxNs339

theorem AuxNs1656 : AuxNs339 := by
  intro p _ K _ _ a N G hG
  obtain ⟨-, C0, h0, h1, h2, h3⟩ :=
    AuxNs339.of_witt_mvpoly_lem_7 (p := p) (K := K) (AuxNs339.of_poly_lem_135 hG)
  rw [AuxNs339.mvpoly_eq_of_poly_ring_hom_lem_5] at h1 h2 h3
  exact ⟨C0, ⟨h0, h3⟩, h1, h2⟩

end aux_sym_5167.AuxNs4750
