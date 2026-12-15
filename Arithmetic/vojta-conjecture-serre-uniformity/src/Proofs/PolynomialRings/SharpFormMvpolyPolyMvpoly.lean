module
public import Proofs.PolynomialRings.SharpFormMvpolyPolySum
public import Proofs.PolynomialRings.ArtinGaloisNs2960CoeffSumMemPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48)
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506

namespace PolynomialRingsNs650

variable {σ K : Type} [Field K] (y : σ → K)

def mvpolyPolyMvpolyDef_298 (P : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ P).map (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom

theorem polynomial_rings_eq_of_mvpoly_poly_lem_710 (x : K) (P : MvPolynomial (Option σ) ℤ) :
    (mvpolyPolyMvpolyDef_298 y P).eval x = aeval (fun o : Option σ ↦ o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyMvpolyDef_298]
  | add p q hp hq => simp_all [mvpolyPolyMvpolyDef_298]
  | mul_X p n hp => cases n <;> simp_all [mvpolyPolyMvpolyDef_298]

theorem deriv_eq_of_mvpoly_poly_lem_102 (P : MvPolynomial (Option σ) ℤ) :
    mvpolyPolyMvpolyDef_298 y (pderiv none P) = (mvpolyPolyMvpolyDef_298 y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyMvpolyDef_298]
  | add p q hp hq => simp_all [mvpolyPolyMvpolyDef_298]
  | mul_X p n hp => cases n <;> simp_all [mvpolyPolyMvpolyDef_298, Derivation.leibniz] <;> ring

theorem poly_deriv_eq_of_mvpoly_lem_36 (P : MvPolynomial (Option σ) ℤ) (k : ℕ) :
    mvpolyPolyMvpolyDef_298 y ((pderiv none)^[k] P) = Polynomial.derivative^[k] (mvpolyPolyMvpolyDef_298 y P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', deriv_eq_of_mvpoly_poly_lem_102, ih]

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_14 {τ : Type} (i : τ) (P : MvPolynomial τ ℤ) (k : ℕ) :
    ((pderiv i)^[k] P).totalDegree ≤ P.totalDegree ∧
      mvpolyPolySuppDef_48 ((pderiv i)^[k] P) ≤ P.totalDegree ^ k * mvpolyPolySuppDef_48 P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(deriv_tot_deg_le_of_mvpoly_poly_lem_30 _ i).trans ih.1, (deriv_tot_deg_le_of_mvpoly_poly_lem_8 _ i).trans ?_⟩
    calc _ ≤ P.totalDegree * (P.totalDegree ^ k * mvpolyPolySuppDef_48 P) := Nat.mul_le_mul ih.1 ih.2
      _ = P.totalDegree ^ (k + 1) * mvpolyPolySuppDef_48 P := by ring

theorem polynomial_rings_le_lem_1388 {X c k : ℕ} (hX : 2 ≤ X) (hc : 1 ≤ c) (hk : k ≤ c) :
    c ^ k * X ^ c ≤ X ^ (c * c) := by
  have h1 : c ≤ X ^ (c - 1) :=
    calc c ≤ 2 ^ (c - 1) := by
          have := Nat.lt_two_pow_self (n := c - 1)
          omega
      _ ≤ X ^ (c - 1) := Nat.pow_le_pow_left hX _
  have h2 : c * c = (c - 1) * c + c := by
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  calc c ^ k * X ^ c ≤ (X ^ (c - 1)) ^ c * X ^ c := by
        refine Nat.mul_le_mul_right _ ?_
        calc c ^ k ≤ c ^ c := Nat.pow_le_pow_right hc hk
          _ ≤ (X ^ (c - 1)) ^ c := Nat.pow_le_pow_left h1 c
    _ = X ^ (c * c) := by rw [← pow_mul, ← pow_add, h2]

theorem polynomial_rings_le_lem_1286 (L : ℕ) : size (L + 1) = size L * size L := by
  unfold size
  rw [pow_succ, pow_mul, sq]

end PolynomialRingsNs650

open PolynomialRingsNs650 in
theorem polynomial_rings_eq_lem_3304 : PolynomialRingsNs650 := by
  intro X L s K _ _ T f hT hX ⟨P, hP0, ⟨IsPolyCoeffNatDegLePred6, val_fld_1682⟩, hPf⟩
  set c := size L with hc
  have hc1 : 1 ≤ c := Nat.one_le_two_pow
  set q := mvpolyPolyMvpolyDef_298 T P with hq
  have hinj : Function.Injective (aeval T : MvPolynomial (Fin s) ℤ →ₐ[ℤ] K) :=
    algebraicIndependent_iff_injective_aeval.mp (hT.restrictScalars (K := ℚ) Int.cast_injective)
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr hP0)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : q.IsRoot f := by rw [Polynomial.IsRoot, hq, polynomial_rings_eq_of_mvpoly_poly_lem_710]; exact hPf
  set m := q.rootMultiplicity f with h_step_hyp_22828
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos polynomial_rings_eq_lem_1442).mpr witt_subspace_prop_of_mvpoly_poly_lem_138
  have coeff_ne_zero_of_val_lem : (Polynomial.derivative^[m] q).eval f ≠ 0 := by
    rw [h_step_hyp_22828, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _)
      (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero f polynomial_rings_eq_lem_1442)
  have matrix_eq_lem_588 : m ≤ c := by
    have h_card_le_hyp_124 : m ≤ q.natDegree := by
      by_contra h
      exact coeff_ne_zero_of_val_lem (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine h_card_le_hyp_124.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree P none).trans IsPolyCoeffNatDegLePred6
  have log_height_finrank_log_le_lem_8 : size (L + 1) = c * c := polynomial_rings_le_lem_1286 L
  have hcc : c ≤ c * c := Nat.le_mul_of_pos_left c hc1
  have hbound : ∀ k ≤ c, ConvexMeasurePermNs X (size (L + 1)) ((pderiv none)^[k] P) := by
    intro k hk
    obtain ⟨h1, h2⟩ := deriv_tot_deg_le_of_mvpoly_poly_lem_14 none P k
    refine ⟨by omega, h2.trans ?_⟩
    rw [log_height_finrank_log_le_lem_8]
    calc P.totalDegree ^ k * mvpolyPolySuppDef_48 P ≤ c ^ k * X ^ c :=
          Nat.mul_le_mul (Nat.pow_le_pow_left IsPolyCoeffNatDegLePred6 k) val_fld_1682
      _ ≤ X ^ (c * c) := polynomial_rings_le_lem_1388 hX hc1 hk
  refine ⟨(pderiv none)^[m - 1] P, hbound (m - 1) (by omega), fun o ↦ ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := deriv_tot_deg_le_of_mvpoly_poly_lem_14 none P (m - 1)
    refine ⟨(deriv_tot_deg_le_of_mvpoly_poly_lem_30 _ o).trans (by omega), (deriv_tot_deg_le_of_mvpoly_poly_lem_8 _ o).trans ?_⟩
    rw [log_height_finrank_log_le_lem_8]
    calc _ ≤ c * (P.totalDegree ^ (m - 1) * mvpolyPolySuppDef_48 P) := Nat.mul_le_mul (h1.trans IsPolyCoeffNatDegLePred6) h2
      _ ≤ c * (c ^ (m - 1) * X ^ c) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left IsPolyCoeffNatDegLePred6 _) val_fld_1682)
      _ = c ^ m * X ^ c := by
          obtain ⟨d, hd⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
          rw [hd, Nat.add_sub_cancel]
          ring
      _ ≤ X ^ (c * c) := polynomial_rings_le_lem_1388 hX hc1 matrix_eq_lem_588
  · rw [← polynomial_rings_eq_of_mvpoly_poly_lem_710, poly_deriv_eq_of_mvpoly_lem_36]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by rw [← hq, ← h_step_hyp_22828]; omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← polynomial_rings_eq_of_mvpoly_poly_lem_710,
      poly_deriv_eq_of_mvpoly_lem_36, Nat.succ_eq_add_one,   hsucc]
    exact coeff_ne_zero_of_val_lem

end Arithmetic2.V.SharpForm
