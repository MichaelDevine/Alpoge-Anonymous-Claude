import Proofs.WittSubspace.IntegralPointsWittSubspace888
import Proofs.WittSubspace.DMatrixLinearEq

noncomputable section
namespace Arithmetic2.IntegralPoints
open Polynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open D (CoreArithmeticNs626 wittMvpolyPolyDef_84 wittPrimeDef_4 wittPrimeDef_28 mvpolyPolySuppDef_10 wittMvpolyPolyDef_58 wittMvpolyPolyDef_18 wittSubspaceDef_716)

namespace WittSubspaceNs378

section primeDef_188
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem coeff_eq_of_witt_lem_40 (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K) (i : ℕ) :
    wittMvpolyPolyDef_58 K (wittMvpolyPolyDef_78 p K a N G i) = (wittWittMvpolyDef_8 p K a N G m0 0).coeff i := by
  have h : wittMvpolyPolyDef_58 K (wittMvpolyPolyDef_78 p K a N G i) = (WittVector.map (wittMvpolyPolyDef_58 K).toRingHom
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_84 p K) (mvpolyPolyDef_1266 a N G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  have hu : WittVector.map (wittMvpolyPolyDef_58 K).toRingHom ∘ wittMvpolyPolyDef_84 p K = threeSiteGhzOrWittVar p wittPrimeDef_4 K ∘ wittSubspaceDef_716 :=
    funext fun j => D.witt_eq_lem_178 j
  rw [h, MvPolynomial.eval₂_comp_left, D.witt_mvpoly_poly_eq_lem_4, hu, wittWittMvpolyDef_8, ← MvPolynomial.eval₂_rename]
  rfl

theorem mvpoly_poly_eq_of_witt_lem_12 (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K) :
    (wittWittMvpolyDef_8 p K a N G m0 1).coeff 0 = MvPolynomial.C (wittPrimeDef_28 m0) -
      (MvPolynomial.X (mvpolyPolySuppDef_10 3 0) * MvPolynomial.X (mvpolyPolySuppDef_10 0 0) + MvPolynomial.X (mvpolyPolySuppDef_10 4 0) * MvPolynomial.X (mvpolyPolySuppDef_10 2 0)) := by
  have hc : ∀ x : WittVector p (CoreArithmeticNs16 K wittPrimeDef_4), x.coeff 0 = WittVector.constantCoeff x := fun _ => rfl
  have hr : rho a N G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [wittWittMvpolyDef_8, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

theorem mvpoly_poly_eq_zero_of_witt_lem_4 (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (rho a N G m0 0) = 0) (i : ℕ) (hi : i < 2) :
    MvPolynomial.eval (wittMvpolyPolyDef_18 ζ) (wittMvpolyPolyDef_78 p K a N G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (wittMvpolyPolyDef_18 ζ))).comp (WittVector.map (MvPolynomial.C : K →+* CoreArithmeticNs626 K)) =
      RingHom.id (WittVector p K) := by
    refine RingHom.ext fun x => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (wittMvpolyPolyDef_18 ζ) (wittMvpolyPolyDef_78 p K a N G i) = (MvPolynomial.eval
      (fun j => WittVector.map (MvPolynomial.eval (wittMvpolyPolyDef_18 ζ)) (wittMvpolyPolyDef_84 p K j)) (mvpolyPolyDef_1266 a N G)).coeff i := by
    rw [wittMvpolyPolyDef_78, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ wittSubspaceDef_716) (mvpolyPolyDef_1266 a N G) = 0 := by
    rw [← MvPolynomial.eval_rename]
    exact hζ
  have matrix_linear_eq_lem_9940 := D.witt_mvpoly_poly_eq_lem_26 2 (mvpolyPolyDef_1266 a N G)
    (fun j => WittVector.map (MvPolynomial.eval (wittMvpolyPolyDef_18 ζ)) (wittMvpolyPolyDef_84 p K j)) (ζ ∘ wittSubspaceDef_716) fun j => by
      refine TruncatedWittVector.ext fun k => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [D.wittMvpolyPolyDef_84, wittMvpolyPolyDef_18]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, matrix_linear_eq_lem_9940, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _
end primeDef_188

theorem witt_subspace_mem_of_weighted_homog_prime_lem_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ω : Fin 5 → ℝ) (w : Fin 3 × Fin 2 → ℕ) (c : ℝ)
    (hω : ∀ v : Fin 3 × Fin 2, ω (wittSubspaceDef_716 v.1) * val_iff_lem_160 p (mvpolyPolySuppDef_10 (wittSubspaceDef_716 v.1) v.2) ≤ (w v : ℝ) / c)
    {e : ℕ} {P : CoreArithmeticNs626 K} (hP : P.IsWeightedHomogeneous w e) :
    wittMvpolyPolyDef_58 K P ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 K ω ((e : ℝ) / c) := by
  rw [IsSubmoduleAbsLePred, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hm' : (MvPolynomial.rename (fun v : Fin 3 × Fin 2 => mvpolyPolySuppDef_10 (wittSubspaceDef_716 v.1) v.2) P).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hm'
  rw [Set.mem_ofPred_eq, deg_ne_lem, D.matrix_linear_eq_lem_7436, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul, nsmul_eq_mul,
    Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

theorem witt_subspace_eq_lem_3080 (a N p : ℕ) (hp : (p : ℝ) ≠ 0) (hN : (N : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    wt a N (wittSubspaceDef_716 v.1) * val_iff_lem_160 p (mvpolyPolySuppDef_10 (wittSubspaceDef_716 v.1) v.2) = (core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a N) p v : ℝ) / (p * (2 * N)) := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;> simp [wt, wittSubspaceDef_888, core_arithmetic_eq_of_matrix_lem_476, wittSubspaceDef_716, mvpolyPolySuppDef_10, val_iff_lem_160] <;> (try field_simp) <;> (try ring_nf) <;> (try simp)

theorem witt_subspace_le_lem_602 (a N p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a) (hN : 1 ≤ N) (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (wittSubspaceDef_716 v.1) * val_iff_lem_160 p (mvpolyPolySuppDef_10 (wittSubspaceDef_716 v.1) v.2) ≤ (core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a N) p v : ℝ) / p := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < p := lt_of_le_of_ne (Nat.cast_nonneg p) (Ne.symm hp)
  have h0 : ∀ l, val_iff_lem_160 p (mvpolyPolySuppDef_10 l 0) = 1 / p := fun l => by
    simp only [val_iff_lem_160, mvpolyPolySuppDef_10, D.wittPrimeDef_4, Fin.val_zero, zero_add, pow_one]; field_simp
  have h1 : ∀ l, val_iff_lem_160 p (mvpolyPolySuppDef_10 l 1) = 1 := fun l => by
    simp only [val_iff_lem_160, mvpolyPolySuppDef_10, D.wittPrimeDef_4, Fin.val_one]; field_simp
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;> simp [wittSubspaceDef_888, core_arithmetic_eq_of_matrix_lem_476, wittSubspaceDef_716, h0, h1] <;>
    first | done | (rw [div_le_div_iff_of_pos_right hpos]; nlinarith) | nlinarith |
      (rw [le_div_iff₀ hpos]; nlinarith) | (rw [h_step_hyp_33062 hpos]; nlinarith) |
      (field_simp; nlinarith)

end WittSubspaceNs378

open WittSubspaceNs378 in
theorem ArtinGaloisNs566 : WittSubspaceNs378 := by
  intro p _ K _ a N G m0 ζ
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨fun i _ => coeff_eq_of_witt_lem_40 a N G m0 i, mvpoly_poly_eq_of_witt_lem_12 a N G m0, D.mvpoly_poly_eq_of_witt_lem_14 ζ,
    fun h i hi => mvpoly_poly_eq_zero_of_witt_lem_4 a N G m0 ζ h i hi, fun ha hN e P hP => ⟨?_, ?_⟩, D.mvpoly_poly_eq_of_prime_lem_18⟩
  · have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    exact witt_subspace_mem_of_weighted_homog_prime_lem_2 _ _ _ (fun      v => (witt_subspace_eq_lem_3080 a N p hp hN' v).le) hP
  · exact witt_subspace_mem_of_weighted_homog_prime_lem_2 _ _ _ (witt_subspace_le_lem_602 a N p hp ha hN) hP

end Arithmetic2.IntegralPoints
