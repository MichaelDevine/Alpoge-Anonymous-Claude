import Proofs.CoreArithmetic.CoreArithmeticNs1128CoreArithmeticEqPart5
import Proofs.MatrixLinear.PolynomialRingsNs14MatrixLinear1592Part2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs1128
open Arithmetic2 MvPolynomial Arithmetic2.V.EffectiveForm PolynomialRingsNs1930.WittSubspaceNs138
open Fintype (card)

namespace PolynomialRingsNs1506

theorem abelian_heights_le_lem_8 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold coreArithmeticDef_1626
  calc b ≤ (a + b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        (Nat.one_le_pow _ _ (by omega))

theorem core_arithmetic_le_lem_262 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (abelian_heights_le_lem_8 hG _)

theorem polynomial_rings_le_lem_1628 (a g : ℕ) : g * (g + g) ≤ coreArithmeticDef_1626 a g := by
  unfold coreArithmeticDef_1626
  have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2)
  calc g * (g + g) ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul (by omega) (by nlinarith)
    _ = (g + 2) ^ 3 := by ring
    _ ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3

theorem artin_galois_le_lem_3438 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') (g : ℕ) : g * (g + g) ≤ G' g := by
  have h_eq_hyp_32 : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply']
    exact h.1.1 (core_arithmetic_le_lem_262 h.1 8 g)
  exact (polynomial_rings_le_lem_1628 a g).trans ((h.1.2 g).trans (h_eq_hyp_32.trans (h.2 g)))

end PolynomialRingsNs1506

open PolynomialRingsNs1506 in
theorem polynomial_rings_eq_lem_7080 : MatrixLinearNs1160 := by
  intro a G G' hS g κ π μ ι _ _ p A hι hA h_exists_hyp_20
  classical
  set M : μ → ι → κ := fun m l => aeval p (A m l)
  obtain ⟨r, f, e, diff_det_eq_of_matrix_lem_6, h_mem_hyp_2074⟩ := MatrixLinearNs1236.PolynomialRingsNs54.PolynomialRingsNs10.MatrixLinearNs724.matrix_det_ne_zero_lem_44 M
  have he := MatrixLinearNs1236.PolynomialRingsNs14.MatrixLinearNs214.inj_prop_of_matrix_det_lem_2 M diff_det_eq_of_matrix_lem_6
  obtain ⟨l₀, hl₀⟩ := MatrixLinearNs1236.PolynomialRingsNs14.MatrixLinearNs214.matrix_linear_exists_of_matrix_det_lem_12 M diff_det_eq_of_matrix_lem_6 h_exists_hyp_20
  set P : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ) := Matrix.of fun i j => A (f i) (e j)
  set Q : ι → MvPolynomial π ℤ :=
    MatrixLinearNs1236.PolynomialRingsNs14.MatrixLinearNs214.matrixLinearDef_1592 e l₀
        (fun k => (P.updateCol k fun i => A (f i) l₀).det) (-P.det)
  set φ : MvPolynomial π ℤ →+* κ := (aeval p : MvPolynomial π ℤ →ₐ[ℤ] κ).toRingHom
  have mvpoly_poly_coeff_eq_lem_106 : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), φ N.det = (φ.mapMatrix N).det :=
    fun N => RingHom.map_det φ N
  have heval : ∀ l, φ (Q l) = MatrixLinearNs1236.PolynomialRingsNs14.MatrixLinearNs214.matrixLinearDef_1592 e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l := by
    intro l
    rw [MatrixLinearNs1236.PolynomialRingsNs14.MatrixLinearNs214.matrix_linear_eq_lem_1412]
    congr 1
    · funext k
      simp only [Function.comp_apply, mvpoly_poly_coeff_eq_lem_106]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, P,
          Matrix.of_apply]
      split_ifs <;> rfl
    · rw [map_neg, mvpoly_poly_coeff_eq_lem_106]
      rfl
  have hr : r ≤ g := by simpa using (Fintype.card_le_of_injective e he).trans hι
  have hsize : r * (g + r) ≤ G' g :=
    (Nat.mul_le_mul hr (Nat.add_le_add_left hr g)).trans (artin_galois_le_lem_3438 hS g)
  have h_step_hyp_58096 : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), (∀ i j, Bounded2 g (N i j)) →
      Bounded2 (G' g) N.det := fun N hN =>
    MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190
        (by simpa using hsize) (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.det_card_prop_of_mvpoly_poly_lem_8 N hN)
  refine ⟨Q, fun l => ?_, ⟨l₀, ?_⟩, fun m => ?_⟩
  · by_cases hl : l ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hl
      have coeff_ne_zero_of_val_lem : e k ≠ l₀ := fun h => hl₀ ⟨k, h⟩
      simp only [Q, MatrixLinearNs1236.PolynomialRingsNs14.MatrixLinearNs214.matrixLinearDef_1592, Pi.add_apply, he.extend_apply,
          Pi.single_apply, coeff_ne_zero_of_val_lem, ↓reduceIte,
          add_zero]
      refine h_step_hyp_58096 _ fun i j => ?_
      simp only [Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs
      · exact hA _ _
      · exact hA _ _
    · simp only [Q, MatrixLinearNs1236.PolynomialRingsNs14.MatrixLinearNs214.matrixLinearDef_1592, Pi.add_apply,
        Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩), Pi.zero_apply, zero_add]
      by_cases h : l = l₀
      · subst h
        simp only [Pi.single_eq_same]
        exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_tot_deg_eq_lem_20 (h_step_hyp_58096 _ fun i j => hA _ _)
      · simp only [Pi.single_apply, h, ↓reduceIte]
        exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_le_lem_90 _
  · change φ (Q l₀) ≠ 0
    rw [heval]
    simp only [MatrixLinearNs1236.PolynomialRingsNs14.MatrixLinearNs214.matrixLinearDef_1592, Pi.add_apply, Function.extend_apply'
        _ _ _ (fun ⟨k, hk⟩ => hl₀ ⟨k, hk⟩),
      Pi.zero_apply, Pi.single_eq_same, zero_add, ne_eq, neg_eq_zero]
    exact diff_det_eq_of_matrix_lem_6
  · have h := MatrixLinearNs1236.PolynomialRingsNs14.MatrixLinearNs214.matrix_det_eq_zero_of_submodule_inj_lem M he l₀ h_mem_hyp_2074 m
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    change M m l * φ (Q l) = _
    rw [heval]

end ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs1128
