import Proofs.MatrixLinear.UIdealIdeal
import Proofs.MatrixLinear.CoreArithmeticNs1418Mono

set_option autoImplicit false
namespace CoreArithmeticNs1418.U
open MatrixLinearNs2372

theorem core_arithmetic_le_lem_980 (m : ℕ) {a y : ℕ} (h : a ≤ ack (m + 1) y) : ack m a ≤ ack (m + 1) (y + 1) := by
  rw [ack_succ_succ]; exact ack_le_ack le_rfl h
theorem submodule_le_lem_128 (k R : ℕ) : E k R ≤ ack 5 (R + 2 * k) := abs_le_lem_1778 (lt_ack_right 5 R).le k
def A (m x k a : ℕ) : Prop := a ≤ ack (m + 6) (x + k)
namespace A
variable {m x k a : ℕ}
theorem mono {k' : ℕ} (h : A m x k a) (hk : k ≤ k' := by norm_num) : A m x k' a :=
  h.trans (ack_le_ack le_rfl (Nat.add_le_add_left hk x))
theorem coreArithmeticDef_56 (h : a ≤ x) : A m x k a := h.trans ((Nat.le_add_right x k).trans (lt_ack_right _ _).le)
theorem core_arithmetic_le_lem_54 {r : ℕ} (h : A m x k a) (hr : r ≤ m + 5 := by norm_num) : A m x (k + 1) (ack r a) :=
  (ack_le_ack hr le_rfl).trans (core_arithmetic_le_lem_980 (m + 5) h)
theorem abelian_heights_eq_lem_14 (artin_galois_eq_lem_2998 : ContainsSpecialLinear x) (h : a ≤ E 1 (_root_.ack (m + 6) (x + k))) : A m x (k + 2) a := by
  have h1 : A m x (k + 1) (_root_.ack (m + 6) (x + k) + 2 * 1) := by
    refine le_trans ?_ (core_arithmetic_le_lem_54 (r := 2) (show A m x k _ from le_rfl) (by omega))
    rw [ack_two]; omega
  exact (h.trans (submodule_le_lem_128 1 _)).trans (h1.core_arithmetic_le_lem_54 (by omega))
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 (artin_galois_eq_lem_2998 : ContainsSpecialLinear x) : ContainsSpecialLinear (_root_.ack (m + 6) (x + k)) := artin_galois_eq_lem_2998.mono (coreArithmeticDef_56 le_rfl)
theorem linearRecurrenceDef (artin_galois_eq_lem_2998 : ContainsSpecialLinear x) (h : Le 99 (_root_.ack (m + 6) (x + k)) a) : A m x (k + 2) a := abelian_heights_eq_lem_14 artin_galois_eq_lem_2998 (matrix_linear_prop_of_surj_lem_4 (matrix_linear_mem_of_mvpoly_poly_lem_134 artin_galois_eq_lem_2998) h)
theorem absDef_436 {n : ℕ} (artin_galois_eq_lem_2998 : ContainsSpecialLinear x) (hn : A m x k n) (h : A m x k a) : A m x (k + 2) (absDef_436 n a) :=
  abelian_heights_eq_lem_14 artin_galois_eq_lem_2998 ((core_arithmetic_le_lem_1846 hn _).trans (abs_le_lem_1406 _ h))
theorem CoreArithmeticNs3744 (artin_galois_eq_lem_2998 : ContainsSpecialLinear x) (h : A m x k a) : A m x (k + 2) (E 1 a) := abelian_heights_eq_lem_14 artin_galois_eq_lem_2998 (matrix_linear_le_lem_1746 1 h)
end A

theorem core_arithmetic_le_lem_3368 {g g' : ℕ} (h : g ≤ g') : core_arithmetic_eq_of_matrix_lem_476 g ∣ core_arithmetic_eq_of_matrix_lem_476 g' :=
  Nat.factorial_dvd_factorial (ack_le_ack le_rfl (Nat.add_le_add_right h 99))
theorem core_arithmetic_le_lem_6266 {g M : ℕ} (hM : 0 < M) (hd : core_arithmetic_eq_of_matrix_lem_476 g ∣ M) : ContainsSpecialLinear M ∧ g ≤ M := by
  have h := (Nat.self_le_factorial _).trans (Nat.le_of_dvd hM hd)
  refine ⟨le_trans ?_ h, (Nat.le_add_right g 99).trans ((lt_ack_right 5 _).le.trans h)⟩
  refine le_trans ?_ (ack_le_ack (show 3 ≤ 5 by norm_num) (show 14 ≤ g + 99 by omega))
  rw [ack_three]; norm_num

theorem CoreArithmeticNs2354.mono {g M D D' : ℕ} {V : Set (ArtinGaloisNs1088 g)} (h : CoreArithmeticNs2354 M D V) (hD : D ≤ D') : CoreArithmeticNs2354 M D' V :=
  let ⟨Θ, ⟨⟨k, h1, h2⟩, h3⟩, h4⟩ := h; ⟨Θ, ⟨⟨k, h1.trans hD, h2⟩, h3⟩, h4⟩

theorem core_arithmetic_prop_lem_934 (key : PolynomialRingsNs954) (lv : CoreArithmeticNs2850) (par : MatrixLinearNs1244) (down : MatrixLinearNs2428) (matrix_linear_eq_lem_11058 : IsMatrixLinearLtPred68) {g M : ℕ} (hM : 0 < M) (hd : core_arithmetic_eq_of_matrix_lem_476 g ∣ M) (e : ℕ)
    (V : Set (ArtinGaloisNs1088 g)) (hV : Sub M V) (he : IsMvpolyPolyExistsPred94 Set.univ M (matrixLinearDef_510 M V) (e : ℕ) V) : CoreArithmeticNs2354 M (ack 6 (e + M + 40)) V := by
  obtain ⟨bM, polynomialRingsDef_390⟩ := core_arithmetic_le_lem_6266 hM hd
  have artin_galois_eq_lem_2998 : ContainsSpecialLinear (e + M) := bM.mono (Nat.le_add_left _ _)
  have coreArithmeticDef_1180 : ∀ {k}, A 0 (e + M) k e := A.coreArithmeticDef_56 (Nat.le_add_right _ _)
  have xM : ∀ {k}, A 0 (e + M) k M := A.coreArithmeticDef_56 (Nat.le_add_left _ _)
  have coreArithmeticDef_134 : ∀ {k}, A 0 (e + M) k g := A.coreArithmeticDef_56 (polynomialRingsDef_390.trans (Nat.le_add_left _ _))
  have h_step_hyp_50054 : A 0 (e + M) 2 (core_arithmetic_le_lem_90 g M e) := A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.mul (Le.pow (Le.coreArithmeticDef_56 xM) (Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 coreArithmeticDef_134)))
    (Le.pow (Le.add (Le.coreArithmeticDef_56 coreArithmeticDef_1180) Le.abelian_heights_le_lem_14) (Le.add (Le.pow (Le.coreArithmeticDef_56 xM) (Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 coreArithmeticDef_134))) Le.abelian_heights_le_lem_14)))
  generalize hμ : core_arithmetic_le_lem_90 g M e = μ at h_step_hyp_50054
  obtain ⟨j, hj⟩ : ∃ j, j = μ + 4 * g ^ 2 + 1 := ⟨_, rfl⟩
  have xj : A 0 (e + M) 4 j := hj ▸ A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.add (Le.coreArithmeticDef_56 h_step_hyp_50054) (Le.mul Le.abelian_heights_le_lem_14 (Le.pow (Le.coreArithmeticDef_56 coreArithmeticDef_134) Le.abelian_heights_le_lem_14))) Le.abelian_heights_le_lem_14)
  have h_step_hyp_58310 : A 0 (e + M) 6 (j * g) := A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.mul (Le.coreArithmeticDef_56 xj) (Le.coreArithmeticDef_56 coreArithmeticDef_134))
  have x1 : A 0 (e + M) 9 (ack 5 (j * g + 99)) := (A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.coreArithmeticDef_56 h_step_hyp_58310) Le.abelian_heights_le_lem_14)).core_arithmetic_le_lem_54
  have h_step_hyp_48714 : A 0 (e + M) 11 (M * core_arithmetic_eq_of_matrix_lem_476 (j * g)) := A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.mul (Le.coreArithmeticDef_56 xM) (Le.core_arithmetic_eq_lem_178 (Le.coreArithmeticDef_56 x1)))
  have hN : 0 < M * core_arithmetic_eq_of_matrix_lem_476 (j * g) := Nat.mul_pos hM (Nat.factorial_pos _)
  have d1 : M ∣ M * core_arithmetic_eq_of_matrix_lem_476 (j * g) := dvd_mul_right _ _
  have d2 : core_arithmetic_eq_of_matrix_lem_476 (j * g) ∣ M * core_arithmetic_eq_of_matrix_lem_476 (j * g) := dvd_mul_left _ _
  generalize M * core_arithmetic_eq_of_matrix_lem_476 (j * g) = N at h_step_hyp_48714 hN d1 d2
  have core_arithmetic_le_lem_5742 : A 0 (e + M) 13 (N ^ (2 * g)) := A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.pow (Le.coreArithmeticDef_56 h_step_hyp_48714) (Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 coreArithmeticDef_134)))
  have core_arithmetic_le_lem_5916 : A 0 (e + M) 13 (N ^ (2 * (j * g))) := A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.pow (Le.coreArithmeticDef_56 h_step_hyp_48714) (Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 h_step_hyp_58310.mono)))
  have convexMeasureDef_642 := (matrix_linear_eq_lem_11058.1 g M 0 hM hd).1
  have l1 := (matrix_linear_eq_lem_11058.1 g N 0 hN (hd.trans d1)).1
  obtain ⟨V', s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := lv g M N V convexMeasureDef_642 l1 d1 hV
  obtain ⟨sqrtNormIntegralDef, -, abs_sum_le_of_matrix_det_lem⟩ := matrix_linear_eq_lem_11058.1 (j * g) N (E 1 (ack (0 + 6) (e + M + 13))) hN d2
  have p := par g j M N e _ V V' convexMeasureDef_642 l1 sqrtNormIntegralDef d1 (A.matrix_linear_mem_of_mvpoly_poly_lem_134 artin_galois_eq_lem_2998) (xj.mono (k' := 13)) h_step_hyp_48714.mono core_arithmetic_le_lem_5742 (hμ ▸ h_step_hyp_50054.mono) hV s1 s2 he
  have h_step_hyp_39182 : A 0 (e + M) 15 (E 1 (ack (0 + 6) (e + M + 13))) := A.abelian_heights_eq_lem_14 artin_galois_eq_lem_2998 le_rfl
  generalize E 1 (ack (0 + 6) (e + M + 13)) = δ at abs_sum_le_of_matrix_det_lem p h_step_hyp_39182
  have h_step_hyp_41234 : A 0 (e + M) 14 (ackermannBound N) := (A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.coreArithmeticDef_56 h_step_hyp_48714) Le.abelian_heights_le_lem_14)).core_arithmetic_le_lem_54
  have h_step_hyp_40182 : A 0 (e + M) 19 (towerBound (j * g) N δ 1) :=
    A.absDef_436 artin_galois_eq_lem_2998 (A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.mul Le.abelian_heights_le_lem_14 (Le.pow (Le.coreArithmeticDef_56 h_step_hyp_58310.mono) Le.abelian_heights_le_lem_14)) Le.abelian_heights_le_lem_14))
      (A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.add (Le.coreArithmeticDef_56 h_step_hyp_39182) Le.abelian_heights_le_lem_14) (Le.coreArithmeticDef_56 h_step_hyp_41234.mono)))
  rw [hμ, ← witt_subspace_eq_lem_2272] at p
  have k := key g j N μ δ _ _ V' l1 sqrtNormIntegralDef (A.matrix_linear_mem_of_mvpoly_poly_lem_134 artin_galois_eq_lem_2998) (core_arithmetic_le_lem_5916.mono (k' := 19)) h_step_hyp_40182 (by omega) s1 abs_sum_le_of_matrix_det_lem p
  have artinGaloisDef_1474 : A 0 (e + M) 23 (E 2 (ack (0 + 6) (e + M + 19))) := by
    rw [← abs_le_lem_1444 1 1]; exact A.CoreArithmeticNs3744 artin_galois_eq_lem_2998 (A.abelian_heights_eq_lem_14 artin_galois_eq_lem_2998 le_rfl)
  exact (down g M N e _ V V' convexMeasureDef_642 l1 d1 (A.matrix_linear_mem_of_mvpoly_poly_lem_134 artin_galois_eq_lem_2998) (h_step_hyp_48714.mono (k' := 23)) core_arithmetic_le_lem_5742.mono coreArithmeticDef_1180 hV s1 s2 witt_subspace_eq_lem_3180 he (k.mono artinGaloisDef_1474)).mono
    (A.abelian_heights_eq_lem_14 artin_galois_eq_lem_2998 le_rfl).mono

theorem top : IsMatrixLinearEqPred862 := by
  intro key lv par down artin_galois_eq_lem_7748 matrix_linear_eq_lem_11058 g M hM hd
  obtain ⟨bM, polynomialRingsDef_390⟩ := core_arithmetic_le_lem_6266 hM hd
  obtain ⟨convexMeasureDef_642, eq, -⟩ := matrix_linear_eq_lem_11058.1 g M 0 hM hd
  have mvpoly_poly_eq_lem_1986 : E 1 M ≤ ackermannBound M := (submodule_le_lem_128 1 M).trans (ack_le_ack le_rfl (by omega))
  have t := artin_galois_eq_lem_7748 g M _ (fun e => ack 6 (e + M + 40)) convexMeasureDef_642 eq ((bM.E 1).mono mvpoly_poly_eq_lem_1986)
    ((matrix_linear_prop_of_surj_lem_4 bM (Le.pow (Le.coreArithmeticDef_56 le_rfl) (Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 polynomialRingsDef_390)))).trans mvpoly_poly_eq_lem_1986)
    (fun a b h => ack_le_ack le_rfl (by omega)) (fun x => le_trans (by omega) (lt_ack_right 6 _).le)
    (core_arithmetic_prop_lem_934 key lv par down matrix_linear_eq_lem_11058 hM hd)
  intro Γ hΓ V hV δ hc
  obtain ⟨a, b, c⟩ := matrix_linear_eq_lem_11058.2 g M _ convexMeasureDef_642 t Γ hΓ V hV δ hc
  have n : ((fun e => E 1 (ack 6 (e + M + 40)))^[ackermannBound M + 2] (δ + ackermannBound M + 1)) ^ 2 ≤ ack 8 (δ + M) := by
    have mk : M ≤ ackermannBound M := (core_arithmetic_le_lem_4468 1 M).trans mvpoly_poly_eq_lem_1986
    have it : ∀ y, ContainsSpecialLinear y → M ≤ y → ∀ n, A 1 y (5 * n) ((fun e => E 1 (ack 6 (e + M + 40)))^[n] y) := fun y h_eq_hyp_7280 my n => by
      induction n with
      | zero => exact A.coreArithmeticDef_56 le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact A.CoreArithmeticNs3744 h_eq_hyp_7280 (A.linearRecurrenceDef h_eq_hyp_7280 (Le.add (Le.add (Le.coreArithmeticDef_56 ih) (Le.coreArithmeticDef_56 (A.coreArithmeticDef_56 my))) Le.abelian_heights_le_lem_14)).core_arithmetic_le_lem_54
    have my : M ≤ δ + ackermannBound M + 1 := mk.trans ((Nat.le_add_left _ δ).trans (Nat.le_succ _))
    have h1 := A.linearRecurrenceDef (bM.mono my) (Le.pow (Le.coreArithmeticDef_56 (it _ (bM.mono my) my (ackermannBound M + 2))) (Le.abelian_heights_le_lem_14 (a := 2)))
    refine h1.trans ?_
    have artin_galois_eq_lem_2998 : ContainsSpecialLinear (δ + M) := bM.mono (Nat.le_add_left _ _)
    have h_step_hyp_41234 : A 0 (δ + M) 3 (ackermannBound M) := (A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.coreArithmeticDef_56 (A.coreArithmeticDef_56 (Nat.le_add_left M δ))) Le.abelian_heights_le_lem_14)).core_arithmetic_le_lem_54
    have h2 : A 0 (δ + M) 5 (δ + ackermannBound M + 1 + (5 * (ackermannBound M + 2) + 2)) :=
      A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.add (Le.add (Le.coreArithmeticDef_56 (A.coreArithmeticDef_56 (Nat.le_add_right δ M))) (Le.coreArithmeticDef_56 h_step_hyp_41234)) Le.abelian_heights_le_lem_14)
        (Le.add (Le.mul Le.abelian_heights_le_lem_14 (Le.add (Le.coreArithmeticDef_56 h_step_hyp_41234) Le.abelian_heights_le_lem_14)) Le.abelian_heights_le_lem_14))
    generalize δ + ackermannBound M + 1 + (5 * (ackermannBound M + 2) + 2) = z at h2 ⊢
    obtain ⟨w, hw⟩ : ∃ w, δ + M = w + 1 + 1 := ⟨δ + M - 2, by have : 65536 ≤ δ + M := artin_galois_eq_lem_2998; omega⟩
    rw [hw] at h2 ⊢
    refine core_arithmetic_le_lem_980 7 (h2.trans ((ack_le_ack (show 0 + 6 ≤ 7 by norm_num) le_rfl).trans (core_arithmetic_le_lem_980 7 ?_)))
    exact le_trans (by omega) (add_lt_ack (7 + 1) w).le
  refine ⟨a, b.trans n, fun W hW x => ?_⟩
  obtain ⟨e', P, p1, p2⟩ := c W hW x
  exact ⟨e', P, p1.trans (Nat.cast_le.2 n), p2⟩

end CoreArithmeticNs1418.U
