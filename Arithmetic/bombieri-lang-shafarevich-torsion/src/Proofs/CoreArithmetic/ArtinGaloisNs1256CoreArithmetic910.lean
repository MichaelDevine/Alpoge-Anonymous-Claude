module
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinear1596
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

namespace Arithmetic2.ArtinGaloisNs1256
open Arithmetic2.V.EffectiveForm

def coreArithmeticDef_910 : ℕ → ℕ := fun b => (b + 2) ^ (b + 2)

theorem computable_eq_lem_1018 : CoreArithmeticNs3170 coreArithmeticDef_910 :=
  ⟨fun a b h => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)),
    fun _ => le_rfl⟩

theorem computable_eq_lem_1004 : Computable coreArithmeticDef_910 := by
  have deriv_coeff_nat_deg_le_lem_6 : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have matrix_linear_le_lem_250 : Primrec fun b : ℕ => b + 2 := Primrec.nat_add.comp Primrec.id (Primrec.const 2)
  exact (deriv_coeff_nat_deg_le_lem_6.comp matrix_linear_le_lem_250 matrix_linear_le_lem_250).to_comp

theorem computable_eq_lem_204 (h : IsComputableEqPred2) : Computable matrixLinearDef_1368 := by
  have hi : ∀ i, Computable (jump^[i] coreArithmeticDef_910) := fun i => by
    induction i with
    | zero => exact computable_eq_lem_1004
    | succ i ih => rw [Function.iterate_succ_apply']; exact h _ ih
  exact hi 6

theorem core_arithmetic_le_lem_5050 : matrixLinearDef_1368 = jump (jump (jump^[4] coreArithmeticDef_910)) := by
  change jump^[4 + 1 + 1] coreArithmeticDef_910 = _
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']

theorem abs_le_lem_322 (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (n + b) := by
  induction n with
  | zero => simpa using (lt_ack_right _ _).le
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right m ih

theorem combinatorics_graph_le_lem_2290 {m : ℕ} (hm : 3 ≤ m) (x : ℕ) : 8 * 2 ^ x ≤ ack m x + 3 := by
  have h := ack_mono_left x hm
  have h₀ : 0 < 2 ^ x := Nat.two_pow_pos x
  simp only [ack_three, pow_add] at h
  omega

theorem combinatorics_graph_le_lem_828 {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (b : ℕ) :
    jump G b ≤ (ack (m + 1))^[5] b := by
  have iter : ∀ n, G^[n] b ≤ ack (m + 1) (5 * n + b) := fun n => by
    refine le_trans (((ack_mono_right m).iterate 5).le_iterate_of_le hG n b) ?_
    rw [← Function.iterate_mul]
    exact abs_le_lem_322 m _ b
  have mono := ack_mono_right (m + 1)
  have h₁ : b + 6 ≤ ack (m + 1) b := by have := add_add_one_le_ack (m + 1) b; omega
  have h₂ : 5 * 99 + b ≤ ack (m + 1) (ack (m + 1) b) := by
    have h₃ := combinatorics_graph_le_lem_2290 (m := m + 1) (by omega) (b + 6)
    have h₄ : b < 2 ^ b := Nat.lt_two_pow_self
    have h₅ := mono h₁
    rw [pow_add] at h₃
    omega
  have h₆ := (iter 99).trans (mono h₂)
  have h₇ : b ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) b)) :=
    le_trans (by omega) (lt_ack_right (m + 1) (ack (m + 1) (ack (m + 1) b))).le
  refine (iter _).trans (mono ?_)
  change _ ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) (ack (m + 1) b)))
  generalize ack (m + 1) (ack (m + 1) (ack (m + 1) b)) = M at h₆ h₇ ⊢
  have h₈ := combinatorics_graph_le_lem_2290 (m := m + 1) (by omega) M
  have h₉ : M < 2 ^ M := Nat.lt_two_pow_self
  omega

theorem abs_le_lem_224 {G : ℕ → ℕ} (hG : ∀ b, G b ≤ (ack 4)^[5] b) (i b : ℕ) : jump^[i] G b ≤ (ack (4 + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact combinatorics_graph_le_lem_828 (by omega) ih b

theorem core_arithmetic_le_lem_4230 (n : ℕ) : ack 3 n + 3 = 2 ^ (n + 3) := by
  have h : 2 ^ 3 ≤ 2 ^ (n + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [ack_three]
  norm_num at h
  omega

theorem core_arithmetic_le_lem_1762 (b : ℕ) : coreArithmeticDef_910 b ≤ (ack 4)^[5] b := by
  have hx : b + 2 < 2 ^ (b + 2) := Nat.lt_two_pow_self
  have h₁ : coreArithmeticDef_910 b ≤ 2 ^ 2 ^ (2 * b + 4) :=
    calc (b + 2) ^ (b + 2) ≤ (2 ^ (b + 2)) ^ (b + 2) := Nat.pow_le_pow_left hx.le _
      _ = 2 ^ ((b + 2) * (b + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ 2 ^ (2 * b + 4) := Nat.pow_le_pow_right (by norm_num) <|
        calc (b + 2) * (b + 2) ≤ 2 ^ (b + 2) * 2 ^ (b + 2) := Nat.mul_le_mul hx.le hx.le
          _ = 2 ^ (2 * b + 4) := by rw [← pow_add]; ring_nf
  have h₂ : 2 ^ 2 ^ (2 * b + 4) = ack 3 (ack 3 (2 * b + 1)) + 3 := by
    rw [core_arithmetic_le_lem_4230, core_arithmetic_le_lem_4230]
  have h₃ : ack 3 (ack 3 (2 * b + 1)) ≤ ack 4 (2 * b + 3) := by
    have h := abs_le_lem_322 3 2 (2 * b + 1)
    rw [show 2 + (2 * b + 1) = 2 * b + 3 by ring] at h
    exact h
  have h₄ : ack 4 (2 * b + 3) + 3 ≤ ack 4 (2 * b + 4) := by
    have h : ack 4 (2 * b + 4) = ack 3 (ack 4 (2 * b + 3)) := ack_succ_succ 3 (2 * b + 3)
    have h' := add_add_one_le_ack 3 (ack 4 (2 * b + 3))
    omega
  have h₅ : 2 * b + 4 ≤ ack 4 b := by
    have h := core_arithmetic_le_lem_4230 b
    have h' : ack 3 b ≤ ack 4 b := ack_mono_left b (by norm_num)
    have hb : b < 2 ^ b := Nat.lt_two_pow_self
    have e : 2 ^ (b + 3) = 2 ^ b * 8 := by rw [pow_add]; norm_num
    omega
  have h₆ : ack 4 (ack 4 b) ≤ (ack 4)^[5] b :=
    calc ack 4 (ack 4 b) = (ack 4)^[2] b := rfl
      _ ≤ (ack 4)^[2] ((ack 4)^[3] b) :=
        (ack_mono_right 4).iterate 2 (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 4 x).le) 3 b)
      _ = (ack 4)^[5] b := by rw [← Function.iterate_add_apply]
  have h₇ := ack_mono_right 4 h₅
  omega

theorem core_arithmetic_le_lem_2462 (g : ℕ) : matrixLinearDef_1368 g ≤ ack 11 (g + 5) := by
  rw [Nat.add_comm]
  exact (abs_le_lem_224 core_arithmetic_le_lem_1762 6 g).trans (abs_le_lem_322 10 5 g)

theorem witt_subspace_prop_of_witt_mvpoly_lem_78 (polynomial_rings_eq_lem_4540 : MvpolyPolyCoeffStruct34) (tot_deg_eq_lem_10 : PolynomialRingsNs2084) (polynomial_rings_eq_lem_3448 : IsMvpolyPolyMatrixExistsPred72)
    (polynomial_rings_eq_lem_2184 : IsMatrixLinearEqPred712) (matrix_linear_eq_lem_614 : IsMatrixLinearEqPred1420) (core_arithmetic_eq_lem_8336 : IsMatrixLinearEqPred1172)
    (matrix_linear_eq_lem_13584 : IsMatrixLinearEqPred696) (polynomial_rings_eq_lem_6148 : IsMatrixLinearEqPred2002) (matrix_linear_eq_lem_10420 : IsMatrixLinearEqPred688)
    (matrix_linear_eq_lem_10772 : IsMatrixLinearEqPred1786) (matrix_linear_eq_lem_6170 : IsMatrixLinearEqPred1302) (matrix_linear_le_lem_2056 : PolynomialRingsNs1178) (polynomial_rings_eq_lem_4352 : IsMatrixLinearEqPred2008)
    (polynomial_rings_eq_lem_5158 : IsMatrixLinearEqPred570) (matrix_linear_eq_lem_10768 : IsMatrixLinearEqPred324) (det_ne_zero_lem_182 : IsMatrixLinearEqPred1614)
    (artin_galois_eq_lem_2308 : ArtinGaloisNs198) (polynomial_rings_eq_lem_3884 : IsMatrixLinearEqPred670) (artin_galois_eq_lem_6966 : IsMatrixLinearEqPred1808)
    (artin_galois_eq_lem_10020 : IsMatrixLinearEqPred2012) (artin_galois_eq_lem_6252 : ArtinGaloisNs1072) (polynomial_rings_eq_lem_2464 : IsMatrixLinearEqPred24)
    (polynomial_rings_eq_lem_6824 : IsMatrixLinearEqPred640) (coeff_eq_lem_128 : IsMatrixLinearEqPred1624) (mvpoly_poly_eq_lem_1840 : IsMvpolyPolyDerivIffPred6)
    (mvpoly_poly_ne_zero_lem_314 : IsMvpolyPolySubmoduleExistsPred16) (mvpoly_poly_eq_lem_48 : MvpolyPolyLinIndepStruct4) (matrix_linear_eq_lem_3614 : IsMatrixLinearEqPred196)
    (matrix_linear_eq_lem_2118 : IsMatrixLinearEqPred890) (artin_galois_eq_lem_3874 : IsMatrixLinearEqPred2006) (combinatorics_graph_eq_lem_3594 : IsMatrixLinearEqPred1744)
    (polynomial_rings_eq_lem_5526 : IsMatrixLinearEqPred384) (size : ∀ G G', CoreArithmeticNs78 3 G G' → PolynomialRingsNs10.CoreArithmeticNs134 G')
    (artin_galois_eq_lem_1552 : PolynomialRingsNs10.IsArtinGaloisEqPred1960) (linear_recurrence_eq_lem_118 : IsComputableEqPred2) : PolynomialRingsNs54 := by
  have h_step_hyp_39158 : IsMvpolyPolyMatrixLePred2 := matrix_linear_eq_lem_614 (polynomial_rings_eq_lem_2184 polynomial_rings_eq_lem_4540 tot_deg_eq_lem_10 polynomial_rings_eq_lem_3448)
  have h₀ : CoreArithmeticNs3170 coreArithmeticDef_910 := computable_eq_lem_1018
  have key : ∀ S, CoreArithmeticNs3170 S → CoreArithmeticNs3494 S ConvexMeasureNs2232 → CoreArithmeticNs3494 S CombinatoricsGraphDegreesNs → CoreArithmeticNs3494 S IsSumExistsPred100 →
      CoreArithmeticNs3494 (jump (jump S)) fun G => ConvexMeasureNs2232 G ∧ PolynomialRingsNs100 G ∧ SchemesCurvesNs112 G := by
    intro S hS sizes degrees h_step_hyp_16584
    have step : ∀ {Q : (ℕ → ℕ) → Prop} (i : ℕ), (∀ G', Lift (S^[99 ^ i]) G' → Q G') →
        CoreArithmeticNs3494 (S^[99 ^ (i + 1)]) Q := fun i h G' hG' => h G' (hS.core_arithmetic_le_lem_572 i hG')
    have core_arithmetic_eq_lem_4396 : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ} (i : ℕ), CoreArithmeticNs3494 (S^[99 ^ j]) A → j ≤ i → A (S^[99 ^ i]) :=
      fun i h hji => h _ fun b => hS.discr_log_abs_le_lem_54 hji b
    have up : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ} (i : ℕ), CoreArithmeticNs3494 (S^[99 ^ j]) A → j ≤ i → CoreArithmeticNs3494 (S^[99 ^ i]) A :=
      fun i h hji G hG => h G fun b => (hS.discr_log_abs_le_lem_54 hji b).trans (hG b)
    have h_step_hyp_29448 : CoreArithmeticNs3494 (S^[99 ^ 0]) ConvexMeasureNs2232 := fun G hG => sizes G fun b => by simpa using hG b
    have h_step_hyp_41376 : CoreArithmeticNs3494 (S^[99 ^ 0]) CombinatoricsGraphDegreesNs := fun G hG => degrees G fun b => by simpa using hG b
    have h_step_hyp_50704 : CoreArithmeticNs3494 (S^[99 ^ 0]) IsSumExistsPred100 := fun G hG =>
      h_step_hyp_16584 G fun b => by simpa using hG b
    have h_step_hyp_21824 : CoreArithmeticNs3494 (S^[99 ^ 1]) fun G => IsMvpolyPolyMatrixExistsPred90 G fun Λ _ => IsField Λ :=
      step 0 fun G' h => matrix_linear_eq_lem_13584 h_step_hyp_39158 _ G' h (core_arithmetic_eq_lem_4396 0 h_step_hyp_41376 le_rfl)
    have solve : CoreArithmeticNs3494 (S^[99 ^ 1]) IsMvpolyPolyMatrixExistsPred :=
      step 0 fun G' h => matrix_linear_eq_lem_10772 h_step_hyp_39158 _ G' h (core_arithmetic_eq_lem_4396 0 h_step_hyp_41376 le_rfl)
    have saturation : CoreArithmeticNs3494 (S^[99 ^ 1]) MvpolyPolyCardStruct :=
      step 0 fun G' h => matrix_linear_le_lem_2056 h_step_hyp_39158 _ G' h (core_arithmetic_eq_lem_4396 0 h_step_hyp_41376 le_rfl)
    have h_step_hyp_18078 : CoreArithmeticNs3494 (S^[99 ^ 1]) IsMvpolyPolyIdealExistsPred18 :=
      step 0 fun G' h => matrix_linear_eq_lem_10768 h_step_hyp_39158 _ G' h (core_arithmetic_eq_lem_4396 0 h_step_hyp_41376 le_rfl)
    have h_step_hyp_35890 : CoreArithmeticNs3494 (S^[99 ^ 1]) IsSumExistsPred88 := step 0 fun G' h =>
      combinatorics_graph_eq_lem_3594 _ G' h (core_arithmetic_eq_lem_4396 0 h_step_hyp_29448 le_rfl).1.2.1 (core_arithmetic_eq_lem_4396 0 h_step_hyp_29448 le_rfl).1.2.2.2.1
    have h_step_hyp_32042 : CoreArithmeticNs3494 (S^[99 ^ 1]) IsMvpolyPolyLePred6 := step 0 fun G' h => polynomial_rings_eq_lem_5526 _ G' h
    have core_arithmetic_eq_lem_4178 : CoreArithmeticNs3494 (S^[99 ^ 2]) IsConvexMeasureExistsPred10 := step 1 fun G' h =>
      artin_galois_eq_lem_2308 _ G' h (core_arithmetic_eq_lem_4396 1 h_step_hyp_29448 (by norm_num)) (core_arithmetic_eq_lem_4396 1 h_step_hyp_50704 (by norm_num))
        (core_arithmetic_eq_lem_4396 1 h_step_hyp_35890 le_rfl) (core_arithmetic_eq_lem_4396 1 h_step_hyp_32042 le_rfl)
    have mvpolyPolyDef_1202 : CoreArithmeticNs3494 (S^[99 ^ 1]) SchemesCurvesNs798 :=
      step 0 fun G' h => artin_galois_eq_lem_6966 _ G' h (core_arithmetic_eq_lem_4396 0 h_step_hyp_29448 le_rfl)
    have artin_galois_eq_lem_7590 : CoreArithmeticNs3494 (S^[99 ^ 2]) IsMvpolyPolyMatrixExistsPred2 :=
      step 1 fun G' h => polynomial_rings_eq_lem_6148 _ G' h (core_arithmetic_eq_lem_4396 1 h_step_hyp_21824 le_rfl)
    have prop_fld_1726 : CoreArithmeticNs3494 (S^[99 ^ 2]) IsMvpolyPolyIdealExistsPred64 := step 1 fun G' h => matrix_linear_eq_lem_6170 _ G' h (core_arithmetic_eq_lem_4396 1 solve le_rfl)
    have syzygies : CoreArithmeticNs3494 (S^[99 ^ 3]) IsMatrixLinearEqPred294 :=
      step 2 fun G' h => matrix_linear_eq_lem_10420 _ G' h (core_arithmetic_eq_lem_4396 2 h_step_hyp_21824 (by norm_num)) (core_arithmetic_eq_lem_4396 2 artin_galois_eq_lem_7590 le_rfl)
    have h_step_hyp_50256 : CoreArithmeticNs3494 (S^[99 ^ 3]) IsMvpolyPolyIrredNeZeroPred2 :=
      step 2 fun G' h => polynomial_rings_eq_lem_6824 _ G' h (core_arithmetic_eq_lem_4396 2 prop_fld_1726 le_rfl)
    have h_step_hyp_51540 : CoreArithmeticNs3494 (S^[99 ^ 4]) IsMvpolyPolyIdealExistsPred10 :=
      step 3 fun G' h => polynomial_rings_eq_lem_4352 _ G' h (core_arithmetic_eq_lem_4396 3 syzygies le_rfl)
    have regular : CoreArithmeticNs3494 (S^[99 ^ 5]) Regular2 :=
      step 4 fun G' h => polynomial_rings_eq_lem_5158 _ G' h (core_arithmetic_eq_lem_4396 4 h_step_hyp_51540 le_rfl) (core_arithmetic_eq_lem_4396 4 solve (by norm_num))
    have artin_galois_iff_of_mvpoly_poly_lem_72 : CoreArithmeticNs3494 (S^[99 ^ 5]) WittSubspaceNs1084 := step 4 fun G' h => det_ne_zero_lem_182 _ G' h (core_arithmetic_eq_lem_4396 4 h_step_hyp_51540 le_rfl)
    have linear : CoreArithmeticNs3494 (S^[99 ^ 5]) PolynomialRingsNs100 := fun G hG =>
      ⟨up 5 syzygies (by norm_num) G hG, up 5 artin_galois_eq_lem_7590 (by norm_num) G hG, up 5 solve (by norm_num) G hG,
        up 5 prop_fld_1726 (by norm_num) G hG, up 5 saturation (by norm_num) G hG, up 5 h_step_hyp_51540 (by norm_num) G hG,
        regular G hG, up 5 h_step_hyp_18078 (by norm_num) G hG, artin_galois_iff_of_mvpoly_poly_lem_72 G hG⟩
    have relations : CoreArithmeticNs3494 (S^[99 ^ 6]) CoreArithmeticNs58 :=
      step 5 fun G' h => polynomial_rings_eq_lem_3884 _ G' h (core_arithmetic_eq_lem_4396 5 linear le_rfl) (core_arithmetic_eq_lem_4396 5 core_arithmetic_eq_lem_4178 (by norm_num))
    have convexMeasureDef_638 : CoreArithmeticNs3494 (S^[99 ^ 7]) ConvexMeasureNs34 := step 6 fun G' h =>
      artin_galois_eq_lem_10020 _ G' h (core_arithmetic_eq_lem_4396 6 linear (by norm_num)) (core_arithmetic_eq_lem_4396 6 relations le_rfl) (core_arithmetic_eq_lem_4396 6 mvpolyPolyDef_1202 (by norm_num))
    have kernel : CoreArithmeticNs3494 (S^[99 ^ 7]) IsMvpolyPolySumExistsPred2 := step 6 fun G' h =>
      artin_galois_eq_lem_6252 _ G' h (core_arithmetic_eq_lem_4396 6 linear (by norm_num)) (core_arithmetic_eq_lem_4396 6 relations le_rfl) (core_arithmetic_eq_lem_4396 6 mvpolyPolyDef_1202 (by norm_num))
    have h_step_hyp_47500 : CoreArithmeticNs3494 (S^[99 ^ 7]) IsMatrixLinearNeZeroPred40 := step 6 fun G' h =>
      polynomial_rings_eq_lem_2464 _ G' h (core_arithmetic_eq_lem_4396 6 linear (by norm_num)) (core_arithmetic_eq_lem_4396 6 relations le_rfl)
    have h_step_hyp_45694 : CoreArithmeticNs3494 (S^[99 ^ 8]) IsMvpolyPolyPrimeNeZeroPred4 := step 7 fun G' h =>
      coeff_eq_lem_128 _ G' h (core_arithmetic_eq_lem_4396 7 h_step_hyp_29448 (by norm_num)) (core_arithmetic_eq_lem_4396 7 linear (by norm_num))
        (core_arithmetic_eq_lem_4396 7 core_arithmetic_eq_lem_4178 (by norm_num)) (core_arithmetic_eq_lem_4396 7 relations (by norm_num)) (core_arithmetic_eq_lem_4396 7 convexMeasureDef_638 le_rfl)
        (core_arithmetic_eq_lem_4396 7 h_step_hyp_50256 (by norm_num))
    have h_step_hyp_19750 : CoreArithmeticNs3494 (S^[99 ^ 8]) IsMvpolyPolySubmoduleExistsPred2 := step 7 fun G' h =>
      matrix_linear_eq_lem_3614 mvpoly_poly_eq_lem_1840 _ G' h (core_arithmetic_eq_lem_4396 7 h_step_hyp_29448 (by norm_num)) (core_arithmetic_eq_lem_4396 7 kernel le_rfl)
    have below : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ}, CoreArithmeticNs3494 (S^[99 ^ j]) A → j ≤ 99 → A (jump S) :=
      fun h hj => h _ fun b => hS.core_arithmetic_le_lem_926 hj b
    have closure : CoreArithmeticNs3494 (jump (jump S)) ArtinGaloisNs8 := fun G hG =>
      matrix_linear_eq_lem_2118 mvpoly_poly_ne_zero_lem_314 mvpoly_poly_eq_lem_48 (jump S) G ⟨hS.jump, hG⟩ (below h_step_hyp_29448 (by norm_num))
        (below core_arithmetic_eq_lem_4178 (by norm_num)) (below h_step_hyp_19750 (by norm_num))
    have top : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ}, CoreArithmeticNs3494 (S^[99 ^ j]) A → j ≤ 99 → CoreArithmeticNs3494 (jump (jump S)) A :=
      fun h hj G hG => h G fun b => ((hS.core_arithmetic_le_lem_926 hj b).trans (hS.jump.core_arithmetic_le_lem_3312 b)).trans (hG b)
    exact fun G hG => ⟨top h_step_hyp_29448 (by norm_num) G hG, top linear (by norm_num) G hG,
      ⟨top relations (by norm_num) G hG, top convexMeasureDef_638 (by norm_num) G hG, top kernel (by norm_num) G hG,
        top h_step_hyp_47500 (by norm_num) G hG, top h_step_hyp_45694 (by norm_num) G hG, closure G hG⟩⟩
  have h_eq_hyp_5922 := size coreArithmeticDef_910 (jump^[3] coreArithmeticDef_910) ⟨h₀, fun _ => le_rfl⟩
  have sizes : CoreArithmeticNs3494 (jump^[4] coreArithmeticDef_910) ConvexMeasureNs2232 := fun G hG => by
    refine ⟨size coreArithmeticDef_910 G ⟨h₀, fun b => (h₀.core_arithmetic_le_lem_2706 3 1 b).trans (hG b)⟩,
      artin_galois_eq_lem_1552 (jump^[3] coreArithmeticDef_910) G ⟨h₀.abs_le_lem_2052 3, fun b => ?_⟩ h_eq_hyp_5922.1 h_eq_hyp_5922.2.2.2.1⟩
    rw [Function.iterate_one, ← Function.iterate_succ_apply' jump 3 coreArithmeticDef_910]
    exact hG b
  have degrees : CoreArithmeticNs3494 (jump^[4] coreArithmeticDef_910) CombinatoricsGraphDegreesNs := fun G hG =>
    core_arithmetic_eq_lem_8336 (jump^[3] coreArithmeticDef_910) G ⟨h₀.abs_le_lem_2052 3, fun b => by
      rw [Function.iterate_one, ← Function.iterate_succ_apply' jump 3 coreArithmeticDef_910]
      exact hG b⟩
  have h_step_hyp_16584 : CoreArithmeticNs3494 (jump^[4] coreArithmeticDef_910) IsSumExistsPred100 := fun G hG =>
    artin_galois_eq_lem_3874 (jump^[3] coreArithmeticDef_910) G ⟨h₀.abs_le_lem_2052 3, fun b => by
      rw [Function.iterate_one, ← Function.iterate_succ_apply' jump 3 coreArithmeticDef_910]
      exact hG b⟩ h_eq_hyp_5922.1 h_eq_hyp_5922.2.2.2.1
  refine ⟨h_step_hyp_39158, ?_, computable_eq_lem_204 linear_recurrence_eq_lem_118, core_arithmetic_le_lem_2462, ?_⟩ <;> rw [core_arithmetic_le_lem_5050]
  · exact (h₀.abs_le_lem_2052 4).jump.jump
  · exact key _ (h₀.abs_le_lem_2052 4) sizes degrees h_step_hyp_16584

end Arithmetic2.ArtinGaloisNs1256
