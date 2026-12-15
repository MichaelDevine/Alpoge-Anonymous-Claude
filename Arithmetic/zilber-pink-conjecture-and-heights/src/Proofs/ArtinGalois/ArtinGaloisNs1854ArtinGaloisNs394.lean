import Proofs.ArtinGalois.ArtinGaloisNs2080CoreArithmeticNs2466
import Proofs.PolynomialRings.PolynomialRingsNs1080AbsLe828
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs228DetMatrixSum

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ArtinGaloisNs2080.ArtinGaloisNs1854
open ArtinGaloisNs2270
def ArtinGaloisNs394 (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c
variable {c c' : ℕ} {f g : ℕ → ℕ}
theorem ArtinGaloisNs394.const (n : ℕ) : ArtinGaloisNs394 n fun _ => n := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem ArtinGaloisNs394.polynomial_rings_eq_lem_6 : ArtinGaloisNs394 1 fun X => X := fun _ _ => (pow_one _).ge
theorem ArtinGaloisNs394.mul (h : ArtinGaloisNs394 c f) (h' : ArtinGaloisNs394 c' g) : ArtinGaloisNs394 (c + c') fun X => f X * g X := fun X l =>
  (Nat.mul_le_mul (h X l) (h' X l)).trans_eq (pow_add ..).symm
theorem ArtinGaloisNs394.add (h : ArtinGaloisNs394 c f) (h' : ArtinGaloisNs394 c' g) : ArtinGaloisNs394 (c + c' + 1) fun X => f X + g X := fun X l => by
  have u := (h X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c'))
  have v := (h' X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left c' c))
  rw [pow_succ]; nlinarith
theorem ArtinGaloisNs394.pow (h : ArtinGaloisNs394 c f) (n : ℕ) : ArtinGaloisNs394 (c * n) fun X => f X ^ n := fun X l => pow_mul X c n ▸ Nat.pow_le_pow_left (h X l) n
variable {R a n r N e : ℕ} (abs_lt_lem_418 : ContainsSpecialLinear R)
include abs_lt_lem_418
theorem abelian_heights_le_lem_14 (ha : a ≤ A 9 R) (hn : n ≤ R) (hr : r ≤ R) (hN : N ≤ R) (he : e ≤ A 9 R) : ∃ c ≤ A 40 R, ArtinGaloisNs394 c fun M =>
    (a * (n + 2).factorial + M) * (((M + 2 + 1) * n + 1) * (4 * r + 1) * (M + 1) ^ N + 1) * (((M + 2 + 1) * n + e + 9) * (2 * M) + 1) := by
  constructor; constructor; swap
  · repeat' with_reducible first | exact ArtinGaloisNs394.const _ | exact ArtinGaloisNs394.polynomial_rings_eq_lem_6 | apply ArtinGaloisNs394.add | apply ArtinGaloisNs394.mul | apply ArtinGaloisNs394.pow
  repeat' first | exact IsIdealAbsExistsPred ‹_› | exact up ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply ad abs_lt_lem_418 | apply core_arithmetic_le_lem_90 abs_lt_lem_418 | apply tensorPower abs_lt_lem_418 | apply linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
theorem polynomial_rings_eq_lem_3770 (ha : a ≤ R) (hn : n ≤ R) : (a * (R + 1) ^ n) ^ (1 + (2 * R + 1) * n + 1 + 1) ≤ A 9 R ∧ 1 + (2 * R + 1) * n + 1 + 1 + 1 ≤ A 9 R := by
  have : R ≤ R := le_rfl
  constructor <;> repeat' first | exact IsIdealAbsExistsPred ‹_› | exact up ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply ad abs_lt_lem_418 | apply core_arithmetic_le_lem_90 abs_lt_lem_418 | apply tensorPower abs_lt_lem_418 | apply linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
end PureShimuraBounds.ArtinGaloisNs2080.ArtinGaloisNs1854

namespace PureShimura.ArtinGaloisNs2080.CombinatoricsGraphNs228
open Matrix PureShimura.N PureShimura.N.MatrixLinearNs1030 MatrixLinearNs2372.CurveReduction
open Finsupp (degree single)
section
variable {k : IntermediateField ℚ ℂ} {D d e m r δ : ℕ} {A ι : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} {R : MatrixLinearNs1698 A N} {G : ι → A}
theorem sum_eq_lem_694 (h : ∀ i, ConvexMeasureNs1494 k R δ m (D ^ e) (G i)) (h0 : 0 < D) (h1 : 0 < δ) (h2 : 2 ^ m ∣ D) (s : Finset ι) :
    ConvexMeasureNs1494 k R δ m (D ^ ((e + 1) * s.card)) (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact core_arithmetic_prop_lem_2660
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_comm (G _)]; exact ih.mul (h i) h0 h1 h2
theorem mvpoly_poly_card_prop_lem_8 [Fintype ι] {P : MvPolynomial ι ℂ} (p : P.totalDegree ≤ r) (q : ∀ ν, ArtinGaloisNs818 k d (P.coeff ν))
    (a : d * (r + 1) ^ Fintype.card ι ∣ D) (h0 : 0 < D) (h1 : 0 < δ) (h2 : 2 ^ m ∣ D) (h : ∀ i, ConvexMeasureNs1494 k R δ m D (G i)) :
    ConvexMeasureNs1494 k R δ m (D ^ (1 + (2 * r + 1) * Fintype.card ι + 1 + 1)) (MvPolynomial.aeval G P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', pow_succ]
  refine sum_eq_lem_1000 (fun ν hν => ConvexMeasureNs1494.mul (linear_recurrence_prop_of_nat_deg_lem ((q ν).up ((dvd_of_mul_right_dvd a).trans (by simp)) (by positivity)))
    (sum_eq_lem_694 (fun i => ?_) h0 h1 h2 _) h0 h1 h2) ((PureShimuraBounds.PolynomialRingsNs1080.card_supp_le_of_tot_deg_lem_2 p).trans (Nat.le_of_dvd h0 (dvd_of_mul_left_dvd a)))
  exact (ConvexMeasureNs1494.pow (e := 1) ((pow_one D).symm ▸ h i) h0 h1 h2 _).le h0 h1 (Nat.mul_le_mul_left 2 (PureShimuraBounds.PolynomialRingsNs1080.matrix_card_le_lem_2 p hν i))
end

theorem artin_galois_eq_lem_1798 : PureShimuraBounds.ArtinGaloisNs2080.IsMvpolyPolyCoeffEqPred2 := by
  intro A _ _ N R ι _ n G b b' P Q l Λ k submoduleAbsDef_18 d abs_lt_lem_418 matrix_le_lem_204 cd d0 derivDef_48 dg h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98
  haveI := matrix_le_lem_204.1
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J : ι → Fin n → ℂ, ∀ t r, R.ev (MvPolynomial.aeval G (Q t r)) = J t r := ⟨_, fun _ _ => rfl⟩
  obtain ⟨D₀, e, s0, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, s1, s2, witt_subspace_eq_lem_2272⟩ : ∃ D₀ e, 0 < D₀ ∧ D₀ ≤ PureShimuraBounds.A 9 submoduleAbsDef_18 ∧ e + 1 ≤ PureShimuraBounds.A 9 submoduleAbsDef_18 ∧ d ∣ D₀ ∧ (∀ t r, ArtinGaloisNs818 k D₀ (J t r)) ∧
      ∀ D δ m, D₀ ∣ D → 2 ^ m ∣ D → 0 < D → 0 < δ → (∀ t, ConvexMeasureNs1494 k R δ m D (G t)) → 0 < e ∧
        ConvexMeasureNs1494 k R δ m (D ^ e) (MvPolynomial.aeval G P) ∧ ∀ t r, ConvexMeasureNs1494 k R δ m (D ^ e) (MvPolynomial.aeval G (Q t r)) := by
    have u := PureShimuraBounds.ArtinGaloisNs2080.ArtinGaloisNs1854.polynomial_rings_eq_lem_3770 abs_lt_lem_418 derivDef_48 (show Fintype.card ι ≤ submoduleAbsDef_18 by omega)
    have v := dvd_pow_self (d * (submoduleAbsDef_18 + 1) ^ Fintype.card ι) (Nat.succ_ne_zero (1 + (2 * submoduleAbsDef_18 + 1) * Fintype.card ι + 1))
    refine ⟨_, _, by positivity, u.1, u.2, dvd_of_mul_right_dvd v, fun t r => ?_, fun D δ m a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 => ⟨Nat.succ_pos _,
      mvpoly_poly_card_prop_lem_8 dg.1 (fun ν => (h1 ν).1) (v.trans a1) a3 polynomial_rings_le_lem_1128 a2 polynomial_rings_le_lem_1056, fun t r =>
        mvpoly_poly_card_prop_lem_8 (dg.2 t r) (fun ν => (h1 ν).2 t r) (v.trans a1) a3 polynomial_rings_le_lem_1128 a2 polynomial_rings_le_lem_1056⟩⟩
    rw [← matrix_eq_zero_lem_168]
    exact coeff_iff_lem_68.1 (mvpoly_poly_card_prop_lem_8 (m := 0) (dg.2 t r) (fun ν => (h1 ν).2 t r) dvd_rfl (by positivity) one_pos (one_dvd _) fun i =>
      coeff_iff_lem_68.2 fun w hw => List.length_eq_zero_iff.1 (Nat.le_zero.1 hw) ▸ ArtinGaloisNs818.up (h4 i) (dvd_mul_right _ _) (by positivity)) [] le_rfl
  have witt_subspace_eq_lem_3180 : ArtinGaloisNs818 k D₀ l := ArtinGaloisNs818.up h2 s1 s0
  have witt_subspace_le_lem_560 : ∀ a, ArtinGaloisNs818 k D₀ (Λ a) := fun a => ArtinGaloisNs818.up (h3 a).1 s1 s0
  have core_arithmetic_eq_lem_5898 : ∀ a r, ArtinGaloisNs818 k D₀ (R.mvpoly_poly_ideal_eq_zero_lem_10 [a] (G (b r))) := fun a r => ArtinGaloisNs818.up ((h3 a).2 r) s1 s0
  have val_mem_lem_44 : ∀ t, ArtinGaloisNs818 k D₀ (R.ev (G t)) := fun t => ArtinGaloisNs818.up (h4 t) s1 s0
  obtain ⟨F, f1, f2⟩ : ∃ F : Option (ι × Fin n) → A, (∀ o, R.ev (F o) = 0 ∧ ∀ D δ m, D₀ ∣ D → 2 ^ m ∣ D → 2 ≤ D → 0 < δ →
      (∀ t, ConvexMeasureNs1494 k R δ m D (G t)) → ConvexMeasureNs1494 k R δ m (D ^ (e + 1)) (F o)) ∧ ∀ a t, R.d a (G t) = ∑ r, J t r • R.d a (G (b r)) +
        ∑ o : Option (Fin n), F (o.map (t, ·)) * R.d a (G (o.elim t b)) := by
    refine ⟨fun o => o.elim (1 - MvPolynomial.aeval G P) fun p => MvPolynomial.aeval G (Q p.1 p.2) - algebraMap ℂ A (J p.1 p.2),
      Option.rec ⟨by simp only [Option.elim, map_sub, map_one, h5, sub_self], fun D δ m a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 => ?x⟩
        fun p => ⟨(map_sub _ _ _).trans (sub_eq_zero.2 ((matrix_eq_zero_lem_168 _ _).trans (R.ev.commutes _).symm)), fun D δ m a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 => ?y⟩, fun a t => ?_⟩
    case x =>
      simp only [Option.elim, sub_eq_add_neg]
      exact (core_arithmetic_prop_lem_2660.le (by omega) polynomial_rings_le_lem_1128 e.zero_le).add (witt_subspace_eq_lem_2272 D δ m a1 a2 (by omega) polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056).2.1.mvpoly_poly_eq_lem_14 a3
    case y =>
      have u := witt_subspace_eq_lem_2272 D δ m a1 a2 (by omega) polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056
      simp only [Option.elim, sub_eq_add_neg]
      exact (u.2.2 _ _).add (linear_recurrence_prop_of_nat_deg_lem ((s2 _ _).up (a1.trans (dvd_pow_self D u.1.ne')) (by positivity))).mvpoly_poly_eq_lem_14 a3
    simp only [Fintype.sum_option, Option.map, Option.elim, sub_mul, Finset.sum_sub_distrib, ← core_arithmetic_eq_lem_23628, Algebra.smul_def]
    ring
  generalize e + 1 = e' at matrix_linear_ne_zero_lem_38 f1
  obtain ⟨c, c1, hc⟩ := PureShimuraBounds.ArtinGaloisNs2080.ArtinGaloisNs1854.abelian_heights_le_lem_14 abs_lt_lem_418 matrix_linear_mem_lem_1776 (show n ≤ submoduleAbsDef_18 by omega) matrix_le_lem_204.2.1 (show N ≤ submoduleAbsDef_18 by omega) matrix_linear_ne_zero_lem_38
  refine ⟨c, c1, fun M₀ => ?_⟩
  have m1 : M₀ ≤ M₀ + 2 ∧ 2 ≤ M₀ + 2 := by omega
  generalize M₀ + 2 = M at m1
  have n1 : ∀ D, D₀ ∣ D → 2 ≤ D → ∀ ν ∈ artin_galois_eq_lem_2998 N M, ∀ r s, ArtinGaloisNs818 k (D ^ (M + 2))
      (((l * prod_eq_lem_2 Λ ν) • (1 : CoreArithmeticNs1920 n ℂ) - of fun r s => J (b' r) s) r s) := fun D a1 a2 ν hν r s => by
    rw [Matrix.sub_apply, sub_eq_add_neg, Matrix.smul_apply, Matrix.one_apply]
    refine ArtinGaloisNs818.add (D := D ^ (M + 1)) ?_ ((s2 _ _).mvpoly_poly_eq_lem_14.up (a1.trans (dvd_pow_self D M.succ_ne_zero)) (by positivity)) a2
    split_ifs
    · rw [smul_eq_mul, mul_one, mul_comm]
      exact ((deg_le_lem_44 (fun a => (witt_subspace_le_lem_560 a).up a1 (by omega)) ν).le (by omega) (polynomial_rings_mem_lem_214.1 hν)).mul (witt_subspace_eq_lem_3180.up a1 (by omega))
    · rw [smul_zero]
      exact artin_galois_lt_lem_540
  have polynomial_rings_not_lem_24 : ∀ D, D₀ * (n + 2).factorial * 2 ^ M ∣ D → 0 < D →
      D₀ ∣ D ∧ 2 ^ M ∣ D ∧ n + 2 ≤ D ∧ n.factorial ≤ D := fun D a1 a2 =>
    have a3 := dvd_of_mul_right_dvd a1
    have polynomial_rings_le_lem_1128 := Nat.le_of_dvd a2 (dvd_of_mul_left_dvd a3)
    ⟨dvd_of_mul_right_dvd a3, dvd_of_mul_left_dvd a1,
      (Nat.self_le_factorial _).trans polynomial_rings_le_lem_1128, (Nat.factorial_le le_self_add).trans polynomial_rings_le_lem_1128⟩
  have convexMeasureDef_106 := polynomial_rings_not_lem_24 _ dvd_rfl (by positivity)
  obtain ⟨D, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := finrank_exists_of_card_lem (artin_galois_eq_lem_2998 N M) (by positivity) (fun ν hν => det_prop_of_matrix_lem_2 convexMeasureDef_106.2.2.2
    (n1 _ convexMeasureDef_106.1 (le_add_self.trans convexMeasureDef_106.2.2.1) ν hν)) card_ncard_abs_le_lem_12
  obtain ⟨g1, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩ := polynomial_rings_not_lem_24 D e1 e2
  have polynomial_rings_le_lem_1608 : ∀ ν ∈ artin_galois_eq_lem_2998 N M, ∀ r s, ArtinGaloisNs818 k (D ^ ((M + 2 + 1) * n + 1 + 1))
      (((l * prod_eq_lem_2 Λ ν) • (1 : CoreArithmeticNs1920 n ℂ) - of fun r s => J (b' r) s)⁻¹ r s) := fun ν hν r s => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, mul_comm (_⁻¹ : ℂ), adjugate_apply]
    refine (det_prop_of_matrix_lem_2 artin_galois_eq_lem_1364 fun i j => ?_).mul (matrix_linear_eq_lem_662 ν hν)
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [artin_galois_lt_lem_42 (by positivity), artin_galois_lt_lem_540, n1 D g1 (by omega) ν hν i j]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = D ^ ((M + 2 + 1) * n + e' + 9) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have main : ∀ m ≤ M, ∀ t, ConvexMeasureNs1494 k R δ m D (G t) := fun m => by
    induction m with
    | zero => exact fun _ t w hw => List.length_eq_zero_iff.1 (Nat.le_zero.1 hw) ▸ (val_mem_lem_44 t).up (g1.mul_right _) (by positivity)
    | succ m ih =>
    intro hm t w hw
    replace ih := ih (by omega)
    obtain hw | hw := (Nat.le_succ_iff.1 hw)
    · exact ih t w hw
    obtain ⟨a, w, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
    obtain rfl : w.length = m := Nat.succ_injective hw
    have artin_galois_eq_lem_4184 := (pow_dvd_pow 2 (Nat.le_of_succ_le hm)).trans coreArithmeticDef_2204
    have core_arithmetic_le_lem_1694 : ∀ t, ArtinGaloisNs818 k (δ ^ (2 * w.length) * D ^ (e' + 3)) (R.mvpoly_poly_ideal_eq_zero_lem_10 (a :: w) (G t) - ∑ r, J t r * R.mvpoly_poly_ideal_eq_zero_lem_10 (a :: w) (G (b r))) := fun t => by
      rw [MatrixLinearNs1698.mvpoly_poly_ideal_eq_zero_lem_10, f2, (matrix_eq_lem_2720 R w).map_add, sum_mem_lem_1458, sum_mem_lem_1458]
      simp only [(matrix_eq_lem_2720 R w).map_smul, smul_eq_mul, MatrixLinearNs1698.mvpoly_poly_ideal_eq_zero_lem_10]
      rw [add_sub_cancel_left, pow_succ, ← mul_assoc]
      refine sum_mem_of_card_lem_14 (fun o _ => (coeff_eq_lem_396 (E := δ ^ (2 * w.length) * D ^ (e' + 1)) w fun u v c => ?_).up
        (by rw [pow_succ D (e' + 1), ← mul_assoc]; exact mul_dvd_mul_left _ artin_galois_eq_lem_4184) (by positivity)) (by simp; omega)
      cases u with
      | nil => rw [MatrixLinearNs1698.mvpoly_poly_ideal_eq_zero_lem_10, (f1 _).1, zero_mul]; exact artin_galois_lt_lem_540
      | cons a' u =>
        rw [List.length_cons] at c
        refine (((f1 _).2 D δ _ g1 artin_galois_eq_lem_4184 (by omega) δ0 ih (a' :: u) (by simp; omega)).mul
          (ih _ (a :: v) (by simp; omega))).up (dvd_of_eq ?_) (by positivity)
        rw [mul_mul_mul_comm, ← pow_add δ, mul_comm, List.length_cons, List.length_cons]
        exact congrArg (δ ^ · * _) (by omega)
    have y2 : ∀ r, ArtinGaloisNs818 k (δ ^ (2 * w.length) * D ^ ((M + 2 + 1) * n + 1 + 1 + (e' + 3) + 1)) (R.mvpoly_poly_ideal_eq_zero_lem_10 (a :: w) (G (b r))) := fun r => by
      cases w with
      | nil => exact (core_arithmetic_eq_lem_5898 a r).up ((g1.trans (dvd_pow_self D (Nat.succ_ne_zero _))).mul_left _) (by positivity)
      | cons a' w =>
        obtain ⟨ν, v1, v2⟩ := abs_sum_exists_of_deg_lem Λ (a :: a' :: w)
        have v3 := h_dvd_hyp_98 (a :: a' :: w) (by simp)
        simp only [matrix_eq_zero_lem_168, v2] at v3
        refine (congrArg _ (sum_eq_of_det_lem_4 v3 (x := fun r => R.mvpoly_poly_ideal_eq_zero_lem_10 (a :: a' :: w) (G (b r))) ?_ r)).mp
          (sum_prop_of_card_lem (polynomial_rings_le_lem_1608 ν (polynomial_rings_mem_lem_214.2 (v1.trans_le hm)) r) (fun s => core_arithmetic_le_lem_1694 (b' s)) (by simp; omega))
        rw [sub_mulVec, smul_mulVec, one_mulVec]
        funext s
        rw [h7, v2]
        rfl
    rw [← sub_add_cancel (R.mvpoly_poly_ideal_eq_zero_lem_10 (a :: w) (G t)) (∑ r, J t r * R.mvpoly_poly_ideal_eq_zero_lem_10 (a :: w) (G (b r)))]
    refine (((core_arithmetic_le_lem_1694 t).up (mul_dvd_mul_left _ (pow_dvd_pow D (by omega))) (by positivity)).add (sum_prop_of_card_lem (e := 1) (fun r =>
      (s2 t r).up (g1.trans (by simp)) (by positivity)) y2 (by simp; omega)) (le_add_self.trans artin_galois_eq_lem_10278)).up ⟨D, ?_⟩ (by positivity)
    rw [show 2 * (a :: w).length - 1 = 2 * w.length + 1 from rfl, pow_succ δ]
    generalize δ ^ (2 * w.length) = z
    rw [hδ]
    ring
  refine artin_galois_le_lem_1964 (D := δ ^ (2 * M) * D) (by positivity) ?_ fun z ⟨t, w, hw, e⟩ => e ▸ (main M le_rfl t w (hw.trans m1.1)).up
    (mul_comm D _ ▸ mul_dvd_mul_left D (pow_dvd_pow δ (by omega))) (by positivity)
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos (hc M m1.2))
  rw [hδ, ← pow_mul, ← pow_succ, pow_mul 2, pow_mul 2, pow_add 2]
  exact Nat.pow_le_pow_left (matrix_linear_eq_lem_9940.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) _)) _
end PureShimura.ArtinGaloisNs2080.CombinatoricsGraphNs228
