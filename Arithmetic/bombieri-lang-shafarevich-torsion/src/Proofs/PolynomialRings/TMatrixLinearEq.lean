import Proofs.MatrixLinear.TMatrixLinearNs1586
import Proofs.PolynomialRings.TPolynomialRingsLe
import Proofs.PolynomialRings.PolynomialRingsNs1370ArtinGaloisNs2300

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.T
open ArtinGaloisNs2890.K
open PolynomialRingsNs (ArtinGaloisStruct462)
open MvPolynomial hiding funext
open Matrix hiding map
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (ArtinGaloisStruct14 K N)}

theorem matrix_linear_eq_zero_of_norm_lem_2 : PolynomialRingsNs1370.IsSuppCoeffTotDegExistsPred := by
  intro δ b abelianHeightsDef_210
  obtain ⟨C₀, h₀⟩ : ∃ C₀, ∀ e ≤ δ ^ 2, 2 * (ArtinGaloisNs2890.X.coreArithmeticDef_2492 1 e + e) + IsAbelianHeightsLePred24 1 (ArtinGaloisNs2890.X.coreArithmeticDef_2492 1 e + e) ≤ C₀ :=
    ⟨_, fun e h => Finset.le_sup (f := fun e => 2 * (ArtinGaloisNs2890.X.coreArithmeticDef_2492 1 e + e) + IsAbelianHeightsLePred24 1 (ArtinGaloisNs2890.X.coreArithmeticDef_2492 1 e + e))
      (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  have i := PolynomialRingsNs1260.polynomial_rings_eq_lem_6
  have k := PolynomialRingsNs1260.const
  have p1 := (i.add (k 1)).pow 2
  obtain ⟨c, hc⟩ := (((k (2 * C₀)).mul i).add (i.mul ((((((k 3).mul (i.mul (k b))).add (k ((b + 1) ^ 3))).add
    (((i.mul (k b)).add p1).mul (k b))).add (k 1)).add ((k b).mul ((((k 3).mul p1).mul (i.add (k 1))).add
      (((k 3).mul p1).pow 2)))))).poly_coeff_mem_of_mvpoly_lem
  clear i k p1
  refine ⟨c + C₀ + δ ^ b + 2, fun n d hn q H j r t matrixMatrixDef_222 artin_galois_exists_lem_488 inv hH IsCoreArithmeticEqPred2272 matrix_linear_eq_lem_8048 z => ?_⟩
  have mp := fun i => matrix_linear_lt_lem_4 (d.C.C i)
  have D1 : 0 < d.D := (mp 0).trans_le (d.C.le 0 (Nat.zero_le _))
  have h_step_hyp_59176 : (1 : ℝ) ≤ δ ^ d.J := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
  obtain ⟨h_le_hyp_8912, PolynomialRingsNs994⟩ := d.one
  have H0 : 0 ≤ H := (ArtinGaloisNs3042.witt_subspace_le_lem_930 _).trans hH
  obtain rfl | t0 := eq_or_ne t 0
  · exact log_height_eq_zero_lem_14.trans_le (by positivity)
  have complexAnalyticDef_86 : b ≤ d.J := (Nat.pow_le_pow_iff_right abelianHeightsDef_210).1
    (le_trans (by omega) ((Nat.le_mul_of_pos_right n (Nat.pow_pos D1)).trans d.matrix_linear_mem_of_mvpoly_poly_lem_134))
  have mvpolyPolySuppDef_90 : ∀ i ≤ 3 * d.J, ∀ x, x ≤ n → GeneralPosition (x * d.D) (d.C.X i) := fun i a x y => (d.C.gen i a).1.mono (Nat.mul_le_mul y
    ((Nat.le_mul_of_pos_left _ Module.finrank_pos).trans (Nat.le_self_pow (by omega) _))) subset_rfl
  let s : ℕ → ArtinGaloisStruct14 ArtinGaloisStruct462 1 := fun i => i.rec t fun i y => ((d.C.φ (j + i)).map d.σ).arithmeticAction y
  have hs : ∀ i, j + i ≤ 3 * d.J → s i ≠ 0 ∧
      (∃ c : ArtinGaloisStruct462, (d.C.C (j + i)).IsConvexMeasureExistsPred2 (s i) = c • (d.f.up d.σ)^[i] ((d.C.C j).IsConvexMeasureExistsPred2 t)) ∧ δ ^ i *
        (d.C.m j * complexAnalyticDef t - d.D * (C₀ * (d.τ + 1))) ≤ d.C.m (j + i) * complexAnalyticDef (s i) - d.D * (C₀ * (d.τ + 1)) := fun i => by
    induction i with
    | zero => exact fun _ => ⟨t0, ⟨1, (one_smul _ _).symm⟩, by rw [pow_zero, one_mul]; rfl⟩
    | succ i ih =>
      intro a
      obtain ⟨a1, ⟨c, a2⟩, a3⟩ := ih (by omega)
      obtain ⟨c', polynomial_rings_le_lem_1128⟩ := polynomial_rings_eq_lem_1376 d.C (j := j + i) a (s i)
      obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -⟩ := d.C.step (j + i) a
      refine ⟨ArtinGaloisNs82.polynomial_rings_ne_zero_lem_482 _ a1, ⟨c' * c ^ δ, polynomial_rings_le_lem_1128.trans ?_⟩, ?_⟩
      · rw [a2, Function.iterate_succ_apply', ← smul_smul]
        exact congrArg _ (funext fun l => by
          simp only [PolynomialRingsNs582.up, ← eval_map, matrix_linear_eq_lem_136 ((d.f.hom l).map d.σ), Pi.smul_apply, smul_eq_mul])
      have := h₀ _ polynomial_rings_eq_lem_4406
      have polynomial_rings_exists_lem_690 := (polynomial_rings_le_lem_216 (σ := d.σ) (Nat.pos_of_ne_zero fun w => (Nat.mul_pos (show 0 < δ by omega)
        (mp (j + i))).ne' (by rw [← mvpoly_poly_eq_lem_1986, w, zero_mul])) polynomial_rings_eq_lem_3516
        ((mvpolyPolySuppDef_90 _ (by omega) _ (by omega)).mono (Nat.le_mul_of_pos_right _ D1) subset_rfl) (d.low _ (by omega)) (d.low _ a)
        a1).trans (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_of_add_le_right this)) (by positivity)) _)
      have core_arithmetic_le_lem_4402 := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (d.C.le _ a)) (show 0 ≤ C₀ * (d.τ + 1) by positivity)
      have val_fld_2500 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ δ by exact_mod_cast abelianHeightsDef_210)
        (show 0 ≤ d.D * (C₀ * (d.τ + 1)) by positivity)
      replace polynomial_rings_exists_lem_690 := mul_le_mul_of_nonneg_left polynomial_rings_exists_lem_690 (d.C.m (j + i + 1)).cast_nonneg
      rw [← mul_assoc, ← Nat.cast_mul, mul_comm (d.C.m _), mvpoly_poly_eq_lem_1986, Nat.cast_mul] at polynomial_rings_exists_lem_690
      rw [pow_succ', mul_assoc]
      refine (mul_le_mul_of_nonneg_left a3 δ.cast_nonneg).trans ?_
      change _ ≤ d.C.m (j + i + 1) * complexAnalyticDef (ArtinGaloisNs82.arithmeticAction _ _) - _
      change (d.C.m (j + i + 1) : ℝ) * _ ≤ _ at core_arithmetic_le_lem_4402
      linarith
  have u := matrixMatrixDef_222.2.aeval _ (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 d.g).hom
  have u0 := (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 d.g).matrix_linear_ne_zero_lem_328 one_pos matrixMatrixDef_222.1
  obtain ⟨i, hi⟩ : ∃ i : Fin (b + 1), ¬ map d.σ (d.C.C (j + (d.J + i))).q ∣ bind₁ (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 d.g).F q := by
    by_contra! w
    have := (totalDegree_le_of_dvd_of_isDomain (Fintype.prod_dvd_of_isRelPrime (fun i l e =>
      (d.C.C _).prime.irreducible.isRelPrime_iff_not_dvd.2 fun x => e (Fin.ext (by
        have := d.C.ne _ (by omega) _ (by omega) (polynomial_rings_dvd_lem_34 _ _ ((d.C.C _).prime.associated_of_dvd (d.C.C _).prime x))
        omega))) w) u0).trans u.totalDegree_le
    rw [(IsHomogeneous.prod _ _ _ fun i _ => (d.C.C _).hom.2.map d.σ).totalDegree
      (Finset.prod_ne_zero_iff.2 fun i _ => (d.C.C _).prime.ne_zero)] at this
    have := (Finset.card_nsmul_le_sum _ _ 1 fun i _ => mp _).trans this
    simp at this
    omega
  have lv : j + (d.J + i) ≤ 3 * d.J := by omega
  have coreArithmeticDef_1244 := d.C.le _ lv
  obtain ⟨-, ⟨c', a2⟩, a3⟩ := hs _ lv
  obtain ⟨y, ρ, IsCoreArithmeticExistsPred468, e, hy⟩ := polynomial_rings_exists_lem_540 (d.C.C (j + (d.J + i))) ((mvpolyPolySuppDef_90 _ lv 2 (by omega)).mono (by omega) subset_rfl)
    (d.low _ lv) d.g (by positivity) fun x a => d.flat _ (by
      obtain ⟨k, l, c, kl, w⟩ := ((d.C.gen _ lv).2 x a).2
      have sc := fun n => Function.Semiconj.iterate_right (f := (d.σ ∘ ·)) (ga := d.f.arithmeticAction) (gb := d.f.up d.σ)
        (fun x => funext fun i => eval₂_comp _ _ _) n fun l => eval x ((d.C.C (j + (d.J + i))).ι l)
      refine ⟨k, l, d.σ c, kl, ?_⟩
      rw [show (d.C.C _).IsConvexMeasureExistsPred2 (d.σ ∘ x) = d.σ ∘ _ from funext fun l => (eval₂_comp _ _ _).symm, ← sc, ← sc, w]
      exact funext fun _ => map_mul d.σ _ _)
  have ev : ∀ x, eval x (bind₁ (matrix_linear_eq_lem_10438 y) q) = ρ ^ q.totalDegree * eval (d.g.1 *ᵥ (d.C.C _).IsConvexMeasureExistsPred2 x) q := fun x => by
    rw [matrix_linear_eq_lem_13820, e, matrix_linear_eq_lem_136 matrixMatrixDef_222.2]
  have polynomial_rings_le_lem_1128 := supp_coeff_le_lem_4 matrixMatrixDef_222.2 y (fun w => hi (matrix_linear_dvd_lem_74 _ u (MvPolynomial.funext fun x => by
    rw [tot_deg_eq_lem_8, ArtinGaloisNs82.matrix_linear_ne_zero_lem_320, ArtinGaloisNs82.matrix_linear_eq_lem_10858, map_zero]
    exact (mul_eq_zero.1 ((ev x).symm.trans (by rw [w, map_zero]))).resolve_left (pow_ne_zero _ IsCoreArithmeticExistsPred468)))) (t := s (d.J + i)) (by
    rw [ev, a2, mulVec_smul, matrix_linear_eq_lem_136 matrixMatrixDef_222.2, Nat.le_induction (P := fun l _ => eval (d.g.1 *ᵥ (d.f.up d.σ)^[l]
      ((d.C.C j).IsConvexMeasureExistsPred2 t)) q = 0) z (fun l _ h => Function.iterate_succ_apply' _ _ _ ▸ inv _ h) _ (by omega), mul_zero,
      mul_zero])
  have polynomial_rings_le_lem_1056 : complexAnalyticDef (s (d.J + i)) ≤ IsMvpolyPolyCoeffNeZeroPred b d.D + (H + b * (3 * (d.D + 1) ^ 2 * (d.U + d.D * d.τ) + (3 * (d.D + 1) ^ 2) ^ 2)) :=
    polynomial_rings_le_lem_1128.trans (add_le_add (Nat.cast_le.2 (by unfold IsMvpolyPolyCoeffNeZeroPred; gcongr)) (add_le_add hH (mul_le_mul (Nat.cast_le.2 artin_galois_exists_lem_488)
      (hy.trans (by gcongr)) (ArtinGaloisNs2890.X.log_height_le_lem_108 _) b.cast_nonneg)))
  replace hc : (2 * C₀ * d.D + d.D * (IsMvpolyPolyCoeffNeZeroPred b d.D + 1 + b * (3 * (d.D + 1) ^ 2 * (d.D + 1) + (3 * (d.D + 1) ^ 2) ^ 2)) : ℝ) ≤
      (c + C₀ + δ ^ b + 2 : ℕ) * d.D ^ (c + C₀ + δ ^ b + 2) := by
    exact_mod_cast (hc _ D1).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right D1 (by omega)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  have MatrixLinearNs2180 : 0 ≤ (d.U + H) / δ ^ d.J := by positivity
  have T1 : d.τ + (d.U + H) ≤ δ ^ (d.J + i) * (d.τ + (d.U + H) / δ ^ d.J) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.2 (by omega))
      (Nat.le_add_right d.J i)) (by positivity))
    rw [mul_add, mul_div_cancel₀ _ (by positivity)]
    exact add_le_add_left (le_mul_of_one_le_left (by positivity) h_step_hyp_59176) _
  generalize (d.U + H) / δ ^ d.J = W at *
  have polynomial_rings_exists_lem_148 : complexAnalyticDef (s (d.J + i)) ≤ (IsMvpolyPolyCoeffNeZeroPred b d.D + 1 + b * (3 * (d.D + 1) ^ 2 * (d.D + 1) + (3 * (d.D + 1) ^ 2) ^ 2)) *
      (d.τ + (d.U + H)) := by
    rw [add_mul, add_mul, add_assoc, mul_assoc, add_mul, mul_assoc _ _ (_ + _), add_comm (d.D : ℝ) 1, add_mul 1]
    rw [add_comm (d.D : ℝ) 1] at polynomial_rings_le_lem_1056
    refine polynomial_rings_le_lem_1056.trans (add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) ?_)
    gcongr
    exacts [by linarith, by linarith, by linarith, le_mul_of_one_le_right (by positivity) (by linarith)]
  have a7 := le_of_mul_le_mul_left ((a3.trans (sub_le_self _ (by positivity))).trans ((mul_le_mul (Nat.cast_le.2 coreArithmeticDef_1244)
    (polynomial_rings_exists_lem_148.trans (mul_le_mul_of_nonneg_left T1 (by positivity))) (ArtinGaloisNs2890.X.log_height_le_lem_108 _) (Nat.cast_nonneg _)).trans_eq (by
      rw [← mul_assoc, mul_left_comm]))) (by positivity)
  have core_arithmetic_le_lem_6554 : complexAnalyticDef t ≤ d.C.m j * complexAnalyticDef t := le_mul_of_one_le_left (ArtinGaloisNs2890.X.log_height_le_lem_108 _) (Nat.one_le_cast.2 (mp j))
  change complexAnalyticDef t ≤ _
  nlinarith [mul_nonneg (mul_nonneg d.D.cast_nonneg C₀.cast_nonneg) (show 0 ≤ d.τ - 1 + 2 * W by linarith)]
theorem polynomial_rings_eq_lem_6576 : PolynomialRingsNs1370.IsPolynomialRingsEqPred1282 := fun _ => matrix_linear_eq_zero_of_norm_lem_2

end ArtinGaloisNs2890.T
