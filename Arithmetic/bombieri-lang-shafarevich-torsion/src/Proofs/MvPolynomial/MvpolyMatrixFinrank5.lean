import Proofs.MvPolynomial.MvpolyPolyMatrix87
import Proofs.NumberField.NumberFieldMvpolyMatrixLe7
import Proofs.NumberField.NumberFieldMvpolyMatrixDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.T
open aux_sym_10004.K
open AuxNs (aux_sym_7787)
open MvPolynomial hiding funext
open Matrix hiding map
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (auxDef_270 K N)}

theorem aux_sym_6746 : AuxNs3998.aux_sym_2593 := by
  intro δ b aux_sym_2499
  obtain ⟨C₀, h₀⟩ : ∃ C₀, ∀ e ≤ δ ^ 2, 2 * (aux_sym_10004.X.aux_sym_9404 1 e + e) + aux_sym_2745 1 (aux_sym_10004.X.aux_sym_9404 1 e + e) ≤ C₀ :=
    ⟨_, fun e h => Finset.le_sup (f := fun e => 2 * (aux_sym_10004.X.aux_sym_9404 1 e + e) + aux_sym_2745 1 (aux_sym_10004.X.aux_sym_9404 1 e + e))
      (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  have i := aux_sym_5800.aux_decl_6
  have k := aux_sym_5800.const
  have p1 := (i.add (k 1)).pow 2
  obtain ⟨c, hc⟩ := (((k (2 * C₀)).mul i).add (i.mul ((((((k 3).mul (i.mul (k b))).add (k ((b + 1) ^ 3))).add
    (((i.mul (k b)).add p1).mul (k b))).add (k 1)).add ((k b).mul ((((k 3).mul p1).mul (i.add (k 1))).add
      (((k 3).mul p1).pow 2)))))).aux_decl_444
  clear i k p1
  refine ⟨c + C₀ + δ ^ b + 2, fun n d hn q H j r t aux_sym_8277 aux_sym_5581 inv hH aux_sym_8370 aux_sym_6384 z => ?_⟩
  have mp := fun i => aux_lt_lem_22 (d.C.C i)
  have D1 : 0 < d.D := (mp 0).trans_le (d.C.le 0 (Nat.zero_le _))
  have h_step_52365 : (1 : ℝ) ≤ δ ^ d.J := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
  obtain ⟨h_step_31902, aux_sym_4540⟩ := d.one
  have H0 : 0 ≤ H := (aux_sym_10583.aux_le_lem_7207 _).trans hH
  obtain rfl | t0 := eq_or_ne t 0
  · exact aux_eq_zero_lem_513.trans_le (by positivity)
  have aux_sym_6023 : b ≤ d.J := (Nat.pow_le_pow_iff_right aux_sym_2499).1
    (le_trans (by omega) ((Nat.le_mul_of_pos_right n (Nat.pow_pos D1)).trans d.aux_sym_7269))
  have aux_sym_10007 : ∀ i ≤ 3 * d.J, ∀ x, x ≤ n → AuxStruct27 (x * d.D) (d.C.X i) := fun i a x y => (d.C.gen i a).1.mono (Nat.mul_le_mul y
    ((Nat.le_mul_of_pos_left _ Module.finrank_pos).trans (Nat.le_self_pow (by omega) _))) subset_rfl
  let s : ℕ → auxDef_270 aux_sym_7787 1 := fun i => i.rec t fun i y => ((d.C.φ (j + i)).map d.σ).aux_sym_47 y
  have hs : ∀ i, j + i ≤ 3 * d.J → s i ≠ 0 ∧
      (∃ c : aux_sym_7787, (d.C.C (j + i)).aux_sym_283 (s i) = c • (d.f.up d.σ)^[i] ((d.C.C j).aux_sym_283 t)) ∧ δ ^ i *
        (d.C.m j * aux_decl_70 t - d.D * (C₀ * (d.τ + 1))) ≤ d.C.m (j + i) * aux_decl_70 (s i) - d.D * (C₀ * (d.τ + 1)) := fun i => by
    induction i with
    | zero => exact fun _ => ⟨t0, ⟨1, (one_smul _ _).symm⟩, by rw [pow_zero, one_mul]; rfl⟩
    | succ i ih =>
      intro a
      obtain ⟨a1, ⟨c, a2⟩, a3⟩ := ih (by omega)
      obtain ⟨c', aux_sym_6438⟩ := aux_eq_lem_3334 d.C (j := j + i) a (s i)
      obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, -⟩ := d.C.step (j + i) a
      refine ⟨aux_sym_328.aux_ne_zero_lem_1096 _ a1, ⟨c' * c ^ δ, aux_sym_6438.trans ?_⟩, ?_⟩
      · rw [a2, Function.iterate_succ_apply', ← smul_smul]
        exact congrArg _ (funext fun l => by
          simp only [AuxNs1847.up, ← eval_map, eval_lem ((d.f.hom l).map d.σ), Pi.smul_apply, smul_eq_mul])
      have := h₀ _ aux_sym_6691
      have aux_sym_9087 := (aux_le_lem_1044 (σ := d.σ) (Nat.pos_of_ne_zero fun w => (Nat.mul_pos (show 0 < δ by omega)
        (mp (j + i))).ne' (by rw [← aux_sym_8407, w, zero_mul])) aux_sym_5404
        ((aux_sym_10007 _ (by omega) _ (by omega)).mono (Nat.le_mul_of_pos_right _ D1) subset_rfl) (d.low _ (by omega)) (d.low _ a)
        a1).trans (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_of_add_le_right this)) (by positivity)) _)
      have aux_sym_7089 := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (d.C.le _ a)) (show 0 ≤ C₀ * (d.τ + 1) by positivity)
      have aux_sym_4226 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ δ by exact_mod_cast aux_sym_2499)
        (show 0 ≤ d.D * (C₀ * (d.τ + 1)) by positivity)
      replace aux_sym_9087 := mul_le_mul_of_nonneg_left aux_sym_9087 (d.C.m (j + i + 1)).cast_nonneg
      rw [← mul_assoc, ← Nat.cast_mul, mul_comm (d.C.m _), aux_sym_8407, Nat.cast_mul] at aux_sym_9087
      rw [pow_succ', mul_assoc]
      refine (mul_le_mul_of_nonneg_left a3 δ.cast_nonneg).trans ?_
      change _ ≤ d.C.m (j + i + 1) * aux_decl_70 (aux_sym_328.aux_sym_47 _ _) - _
      change (d.C.m (j + i + 1) : ℝ) * _ ≤ _ at aux_sym_7089
      linarith
  have u := aux_sym_8277.2.aeval _ (aux_sym_328.aux_sym_378 d.g).hom
  have u0 := (aux_sym_328.aux_sym_378 d.g).aux_ne_zero_lem_431 one_pos aux_sym_8277.1
  obtain ⟨i, hi⟩ : ∃ i : Fin (b + 1), ¬ map d.σ (d.C.C (j + (d.J + i))).q ∣ bind₁ (aux_sym_328.aux_sym_378 d.g).F q := by
    by_contra! w
    have := (totalDegree_le_of_dvd_of_isDomain (Fintype.prod_dvd_of_isRelPrime (fun i l e =>
      (d.C.C _).prime.irreducible.isRelPrime_iff_not_dvd.2 fun x => e (Fin.ext (by
        have := d.C.ne _ (by omega) _ (by omega) (aux_lem_19271 _ _ ((d.C.C _).prime.associated_of_dvd (d.C.C _).prime x))
        omega))) w) u0).trans u.totalDegree_le
    rw [(IsHomogeneous.prod _ _ _ fun i _ => (d.C.C _).hom.2.map d.σ).totalDegree
      (Finset.prod_ne_zero_iff.2 fun i _ => (d.C.C _).prime.ne_zero)] at this
    have := (Finset.card_nsmul_le_sum _ _ 1 fun i _ => mp _).trans this
    simp at this
    omega
  have lv : j + (d.J + i) ≤ 3 * d.J := by omega
  have aux_sym_4757 := d.C.le _ lv
  obtain ⟨-, ⟨c', a2⟩, a3⟩ := hs _ lv
  obtain ⟨y, ρ, aux_sym_9724, e, hy⟩ := eval_ne_zero_lem_23 (d.C.C (j + (d.J + i))) ((aux_sym_10007 _ lv 2 (by omega)).mono (by omega) subset_rfl)
    (d.low _ lv) d.g (by positivity) fun x a => d.flat _ (by
      obtain ⟨k, l, c, kl, w⟩ := ((d.C.gen _ lv).2 x a).2
      have sc := fun n => Function.Semiconj.iterate_right (f := (d.σ ∘ ·)) (ga := d.f.aux_sym_47) (gb := d.f.up d.σ)
        (fun x => funext fun i => eval₂_comp _ _ _) n fun l => eval x ((d.C.C (j + (d.J + i))).ι l)
      refine ⟨k, l, d.σ c, kl, ?_⟩
      rw [show (d.C.C _).aux_sym_283 (d.σ ∘ x) = d.σ ∘ _ from funext fun l => (eval₂_comp _ _ _).symm, ← sc, ← sc, w]
      exact funext fun _ => map_mul d.σ _ _)
  have ev : ∀ x, eval x (bind₁ (aux_sym_8190 y) q) = ρ ^ q.totalDegree * eval (d.g.1 *ᵥ (d.C.C _).aux_sym_283 x) q := fun x => by
    rw [eval_eq_lem_132, e, eval_lem aux_sym_8277.2]
  have aux_sym_6438 := coeff_le_of_eval_lem aux_sym_8277.2 y (fun w => hi (aux_lem_28953 _ u (MvPolynomial.funext fun x => by
    rw [eval_eq_lem_48, aux_sym_328.eval_eq_lem_50, aux_sym_328.aux_eq_lem_12787, map_zero]
    exact (mul_eq_zero.1 ((ev x).symm.trans (by rw [w, map_zero]))).resolve_left (pow_ne_zero _ aux_sym_9724)))) (t := s (d.J + i)) (by
    rw [ev, a2, mulVec_smul, eval_lem aux_sym_8277.2, Nat.le_induction (P := fun l _ => eval (d.g.1 *ᵥ (d.f.up d.σ)^[l]
      ((d.C.C j).aux_sym_283 t)) q = 0) z (fun l _ h => Function.iterate_succ_apply' _ _ _ ▸ inv _ h) _ (by omega), mul_zero,
      mul_zero])
  have aux_sym_6135 : aux_decl_70 (s (d.J + i)) ≤ aux_sym_638 b d.D + (H + b * (3 * (d.D + 1) ^ 2 * (d.U + d.D * d.τ) + (3 * (d.D + 1) ^ 2) ^ 2)) :=
    aux_sym_6438.trans (add_le_add (Nat.cast_le.2 (by unfold aux_sym_638; gcongr)) (add_le_add hH (mul_le_mul (Nat.cast_le.2 aux_sym_5581)
      (hy.trans (by gcongr)) (aux_sym_10004.X.aux_sym_7400 _) b.cast_nonneg)))
  replace hc : (2 * C₀ * d.D + d.D * (aux_sym_638 b d.D + 1 + b * (3 * (d.D + 1) ^ 2 * (d.D + 1) + (3 * (d.D + 1) ^ 2) ^ 2)) : ℝ) ≤
      (c + C₀ + δ ^ b + 2 : ℕ) * d.D ^ (c + C₀ + δ ^ b + 2) := by
    exact_mod_cast (hc _ D1).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right D1 (by omega)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  have aux_sym_8380 : 0 ≤ (d.U + H) / δ ^ d.J := by positivity
  have T1 : d.τ + (d.U + H) ≤ δ ^ (d.J + i) * (d.τ + (d.U + H) / δ ^ d.J) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.2 (by omega))
      (Nat.le_add_right d.J i)) (by positivity))
    rw [mul_add, mul_div_cancel₀ _ (by positivity)]
    exact add_le_add_left (le_mul_of_one_le_left (by positivity) h_step_52365) _
  generalize (d.U + H) / δ ^ d.J = W at *
  have aux_sym_1912 : aux_decl_70 (s (d.J + i)) ≤ (aux_sym_638 b d.D + 1 + b * (3 * (d.D + 1) ^ 2 * (d.D + 1) + (3 * (d.D + 1) ^ 2) ^ 2)) *
      (d.τ + (d.U + H)) := by
    rw [add_mul, add_mul, add_assoc, mul_assoc, add_mul, mul_assoc _ _ (_ + _), add_comm (d.D : ℝ) 1, add_mul 1]
    rw [add_comm (d.D : ℝ) 1] at aux_sym_6135
    refine aux_sym_6135.trans (add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) ?_)
    gcongr
    exacts [by linarith, by linarith, by linarith, le_mul_of_one_le_right (by positivity) (by linarith)]
  have a7 := le_of_mul_le_mul_left ((a3.trans (sub_le_self _ (by positivity))).trans ((mul_le_mul (Nat.cast_le.2 aux_sym_4757)
    (aux_sym_1912.trans (mul_le_mul_of_nonneg_left T1 (by positivity))) (aux_sym_10004.X.aux_sym_7400 _) (Nat.cast_nonneg _)).trans_eq (by
      rw [← mul_assoc, mul_left_comm]))) (by positivity)
  have aux_sym_10581 : aux_decl_70 t ≤ d.C.m j * aux_decl_70 t := le_mul_of_one_le_left (aux_sym_10004.X.aux_sym_7400 _) (Nat.one_le_cast.2 (mp j))
  change aux_decl_70 t ≤ _
  nlinarith [mul_nonneg (mul_nonneg d.D.cast_nonneg C₀.cast_nonneg) (show 0 ≤ d.τ - 1 + 2 * W by linarith)]
theorem aux_lem_29436 : AuxNs3998.auxDef_10919 := fun _ => aux_sym_6746

end aux_sym_10004.T
