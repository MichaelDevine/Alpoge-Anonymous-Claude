module
public import Proofs.Measure.MeasureZmodPrimeEq7

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs2241
open aux_sym_10020 aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {X Y : aux_sym_1797 → ZMod (p ^ (m + 1))}
  (hE : AuxNs2909 (aux_sym_352 X Y))
include hE

theorem aux_eq_lem_13746 {x x' y y' : aux_sym_6687 W (m + 1)} (hx : ∀ E, AuxNs2909 E → x E = x' E) (hy : ∀ E, AuxNs2909 E → y E = y' E) :
    zmodDef_14 x y X Y = zmodDef_14 x' y' X Y ∧ auxDef_9347 x y X Y = auxDef_9347 x' y' X Y ∧ ∀ s, zmodDef_269 x y X Y s = zmodDef_269 x' y' X Y s := by
  obtain ⟨hX, hY, -⟩ := aux_sym_3104.1 hE
  have hS := (aux_sym_3104.1 (aux_lem_3356 hE)).1
  refine ⟨?_, ?_, fun s => ?_⟩
  · rw [zmodDef_14, zmodDef_14, hx X hX, hx Y hY, hy Y hY, hx _ hS]
  · rw [auxDef_9347, auxDef_9347, hx X hX, hx Y hY, hy Y hY, hx _ hS]
  · rw [zmodDef_269, zmodDef_269, hx X hX, hx Y hY, hy Y hY, hx _ (aux_sym_3104.1 (AuxNs4970.of_zmod_lem_22 hE _)).1]

variable [W.IsDense] (S : aux_sym_10109 D) {η l : ℝ}

theorem zmod_dist_le_lem_4 (h : aux_sym_1256.aux_sym_5591 p η l) (hI : aux_sym_3054 η l ⊆ aux_decl_165 p) :
    aux_sym_48 p (auxDef_8627 p) (aux_sym_5491 S (aux_sym_2084 η l) X Y) = aux_sym_48 p (auxDef_8627 p) (aux_sym_3952 S (aux_sym_2084 η l) X Y) ∧
      ∀ s : ZMod p, dist (aux_sym_10283 p (auxDef_8627 p) (aux_sym_5491 S (aux_sym_2084 η l) X Y) (aux_sym_138 p s)) (aux_sym_7955 S (aux_sym_2084 η l) X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * aux_sym_197 η := by
  obtain ⟨L⟩ := aux_lem_16527 (D := D) h
  have top : ∀ E, AuxNs2909 E → S.G (aux_sym_2084 η l) (m + 1) (m + 1) E = aux_sym_6687.mul (lo η l).toNNReal (L.G (m + 1)) E :=
    fun E hE => by rw [S.aux_eq_lem_8545 (aux_lem_17675 hI) _ le_rfl hE, S.eq_of_nnreal_lem_527, S.link η l h hI L _ E hE]
  have low : ∀ E, AuxNs2909 E → S.G (aux_sym_2084 η l) (m + 1) m E = aux_sym_6687.mul (lo η l).toNNReal ((L.G m).up (m + 1)) E :=
    fun E hE => (S.aux_eq_lem_8545 (aux_lem_17675 hI) _ m.le_succ hE).trans
      (congrArg _ (S.link η l h hI L m _ (hE.comp (zmod_lem_146 m.le_succ))))
  obtain ⟨eA, eB, aux_sym_10544⟩ := aux_eq_lem_13746 hE top low
  simp only [aux_sym_5491, aux_sym_3952, aux_sym_7955, eA, eB, aux_sym_10544]
  exact of_zmod_lem_43 h L m hE

variable {ξ : aux_sym_3096 p W.M} (s : ZMod p)

theorem aux_le_lem_8675 (h : aux_sym_1256.aux_sym_5591 p η l) (hI : aux_sym_3054 η l ⊆ aux_decl_165 p) {t : ℝ} (ht : 0 < t) (aux_sym_799 : t ≤ 1) (hη : η ≤ t ^ 2)
    (test : aux_sym_2804 (aux_sym_48 p (auxDef_8627 p) (aux_sym_5491 S (aux_sym_2084 η l) X Y)) ^ 2 ≤ aux_sym_6129 (aux_sym_48 p (auxDef_8627 p) (aux_sym_5491 S (aux_sym_2084 η l) X Y)) ξ) :
    (8 * m + 5 - (12 * aux_sym_2804 ξ + 8) * t) * integralPrimeNnrealDef p (aux_sym_2084 η l) (aux_sym_2084 η l) ≤
      aux_sym_6129 (ξ.aux_sym_347 (aux_sym_138 p s)) (aux_sym_7955 S (aux_sym_2084 η l) X Y s) := by
  have fib := test.trans (aux_sym_10033.AuxNs4528.aux_le_lem_412 _ _ (aux_sym_138 p s))
  rw [aux_eq_lem_12179 p _ _ (aux_sym_138 p s), aux_eq_lem_14502] at fib
  have aux_sym_3679 := (zmod_dist_le_lem_4 hE S h hI).2 s
  obtain ⟨e₁, e₂⟩ := aux_le_lem_4976 h ht aux_sym_799 hη
  have key := le_of_dist_lem_2 fib le_rfl (y := aux_sym_7955 S (aux_sym_2084 η l) X Y s)
  rw [eq_of_zmod_lem_121 S hE ((aux_lem_17675 hI).smul _), aux_sym_10033.AuxNs4528.aux_eq_lem_8989] at key
  have lin := mul_le_mul_of_nonneg_left ((Real.le_sqrt_of_sq_le aux_sym_3679).trans e₁) (aux_sym_6881 ξ)
  linarith

theorem aux_le_lem_2646 {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ aux_decl_165 p)
    (test : ∀ η l, aux_sym_1256.aux_sym_5591 p η l → aux_sym_3054 η l ⊆ U →
      aux_sym_2804 (aux_sym_48 p (auxDef_8627 p) (aux_sym_5491 S (aux_sym_2084 η l) X Y)) ^ 2 ≤ aux_sym_6129 (aux_sym_48 p (auxDef_8627 p) (aux_sym_5491 S (aux_sym_2084 η l) X Y)) ξ) :
    (8 * m + 5) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) ≤ aux_sym_6129 (ξ.aux_sym_347 (aux_sym_138 p s)) (aux_sym_7955 S (aux_sym_9676 U) X Y s) := by
  have pf := of_measurable_lem_2 hU.measurableSet hI
  have one : (1 : ℝ) ≤ 8 * m + 5 := by linarith [m.cast_nonneg (α := ℝ)]
  have h_step_55555 := aux_sym_6881 ξ
  rw [← eq_of_zmod_lem_121 S hE pf s]
  refine le_of_dist_lem_24 (8 * m + 5 + (12 * aux_sym_2804 ξ + 8)) fun t ht aux_sym_799 => ?_
  obtain ⟨η, Λ, hη, aux_sym_7302, sub, aux_sym_3679⟩ := finset_sum_lt_lem_5 S.aux_sym_9678 hU hI (pow_pos ht 2)
  have aux_sym_6775 : ∀ l ∈ Λ, aux_sym_8188 p (aux_sym_2084 η l) := fun l hl => (aux_lem_17675 ((sub l hl).trans hI)).smul _
  refine ⟨aux_sym_7955 S (∑ l ∈ Λ, aux_sym_2084 η l) X Y s, ?_, ?_⟩
  · refine le_trans (b := (8 * m + 5) * t) (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      (mul_le_mul_of_nonneg_right (by linarith) ht.le)
    rw [dist_comm, dist_eq_of_zmod_lem_2 S hE pf (aux_sym_8188.aux_sym_39 aux_sym_6775), mul_pow]
    exact mul_le_mul (le_self_pow₀ one two_ne_zero) aux_sym_3679.le
      (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  · have sum := (Finset.sum_le_sum fun l hl => aux_le_lem_8675 hE S s (aux_sym_7302.par l hl) ((sub l hl).trans hI) ht aux_sym_799 hη.le
      (test η l (aux_sym_7302.par l hl) (sub l hl))).trans (sum_le_of_zmod_nnreal_lem_5 S hE aux_sym_6775 s _)
    rw [← Finset.mul_sum, ← sum_of_finset_lem_7 aux_sym_7302 fun l hl => (sub l hl).trans hI] at sum
    rw [eq_of_zmod_lem_121 S hE (aux_sym_8188.aux_sym_39 aux_sym_6775), ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (MeasureTheory.integral_nonneg fun _ => by positivity)) sum
    have : 0 ≤ (12 * aux_sym_2804 ξ + 8) * t := by positivity
    nlinarith [mul_le_mul_of_nonneg_left one this, mul_nonneg (sq_nonneg (8 * m + 5 : ℝ)) ht.le]

end aux_sym_4249.AuxNs4096.AuxNs2241
