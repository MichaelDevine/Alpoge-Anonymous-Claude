module
public import Proofs.Measure.MeasureZmodPrimeEq30

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs2241
open aux_sym_10020 aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {X Y : aux_sym_1797 → ZMod (p ^ (m + 1))}
  (hE : AuxNs2909 (aux_sym_352 X Y))
include hE

theorem aux_eq_lem_13746 {x x' y y' : aux_sym_6687 W (m + 1)} (hx : ∀ E, AuxNs2909 E → x E = x' E)
    (hy : ∀ E, AuxNs2909 E → y E = y' E) : zmodDef_14 x y X Y = zmodDef_14 x' y' X Y ∧
      auxDef_9347 x y X Y = auxDef_9347 x' y' X Y ∧ ∀ s, zmodDef_269 x y X Y s = zmodDef_269 x' y' X Y s := by
  obtain ⟨hX, hY, -⟩ := aux_sym_3104.1 hE
  simp [zmodDef_14, auxDef_9347, zmodDef_269, hx X hX, hx Y hY, hx _ (aux_sym_3104.1 (aux_lem_3356 hE)).1, hy Y hY,
    fun c => hx _ (aux_sym_3104.1 (AuxNs4970.of_zmod_lem_22 hE c)).1]

variable [W.IsDense] (S : aux_sym_10109 D) {η l : ℝ}

theorem zmod_dist_le_lem_4 (h : aux_sym_1256.aux_sym_5591 p η l) (hI : aux_sym_3054 η l ⊆ aux_decl_165 p) :
    aux_sym_48 p (auxDef_8627 p) (aux_sym_5491 S (aux_sym_2084 η l) X Y) = aux_sym_48 p (auxDef_8627 p) (aux_sym_3952 S (aux_sym_2084 η l) X Y) ∧
      ∀ s : ZMod p, dist (aux_sym_10283 p (auxDef_8627 p) (aux_sym_5491 S (aux_sym_2084 η l) X Y) (aux_sym_138 p s))
        (aux_sym_7955 S (aux_sym_2084 η l) X Y s) ^ 2 ≤ 2 * (η * l) ^ 2 * aux_sym_197 η := by
  obtain ⟨L⟩ := aux_lem_16527 (D := D) h
  have G := fun j (hj : j ≤ m + 1) E (h_step_42058 : AuxNs2909 E) =>
    (S.aux_eq_lem_8545 (aux_lem_17675 hI) (lo η l).toNNReal hj h_step_42058).trans
    (congrArg _ (S.link η l h hI L j _ (h_step_42058.comp (zmod_lem_146 hj))))
  obtain ⟨a, b, c⟩ := aux_eq_lem_13746 hE (fun E h_step_42058 => (G _ le_rfl E h_step_42058).trans (by
    rw [show aux_sym_27 p (m + 1) ∘ E = E from funext fun _ => eq_of_zmod_lem_193 _])) (G m m.le_succ)
  simpa only [aux_sym_5491, aux_sym_3952, aux_sym_7955, a, b, c] using of_zmod_lem_43 h L m hE

variable {ξ : aux_sym_3096 p W.M} (s : ZMod p)

theorem aux_le_lem_8675 (h : aux_sym_1256.aux_sym_5591 p η l) (hI : aux_sym_3054 η l ⊆ aux_decl_165 p) {t : ℝ} (ht : 0 < t)
    (aux_sym_799 : t ≤ 1) (hη : η ≤ t ^ 2) (test : aux_sym_2804 (aux_sym_48 p (auxDef_8627 p) (aux_sym_5491 S (aux_sym_2084 η l) X Y)) ^ 2 ≤
      aux_sym_6129 (aux_sym_48 p (auxDef_8627 p) (aux_sym_5491 S (aux_sym_2084 η l) X Y)) ξ) :
    (8 * m + 5 - (12 * aux_sym_2804 ξ + 8) * t) * integralPrimeNnrealDef p (aux_sym_2084 η l) (aux_sym_2084 η l) ≤
      aux_sym_6129 (ξ.aux_sym_347 (aux_sym_138 p s)) (aux_sym_7955 S (aux_sym_2084 η l) X Y s) := by
  have n := (zmod_dist_le_lem_4 hE S h hI).2 s
  have e := aux_le_lem_4976 h ht aux_sym_799 hη
  have k := le_of_dist_lem_2 (u := ξ.aux_sym_347 (aux_sym_138 p s)) (by
    rw [← aux_eq_lem_14502, aux_sym_10033.AuxNs4528.aux_eq_lem_8989]; exact test.trans (aux_sym_10033.AuxNs4528.aux_le_lem_412 _ _ _))
    ((le_abs_self _).trans (Real.abs_le_sqrt n))
  rw [aux_sym_10033.AuxNs4528.aux_eq_lem_8989, eq_of_zmod_lem_121 S hE ((aux_lem_17675 hI).smul _), Real.sq_sqrt ((sq_nonneg _).trans n)] at k
  nlinarith [mul_le_mul_of_nonneg_left e.1 (aux_sym_6881 ξ), e.2]

theorem aux_le_lem_2646 {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ aux_decl_165 p)
    (test : ∀ η l, aux_sym_1256.aux_sym_5591 p η l → aux_sym_3054 η l ⊆ U → aux_sym_2804 (aux_sym_48 p (auxDef_8627 p)
      (aux_sym_5491 S (aux_sym_2084 η l) X Y)) ^ 2 ≤ aux_sym_6129 (aux_sym_48 p (auxDef_8627 p) (aux_sym_5491 S (aux_sym_2084 η l) X Y)) ξ) :
    (8 * m + 5) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) ≤ aux_sym_6129 (ξ.aux_sym_347 (aux_sym_138 p s)) (aux_sym_7955 S (aux_sym_9676 U) X Y s) := by
  have aux_sym_6909 := of_measurable_lem_2 hU.measurableSet hI
  have hm : (1 : ℝ) ≤ 8 * m + 5 := by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have c1 : 1 ≤ 12 * aux_sym_2804 ξ + 8 := by linarith [aux_sym_6881 ξ]
  rw [← eq_of_zmod_lem_121 S hE aux_sym_6909 s]
  refine le_of_dist_lem_24 (12 * aux_sym_2804 ξ + 8) fun t ht aux_sym_799 => ?_
  obtain ⟨η, Λ, e, hΛ, hW, hd⟩ := finset_sum_lt_lem_5 S.aux_sym_9678 hU hI (ε := t ^ 2 / (8 * m + 5)) (by positivity)
  have hI' := fun l hl => (hW l hl).trans hI
  have pf : ∀ l ∈ Λ, aux_sym_8188 p (aux_sym_2084 η l) := fun l hl => (aux_lem_17675 (hI' l hl)).smul _
  refine ⟨aux_sym_7955 S (∑ l ∈ Λ, aux_sym_2084 η l) X Y s,
    (lt_of_pow_lt_pow_left₀ 2 ht.le ?_).le.trans (le_mul_of_one_le_left ht.le c1), ?_⟩
  · rw [dist_comm, dist_eq_of_zmod_lem_2 S hE aux_sym_6909 (aux_sym_8188.aux_sym_39 pf) s]
    exact (mul_lt_mul_of_pos_left hd (by positivity)).trans_eq (by field_simp)
  · rw [eq_of_zmod_lem_121 S hE (aux_sym_8188.aux_sym_39 pf), sum_of_finset_lem_7 hΛ hI']
    have sum := (Finset.sum_le_sum fun l hl => aux_le_lem_8675 hE S s (hΛ.par l hl) (hI' l hl) ht aux_sym_799
      (e.le.trans (div_le_self (sq_nonneg t) hm)) (test η l (hΛ.par l hl) (hW l hl))).trans
      (sum_le_of_zmod_nnreal_lem_5 S hE pf s _)
    rw [← Finset.mul_sum] at sum
    have P0 : 0 ≤ ∑ l ∈ Λ, integralPrimeNnrealDef p (aux_sym_2084 η l) (aux_sym_2084 η l) :=
      Finset.sum_nonneg fun l _ => MeasureTheory.integral_nonneg fun _ => by positivity
    nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans c1) ht.le) P0]

end aux_sym_4249.AuxNs4096.AuxNs2241
