import Proofs.NumberField.NumberFieldPlaceMvpoly40

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
open NumberField Module MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058

variable {F : Type} [Field F] [NumberField F]

private theorem eval_eq_lem_43 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (c : R) (v : Fin 2 → R) : eval (c • v) G = c ^ q * eval v G := by
  simp only [eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have aux_sym_8921 : ∑ i, e i = q := by
    rw [← Finsupp.degree_eq_sum]
    by_contra aux_sym_8036
    exact (mem_support_iff.mp he) (hG.coeff_eq_zero aux_sym_8036)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

private theorem eval_ne_zero_of_mvpoly_lem {R : Type} [CommRing R] [IsDomain R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {a b a₁ b₁ : R} (hb₁ : b₁ ≠ 0) (hab : a₁ * b = b₁ * a) (aux_sym_6589 : eval ![a, b] G ≠ 0) :
    eval ![a₁, b₁] G ≠ 0 := by
  intro h0
  have aux_sym_7047 : b • ![a₁, b₁] = b₁ • ![a, b] := by
    simp only [Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    rw [mul_comm b a₁, hab, mul_comm b b₁]
  have h1 : eval (b • ![a₁, b₁]) G = eval (b₁ • ![a, b]) G := by rw [aux_sym_7047]
  rw [eval_eq_lem_43 hG, eval_eq_lem_43 hG, h0, mul_zero] at h1
  exact mul_ne_zero (pow_ne_zero _ hb₁) aux_sym_6589 h1.symm

private theorem le_of_place_lem_124 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (hx : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    aux_sym_2211 x ≤ Real.log B := by
  unfold aux_sym_2211
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB ?_)
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
  have := hx (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

private theorem le_of_exp_lem_27 {x : 𝓞 F} {H : ℝ} (hH : 0 ≤ H) (hx : house (x : F) ≤ Real.exp H) : aux_sym_2211 x ≤ H := by
  unfold aux_sym_2211
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp H) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (Real.one_le_exp hH) hx)
    _ = H := Real.log_exp H

theorem aux_decl_739 (hB : AuxNs4798) (hC : numberFieldFinrankLogDef_63) (hSC : aux_sym_5167.AuxNs477.AuxNs5858)
    (hSA : aux_sym_5167.AuxNs477.AuxNs4181) (hSK : aux_sym_5167.AuxNs477.numberFieldMvpolyLogDef_3) (hV : aux_sym_5167.AuxNs477.AuxNs1152)
    (hR : aux_sym_5167.AuxNs477.AuxNs1212) (hTS : aux_sym_5167.AuxNs477.AuxNs4851)
    (h_step_32104 : aux_sym_5167.AuxNs477.numberFieldMvpolyDef_2) : numberFieldPlaceMvpolyDef_26 := by
  intro F _ _ q G H a b hG hH hcoeff hb aux_sym_6589 hL
  obtain ⟨-, hμ, -, -, -⟩ := hC F
  obtain ⟨a₁, b₁, hb₁, hab, h_step_12597, hnorm⟩ := hB F a b hb
  set h := aux_sym_4157.ht ((a : F) / b)
  set μ := finrankExpDef F
  set L := Real.log (2 * (finrank ℚ F + q + 1))
  have h_step_41509 : G ≠ 0 := by rintro rfl; simp at aux_sym_6589
  have h_step_40290 : 0 < μ := by linarith
  have h_step_11388 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_11020 : Real.log 2 ≤ Real.log μ := Real.log_le_log (by norm_num) hμ
  have h_step_14704 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
  have aux_sym_8602 : 0 ≤ h := by linarith
  have h_step_47213 : Real.log (3 * μ * Real.exp h) = numberFieldLogDef_15 F + h := by
    rw [Real.log_mul (by positivity) (Real.exp_pos h).ne', Real.log_exp]; rfl
  have hB1 : 1 ≤ 3 * μ * Real.exp h := by nlinarith [Real.one_le_exp aux_sym_8602]
  have h_step_53970 : ∀ w : InfinitePlace F, h + Real.log μ ≤ Real.log (max (w (a₁ : F)) (w (b₁ : F))) := by
    intro w
    calc h + Real.log μ = Real.log (μ * Real.exp h) := by
          rw [Real.log_mul h_step_40290.ne' (Real.exp_pos h).ne', Real.log_exp]; ring
      _ ≤ _ := Real.log_le_log (by positivity) (h_step_12597 w).1
  obtain ⟨j, hj, h_step_26091, hwx⟩ := hSC F q G h_step_41509 hG a₁ b₁ _ h_step_53970
  obtain ⟨-, h_step_37406, h_step_28788, -, -⟩ := hSA (𝓞 F) (j : 𝓞 F) G
  have aux_sym_1515 : eval ![a₁ + j * b₁, b₁] (mvpolyAevalDef_6 j G) = eval ![a₁, b₁] G := h_step_37406 a₁ b₁
  have hv₁ : eval ![a₁, b₁] G ≠ 0 := eval_ne_zero_of_mvpoly_lem hG hb₁ hab aux_sym_6589
  have hxc : ((a₁ + j * b₁ : 𝓞 F) : F) = (a₁ : F) + j * b₁ := by push_cast; rfl
  have h_step_26873 : Ideal.span {a₁ + (j : 𝓞 F) * b₁, b₁} = Ideal.span {a₁, b₁} :=
    Ideal.span_pair_add_mul_right a₁ b₁ _
  have h_step_35353 : ((j : ℝ) + 1) ≤ finrank ℚ F + q + 1 := by exact_mod_cast Nat.succ_le_succ hj
  have h_step_21006 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_3605 : ∀ i, aux_sym_2211 (G.coeff i) ≤ H := fun i => le_of_exp_lem_27 hH (hcoeff i)
  have h_step_41736 : ∀ c : 𝓞 F, (∀ w : InfinitePlace F, w (c : F) ≤ 3 * μ * Real.exp h) → aux_sym_2211 c ≤ h + numberFieldLogDef_15 F :=
    fun c hc => (le_of_place_lem_124 hB1 hc).trans h_step_47213.le |>.trans (by linarith)
  have ha₁ : aux_sym_2211 a₁ ≤ h + numberFieldLogDef_15 F := h_step_41736 a₁ fun w => (le_max_left _ _).trans (h_step_12597 w).2
  have h_step_37923 : aux_sym_2211 b₁ ≤ h + numberFieldLogDef_15 F := h_step_41736 b₁ fun w => (le_max_right _ _).trans (h_step_12597 w).2
  refine ⟨j, a₁ + j * b₁, b₁, hj, by linear_combination hab, hb₁, ?_, ?_, ?_, ?_, h_step_37923, ?_, ?_, ?_, ?_⟩
  · show aux_sym_5167.AuxNs477.auxDef_426 (aux_sym_5167.AuxNs477.aux_sym_4519 (j : 𝓞 F) G) 0 1 ≠ 0
    rw [h_step_28788]
    exact h_step_26091
  · rw [aux_sym_1515]; exact hv₁
  · intro w
    have h1 := hwx w
    rw [← hxc] at h1
    have h2 : h - L ≤ Real.log (w ((a₁ + j * b₁ : 𝓞 F) : F)) := by linarith
    refine ⟨?_, h2⟩
    by_contra hlt
    have := Real.log_nonpos (apply_nonneg w _) (le_of_lt (not_le.mp hlt))
    linarith
  · have hx : ∀ w : InfinitePlace F, w ((a₁ + j * b₁ : 𝓞 F) : F) ≤ ((j : ℝ) + 1) * (3 * μ * Real.exp h) := by
      intro w
      have hA := (le_max_left _ _).trans (h_step_12597 w).2
      have h_step_16121 := (le_max_right _ _).trans (h_step_12597 w).2
      rw [hxc, ← InfinitePlace.norm_embedding_eq w, map_add, map_mul, map_natCast]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq]
      nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    refine (le_of_place_lem_124 (one_le_mul_of_one_le_of_one_le hj1 hB1) hx).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), h_step_47213]
    linarith [Real.log_le_log (by positivity) h_step_35353]
  · rw [h_step_26873]; exact hnorm
  · rw [aux_sym_1515]
    refine (hV F q G H a₁ b₁ hG hH h_step_3605).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    nlinarith [max_le ha₁ h_step_37923]
  · have h_step_3470 := hR F q (aux_sym_5167.AuxNs477.aux_sym_4519 (j : 𝓞 F) G) _ _ hb₁
      (show aux_sym_5167.AuxNs477.auxDef_426 _ _ _ ≠ 0 by rw [h_step_37406]; exact hv₁)
    rw [h_step_32104, hTS F q G a b a₁ b₁ hG hb hb₁ hab, h_step_26873] at h_step_3470
    rw [div_le_iff₀ h_step_21006]
    have : numberFieldMvpolyFinrankDef_55 q G a b = aux_sym_5167.AuxNs477.mvpolyFinrankIdealDef_2 q G a b := rfl
    rw [this]
    exact h_step_3470.trans (by linarith)
  · intro i
    refine (hSK F q G H j hG hH h_step_3605 i).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    have := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left h_step_35353 (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
