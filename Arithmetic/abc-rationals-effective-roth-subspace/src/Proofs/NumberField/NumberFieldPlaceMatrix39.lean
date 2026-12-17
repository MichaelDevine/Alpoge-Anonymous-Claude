import Proofs.NumberField.NumberFieldMatrixDet52
import Proofs.Finset.FinsetCardSumMem4
import Proofs.NumberField.NumberFieldPlaceMatrix51
import Proofs.NumberField.NumberFieldPlaceIdealLe14
section
noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380 _root_.NumberField Matrix

set_option maxHeartbeats 1600000 in
theorem aux_lem_29856 : auxDef_13832 := by
  intro aux_sym_10419 C₃ h_step_4249 hH hM hE hCB h_step_39252 h_step_36136 h_step_38099 n R d s u hn K _ _ hd L h₁ hL hh₁ T h_step_14247 aux_sym_5389 h_step_34781 a b x lam
    aux_sym_2099 h S₀ h_step_11691 hb hV k hk aux_sym_6640 aux_sym_3898 hG
  classical
  set X := numberFieldLogDef_7 K h₁ + S₀ with hX
  set AuxStruct114 : ℝ := (aux_decl_586 aux_sym_10419 C₃ h_step_4249 n R d s u : ℝ) with h_step_44704
  set h_step_5466 := aux_sym_10419 (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u with h_step_25866
  have aux_sym_1538 : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Module.finrank_pos.ne'
  have aux_sym_6653 : (0 : ℝ) ≤ d := by linarith
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
    rw [← Int.cast_abs]
    exact_mod_cast this
  have aux_sym_4786 : 0 ≤ Real.log (placeIdealFinsetDef T) := by
    apply Real.log_nonneg
    unfold placeIdealFinsetDef
    calc (1 : ℝ) = ∏ v ∈ T, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun v _ => by
        have : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
          rw [Ne, Ideal.absNorm_eq_zero_iff]
          exact v.maximalIdeal.ne_bot
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have h_step_25411 : 1 ≤ numberFieldLogDef_7 K h₁ := by simp only [numberFieldLogDef_7]; linarith
  have h_step_10701 : h₁ ≤ X := by simp only [hX, numberFieldLogDef_7]; linarith
  have h_step_1652 : numberFieldLogDef_7 K h₁ ≤ X := by simp only [hX]; linarith
  have h_step_21253 : S₀ ≤ X := by simp only [hX]; linarith
  have hX1 : 1 ≤ X := by linarith
  have h_step_28926 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have h_step_6027 : (0 : ℝ) ≤ h_step_4249 n R d := Nat.cast_nonneg _
  have h_step_37526 : (0 : ℝ) ≤ h_step_5466 := Nat.cast_nonneg _
  have h_step_37172 : (1 : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h_step_12408 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have h_step_47881 : ((C₃ n R d : ℝ) + h_step_4249 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + h_step_5466) ≤ AuxStruct114 := by
    have hsum : (h_step_5466 : ℝ) ≤ ∑ j ∈ Finset.range n,
        (aux_sym_10419 (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) :=
      Finset.single_le_sum
        (f := fun j => (aux_sym_10419 (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr hk)
    have e1 : ((n : ℝ) + 2) ^ 2 ≤ ((n : ℝ) + R + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ((C₃ n R d : ℝ) + h_step_4249 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + h_step_5466)
        ≤ ((C₃ n R d : ℝ) + h_step_4249 n R d + 1) * ((n : ℝ) + R + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + ∑ j ∈ Finset.range n,
            (aux_sym_10419 (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ)) := by
          gcongr
      _ = AuxStruct114 := by
          simp only [h_step_44704, aux_decl_586]
          push_cast
          ring
  have h_step_10679 : (1 : ℝ) ≤ (C₃ n R d : ℝ) + h_step_4249 n R d + 1 := by linarith
  have hP1 : 1 ≤ ((C₃ n R d : ℝ) + h_step_4249 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) := by
    have h2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_step_10679 h2) h3
  have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith
  have hP2 : 1 ≤ ((C₃ n R d : ℝ) + h_step_4249 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 (by linarith)
  have h_step_8501 : ((n.factorial : ℝ) + 1) * h_step_5466 ≤ AuxStruct114 := by
    refine le_trans ?_ h_step_47881
    have e2 : 1 ≤ ((C₃ n R d : ℝ) + h_step_4249 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
        ((s : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 hs1
    calc ((n.factorial : ℝ) + 1) * h_step_5466 ≤ ((n.factorial : ℝ) + 1) * (1 + h_step_5466) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (((C₃ n R d : ℝ) + h_step_4249 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((s : ℝ) + 1)) *
          (((n.factorial : ℝ) + 1) * (1 + h_step_5466)) := le_mul_of_one_le_left (by positivity) e2
      _ = _ := by ring
  have h_step_19301 : ((C₃ n R d : ℝ) + h_step_4249 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) ≤ AuxStruct114 := by
    refine le_trans ?_ h_step_47881
    have e2 : 1 ≤ ((s : ℝ) + 1) * (1 + h_step_5466) := one_le_mul_of_one_le_of_one_le hs1 (by linarith)
    calc ((C₃ n R d : ℝ) + h_step_4249 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)
        ≤ (((C₃ n R d : ℝ) + h_step_4249 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)) * (((s : ℝ) + 1) * (1 + h_step_5466)) :=
          le_mul_of_one_le_right (by linarith) e2
      _ = _ := by ring
  have h_step_43244 : 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + h_step_4249 n R d + 1) ≤ AuxStruct114 := by
    refine le_trans ?_ h_step_47881
    have t1 : 2 * (n.factorial : ℝ) ≤ ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((n.factorial : ℝ) + 1) *
        (1 + h_step_5466) := by
      have a1 : (2 : ℝ) ≤ (d : ℝ) + 1 := by linarith
      have a2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
      have a3 : (n.factorial : ℝ) ≤ n.factorial + 1 := by linarith
      have aux_sym_6438 : (1 : ℝ) ≤ 1 + h_step_5466 := by linarith
      calc 2 * (n.factorial : ℝ) = 1 * 2 * n.factorial * 1 := by ring
        _ ≤ _ := by gcongr
    calc 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + h_step_4249 n R d + 1)
        = (((C₃ n R d : ℝ) + h_step_4249 n R d + 1) * ((s : ℝ) + 1)) * (2 * n.factorial) := by ring
      _ ≤ (((C₃ n R d : ℝ) + h_step_4249 n R d + 1) * ((s : ℝ) + 1)) * (((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * (1 + h_step_5466)) := mul_le_mul_of_nonneg_left t1 (by positivity)
      _ = _ := by ring
  have aux_sym_4939 : 1 ≤ AuxStruct114 := le_trans hP2 h_step_19301
  have hGX : AuxStruct114 * X ≤ h := hG
  have h_step_22194 : X ≤ h := le_trans (le_mul_of_one_le_left (by linarith) aux_sym_4939) hGX
  have aux_sym_8602 : 0 < h := by linarith
  have aux_sym_1930 : 0 < n := by omega
  have hmono : Monotone lam := aux_sym_2099.aux_lem_448
  have hx0 := (aux_sym_2099.2 ⟨0, aux_sym_1930⟩).1
  have h_step_41741 := finrank_exp_le_of_place_lem_2 h_step_39252 hL hh₁ T h_step_14247 aux_sym_5389 h_step_34781.1 b (h + S₀) hb (x ⟨0, aux_sym_1930⟩) hx0.1
    (aux_sym_2099.1.ne_zero _)
  rw [← (aux_sym_2099.2 ⟨0, aux_sym_1930⟩).2.1, hd] at h_step_41741
  have h_step_21137 : 0 < Real.exp (-(h + S₀)) *
      (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d + 1))⁻¹ := by positivity
  have h_step_28415 : 0 < lam ⟨0, aux_sym_1930⟩ := lt_of_lt_of_le h_step_21137 h_step_41741
  have h_step_25968 : ∀ i, 0 < lam i := fun i =>
    lt_of_lt_of_le h_step_28415 (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  have h_step_19097 : 0 ≤ Real.log n.factorial := Real.log_nonneg h_step_37172
  have h_step_491 : -(h + S₀) - ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
      Real.log (lam ⟨0, aux_sym_1930⟩) := by
    have := Real.log_le_log h_step_21137 h_step_41741
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_inv, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
    push_cast at this
    linarith
  have h_step_34212 : ∀ i, Real.log (lam ⟨0, aux_sym_1930⟩) ≤ Real.log (lam i) := fun i =>
    Real.log_le_log h_step_28415 (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  set h_step_48085 := ∑ i, Real.log (lam i) with h_step_6095
  have hMk := hM n R d K hd L h₁ hL hh₁ T h_step_14247 aux_sym_5389 h_step_34781 a b x lam aux_sym_2099
  rw [Real.log_prod (s := Finset.univ) (f := lam) (fun i _ => (h_step_25968 i).ne')] at hMk
  have h_step_22745 : (d : ℝ) * h_step_48085 + placeLogSumDef (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) a b ≤ C₃ n R d * numberFieldLogDef_7 K h₁ :=
    (abs_le.mp hMk).2
  have h_step_26762 : h_step_48085 ≤ R * h + S₀ + C₃ n R d * numberFieldLogDef_7 K h₁ := by
    have h2 : (C₃ n R d : ℝ) * numberFieldLogDef_7 K h₁ ≤ d * (C₃ n R d * numberFieldLogDef_7 K h₁) :=
      le_mul_of_one_le_left (mul_nonneg h_step_28926 (by linarith)) aux_sym_1538
    have : (d : ℝ) * h_step_48085 ≤ d * (R * h + S₀ + C₃ n R d * numberFieldLogDef_7 K h₁) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have h_step_51884 : k - 1 < n := by omega
  set aux_sym_10411 := Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, h_step_51884⟩) with h_step_51117
  have h_step_13665 : Real.log (placeIdealFinsetDef T) / d + h / ((s : ℝ) + 1) ≤ aux_sym_10411 := aux_sym_3898
  have h_step_24109 : h / ((s : ℝ) + 1) ≤ aux_sym_10411 := by linarith [div_nonneg aux_sym_4786 aux_sym_6653]
  have h_step_25155 : 0 ≤ aux_sym_10411 := le_trans (div_nonneg aux_sym_8602.le (by positivity)) h_step_24109
  obtain ⟨g, π, h_step_41396, h_step_47701, h_step_51058⟩ := hE n R d K hd L h₁ hL hh₁ T h_step_14247 aux_sym_5389 h_step_34781 a b x lam aux_sym_2099
  have h_step_44826 : ∀ j, ∃ t : Fin n → K, (∀ i, j ≤ i → t i = 0) ∧ g j = x j + ∑ i, t i • x i :=
    fun j => by
      obtain ⟨t, -, aux_sym_9449, h_step_9107⟩ := h_step_47701 j
      exact ⟨t, aux_sym_9449, h_step_9107⟩
  have h_step_42210 := eq_of_sum_lem_35 h_step_44826 k hk.le
  obtain ⟨ξ, y, h_step_12211, h_step_18890, h_step_39505, h_step_44324, h_step_5562⟩ :=
    h_step_38099 K n k hk g (lin_indep_lem_10 aux_sym_2099.1 h_step_44826)
  have hp1 : 1 ≤ n - k := by omega
  have hkp : k + (n - k) = n := by omega
  have hgint : ∀ j i, IsIntegral ℤ (g j i) := fun j i => (h_step_41396 j).1 i
  have h_step_6147 : ∀ c i, IsIntegral ℤ (y c i) := fun c i => by
    obtain ⟨J, aux_sym_5952, -, hyc⟩ := h_step_5562 c
    rw [hyc]
    exact det_of_matrix_lem_8 _ fun _ _ => hgint _ _
  let y' : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) → 𝓞 K :=
    fun c i => ⟨y c i, h_step_6147 c i⟩
  have h_step_18010 : ∀ r j, IsIntegral ℤ (L r j) := fun r j => (hL r j).1
  have h_step_3785 : ∀ w, (matrixDef_208 L (h_step_14247 w)).det ≠ 0 := fun w => det_ne_zero_of_matrix_lin_indep_lem_2 (h_step_34781.1 w)
  have h_step_46286 : ∀ v ∈ T, (matrixDef_208 L (aux_sym_5389 v)).det ≠ 0 :=
    fun v aux_sym_6589 => det_ne_zero_of_matrix_lin_indep_lem_2 (h_step_34781.2 v aux_sym_6589)
  let aux_sym_7350 : Finset (Fin n) :=
    Finset.univ.image fun a : Fin (n - k) => (⟨k + a.val, by have := a.isLt; omega⟩ : Fin n)
  let cond : InfinitePlace K → Fin (n.choose (n - k)) → Prop := fun w I =>
    Finset.univ.image (fun a => (π w).symm (aux_decl_1017 n (n - k) I a)) = aux_sym_7350
  let rat : ℝ := lam ⟨k - 1, h_step_51884⟩ / lam ⟨k, hk⟩
  let F : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => if cond w I then rat else 1
  let aux_sym_2926 : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I =>
    (n - k).factorial * Real.exp (h_step_4249 n R d * numberFieldLogDef_7 K h₁) ^ (n - k) *
      (∏ j, Real.exp (b w (aux_decl_1017 n (n - k) I j))) *
      ((∏ j, lam ((π w).symm (aux_decl_1017 n (n - k) I j))) * F w I)
  have h_step_32471 : 0 < rat := div_pos (h_step_25968 _) (h_step_25968 _)
  have h_step_44760 : rat ≤ 1 := (div_le_one (h_step_25968 _)).mpr (hmono (Fin.mk_le_mk.mpr (Nat.sub_le k 1)))
  have hF0 : ∀ w I, 0 < F w I := fun w I => by
    simp only [F]
    split_ifs
    · exact h_step_32471
    · exact one_pos
  have h_step_40152 : ∀ w I, 0 < aux_sym_2926 w I := fun w I => by
    have hP : 0 < ∏ j, lam ((π w).symm (aux_decl_1017 n (n - k) I j)) :=
      Finset.prod_pos fun _ _ => h_step_25968 _
    exact mul_pos (mul_pos (by positivity) (Finset.prod_pos fun _ _ => Real.exp_pos _))
      (mul_pos hP (hF0 w I))
  have hinj : ∀ (w : InfinitePlace K) (I : Fin (n.choose (n - k))),
      Function.Injective fun a => (π w).symm (aux_decl_1017 n (n - k) I a) :=
    fun w I => (π w).symm.injective.comp (aux_injective_lem_346 n (n - k) I)
  have hwy : ∀ w I c, w ((matrixDetDef_40 (n - k) (matrixDef_208 L (h_step_14247 w)) *ᵥ y c) I) ≤ aux_sym_2926 w I := by
    intro w I c
    obtain ⟨J, aux_sym_5952, h_step_31735, hyc⟩ := h_step_5562 c
    rw [hyc, ← (hCB K n (n - k) (matrixDef_208 L (h_step_14247 w)) (matrixDef_208 L (h_step_14247 w))).2.2]
    have aux_sym_6395 := h_step_39252 K w.1 (n - k)
      (Matrix.of fun a b' => (matrixDef_208 L (h_step_14247 w) *ᵥ g (J.orderEmbOfFin aux_sym_5952 b')) (aux_decl_1017 n (n - k) I
          a))
      (fun a => Real.exp (b w (aux_decl_1017 n (n - k) I a)))
      (fun a => lam ((π w).symm (aux_decl_1017 n (n - k) I a))) (fun b' => lam (J.orderEmbOfFin aux_sym_5952 b'))
      (Real.exp (h_step_4249 n R d * numberFieldLogDef_7 K h₁))
      (Real.exp_pos _).le (fun _ => (Real.exp_pos _).le) (fun _ => (h_step_25968 _).le)
      (fun _ => (h_step_25968 _).le) (fun a b' => by
        have h1 := h_step_51058 w ((π w).symm (aux_decl_1017 n (n - k) I a)) (J.orderEmbOfFin aux_sym_5952 b')
        rw [Equiv.apply_symm_apply, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
        refine le_of_le_of_eq h1 ?_
        ring)
    have h_step_55721 : min (∏ a, lam ((π w).symm (aux_decl_1017 n (n - k) I a)))
        (∏ b', lam (J.orderEmbOfFin aux_sym_5952 b')) ≤
        (∏ a, lam ((π w).symm (aux_decl_1017 n (n - k) I a))) * F w I := by
      by_cases hc : cond w I
      · simp only [F, rat, hc, ↓reduceIte]
        have e1 : ∏ i ∈ Finset.univ.image (fun a => (π w).symm (aux_decl_1017 n (n - k) I a)), lam i =
            ∏ a, lam ((π w).symm (aux_decl_1017 n (n - k) I a)) :=
          Finset.prod_image fun a _ b' _ hab => hinj w I hab
        have e2 : ∏ i ∈ aux_sym_7350, lam i = ∏ a : Fin (n - k), lam ⟨k + a.val, by have := a.isLt; omega⟩ :=
          Finset.prod_image fun a _ b' _ hab => Fin.ext (by simpa using hab)
        have hc' : Finset.univ.image (fun a => (π w).symm (aux_decl_1017 n (n - k) I a)) = aux_sym_7350 := hc
        have key := prod_le_of_finset_card_lem hkp aux_sym_6640 hp1 lam (fun i => (h_step_25968 i).le) hmono J aux_sym_5952
          h_step_31735
        refine (min_le_right _ _).trans ?_
        rw [← e1, hc', e2, mul_div_assoc', le_div_iff₀ (h_step_25968 _)]
        exact le_of_le_of_eq key (mul_comm _ _)
      · simp only [F, hc, ↓reduceIte, mul_one]
        exact min_le_left _ _
    calc w (aux_sym_245 (fun b' => matrixDef_208 L (h_step_14247 w) *ᵥ g (J.orderEmbOfFin aux_sym_5952 b')) I)
        = w.1 (Matrix.of fun a b' =>
            (matrixDef_208 L (h_step_14247 w) *ᵥ g (J.orderEmbOfFin aux_sym_5952 b')) (aux_decl_1017 n (n - k) I a)).det := rfl
      _ ≤ _ := aux_sym_6395
      _ ≤ aux_sym_2926 w I := by
        simp only [aux_sym_2926]
        gcongr
  have h_step_16587 : ∀ w I, Real.log (F w I) ≤ 0 := fun w I => by
    simp only [F]
    split_ifs
    · exact Real.log_nonpos h_step_32471.le h_step_44760
    · simp
  have h_step_44801 : ∀ w I, Real.log (aux_sym_2926 w I) = Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (h_step_4249 n R d * numberFieldLogDef_7 K h₁) + ∑ j, b w (aux_decl_1017 n (n - k) I j) +
      ∑ j, Real.log (lam ((π w).symm (aux_decl_1017 n (n - k) I j))) + Real.log (F w I) := fun w I => by
    have hf : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have h_step_42058 : Real.exp (h_step_4249 n R d * numberFieldLogDef_7 K h₁) ^ (n - k) ≠ 0 := by positivity
    have hP1 : ∏ j, Real.exp (b w (aux_decl_1017 n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => Real.exp_pos _).ne'
    have hP2 : ∏ j, lam ((π w).symm (aux_decl_1017 n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => h_step_25968 _).ne'
    simp only [aux_sym_2926]
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero hf h_step_42058) hP1) (mul_ne_zero hP2 (hF0 w I).ne'),
      Real.log_mul (mul_ne_zero hf h_step_42058) hP1, Real.log_mul hf h_step_42058, Real.log_mul hP2 (hF0 w I).ne',
      Real.log_pow, Real.log_exp,
      Real.log_prod (s := Finset.univ) (f := fun j => Real.exp (b w (aux_decl_1017 n (n - k) I j)))
        (fun j _ => (Real.exp_pos _).ne'),
      Real.log_prod (s := Finset.univ) (f := fun j => lam ((π w).symm (aux_decl_1017 n (n - k) I j)))
        (fun j _ => (h_step_25968 _).ne')]
    simp only [Real.log_exp]
    ring
  have h_step_21604 : ∀ w, ∑ I, Real.log (F w I) ≤ -aux_sym_10411 := fun w => by
    let S : Finset (Fin n) := aux_sym_7350.map (π w).toEmbedding
    have h_step_32664 : aux_sym_7350.card = n - k := by
      rw [Finset.card_image_of_injective _ (fun a b' hab => Fin.ext (by simpa using hab))]
      simp
    have hS : S.card = n - k := by simp only [S, Finset.card_map, h_step_32664]
    have hr : aux_decl_1017 n (n - k) (auxDef_9226 n (n - k) ⟨S, hS⟩) = S.orderEmbOfFin hS := by
      simp [aux_decl_1017]
    have hc : cond w (auxDef_9226 n (n - k) ⟨S, hS⟩) := by
      show Finset.univ.image
        (fun a => (π w).symm (aux_decl_1017 n (n - k) (auxDef_9226 n (n - k) ⟨S, hS⟩) a)) = aux_sym_7350
      have e1 : (Finset.univ.image (S.orderEmbOfFin hS)).image (π w).symm =
          Finset.univ.image (fun a => (π w).symm (S.orderEmbOfFin hS a)) := by
        rw [Finset.image_image]
        rfl
      rw [hr, ← e1, Finset.image_orderEmbOfFin_univ]
      simp only [S]
      rw [Finset.map_eq_image, Finset.image_image]
      simp
    obtain ⟨I₀, hI₀⟩ : ∃ I₀, cond w I₀ := ⟨_, hc⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I₀)]
    have h1 : ∑ I ∈ Finset.univ.erase I₀, Real.log (F w I) ≤ 0 :=
      Finset.sum_nonpos fun I _ => h_step_16587 w I
    have h2 : Real.log (F w I₀) = -aux_sym_10411 := by
      simp only [F, hI₀, ↓reduceIte, rat, h_step_51117]
      rw [← inv_div, Real.log_inv]
    linarith
  have h_step_39578 : ∀ w I, ∑ j, Real.log (lam ((π w).symm (aux_decl_1017 n (n - k) I j))) ≤
      h_step_48085 - k * Real.log (lam ⟨0, aux_sym_1930⟩) := fun w I => by
    let S' := Finset.univ.image fun j => (π w).symm (aux_decl_1017 n (n - k) I j)
    have h1 : ∑ j, Real.log (lam ((π w).symm (aux_decl_1017 n (n - k) I j))) =
        ∑ i ∈ S', Real.log (lam i) :=
      (Finset.sum_image (s := Finset.univ) (f := fun i => Real.log (lam i))
        fun a _ b' _ hab => hinj w I hab).symm
    have hcard : S'.card = n - k := by
      have := Finset.card_image_of_injective (Finset.univ : Finset (Fin (n - k))) (hinj w I)
      simpa using this
    have h2 : ∑ i ∈ S', Real.log (lam i) + ∑ i ∈ S'ᶜ, Real.log (lam i) = h_step_48085 :=
      Finset.sum_add_sum_compl _ _
    have hc : S'ᶜ.card = k := by rw [Finset.card_compl, hcard, Fintype.card_fin]; omega
    have h3 : (k : ℝ) * Real.log (lam ⟨0, aux_sym_1930⟩) ≤ ∑ i ∈ S'ᶜ, Real.log (lam i) := by
      calc (k : ℝ) * Real.log (lam ⟨0, aux_sym_1930⟩) = ∑ i ∈ S'ᶜ, Real.log (lam ⟨0, aux_sym_1930⟩) := by
            rw [Finset.sum_const, hc, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => h_step_34212 i
    linarith
  have hcast : ((n - k : ℕ) : ℝ) = n - k := by rw [Nat.cast_sub hk.le]
  have h_step_7784 : ∀ w I, ∑ j, b w (aux_decl_1017 n (n - k) I j) ≤ ((n : ℝ) - k) * (h + S₀) := fun w I => by
    calc ∑ j, b w (aux_decl_1017 n (n - k) I j) ≤ ∑ j : Fin (n - k), (h + S₀) :=
          Finset.sum_le_sum fun j _ => hb w _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast]
  have aux_sym_6075 : Real.log n.factorial ≤ n.factorial := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n.factorial)
    linarith
  have h_step_31819 : Real.log ((n - k).factorial) ≤ Real.log n.factorial :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.sub_le n k))
  have aux_sym_11025 : (k : ℝ) ≤ n := by exact_mod_cast hk.le
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hCs : (0 : ℝ) ≤ h_step_4249 n R d * numberFieldLogDef_7 K h₁ := mul_nonneg h_step_6027 (by linarith)
  have h_step_12541 : (0 : ℝ) ≤ C₃ n R d * numberFieldLogDef_7 K h₁ := mul_nonneg h_step_28926 (by linarith)
  have h_step_2275 : ((n : ℝ) + 1) * S₀ + Real.log n.factorial + n * (h_step_4249 n R d * numberFieldLogDef_7 K h₁) +
      C₃ n R d * numberFieldLogDef_7 K h₁ + k * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤ h := by
    have r1 : (n : ℝ) * h₁ ≤ n * X := mul_le_mul_of_nonneg_left h_step_10701 (Nat.cast_nonneg _)
    have aux_sym_3922 : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
    have aux_sym_1323 : Real.log n.factorial + n * h₁ ≤ (n.factorial + n) * X := by linarith
    have hA : 0 ≤ Real.log n.factorial + n * h₁ := by
      have := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hh₁
      linarith
    have h_step_32151 : (k : ℝ) * ((d : ℝ) + 1) ≤ n * ((d : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right aux_sym_11025 (by linarith)
    have aux_sym_1492 : (k : ℝ) * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
        n * ((d : ℝ) + 1) * ((n.factorial + n) * X) :=
      le_trans (mul_le_mul_of_nonneg_right h_step_32151 hA) (mul_le_mul_of_nonneg_left aux_sym_1323 (by positivity))
    have aux_sym_5944 := aux_le_lem_6502 n d (C₃ n R d) (h_step_4249 n R d) (by omega)
    have aux_sym_4257 : (n : ℝ) * (h_step_4249 n R d * numberFieldLogDef_7 K h₁) ≤ n * (h_step_4249 n R d * X) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_1652 h_step_6027) (Nat.cast_nonneg _)
    have aux_sym_9620 : (C₃ n R d : ℝ) * numberFieldLogDef_7 K h₁ ≤ C₃ n R d * X := mul_le_mul_of_nonneg_left h_step_1652 h_step_28926
    have aux_sym_4065 : ((n : ℝ) + 1) * S₀ ≤ ((n : ℝ) + 1) * X := mul_le_mul_of_nonneg_left h_step_21253 (by
        positivity)
    have h_step_24688 : (((n : ℝ) + 1) + n.factorial + n * h_step_4249 n R d + C₃ n R d +
        n * ((d : ℝ) + 1) * (n.factorial + n)) * X ≤ AuxStruct114 * X :=
      mul_le_mul_of_nonneg_right (aux_sym_5944.trans h_step_19301) (by linarith)
    linarith
  have h_step_15765 : 0 < ((n : ℝ) + R + 1) * h := mul_pos (by positivity) aux_sym_8602
  have h_step_22760 : ∀ w I, Real.log (aux_sym_2926 w I) ≤ ((n : ℝ) + R + 1) * h := fun w I => by
    rw [h_step_44801]
    have e2 : ((n - k : ℕ) : ℝ) * (h_step_4249 n R d * numberFieldLogDef_7 K h₁) ≤ n * (h_step_4249 n R d * numberFieldLogDef_7 K h₁) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n k) hCs
    have aux_sym_8197 : (k : ℝ) * (-(Real.log (lam ⟨0, aux_sym_1930⟩))) ≤
        k * ((h + S₀) + ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁)) :=
      mul_le_mul_of_nonneg_left (by linarith) aux_sym_6142
    linarith [h_step_7784 w I, h_step_39578 w I, h_step_16587 w I]
  set J : ℝ := ((n : ℝ) + R + 1) * h with aux_sym_5952
  have h_step_9750 : J ≠ 0 := h_step_15765.ne'
  let c : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => Real.log (aux_sym_2926 w I) / J
  have aux_sym_4200 : ∀ w I, Real.exp (c w I * J) = aux_sym_2926 w I := fun w I => by
    simp only [c]
    rw [div_mul_cancel₀ _ h_step_9750, Real.exp_log (h_step_40152 w I)]
  have hc1 : ∀ w I, c w I ≤ 1 := fun w I => (div_le_one h_step_15765).mpr (h_step_22760 w I)
  have hper : ∀ w, ∑ I, Real.log (aux_sym_2926 w I) ≤
      (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (h_step_4249 n R d * numberFieldLogDef_7 K h₁)) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ r, b w r +
      ((n - 1).choose (n - k - 1) : ℝ) * h_step_48085 - aux_sym_10411 := fun w => by
    rw [Finset.sum_congr rfl fun I _ => h_step_44801 w I]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have s1 := sum_lem_20 hp1 (b w)
    have aux_sym_7858 : ∑ r, Real.log (lam ((π w).symm r)) = h_step_48085 :=
      Equiv.sum_comp (π w).symm fun i => Real.log (lam i)
    have s2 : ∑ I : Fin (n.choose (n - k)), ∑ j, Real.log (lam ((π w).symm (aux_decl_1017 n (n - k) I
        j))) =
        ((n - 1).choose (n - k - 1) : ℝ) * h_step_48085 := by
      rw [← aux_sym_7858]
      exact sum_lem_20 hp1 fun r => Real.log (lam ((π w).symm r))
    have := h_step_21604 w
    linarith
  have h_step_5457 : ∑ w : InfinitePlace K, (w.mult : ℝ) = d := by
    rw [← hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hm0 : (0 : ℝ) ≤ ((n - 1).choose (n - k - 1) : ℝ) := Nat.cast_nonneg _
  let a' : FinitePlace K → Fin (n.choose (n - k)) → ℕ := fun v I => ∑ j, a v (aux_decl_1017 n (n - k) I j)
  have h_step_27898 : ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (placeIdealDef_2 v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hs : ∑ I : Fin (n.choose (n - k)), ∑ j, (a v (aux_decl_1017 n (n - k) I j) : ℝ) =
        ((n - 1).choose (n - k - 1) : ℝ) * ∑ i, (a v i : ℝ) :=
      sum_lem_20 hp1 fun r => (a v r : ℝ)
    simp only [a', Nat.cast_sum, ← Finset.sum_mul, placeIdealDef_2]
    rw [hs]
    ring
  have h_step_42457 : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J =
      ∑ w, (w.mult : ℝ) * ∑ I, Real.log (aux_sym_2926 w I) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [c]
    rw [mul_assoc, div_mul_cancel₀ _ h_step_9750]
  have h_step_17794 : ∑ w, (w.mult : ℝ) * ∑ I, Real.log (aux_sym_2926 w I) ≤
      (d : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (h_step_4249 n R d * numberFieldLogDef_7 K h₁)) + ((n - 1).choose (n - k - 1) :
            ℝ) * h_step_48085 - aux_sym_10411) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ w, (w.mult : ℝ) * ∑ r, b w r := by
    have hC : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ I, Real.log (aux_sym_2926 w I) ≤
        (w.mult : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (h_step_4249 n R d * numberFieldLogDef_7 K h₁)) + ((n - 1).choose (n - k - 1) :
            ℝ) * h_step_48085 - aux_sym_10411) +
        ((n - 1).choose (n - k - 1) : ℝ) * ((w.mult : ℝ) * ∑ r, b w r) := fun w => by
      have := mul_le_mul_of_nonneg_left (hper w) (Nat.cast_nonneg w.mult : (0 : ℝ) ≤ w.mult)
      linarith
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hC w
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h_step_5457] at hsum
    linarith [hsum]
  have h_step_27034 : placeLogSumDef (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) a b = (∑ w, (w.mult : ℝ) * ∑ r, b w r) -
      ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (placeIdealDef_2 v) := rfl
  have h_step_12081 : (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (h_step_4249 n R d * numberFieldLogDef_7 K h₁)) ≤ n.factorial * (1 + h_step_4249 n R d * numberFieldLogDef_7 K h₁) := by
    have e1 : (n.choose (n - k) * (n - k).factorial : ℝ) ≤ n.factorial := by
      exact_mod_cast aux_le_lem_1262 (Nat.sub_le n k)
    have e2 : Real.log ((n - k).factorial) ≤ (n - k).factorial := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n - k).factorial)
      linarith
    have aux_sym_7858 : ((n - k : ℕ) : ℝ) ≤ (n - k).factorial := by exact_mod_cast Nat.self_le_factorial _
    have aux_sym_6804 : (0 : ℝ) ≤ (n.choose (n - k) : ℝ) := Nat.cast_nonneg _
    have aux_sym_755 : (n.choose (n - k) : ℝ) * Real.log ((n - k).factorial) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left e2 aux_sym_6804) e1
    have aux_sym_6595 : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left aux_sym_7858 aux_sym_6804) e1
    have aux_sym_8197 : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) * (h_step_4249 n R d * numberFieldLogDef_7 K h₁) ≤
        n.factorial * (h_step_4249 n R d * numberFieldLogDef_7 K h₁) := mul_le_mul_of_nonneg_right aux_sym_6595 hCs
    linarith
  have h_step_30578 : ((n - 1).choose (n - k - 1) : ℝ) ≤ n.factorial := by
    have e1 : (n - 1).choose (n - k - 1) * (n - k - 1).factorial ≤ (n - 1).factorial :=
      aux_le_lem_1262 (by omega)
    have e2 : (n - 1).choose (n - k - 1) ≤ (n - 1).factorial :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)) e1
    have aux_sym_7858 : (n - 1).factorial ≤ n.factorial := Nat.factorial_le (Nat.sub_le n 1)
    exact_mod_cast e2.trans aux_sym_7858
  have hW : 2 * ((s : ℝ) + 1) * ((d : ℝ) * ((n.choose (n - k) : ℝ) *
      (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (h_step_4249 n R d * numberFieldLogDef_7 K h₁))) +
      ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * numberFieldLogDef_7 K h₁)) ≤ d * h := by
    have e1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (h_step_4249 n R d * numberFieldLogDef_7 K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * numberFieldLogDef_7 K h₁) ≤
        d * (n.factorial * (((C₃ n R d : ℝ) + h_step_4249 n R d + 1) * X)) := by
      have f1 := mul_le_mul_of_nonneg_left h_step_12081 aux_sym_6653
      have f2 : ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * numberFieldLogDef_7 K h₁) ≤
          n.factorial * (C₃ n R d * numberFieldLogDef_7 K h₁) := mul_le_mul_of_nonneg_right h_step_30578 h_step_12541
      have aux_sym_2616 : (n.factorial : ℝ) * (C₃ n R d * numberFieldLogDef_7 K h₁) ≤
          d * (n.factorial * (C₃ n R d * numberFieldLogDef_7 K h₁)) :=
        le_mul_of_one_le_left (mul_nonneg (by positivity) h_step_12541) aux_sym_1538
      have aux_sym_9157 : 1 + h_step_4249 n R d * numberFieldLogDef_7 K h₁ + C₃ n R d * numberFieldLogDef_7 K h₁ ≤
          ((C₃ n R d : ℝ) + h_step_4249 n R d + 1) * X := by
        linarith [mul_le_mul_of_nonneg_left h_step_1652 h_step_6027, mul_le_mul_of_nonneg_left h_step_1652 h_step_28926]
      have aux_sym_3991 : (d : ℝ) * (n.factorial * (1 + h_step_4249 n R d * numberFieldLogDef_7 K h₁ + C₃ n R d * numberFieldLogDef_7 K h₁)) ≤
          d * (n.factorial * (((C₃ n R d : ℝ) + h_step_4249 n R d + 1) * X)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aux_sym_9157 (by positivity)) aux_sym_6653
      linarith
    have e2 : 2 * ((s : ℝ) + 1) * (d * (n.factorial * (((C₃ n R d : ℝ) + h_step_4249 n R d + 1) * X))) ≤
        d * (AuxStruct114 * X) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_43244 (by
          linarith : (0 : ℝ) ≤ X))
        aux_sym_6653
      linarith
    have aux_sym_7858 : (d : ℝ) * (AuxStruct114 * X) ≤ d * h := mul_le_mul_of_nonneg_left hGX aux_sym_6653
    have e0 : 0 ≤ 2 * ((s : ℝ) + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_left e1 e0]
  have h_step_8468 : ((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1) := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    push_cast
    ring
  have h_step_1897 : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J -
      ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
        Real.log (placeIdealFinsetDef T) ≤
      -((d : ℝ) * J / (((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1)) := by
    rw [h_step_42457, h_step_27898, h_step_8468]
    have hJt : (d : ℝ) * J / (2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1)) =
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [aux_sym_5952]
      have : ((n : ℝ) + R + 1) ≠ 0 := by positivity
      field_simp
    rw [hJt]
    have h_step_52723 : (0 : ℝ) < 2 * ((s : ℝ) + 1) := by positivity
    have g1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (h_step_4249 n R d * numberFieldLogDef_7 K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * numberFieldLogDef_7 K h₁) ≤
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [le_div_iff₀ h_step_52723]
      linarith
    have g2 : (d : ℝ) * h / ((s : ℝ) + 1) + Real.log (placeIdealFinsetDef T) ≤ d * aux_sym_10411 := by
      have e1 := mul_le_mul_of_nonneg_left h_step_13665 aux_sym_6653
      have e2 : (d : ℝ) * (Real.log (placeIdealFinsetDef T) / d) = Real.log (placeIdealFinsetDef T) := by
        field_simp
      rw [mul_add, e2, ← mul_div_assoc] at e1
      linarith
    have aux_sym_8244 : (d : ℝ) * h / (2 * ((s : ℝ) + 1)) = (d : ℝ) * h / ((s : ℝ) + 1) / 2 := by
      field_simp
    have aux_sym_10718 := mul_le_mul_of_nonneg_left h_step_22745 hm0
    rw [h_step_27034] at aux_sym_10718
    linarith [h_step_17794, g1, g2, aux_sym_8244, aux_sym_10718]
  have hvol : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J - placeIdealLogDef_5 T a' ≤
      -((d : ℝ) * J / (((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1)) := by
    have := ideal_log_le_of_place_lem_8 T a'
    linarith
  have hfin : ∀ v ∈ T, ∀ (I : Fin (n.choose (n - k))) (c' : Fin (n.choose (n - k) - 1)),
      v (sumDef_149 (matrixDetDef_25 L h_step_18010 (n - k)) (finFunctionFinEquiv (aux_sym_5389 v)) I
        fun j => ((y' c' j : 𝓞 K) : K)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
    intro v aux_sym_6589 I c'
    rw [of_det_lem_4 hCB L h_step_18010 (n - k) (aux_sym_5389 v) (h_step_46286 v aux_sym_6589)]
    obtain ⟨J, aux_sym_5952, -, hyc⟩ := h_step_5562 c'
    change v ((matrixDetDef_40 (n - k) (matrixDef_208 L (aux_sym_5389 v)) *ᵥ y c') I) ≤ _
    rw [hyc, ← (hCB K n (n - k) (matrixDef_208 L (aux_sym_5389 v)) (matrixDef_208 L (aux_sym_5389 v))).2.2]
    have aux_sym_6395 := h_step_36136 K v.1 (fun p q => FinitePlace.add_le v p q) (n - k)
      (Matrix.of fun i b' => (matrixDef_208 L (aux_sym_5389 v) *ᵥ g (J.orderEmbOfFin aux_sym_5952 b')) (aux_decl_1017 n (n - k) I
          i))
      (fun i => placeIdealDef_2 v ^ (-(a v (aux_decl_1017 n (n - k) I i) : ℤ)))
      (fun i b' => (h_step_41396 (J.orderEmbOfFin aux_sym_5952 b')).2 v aux_sym_6589 _)
    calc v (aux_sym_245 (fun b' => matrixDef_208 L (aux_sym_5389 v) *ᵥ g (J.orderEmbOfFin aux_sym_5952 b')) I)
        = v.1 (Matrix.of fun i b' =>
            (matrixDef_208 L (aux_sym_5389 v) *ᵥ g (J.orderEmbOfFin aux_sym_5952 b')) (aux_decl_1017 n (n - k) I i)).det := rfl
      _ ≤ _ := aux_sym_6395
      _ = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
        simp only [placeIdealDef_2, _root_.zpow_neg, _root_.zpow_natCast, a']
        rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  have h_step_16030 : (aux_sym_10419 (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) *
      matrixLogDef_2 (matrixDetDef_25 L h_step_18010 (n - k)) ≤ J := by
    have h_step_39777 : (aux_sym_10419 (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) = h_step_5466 := by
      rw [Nat.choose_symm hk.le]
    rw [h_step_39777]
    have hB : matrixISupDef_3 (matrixDetDef_25 L h_step_18010 (n - k)) ≤ (n - k).factorial * Real.exp ((n - k : ℕ) *
        h₁) :=
      exp_le_lem_38 hL hh₁ (n - k)
    have hB1 : 1 ≤ matrixISupDef_3 (matrixDetDef_25 L h_step_18010 (n - k)) := le_max_left _ _
    have h_step_47213 : Real.log (matrixISupDef_3 (matrixDetDef_25 L h_step_18010 (n - k))) ≤
        Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * h₁ := by
      have := Real.log_le_log (by linarith) hB
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
      exact this
    have hpn : ((n - k : ℕ) : ℝ) * h₁ ≤ n * X :=
      mul_le_mul (by exact_mod_cast Nat.sub_le n k) h_step_10701 hh₁ (Nat.cast_nonneg _)
    have aux_sym_6672 : (n : ℝ) ≤ n.factorial := by exact_mod_cast Nat.self_le_factorial n
    have h_step_28323 : matrixLogDef_2 (matrixDetDef_25 L h_step_18010 (n - k)) ≤ 2 * ((n.factorial : ℝ) + 1) * X := by
      unfold matrixLogDef_2
      have aux_sym_3922 : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
      have h_step_35026 : (n : ℝ) * X ≤ n.factorial * X := mul_le_mul_of_nonneg_right aux_sym_6672 (by linarith)
      have aux_sym_1366 : 1 + Real.log |(discr K : ℝ)| ≤ X := by
        simp only [hX, numberFieldLogDef_7]
        linarith
      linarith
    calc (h_step_5466 : ℝ) * matrixLogDef_2 (matrixDetDef_25 L h_step_18010 (n - k)) ≤ h_step_5466 * (2 * ((n.factorial : ℝ) + 1) * X) :=
          mul_le_mul_of_nonneg_left h_step_28323 h_step_37526
      _ = 2 * (((n.factorial : ℝ) + 1) * h_step_5466) * X := by ring
      _ ≤ 2 * AuxStruct114 * X := by
          have := mul_le_mul_of_nonneg_right h_step_8501 (show (0 : ℝ) ≤ X by linarith)
          linarith
      _ ≤ 2 * h := by linarith
      _ ≤ J := by
          rw [aux_sym_5952]
          have : (2 : ℝ) ≤ (n : ℝ) + R + 1 := by
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          exact mul_le_mul_of_nonneg_right this aux_sym_8602.le
  have hres := hH (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u (aux_le_lem_10481 hk
      aux_sym_6640)
    K hd (matrixDetDef_25 L h_step_18010 (n - k)) (det_ne_zero_lem_10 L h_step_18010 (n - k)) T
    (fun w => finFunctionFinEquiv (h_step_14247 w)) (fun v => finFunctionFinEquiv (aux_sym_5389 v)) y' h_step_39505 c a' J hc1
    (fun w I c' => by
      rw [aux_sym_4200, of_det_lem_4 hCB L h_step_18010 (n - k) (h_step_14247 w) (h_step_3785 w)]
      exact hwy w I c')
    hfin hvol h_step_16030 ξ h_step_12211 h_step_44324
  rw [h_step_18890, h_step_42210] at hres
  exact hres
end aux_sym_4781.AuxNs4098
