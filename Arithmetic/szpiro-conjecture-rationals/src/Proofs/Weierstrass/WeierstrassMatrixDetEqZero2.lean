module
public import Proofs.Weierstrass.WeierstrassSubmoduleLinIndep2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real

section h_step_51836

variable {A : Type*} [AddCommGroup A] {q : A → ℝ}

private lemma aux_eq_zero_lem_636 (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) :
    q 0 = 0 := by
  have h := hq 0 0
  simp only [add_zero, sub_zero] at h
  linarith

private lemma aux_eq_lem_11274 (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (x : A) : q (x + x) = 4 * q x := by
  have h := hq x x
  rw [sub_self, aux_eq_zero_lem_636 hq] at h
  linarith

private lemma aux_eq_lem_16002 (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (x y z : A) :
    q (x + y + z) = q (x + y) + q (x + z) + q (y + z) - q x - q y - q z := by
  have h₁ := hq (x + z) y
  have h₂ := hq (y + z) x
  have h₃ := hq z (x - y)
  have h₄ := hq x y
  rw [show x + z + y = x + y + z by abel] at h₁
  rw [show y + z + x = x + y + z by abel] at h₂
  rw [show z + (x - y) = x + z - y by abel, show z - (x - y) = y + z - x by abel] at h₃
  linarith

private noncomputable def auxDef_7835 (q : A → ℝ) (x y : A) : ℝ :=
  (q (x + y) - q x - q y) / 2

private lemma aux_eq_lem_7348
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (x y z : A) :
    auxDef_7835 q (x + y) z = auxDef_7835 q x z + auxDef_7835 q y z := by
  unfold auxDef_7835
  linarith [aux_eq_lem_16002 hq x y z]

private lemma aux_eq_lem_9185 (x y : A) :
    auxDef_7835 q x y = auxDef_7835 q y x := by
  unfold auxDef_7835
  rw [add_comm x y]
  ring

private noncomputable def auxDef_5781
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (z : A) : A →+ ℝ :=
  AddMonoidHom.mk' (fun x => auxDef_7835 q x z)
    (fun x y => aux_eq_lem_7348 hq x y z)

private lemma sum_lem_249 {k : ℕ}
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (v : Fin k → ℤ) (P : Fin k → A)
    (z : A) :
    auxDef_7835 q (∑ i, v i • P i) z =
      ∑ i, (v i : ℝ) * auxDef_7835 q (P i) z := by
  have h := map_sum (auxDef_5781 hq z) (fun i => v i • P i) Finset.univ
  simp only [map_zsmul, zsmul_eq_mul] at h
  exact h

private lemma matrix_sum_lem_3 {k : ℕ}
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (v : Fin k → ℤ) (P : Fin k → A) :
    q (∑ i, v i • P i) =
      ∑ i, ∑ j, Matrix.of (fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2) i j *
        (v i : ℝ) * (v j : ℝ) := by
  have aux_sym_6294 : ∀ x, q x = auxDef_7835 q x x := fun x => by
    unfold auxDef_7835
    rw [aux_eq_lem_11274 hq]
    ring
  rw [aux_sym_6294, sum_lem_249 hq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aux_eq_lem_9185, sum_lem_249 hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [aux_eq_lem_9185, Matrix.of_apply]
  unfold auxDef_7835
  ring

end h_step_51836

private lemma lt_of_weierstrass_lem_2 (h_step_8240 : weierstrassDef_37) (W : WeierstrassCurve ℝ) (hΔ : W.Δ ≠ 0) :
    0 < integralWeierstrassDef W := by
  have h_step_31444 : 0 < max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
    by_contra h
    push Not at h
    have h₄ : W.c₄ = 0 := by
      by_contra h'
      have := pow_pos (abs_pos.2 h') 3
      linarith [le_max_left (|W.c₄| ^ 3) (W.c₆ ^ 2)]
    have h₆ : W.c₆ = 0 := by
      by_contra h'
      have := pow_pos (abs_pos.2 h') 2
      rw [sq_abs] at this
      linarith [le_max_right (|W.c₄| ^ 3) (W.c₆ ^ 2)]
    have hrel := W.c_relation
    rw [h₄, h₆] at hrel
    apply hΔ
    linarith
  have := h_step_8240 W hΔ
  have hpos : 0 < (1 / 3 : ℝ) * max (|W.c₄| ^ 3) (W.c₆ ^ 2) ^ (-(1 / 12 : ℝ)) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos h_step_31444 _)
  linarith

private lemma sum_of_lin_indep_lem {A : Type*} [AddCommGroup A] {k : ℕ} {P : Fin k → A}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (aux_sym_6589 : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  intro h
  obtain ⟨n, hn, aux_sym_1930⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h
  have aux_sym_3246 := Fintype.linearIndependent_iff.1 hP (fun i => (n : ℤ) * v i) (by
    rw [← aux_sym_1930, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul, natCast_zsmul])
  apply aux_sym_6589
  funext i
  have := aux_sym_3246 i
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd h' (by exact_mod_cast hn.ne')
  · exact h'

private lemma matrix_ne_zero_lem {k : ℕ} (U : GL (Fin k) ℤ) (l : Fin k) :
    (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
  intro h
  have aux_sym_6395 := congrArg Matrix.det U.mul_inv
  rw [Matrix.det_mul, Matrix.det_one,
    Matrix.det_eq_zero_of_row_eq_zero l (fun j => congrFun h j), zero_mul] at aux_sym_6395
  exact zero_ne_one aux_sym_6395

private lemma matrix_submodule_lem {A : Type*} [AddCommGroup A] {k : ℕ} (U : GL (Fin k) ℤ)
    (P : Fin k → A) :
    Submodule.span ℤ (Set.range fun l => ∑ i, (U : Matrix (Fin k) (Fin k) ℤ) l i • P i) =
      Submodule.span ℤ (Set.range P) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hU : U.inv * (U : Matrix (Fin k) (Fin k) ℤ) = 1 := U.inv_val
    have hP : ∑ l, U.inv i l • ∑ m, (U : Matrix (Fin k) (Fin k) ℤ) l m • P m = P i := by
      calc _ = ∑ m, (U.inv * (U : Matrix (Fin k) (Fin k) ℤ)) i m • P m := by
            simp_rw [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
            exact Finset.sum_comm
        _ = P i := by rw [hU]; simp [Matrix.one_apply]
    rw [← hP]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private lemma le_of_log_lem_52 {h C X : ℝ} {d e k : ℕ} (hd : 0 < (d : ℝ)) (hh : 0 ≤ h)
    (hC : 0 ≤ C) (hX : 0 ≤ X)
    (hle : h * (log 2 / d) ^ (k - 1) ≤ (4 / 3 : ℝ) ^ e * (C * X)) :
    h ≤ 2 ^ e * C * (2 * d) ^ (k - 1) * X := by
  have aux_sym_5417 : (1 : ℝ) ≤ 2 * log 2 := by linarith [Real.log_two_gt_d9]
  have aux_sym_3753 : (1 : ℝ) ≤ (2 * log 2) ^ (k - 1) := one_le_pow₀ aux_sym_5417
  have hsplit : (2 * log 2) ^ (k - 1) = (log 2 / d) ^ (k - 1) * (2 * d) ^ (k - 1) := by
    rw [← mul_pow]
    congr 1
    field_simp
  have h_step_53731 : (4 / 3 : ℝ) ^ e ≤ 2 ^ e := pow_le_pow_left₀ (by norm_num) (by norm_num) e
  have aux_sym_5488 : 0 ≤ (2 * (d : ℝ)) ^ (k - 1) := by positivity
  calc h ≤ h * (2 * log 2) ^ (k - 1) := le_mul_of_one_le_right hh aux_sym_3753
    _ = h * (log 2 / d) ^ (k - 1) * (2 * d) ^ (k - 1) := by rw [hsplit]; ring
    _ ≤ (4 / 3 : ℝ) ^ e * (C * X) * (2 * d) ^ (k - 1) := mul_le_mul_of_nonneg_right hle aux_sym_5488
    _ ≤ 2 ^ e * (C * X) * (2 * d) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_53731 (by positivity)) aux_sym_5488
    _ = 2 ^ e * C * (2 * d) ^ (k - 1) * X := by ring

theorem aux_lem_16660 : auxDef_9355 := by
  intro S d s h_step_48398 h_step_8240 h_step_41842 h_step_20385 h_step_35765 h_step_47775 k n W L M f G θ hW hG hθ P hP h_step_3579
  obtain ⟨hc, h_step_35765⟩ := h_step_35765
  have hd : (0 : ℝ) < d := one_div_pos.mp hc
  set c : ℝ := 1 / (d : ℝ)
  have hμ : 0 < c * log 2 := mul_pos hc (Real.log_pos (by norm_num))
  have h_step_29192 : c * log 2 = log 2 / d := by simp only [c]; ring
  obtain ⟨hΔ, aux_sym_2099, -, -, -⟩ := id hW
  set X := (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1))
  set C₀ : ℝ := (S k 0 n : ℝ)
  have h_step_28226 : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
    simpa [WeierstrassCurve.map_Δ] using hΔ
  have h_step_54887 := lt_of_weierstrass_lem_2 h_step_8240 _ h_step_28226
  set Ω := integralWeierstrassDef (W.map (Int.castRingHom ℝ))
  have hR : aux_decl_123 (W.baseChange ℚ) P ≤ C₀ * X := by
    have h0 := h_step_48398 k 0 n W L M f G θ hW hG hθ ![] linearIndependent_empty_type
    have h_step_6056 : aux_decl_123 (W.baseChange ℚ) (![] : Fin 0 → (W.baseChange ℚ).toAffine.Point) = 1 :=
      Matrix.det_fin_zero
    rw [h_step_6056, mul_one] at h0
    have h1 : Ω * aux_decl_123 (W.baseChange ℚ) P ≤ Ω * (C₀ * X) := by
      have := h_step_3579.trans h0
      linarith
    exact le_of_mul_le_mul_left h1 h_step_54887
  obtain ⟨A, B, e, hdisc, h_step_23599, -, he⟩ := h_step_41842 W hΔ aux_sym_2099
  set q := weierstrassFilterDef (W.baseChange ℚ)
  have hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y := fun x y => by
    rw [he, he, he, he, map_add, map_sub]
    exact h_step_20385 A B hdisc _ _
  have aux_sym_8976 : ∀ x, ¬ IsOfFinAddOrder x → c * log 2 ≤ q x := fun x hx => by
    rw [he]
    have hfin : ¬ IsOfFinAddOrder (e x) := fun h' => hx (by
      obtain ⟨m, hm, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h'
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, hm, ?_⟩
      rw [← map_nsmul] at hm0
      exact e.injective (hm0.trans (map_zero e).symm))
    have hsize : log 2 ≤ logDef_64 A B :=
      Real.log_le_log (by norm_num) (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_left hsize hc.le).trans (h_step_35765 A B hdisc h_step_23599 _ hfin)
  obtain ⟨U, hU⟩ := h_step_47775 k (Matrix.of fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2)
    (c * log 2) (by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      rw [add_comm (P j) (P i)]
      ring) hμ (fun v aux_sym_6589 => by
      rw [← matrix_sum_lem_3 hq]
      exact aux_sym_8976 _ (sum_of_lin_indep_lem hP aux_sym_6589))
  set Q : Fin k → (W.baseChange ℚ).toAffine.Point :=
    fun l => ∑ i, (U : Matrix (Fin k) (Fin k) ℤ) l i • P i
  have hQ : ∀ l, q (Q l) = ∑ i, ∑ j,
      Matrix.of (fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2) i j *
        ((U : Matrix (Fin k) (Fin k) ℤ) l i : ℝ) * ((U : Matrix (Fin k) (Fin k) ℤ) l j : ℝ) :=
    fun l => matrix_sum_lem_3 hq _ P
  have h_step_54300 : ∀ l, c * log 2 ≤ q (Q l) := fun l =>
    aux_sym_8976 _ (sum_of_lin_indep_lem hP (matrix_ne_zero_lem U l))
  have aux_sym_8200 : ∏ l, q (Q l) ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * (C₀ * X) := by
    simp_rw [hQ]
    refine hU.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact hR
  refine ⟨Q, matrix_submodule_lem U P, fun l => ?_⟩
  have h_step_17512 : q (Q l) * (c * log 2) ^ (k - 1) ≤ ∏ m, q (Q m) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    refine mul_le_mul_of_nonneg_left ?_ (hμ.le.trans (h_step_54300 l))
    calc (c * log 2) ^ (k - 1) = ∏ _m ∈ Finset.univ.erase l, c * log 2 := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l),
            Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ m ∈ Finset.univ.erase l, q (Q m) :=
          Finset.prod_le_prod₀ (fun _ _ => hμ.le) (fun m _ => h_step_54300 m)
  have hX : 0 ≤ X := by positivity
  have hC₀ : 0 ≤ C₀ := Nat.cast_nonneg _
  rw [h_step_29192] at h_step_17512
  have h_step_7688 := le_of_log_lem_52 hd (hμ.le.trans (h_step_54300 l)) hC₀ hX (h_step_17512.trans aux_sym_8200)
  unfold auxDef_6267
  push_cast
  exact h_step_7688

end AuxNs3019
