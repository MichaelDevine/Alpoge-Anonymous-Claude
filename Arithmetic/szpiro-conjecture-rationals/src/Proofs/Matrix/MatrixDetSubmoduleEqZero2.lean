module

public import Proofs.Weierstrass.WeierstrassSubmoduleLinIndep2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real

section Pairing

variable {G : Type*} [AddCommGroup G] {h : G → ℝ}

private lemma aux_eq_zero_lem_1455
    (aux_sym_5649 : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) : h 0 = 0 := by
  have := aux_sym_5649 0 0
  simp only [add_zero, sub_zero] at this
  linarith

private lemma aux_eq_lem_3223
    (aux_sym_5649 : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) (x y z : G) :
    h (x + y + z) = h (x + y) + h (y + z) + h (x + z) - h x - h y - h z := by
  have p2 := aux_sym_5649 (x + y) z
  have aux_sym_838 := aux_sym_5649 (x + z) y
  have aux_sym_2364 := aux_sym_5649 x (y - z)
  have aux_sym_7726 := aux_sym_5649 y z
  rw [show x + z + y = x + y + z by abel, show x + z - y = x - y + z by abel] at aux_sym_838
  rw [show x + (y - z) = x + y - z by abel, show x - (y - z) = x - y + z by abel] at aux_sym_2364
  linarith

private lemma sum_lem_105
    (aux_sym_5649 : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) {k : ℕ} (v : Fin k → ℤ)
    (P : Fin k → G) (z : G) :
    h ((∑ i, v i • P i) + z) - h (∑ i, v i • P i) - h z =
      ∑ i, (v i : ℝ) * (h (P i + z) - h (P i) - h z) := by
  let φ : G →+ ℝ := AddMonoidHom.mk' (fun x => h (x + z) - h x - h z) fun x y => by
    have := aux_eq_lem_3223 aux_sym_5649 x y z
    linarith
  have := map_sum φ (fun i => v i • P i) Finset.univ
  simp only [map_zsmul, zsmul_eq_mul] at this
  exact this

private lemma sum_lem_110
    (aux_sym_5649 : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) {k : ℕ} (v : Fin k → ℤ)
    (P : Fin k → G) :
    h (∑ i, v i • P i) =
      ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) / 2 * (v i : ℝ) * (v j : ℝ) := by
  have h0 := aux_eq_zero_lem_1455 aux_sym_5649
  have aux_sym_10652 := aux_sym_5649 (∑ i, v i • P i) (∑ i, v i • P i)
  rw [sub_self, h0] at aux_sym_10652
  have e1 := sum_lem_105 aux_sym_5649 v P (∑ i, v i • P i)
  have e2 : ∀ i, h (P i + ∑ i, v i • P i) - h (P i) - h (∑ i, v i • P i) =
      ∑ j, (v j : ℝ) * (h (P j + P i) - h (P j) - h (P i)) := by
    intro i
    have := sum_lem_105 aux_sym_5649 v P (P i)
    rw [add_comm (P i)]
    linarith
  have h_step_30468 : 2 * h (∑ i, v i • P i) =
      ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) * (v i : ℝ) * (v j : ℝ) := by
    rw [show 2 * h (∑ i, v i • P i) = h ((∑ i, v i • P i) + ∑ i, v i • P i) -
      h (∑ i, v i • P i) - h (∑ i, v i • P i) by linarith, e1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e2 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm (P j) (P i)]
    ring
  have h_step_6520 : ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) / 2 * (v i : ℝ) * (v j : ℝ) =
      (∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) * (v i : ℝ) * (v j : ℝ)) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h_step_6520]
  linarith

end Pairing

private lemma prod_le_lem_49 {k : ℕ} (a : Fin k → ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (ha : ∀ l, μ ≤ a l) (l : Fin k) : a l * μ ^ (k - 1) ≤ ∏ m, a m := by
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ l)]
  have hcard : (Finset.univ.erase l).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (hμ.trans (ha l))
  rw [← hcard, ← Finset.prod_const]
  gcongr with m hm
  all_goals first | exact hμ | exact ha _

private lemma sum_of_lin_indep_lem {G : Type*} [AddCommGroup G] {k : ℕ} {P : Fin k → G}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (aux_sym_6589 : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  intro ht
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  have hsum : ∑ i, ((n : ℤ) * v i) • P i = 0 := by
    simp_rw [mul_smul, ← Finset.smul_sum, natCast_zsmul]
    exact hnx
  have aux_sym_6647 := Fintype.linearIndependent_iff.mp hP _ hsum
  refine aux_sym_6589 (funext fun i => ?_)
  rcases mul_eq_zero.mp (aux_sym_6647 i) with h | h
  · exact absurd h (by exact_mod_cast hn.ne')
  · exact h

private lemma log_le_lem_775 : (1 : ℝ) ≤ 2 * log 2 := by
  have := Real.log_two_gt_d9
  linarith

theorem aux_lem_21628 : auxDef_9722 := by
  intro d s h_step_6774 aux_sym_5649 h_step_21936 h_step_42939 k
  obtain ⟨hc, hl⟩ := h_step_21936
  set c : ℝ := 1 / (d : ℝ) with h_step_47321
  have hd : (0 : ℝ) < d := by
    rcases (d.cast_nonneg : (0 : ℝ) ≤ d).lt_or_eq with h | h
    · exact h
    · rw [h_step_47321, ← h, div_zero] at hc
      exact absurd hc (lt_irrefl 0)
  have hcd : c * d = 1 := by rw [h_step_47321]; field_simp
  have hμ₀ : 0 < c * log 2 := mul_pos hc (log_pos one_lt_two)
  intro W hΔ aux_sym_2099 P hP
  obtain ⟨A₀, B₀, e, hdisc, h_step_23599, -, h_step_13691⟩ := h_step_6774 W hΔ aux_sym_2099
  have h_step_26830 : ∀ x y,
      weierstrassFilterDef (W.baseChange ℚ) (x + y) + weierstrassFilterDef (W.baseChange ℚ) (x - y) =
      2 * weierstrassFilterDef (W.baseChange ℚ) x + 2 * weierstrassFilterDef (W.baseChange ℚ) y := by
    intro x y
    simp only [h_step_13691, map_add, map_sub]
    exact aux_sym_5649 A₀ B₀ hdisc (e x) (e y)
  have hsize : log 2 ≤ logDef_64 A₀ B₀ := by
    unfold logDef_64
    exact log_le_log two_pos (le_max_right _ _)
  have hμ : c * log 2 ≤ c * logDef_64 A₀ B₀ := mul_le_mul_of_nonneg_left hsize hc.le
  have h_step_21543 : ∀ v : Fin k → ℤ, v ≠ 0 →
      c * logDef_64 A₀ B₀ ≤ weierstrassFilterDef (W.baseChange ℚ) (∑ i, v i • P i) := by
    intro v aux_sym_6589
    rw [h_step_13691]
    refine hl A₀ B₀ hdisc h_step_23599 _ fun ht => sum_of_lin_indep_lem hP aux_sym_6589 ?_
    have ht' : IsOfFinAddOrder (e (∑ i, v i • P i)) := ht
    exact (Function.Injective.isOfFinAddOrder_iff (f := e.toAddMonoidHom) e.injective).mp ht'
  let aux_sym_1872 : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    (weierstrassFilterDef (W.baseChange ℚ) (P i + P j) - weierstrassFilterDef (W.baseChange ℚ) (P i) -
      weierstrassFilterDef (W.baseChange ℚ) (P j)) / 2
  have aux_sym_4336 : ∀ v : Fin k → ℤ, ∑ i, ∑ j, aux_sym_1872 i j * (v i : ℝ) * (v j : ℝ) =
      weierstrassFilterDef (W.baseChange ℚ) (∑ i, v i • P i) := by
    intro v
    rw [sum_lem_110 h_step_26830 v P]
    rfl
  have hsymm : aux_sym_1872.IsSymm := by
    ext i j
    simp only [aux_sym_1872, Matrix.transpose_apply, Matrix.of_apply, add_comm (P i) (P j)]
    ring
  obtain ⟨U, hU⟩ := h_step_42939 k aux_sym_1872 (c * logDef_64 A₀ B₀) hsymm (hμ₀.trans_le hμ)
    fun v aux_sym_6589 => (h_step_21543 v aux_sym_6589).trans_eq (aux_sym_4336 v).symm
  let Q : Fin k → (W.baseChange ℚ).toAffine.Point := fun l =>
    ∑ i, (U : Matrix (Fin k) (Fin k) ℤ) l i • P i
  have aux_sym_10077 : ∀ l, (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
    intro l hl
    have hz : ∀ i, (U : Matrix (Fin k) (Fin k) ℤ) l i = 0 := fun i => congrFun hl i
    have h1 : ((U : Matrix (Fin k) (Fin k) ℤ) *
        ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)) l l = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at h1
    simp [hz] at h1
  have hQ : ∀ l, c * logDef_64 A₀ B₀ ≤ weierstrassFilterDef (W.baseChange ℚ) (Q l) :=
    fun l => h_step_21543 _ (aux_sym_10077 l)
  have aux_sym_8200 : ∀ l, weierstrassFilterDef (W.baseChange ℚ) (Q l) * (c * logDef_64 A₀ B₀) ^ (k - 1) ≤
      (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * aux_sym_1872.det := by
    intro l
    refine (prod_le_lem_49 (fun m => weierstrassFilterDef (W.baseChange ℚ) (Q m))
      (hμ₀.trans_le hμ).le hQ l).trans ?_
    exact (Finset.prod_congr rfl fun m _ => (aux_sym_4336 _).symm).trans_le hU
  have h_step_14939 : ∀ i,
      P i = ∑ l, ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) i l • Q l := by
    intro i
    have hinv : ∀ m, ∑ l, ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) i l *
        (U : Matrix (Fin k) (Fin k) ℤ) l m = if i = m then 1 else 0 := by
      intro m
      rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply]
    simp only [Q, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hinv, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  refine ⟨Q, le_antisymm ?_ ?_, fun l => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [h_step_14939 i]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · have hreg : aux_decl_123 (W.baseChange ℚ) P = aux_sym_1872.det := rfl
    have aux_sym_8602 : 0 ≤ weierstrassFilterDef (W.baseChange ℚ) (Q l) := (hμ₀.trans_le hμ).le.trans (hQ l)
    have aux_sym_5024 : weierstrassFilterDef (W.baseChange ℚ) (Q l) * (c * log 2) ^ (k - 1) ≤
        (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * aux_sym_1872.det :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ₀.le hμ _) aux_sym_8602).trans (aux_sym_8200 l)
    have aux_sym_6395 : 0 ≤ aux_sym_1872.det := by
      have h_step_53731 : (0 : ℝ) < (4 / 3 : ℝ) ^ (k * (k - 1) / 2) := by positivity
      have := (mul_nonneg aux_sym_8602 (pow_pos hμ₀ (k - 1)).le).trans aux_sym_5024
      exact nonneg_of_mul_nonneg_right (by linarith) h_step_53731
    have aux_sym_5406 : (4 / 3 : ℝ) ^ (k * (k - 1) / 2) ≤ 2 ^ (k * (k - 1) / 2) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have aux_sym_3753 : (1 : ℝ) ≤ (c * log 2) ^ (k - 1) * (2 * d) ^ (k - 1) := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      have : c * log 2 * (2 * d) = 2 * log 2 := by
        calc c * log 2 * (2 * d) = (c * d) * (2 * log 2) := by ring
          _ = 2 * log 2 := by rw [hcd, one_mul]
      rw [this]
      exact log_le_lem_775
    rw [hreg]
    simp only [auxDef_1246]
    push_cast
    calc weierstrassFilterDef (W.baseChange ℚ) (Q l)
        ≤ weierstrassFilterDef (W.baseChange ℚ) (Q l) * ((c * log 2) ^ (k - 1) * (2 * d) ^ (k - 1)) :=
          le_mul_of_one_le_right aux_sym_8602 aux_sym_3753
      _ = weierstrassFilterDef (W.baseChange ℚ) (Q l) * (c * log 2) ^ (k - 1) * (2 * d) ^ (k - 1) := by
          ring
      _ ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * aux_sym_1872.det * (2 * d) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right aux_sym_5024 (by positivity)
      _ ≤ 2 ^ (k * (k - 1) / 2) * aux_sym_1872.det * (2 * d) ^ (k - 1) := by
          gcongr
      _ = 2 ^ (k * (k - 1) / 2) * (2 * d) ^ (k - 1) * aux_sym_1872.det := by ring

end AuxNs3019
