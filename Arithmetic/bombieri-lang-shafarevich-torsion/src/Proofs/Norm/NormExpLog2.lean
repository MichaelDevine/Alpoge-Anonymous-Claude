import Proofs.Finset.ExpFinsetCardEq2

set_option autoImplicit false
namespace aux_sym_3620
open aux_sym_9078
namespace AuxNs1116
variable {j R b : ℕ} {x y : ℝ}
theorem aux_sym_2072 (h : x ≤ R) (h0 : 0 ≤ x) : AuxNs1116 j R x := aux_decl_256 h0 h
theorem aux_decl_448 (hx : AuxNs1116 j R x) (hy : AuxNs1116 j R y⁻¹) : AuxNs1116 (j + 1) R (x / y) := div_eq_mul_inv x y ▸ hx.mul hy
theorem aux_sym_60 (hx : AuxNs1116 j R x) (hy : AuxNs1116 j R y) : AuxNs1116 (j + 1) R (x - y) :=
  sub_eq_add_neg x y ▸ hx.add (hy.aux_sym_224 (abs_neg y).le)
theorem aux_lem_84 (hx : AuxNs1116 j R x⁻¹) (hy : AuxNs1116 j R y⁻¹) : AuxNs1116 (j + 1) R (x * y)⁻¹ := mul_inv x y ▸ hx.mul hy
theorem aux_lem_38 (hx : AuxNs1116 j R x⁻¹) (hb : Le j R b) : AuxNs1116 (j + 2) R (x ^ b)⁻¹ := _root_.inv_pow x b ▸ hx.pow hb
theorem aux_lem_489 (hy : AuxNs1116 j R y) (hx : AuxNs1116 j R x⁻¹) : AuxNs1116 (j + 1) R (x / y)⁻¹ := _root_.inv_div x y ▸ hy.aux_decl_448 hx
theorem aux_lem_156 (h : x ≤ R) : AuxNs1116 j R (Real.sqrt x) := aux_decl_256 (Real.sqrt_nonneg x)
  (Real.sqrt_le_iff.2 ⟨R.cast_nonneg, h.trans (by exact_mod_cast Nat.le_self_pow two_ne_zero R)⟩)
theorem aux_decl_95 (hx : AuxNs1116 j R x) (hy : AuxNs1116 j R x⁻¹) : AuxNs1116 (j + 1) R (Real.log x) := by
  refine (hx.aux_lem_90.add hy.aux_lem_90).aux_sym_224 (le_trans ?_ (le_abs_self _))
  have h1 := Real.log_le_self (abs_nonneg x)
  have h2 := Real.log_le_self (abs_nonneg x⁻¹)
  rw [Real.log_abs] at h1 h2
  rw [Real.log_inv] at h2
  exact abs_le.2 ⟨by linarith [abs_nonneg x], by linarith [abs_nonneg x⁻¹]⟩
end AuxNs1116
variable {g M R n : ℕ} {x y : ℝ}
theorem aux_le_lem_8827 (hR : aux_sym_6058 R) (h : AuxNs1116 99 R x) : x ≤ E 1 R := aux_decl_526 (k := 0) hR h
theorem aux_le_lem_9081 {k : ℕ} (hR : aux_sym_6058 R) (hx : x ≤ E k R) (h0 : 0 ≤ y) (h : AuxNs1116 98 (E k R) y) : x * y ≤ E (k + 1) R :=
  (mul_le_mul_of_nonneg_right hx h0).trans (aux_decl_526 hR ((AuxNs1116.aux_decl_221 (Le.aux_decl_256 le_rfl)).mul h))
theorem aux_le_lem_6840 (hx : x⁻¹ ≤ R) (hy : y⁻¹ ≤ R) : (min x y)⁻¹ ≤ R := by
  rcases min_choice x y with h | h <;> rwa [h]
theorem aux_sym_6058.aux_le_lem_125 (hR : aux_sym_6058 R) : (1 : ℝ)⁻¹ ≤ R := by
  rw [_root_.inv_one]; exact_mod_cast le_trans (by norm_num) hR
theorem aux_lt_lem_881 (h : x ≤ n) : x < 2 ^ n := h.trans_lt (by exact_mod_cast Nat.lt_two_pow_self)
theorem aux_sym_10582 {ι : Type} [Fintype ι] (hR : aux_sym_6058 R) (h : Fintype.card ι ≤ R) : Fintype.card (ι × ι) ≤ E 1 R :=
  aux_sym_10407 hR (by rw [Fintype.card_prod]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373)
theorem aux_sym_1244 (hR : aux_sym_6058 R) (h : g ≤ R) : Fintype.card (aux_sym_6975 g) ≤ E 1 R :=
  aux_sym_10407 hR (by simp only [Fintype.card_sum, Fintype.card_fin]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373)
theorem aux_sym_3651 (hR : aux_sym_6058 R) (h : g ≤ R) : Fintype.card (aux_sym_6975 g × aux_sym_6975 g) ≤ E 1 R :=
  aux_sym_10407 hR (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373)
theorem card_le_lem_36 (hR : aux_sym_6058 R) (h : g ≤ R) : Fintype.card (aux_sym_6975 g × aux_sym_6975 g ⊕ aux_sym_6975 g × aux_sym_6975 g) ≤ E 1 R :=
  aux_sym_10407 hR (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373)
theorem aux_le_lem_5926 {r a : ℕ} (hR : aux_sym_6058 R) (h : Le 99 (aux_sym_8248 (99 * r) R) a) : a ≤ aux_sym_8248 (99 * (r + 1)) R := by
  rw [mul_add_one, add_comm, ← aux_eq_lem_8616]; exact h (hR.aux_sym_8248 _)
theorem aux_le_lem_3425 (h : n ≤ E 1 R) : aux_sym_8248 n R ≤ E 2 R := (aux_le_lem_2757 h R).trans (aux_lem_19385 _ (aux_le_lem_6896 1 R))
theorem aux_le_lem_4219 (G : aux_sym_8606 g M R) : aux_sym_6058 R ∧ g ≤ R := by
  have h := G.low.trans G.le.1
  refine ⟨le_trans ?_ ((aux_le_lem_2757 (show 2 ≤ 3 by norm_num) _).trans h), (Nat.le_add_right g 8).trans ((aux_le_lem_8309 _ _).trans h)⟩
  exact (show 65536 = aux_sym_8248 2 4 by norm_num [aux_sym_8248]).trans_le (aux_lem_19385 2 (by omega))
theorem norm_exp_le_lem_11 (G : aux_sym_8606 g M R) : ∃ c C δ : ℝ, c = 1 / N.aux_sym_27 g ∧ 0 < c ∧ c⁻¹ ≤ R ∧ Base g M c (aux_sym_1465 g M) ∧
    (∀ τ ∈ aux_sym_5808 g, ∃ γ : aux_sym_5458 g, AuxNs143 c (aux_sym_47 γ.1 τ)) ∧ 0 < C ∧ 0 < δ ∧ C ≤ R ∧ C⁻¹ ≤ R ∧ δ ≤ R ∧ δ⁻¹ ≤ R ∧
    ∀ τ : aux_sym_3628 g, AuxNs143 c τ → (∃ i, δ ≤ ‖aux_sym_9136 M τ i‖) ∧ (∀ i, ‖aux_sym_9136 M τ i‖ ≤ C) ∧
      ∀ T ∈ aux_sym_1465 g M, ‖∏ i ∈ T, aux_sym_9136 M τ i‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)) := by
  have h1 : (1 : ℝ) ≤ R := inv_one (G := ℝ) ▸ (aux_le_lem_4219 G).1.aux_le_lem_125
  have h2 := (inv_le_one_of_one_le₀ h1).trans h1
  have := N.aux_lt_lem_743 g
  exact ⟨_, R, _, rfl, by positivity, by simpa using G.red.2.2, G.base,
    fun τ h => (G.red.1 τ h).imp fun _ => G.red.2.1 _, by positivity, by positivity, le_rfl, h2,
    by rwa [one_div], by simp, G.decay⟩

end aux_sym_3620
