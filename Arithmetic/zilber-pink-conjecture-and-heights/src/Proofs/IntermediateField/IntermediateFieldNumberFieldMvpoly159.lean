import Proofs.Scheme.SchemeNumberFieldMvpoly3
import Proofs.Matrix.MatrixTraceSubmodule14
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly18
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe57
import Proofs.Matrix.MatrixComplexEventuallyEq4

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_1874
open Matrix aux_sym_9078 aux_sym_2832.aux_sym_7288 NumberField
variable {g M : ℕ}
def aux_sym_3824 (g b : ℕ) : ℕ := (1 + 2 * (b + 4 ^ g * b)) * b + 2 * (1 + 2 * (b + b) + (1 + 2 * b) + b * (2 + (1 + 2 * (b + 4 ^ g * b)) * b))
def aux_decl_957 (r : ℕ) (𝒯 : Finset (Finset (aux_sym_6119 g M))) (C : ℕ) : Prop := ∀ T ∈ aux_sym_10858 g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X →
  ‖aux_sym_2832.co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, aux_sym_2832.co M T (none, c)‖ → (∀ o, ‖aux_sym_2832.co M T‖ ≤ X * ‖fun c => aux_sym_2832.co M T (o, c)‖) →
    ∀ i j, |(aux_sym_9323 T i j).im| ≤ C * Real.log X
def normExpFinsetDef (r : ℕ) (𝒯 : Finset (Finset (aux_sym_6119 g M))) (C : ℕ) : Prop := ∀ T ∈ aux_sym_10858 g r,
  ∀ (P : aux_sym_3063 g r M → Prop) (β : ℝ), 1 ≤ β → (∃ U ∈ 𝒯, ∀ c ∈ U, P (none, c)) → (∀ o, ∃ c, P (o, c)) →
    (∀ c, P c → ∀ c', ‖aux_sym_2832.co M T c'‖ ≤ Real.exp β * ‖aux_sym_2832.co M T c‖) → ∀ i j, |(aux_sym_9323 T i j).im| ≤ C * β
def AuxNs6270 (g r M e : ℕ) : Prop := ∀ (T : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] y, aux_sym_7939 M T k y →
  ∃ N : ℕ, aux_sym_1601 (aux_sym_10014 ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ e
end aux_sym_2832.aux_sym_1874

namespace aux_sym_2832.B.aux_sym_190
open Matrix Complex aux_sym_9078 Filter Topology
variable {g r M : ℕ} {c₀ : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (X : aux_sym_190)
include X
theorem log_le_of_norm_exp_lem {C₁ δ C₂ K₁ K₂ K₃ : ℝ} (hδ : 0 < δ) (hd : ∀ τ : aux_sym_3628 g, AuxNs143 c₀ τ → (∃ i, δ ≤ ‖aux_sym_9136 M τ i‖) ∧
    (∀ i, ‖aux_sym_9136 M τ i‖ ≤ C₁) ∧ ∀ T ∈ 𝒯, ‖∏ i ∈ T, aux_sym_9136 M τ i‖ ≤ C₁ * Real.exp (-(δ * ∑ i, (τ i i).im))) (hC₂ : 0 < C₂)
    (hl : ∀ τ : aux_sym_3628 g, AuxNs143 c₀ τ → ∀ y, Real.exp (-(C₂ * (1 + sumDef_219 τ))) ≤ ‖aux_sym_347 M τ y‖ ∧ ‖aux_sym_347 M τ y‖ ≤ C₂)
    (e₁ : K₁ = (1 + 2 * |Real.log C₁ - Real.log (δ ^ 4 ^ g)|) / δ) (e₂ : K₂ = 1 + 2 * |Real.log C₂ - Real.log δ|)
    (e₃ : K₃ = 1 + 2 * |Real.log C₁ - Real.log 1|) : ∀ T ∈ aux_sym_10858 g r, AuxNs143 c₀ (aux_sym_358 T) → ∀ Y, 2 ≤ Y → AuxNs327 𝒯 Y (co M T) →
      ∀ i j, |(aux_sym_9323 T i j).im| ≤ (K₁ + 2 * (K₂ + K₃ + C₂ * (2 + K₁))) * Real.log Y := by
  intro T hT hr Y hY ⟨⟨U, hU, aux_sym_5336⟩, aux_sym_5555⟩
  obtain ⟨⟨i₀, d1⟩, d2, d3⟩ := hd _ hr
  have hC₁ : 0 < C₁ := hδ.trans_le (d1.trans (d2 i₀))
  have h_step_33655 : 0 ≤ Y := by linarith
  have hL := log_le_lem_324 hY
  have n1 : δ ≤ ‖co M T‖ := d1.trans (aux_eq_lem_8891 hT.1 i₀ ▸ norm_le_pi_norm (co M T) (none, i₀))
  have aux_sym_6544 : ‖co M T‖ ≤ Y * C₁ := (aux_sym_5555 none).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg hC₁.le).2 fun c => by rw [aux_eq_lem_8891 hT.1]; exact d2 c) h_step_33655)
  simp only [aux_eq_lem_8891 hT.1] at aux_sym_5336
  have t1 : sumDef_219 (aux_sym_358 T) ≤ K₁ * Real.log Y := by
    rw [e₁, div_mul_eq_mul_div, le_div_iff₀' hδ]
    exact aux_le_lem_3273 (pow_pos hδ _) hC₁ hY
      ((pow_le_pow_left₀ hδ.le n1 _).trans (aux_sym_5336.trans (mul_le_mul_of_nonneg_left (d3 U hU) h_step_33655)))
  have p1 : 0 ≤ K₁ * Real.log Y := mul_nonneg (by rw [e₁]; positivity) (by linarith)
  have p2 : 0 ≤ K₂ * Real.log Y := mul_nonneg (by rw [e₂]; positivity) (by linarith)
  have aux_sym_838 : 0 ≤ K₃ * Real.log Y := mul_nonneg (by rw [e₃]; positivity) (by linarith)
  have aux_sym_2364 : 0 ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) := mul_nonneg hC₂.le (by linarith)
  have hI : ∀ o, |(aux_sym_10135 (aux_sym_9323 T) o).im| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := fun o => by
    have hb : ‖fun c => co M T (o, c)‖ =
        Real.exp (-(Real.pi * (aux_sym_10135 (aux_sym_9323 T) o).im)) * ‖aux_sym_347 M (aux_sym_358 T) (aux_sym_4028 T *ᵥ aux_sym_1403 o)‖ :=
      norm_eq_of_complex_lem_31 (Equiv.refl _) (Real.exp_pos _).le fun c => by
        rw [Equiv.refl_apply, aux_eq_lem_12489 hT, norm_mul, aux_lem_1349, mul_comm, div_ofNat_im]
        congr 3; ring
    have hb' : ‖fun c => co M T (o, c)‖ ≤ ‖co M T‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => norm_le_pi_norm _ _
    obtain ⟨l1, aux_sym_1247⟩ := hl _ hr (aux_sym_4028 T *ᵥ aux_sym_1403 o)
    generalize (aux_sym_10135 (aux_sym_9323 T) o).im = w at hb ⊢
    have u1 := aux_le_lem_3273 (t := Real.pi * w) hδ hC₂ hY (n1.trans ((aux_sym_5555 o).trans (mul_le_mul_of_nonneg_left (by
      rw [hb, mul_comm]; exact mul_le_mul_of_nonneg_right aux_sym_1247 (Real.exp_pos _).le) h_step_33655)))
    have aux_sym_8753 := aux_le_lem_3273 (t := -(Real.pi * w) + -(C₂ * (1 + sumDef_219 (aux_sym_358 T)))) one_pos hC₁ hY (by
      rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, one_le_div (Real.exp_pos _), Real.exp_add]
      exact (mul_le_mul_of_nonneg_left l1 (Real.exp_pos _).le).trans (hb.ge.trans (hb'.trans aux_sym_6544)))
    rw [← e₂] at u1
    rw [← e₃] at aux_sym_8753
    have aux_sym_10939 : C₂ * (1 + sumDef_219 (aux_sym_358 T)) ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₂.le
    have u4 : |Real.pi * w| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos Real.pi_pos] at u4
    exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans u4
  intro i j
  rcases aux_sym_382 ((X.aux_sym_9946 g r).1 T hT).2.1 i j with h | ⟨o, h⟩
  · rw [h]; linarith [hI (aux_sym_92 i)]
  · have h1 := congrArg im h
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, sub_im] at h1
    have a1 := abs_le.1 (hI o)
    have a2 := abs_le.1 (hI (aux_sym_92 i))
    have a3 := abs_le.1 (hI (aux_sym_92 j))
    exact abs_le.2 ⟨by linarith [a1.1, a2.2, a3.2], by linarith [a1.2, a2.1, a3.1]⟩

theorem aux_lem_10573 {b : ℕ} (G : AuxNs893.MvpolyComplexNormStruct g M b) : aux_sym_1874.aux_decl_957 r (aux_sym_1465 g M) (aux_sym_1874.aux_sym_3824 g b) := by
  have aux_sym_8407 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (le_trans (by norm_num) G.pure.1.1.aux_sym_7269)
  have aux_sym_7933 := Real.log_nonneg aux_sym_8407
  have l1 := Real.log_le_self (zero_le_one.trans aux_sym_8407)
  have hG := G.good
  intro T hT U hU Y hY aux_sym_5336 aux_sym_5555 i j
  obtain ⟨γ, h, m1, aux_sym_1112, -⟩ := (X.aux_sym_9946 g r).2.2.2.2.2.2 _ hG.red.2 T hT
  obtain ⟨-, γ₀, b', c', -, e⟩ := (X.aux_sym_1112 g r).2.2.1 γ h
  have := X.log_le_of_norm_exp_lem (by positivity) G.pure.1.1.decay (by positivity) G.low rfl rfl rfl _ m1 aux_sym_1112 Y hY
    (X.aux_lem_19137 hG h hT ⟨⟨U, hU, aux_sym_5336⟩, aux_sym_5555⟩) i j
  rw [(X.aux_eq_lem_12257 h e hT).2.2, Matrix.add_apply, add_im, aux_sym_267, Matrix.map_apply, ofReal_im, add_zero] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by linarith)))
  rw [Real.log_pow, one_div, Real.log_inv, Real.log_one, sub_zero, div_inv_eq_mul, mul_neg, sub_neg_eq_add, sub_neg_eq_add,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg aux_sym_7933, aux_sym_1874.aux_sym_3824]
  push_cast
  gcongr
end aux_sym_2832.B.aux_sym_190

namespace aux_sym_2832.aux_sym_1874
open Filter Topology Matrix Complex aux_sym_9078 aux_sym_2832.aux_sym_7288 NumberField aux_sym_9078.aux_sym_6091.I
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_1184 auxDef_2809 aux_sym_7103 AuxNs2290)
open aux_sym_9078.aux_sym_3096 (aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 aux_sym_4958)
open aux_sym_9078.aux_sym_6091 (finsetCardDef_52 aux_sym_5701 complexExpDef_3 aux_sym_4323 mvpolyOptionDef mvpolyComplexDef_27 AuxNs32)
open aux_sym_9078.aux_sym_6091.R (aux_eq_lem_13595)
variable {g r M m n : ℕ}
theorem aux_lem_10573 {𝒯 : Finset (Finset (aux_sym_6119 g M))} {k : ℕ} (H : aux_decl_957 r 𝒯 k) (hT : ∀ U ∈ 𝒯, U.card = 4 ^ g) : normExpFinsetDef r 𝒯 (k * 4 ^ g) := by
  intro T h P β hβ ⟨U, hU, h1⟩ h2 h3 i j
  replace h3 := fun c hc => (pi_norm_le_iff_of_nonneg (by positivity)).2 (h3 c hc)
  have e := le_self_pow₀ (Real.one_le_exp (zero_le_one.trans hβ)) (show 4 ^ g ≠ 0 by positivity)
  refine (H T h U hU (Real.exp β ^ 4 ^ g) (le_trans (by linarith [Real.add_one_le_exp β]) e) ?_
    (fun o => (h2 o).elim fun c hc => (h3 _ hc).trans (mul_le_mul e (norm_le_pi_norm (fun c => aux_sym_2832.co M T (o, c)) c)
      (norm_nonneg _) (by positivity))) i j).trans ?_
  · rw [← hT U hU, norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c hc => h3 _ (h1 c hc)
  · rw [Real.log_pow, Real.log_exp, Nat.cast_mul, mul_assoc]

theorem matrix_complex_ne_zero_of_finset_lem (aux_sym_9946 : auxDef_13014) (aux_sym_8407 : aux_sym_10729) {𝒯 : Finset (Finset (aux_sym_6119 g M))} {C : ℕ} (H : normExpFinsetDef r 𝒯 C) (hT : ∀ U, U ∈ 𝒯 ↔ finsetCardDef_52 U) :
    ∀ (I : aux_sym_6957 g r M m) X t (s : Fin m → ℂ) (β t' : ℝ) (j : Bool) c₀, ∀ T ∈ aux_sym_10858 g r, Is I (8 * (r * C) + 1) X s t → s I.z ≠ 0 → 1 ≤ β →
      (∀ i, ‖s i‖ ≤ Real.exp β) → aux_sym_2832.co M T c₀ ≠ 0 → F.aux_sym_138 (aux_sym_2832.co M) c₀ T = s ∘ cond j I.u' I.u →
      (2 * (r * C) * (Fintype.card (aux_sym_3063 g r M) + 1) + 1 : ℕ) * β ≤ t' →
      ((aux_sym_9323 T).map im + t' • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  intro I X t s β t' j c₀ T h hI hz hβ hs h0 e ht
  obtain ⟨U, μ, ⟨⟨U₀, u1, aux_sym_8753⟩, aux_sym_10939⟩, hμ, u4, h_step_45198⟩ := aux_sym_16 hI (Nat.succ_pos _) hz (zero_le_one.trans hβ) hs j
  have aux_sym_4960 := ((aux_sym_9946 g r).1 T h).2.1.add (isSymm_one.smul (-(Complex.I * (μ / Real.pi : ℝ))))
  obtain ⟨a1, a2, a3, aux_sym_6438, -⟩ := (aux_sym_9946 g r).2.1 (aux_sym_358 T) h.2 (aux_sym_4028 T) _ aux_sym_4960
  generalize aux_sym_283 _ _ _ = T' at a1 a2 a3 aux_sym_6438
  have n : ∀ c, ‖aux_sym_2832.co M T' c‖ = ‖aux_sym_2832.co M T c₀‖ * (‖s (cond j I.u' I.u c)‖ *
      Real.exp (μ * (aux_sym_317 c.1 ⬝ᵥ aux_sym_317 c.1 : ℚ))) := fun c => by
    rw [← mul_assoc, ← norm_mul, ← show _ = s (cond j I.u' I.u c) from congrFun e c, F.aux_sym_138, mul_div_cancel₀ _ h0,
      (((aux_sym_8407 g r).1 T h).2.2.2 M c).1, (((aux_sym_8407 g r).1 T' a1).2.2.2 M c).1, a2, a3, aux_sym_6438, add_mulVec, dotProduct_add,
      add_div, AuxNs6879.aux_lem_32162, ← mul_assoc, norm_mul, AuxNs6879.aux_lem_1349, smul_mulVec, one_mulVec, dotProduct_smul,
      show (fun j => (aux_sym_317 c.1 j : ℂ)) ⬝ᵥ (fun j => (aux_sym_317 c.1 j : ℂ)) = (((aux_sym_317 c.1 ⬝ᵥ aux_sym_317 c.1 : ℚ) : ℝ) : ℂ) by
        simp [dotProduct]]
    congr 2
    simp only [smul_eq_mul, neg_mul, mul_assoc, ← ofReal_mul, div_ofNat_im, neg_im, I_mul_im, ofReal_re]
    field_simp
  obtain ⟨γ, hγ⟩ : ∃ γ, (Fintype.card (aux_sym_3063 g r M) + 1) * β + μ / (8 * (r * C) + 1 : ℕ) = γ := ⟨_, rfl⟩
  have q : 0 ≤ μ / (8 * (r * C) + 1 : ℕ) := by positivity
  have K := mul_nonneg (Fintype.card (aux_sym_3063 g r M)).cast_nonneg (zero_le_one.trans hβ)
  have := aux_sym_233 (aux_sym_4960.map im) (t := μ / Real.pi + t') (aux_sym_6438 ▸ H T' a1 (· ∈ U) (γ + γ) (by linarith) ⟨U₀, (hT _).2 u1, aux_sym_8753⟩ aux_sym_10939
    fun c hc c' => by
      rw [n, n, mul_left_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases h' : s (cond j I.u' I.u c') = 0
      · rw [h', norm_zero, zero_mul]; positivity
      rw [← Real.exp_log (norm_pos_iff.2 h'), ← Real.exp_log (norm_pos_iff.2 (u4 c hc).1)]
      simp only [← Real.exp_add, Real.exp_le_exp]
      linarith [(u4 c hc).2.1, h_step_45198 c' h']) (by
      have aux_sym_1323 : μ / 4 ≤ μ / Real.pi := div_le_div_of_nonneg_left hμ Real.pi_pos Real.pi_le_four
      have aux_sym_1492 := mul_div_cancel₀ μ (show ((8 * (r * C) + 1 : ℕ) : ℝ) ≠ 0 by positivity)
      rw [← hγ]
      generalize μ / (8 * (r * C) + 1 : ℕ) = y at q aux_sym_1492
      push_cast at ht aux_sym_1492
      linarith)
  convert this using 1
  ext a b
  simp only [Matrix.add_apply, map_apply, Matrix.smul_apply, one_apply, add_im]
  split_ifs <;> simp [-ofReal_div]

theorem le_of_card_lem_15 (aux_sym_3185 : auxDef_11251) {q : ℕ} (hq : Fintype.card (aux_sym_6975 g) = q) : ∀ (T : aux_sym_3628 (g + r)) (c P : ℝ), auxDef_12497 c T → 1 ≤ P → aux_sym_5701 P (aux_sym_822 (aux_sym_358 T)) →
    (∀ i j, |(aux_sym_9323 T i j).im| ≤ P) → aux_sym_5701 ((q ^ 3 + q ^ 2 + q + 4 : ℕ) * P) (aux_sym_8744 T) := by
  intro T c P h aux_sym_918 h1 h2
  have v : aux_sym_5701 1 (aux_sym_4028 T) := h.2.2.1
  have w := aux_lem_9406 h1 v
  have x : aux_sym_5701 (1 + Fintype.card (aux_sym_6975 g) * (P * 1)) (I • aux_sym_267 (aux_sym_4028 T) - aux_sym_267 (aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T)) := fun i j =>
    (norm_sub_le _ _).trans (add_le_add (by simpa [aux_sym_267] using v i j) ((norm_real _).trans_le (w i j)))
  have x' := aux_lem_9406 (A := _ᵀ) (fun i j => x j i) (of_norm_lem_40 ℂ)
  have y := aux_lem_9406 (aux_lem_9406 (A := _ᵀ) (fun i j => w j i) (of_norm_lem_40 ℝ)) v
  have y' := aux_lem_9406 (aux_lem_9406 (A := _ᵀ) (fun i j => v j i) (of_norm_lem_40 ℝ)) w
  rw [hq] at x x' y y'
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have := mul_le_mul_of_nonneg_left aux_sym_918 q0
  have := mul_nonneg (pow_nonneg q0 2) (zero_le_one.trans aux_sym_918)
  have := mul_nonneg (pow_nonneg q0 3) (zero_le_one.trans aux_sym_918)
  have o : ∀ (c : ℂ) (a b : Fin r), ‖c‖ = 1 → ‖(c • (1 : AuxNs4330 r ℂ)) a b‖ ≤ 1 := fun c a b h => by
    rw [Matrix.smul_apply, one_apply]; split_ifs <;> simp [h]
  rw [(aux_sym_3185 g r T h.1).2.2.1]
  intro i j
  rw [aux_sym_241, aux_sym_7739, reindex_apply, submatrix_apply]
  generalize (aux_sym_7858 g r).symm i = a, (aux_sym_7858 g r).symm j = b
  push_cast
  obtain a | a | a := a <;> obtain b | b | b := b
  exacts [((norm_real _).trans_le (h1 a b)).trans (by linarith), norm_zero.trans_le (by linarith),
    (x a b).trans (by linarith), ((norm_neg _).trans_le (x' a b)).trans (by linarith),
    (o _ a b (by simp)).trans (by linarith), ((norm_sub_le _ _).trans (add_le_add ((norm_mul _ _).trans_le
      (mul_le_mul (show ‖(2 * I : ℂ)‖ ≤ 2 by simp) ((norm_le_abs_re_add_abs_im _).trans (add_le_add (h.2.2.2 a b) (h2 a b)))
        (norm_nonneg _) zero_le_two)) ((norm_mul _ _).trans_le (mul_le_mul (show ‖(2 : ℂ)⁻¹‖ ≤ 2⁻¹ by simp)
      ((norm_real _).trans_le ((norm_sub_le _ _).trans (add_le_add (y a b) (y' a b)))) (norm_nonneg _)
        (by norm_num))))).trans (by linarith), norm_zero.trans_le (by linarith), norm_zero.trans_le (by linarith),
    (o _ a b (by simp)).trans (by linarith)]

theorem finrank_ring_hom_ne_zero_of_card_lem (aux_sym_1247 : AuxNs459) (aux_sym_10718 : aux_sym_7320.aux_sym_2249) (f2 : aux_sym_2859.aux_sym_4354) (c1 : aux_sym_2859.AuxNs335) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014)
    (aux_sym_629 : auxDef_5463) (aux_sym_8407 : aux_sym_10729) {c 𝒯} (aux_sym_1573 : aux_sym_8606 g M c 𝒯) (b : DetComplexDerivStruct g r M 𝒯) {h_step_48095 aux_sym_2246 K e q : ℕ}
    (H1 : ∀ (τ : aux_sym_3628 g) k η, AuxNs143 c τ → aux_sym_7320.AuxStruct101 M k τ → aux_sym_7320.AuxNs211 M k τ η →
      ∀ i j, |aux_sym_822 τ i j| ≤ h_step_48095 * ((Module.finrank ℚ k + 1) * η + 1)) (H2 : normExpFinsetDef r 𝒯 aux_sym_2246)
    (aux_sym_7685 : ∀ (T : aux_sym_3628 (g + r)) (c P : ℝ), auxDef_12497 c T → 1 ≤ P → aux_sym_5701 P (aux_sym_822 (aux_sym_358 T)) → (∀ i j, |(aux_sym_9323 T i j).im| ≤ P) → aux_sym_5701 (K * P) (aux_sym_8744 T))
    (aux_sym_9913 : AuxNs6270 (g + g) (r + r) M e) (hq : Fintype.card (aux_sym_3063 (g + g) (r + r) M × aux_sym_3063 (g + g) (r + r) M) = q) :
    ∀ (I : aux_sym_6957 g r M m) c₀ T T' (s : Fin m → ℂ) (k : AuxStruct297) [FiniteDimensional ℚ k] (D : ℂ) (η P : ℝ),
      aux_sym_6738 I c₀ T T' s → D ≠ 0 → 1 ≤ η → (∀ i, s i ∈ k ∧ D * s i ∈ k ∧ IsIntegral ℤ (D * s i) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (D * s i)‖ ≤ Real.exp η) →
      (K * (h_step_48095 + aux_sym_2246 + 1) + (2 * q + 2) : ℕ) * ((Module.finrank ℚ k + 1) * η + 1) ≤ P →
      (∃ N : ℕ, aux_sym_1601 (aux_sym_10014 ⊥ (aux_sym_2836 T T')) N ∧ (N : ℝ) ≤ P ^ e) ∧
        ∀ j, ∃ α : aux_sym_5458 (g + r), AuxNs3229 α ∧ aux_sym_5701 P (aux_sym_8744 (aux_sym_47 α.1 (cond j T' T))) := by
  obtain ⟨π₁, π₂, hπ, -⟩ := (aux_sym_8407 g r).2 g r M
  intro I c₀ T T' s k _ D η P h aux_sym_1531 hη hs hP
  have : NumberField k := ⟨⟩
  have d0 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have aux_sym_3836 : ∀ j c, aux_sym_2832.co M (cond j T' T) c = aux_sym_2832.co M (cond j T' T) (none, c₀) / D * (D * s (cond j I.u' I.u c)) :=
    fun j c => by
      rw [← show _ = s (cond j I.u' I.u c) from congrFun (ne_zero_of_complex_lem_96 h j).2.2 c, F.aux_sym_138, ← mul_assoc,
        div_mul_cancel₀ _ aux_sym_1531, mul_div_cancel₀ _ (ne_zero_of_complex_lem_96 h j).2.1]
  have n0 := fun j => div_ne_zero (ne_zero_of_complex_lem_96 h j).2.1 aux_sym_1531
  have aux_sym_10280 := mul_le_mul_of_nonneg_left hη d0.le
  obtain ⟨E, hE⟩ : ∃ E, (Module.finrank ℚ k + 1) * η + 1 = E := ⟨_, rfl⟩
  have aux_sym_5432 : 1 ≤ E := by linarith
  rw [hE] at hP
  push_cast at hP
  refine ⟨?_, fun j => ?_⟩
  · let a : aux_sym_3063 (g + g) (r + r) M → k := fun c =>
      ⟨D * s (I.u (π₁ c)) * (D * s (I.u' (π₂ c))), mul_mem (hs _).2.1 (hs _).2.1⟩
    have ha : ∀ c, IsIntegral ℤ (a c) ∧ ∀ φ : k →+* ℂ, ‖φ (a c)‖ ≤ Real.exp (η + η) := fun c =>
      ⟨(isIntegral_algHom_iff (algebraMap k ℂ).toIntAlgHom Subtype.val_injective).1
        ((hs _).2.2.1.mul (hs _).2.2.1), fun φ => by
        obtain ⟨σ, e⟩ := aux_sym_2859.ring_hom_complex_eq_of_intermediate_field_lem c1 k φ.toRatAlgHom
        rw [← show σ (_ * _) = φ (a c) from e (a c), map_mul, norm_mul, Real.exp_add]
        exact mul_le_mul ((hs _).2.2.2 σ) ((hs _).2.2.2 σ) (norm_nonneg _) (Real.exp_nonneg _)⟩
    obtain ⟨N, n1, aux_sym_6544⟩ := aux_sym_9913 (aux_sym_2836 T T') k (fun i => a i.1 / a i.2) ⟨((aux_sym_629 g r g r).1 _ _).1.2 ⟨h.1, h.2.1⟩,
      h.2.2.2.2.1 ▸ (hs _).1, fun i => by
        have : ∀ c, aux_sym_2832.co M (aux_sym_2836 T T') c = _ * _ * (a c : ℂ) := fun c => (hπ T h.1 T' h.2.1 c).trans
          ((congrArg₂ _ (aux_sym_3836 false _) (aux_sym_3836 true _)).trans (mul_mul_mul_comm _ _ _ _))
        rw [aux_sym_638, this, this, mul_div_mul_left _ _ (mul_ne_zero (n0 false) (n0 true))]
        rfl⟩
    have t0 : 0 ≤ ht fun i : _ × _ => a i.1 / a i.2 :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) d0.le
    have t1 : (ht fun i : _ × _ => a i.1 / a i.2) ≤ q * (η + η) := (div_le_iff₀ d0).2 ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => (Height.logHeight₁_div_eq_logHeight _ _).trans_le (aux_decl_267 (by linarith)
        (Fin.forall_fin_two.2 ⟨ha _, ha _⟩))).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ, hq]; ring))
    refine ⟨N, n1, aux_sym_6544.trans (pow_le_pow_left₀ (by positivity) ?_ e)⟩
    have := mul_le_mul_of_nonneg_left (show η ≤ E by linarith) q.cast_nonneg
    have : 0 ≤ K * (h_step_48095 + aux_sym_2246 + 1) * E := by positivity
    linarith
  · obtain ⟨t1, t2, -⟩ := ne_zero_of_complex_lem_96 h j
    replace aux_sym_3836 := aux_sym_3836 j
    replace n0 := n0 j
    generalize cond j T' T = T₀, cond j I.u' I.u = u at t1 t2 aux_sym_3836 n0
    have nu : ∀ c, aux_sym_9136 M (aux_sym_358 T₀) c = _ := fun c => (((aux_sym_8407 g r).1 T₀ t1).2.2.2 M (none, c)).2.symm.trans (aux_sym_3836 _)
    obtain ⟨α, a1, a2⟩ := (aux_sym_9946 g r).2.2.2.2.2.2 c aux_sym_1573.red.2 T₀ t1
    obtain ⟨-, -, ⟨γ, a3⟩, aux_sym_6438⟩ := aux_lem_22877 aux_sym_1247 aux_sym_1112 aux_sym_9946 a1 t1
    obtain ⟨aux_sym_7635, aux_sym_4725⟩ := (aux_sym_10718 g γ (aux_sym_358 T₀)).2 M c 𝒯 k aux_sym_1573.base aux_sym_1573.aux_sym_5190.1 ⟨t1.2, ‹_›, 
      (h.2.2.2.2.1 ▸ (hs I.ζ).1 : aux_sym_7288.aux_sym_9820 M ∈ k), fun c c' => by
      rw [aux_sym_177, nu, nu, mul_div_mul_left _ _ n0]
      exact div_mem (hs _).2.1 (hs _).2.1⟩
    have aux_sym_8407 := H1 _ k η (a3 ▸ a2.2.1) aux_sym_7635 (aux_sym_4725 η ⟨by linarith, _, inv_ne_zero n0, fun c => by
      rw [nu, inv_mul_cancel_left₀ n0]; exact (hs _).2⟩)
    have aux_sym_6691 := H2 T₀ t1 (aux_sym_2832.co M T₀ · ≠ 0) E aux_sym_5432 ((b.off _ t1).1.imp fun U h =>
      ⟨h.1, Finset.prod_ne_zero_iff.1 h.2⟩) (b.off _ t1).2 fun c hc c' => by
        rw [aux_sym_3836 c, aux_sym_3836 c', norm_mul, norm_mul _ (D * _), mul_left_comm]
        refine mul_le_mul_of_nonneg_left (((hs _).2.2.2 (RingEquiv.refl ℂ)).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (f2 k _ η (hs _).2.1 (right_ne_zero_of_mul (aux_sym_3836 c ▸ hc)) (by linarith)
            (hs _).2.2.1 (hs _).2.2.2) (Real.exp_nonneg _)))) (norm_nonneg _)
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
    rw [hE, ← a3] at aux_sym_8407
    have : 0 ≤ h_step_48095 * E := by positivity
    have : 0 ≤ aux_sym_2246 * E := by positivity
    have : 0 ≤ q * E := by positivity
    exact ⟨α, a1, fun x y => (aux_sym_7685 _ c ((h_step_48095 + aux_sym_2246 + 1) * E) a2 (by linarith) (fun i j => (aux_sym_8407 i j).trans (by linarith))
      (fun i j => aux_sym_6438 i j ▸ (aux_sym_6691 i j).trans (by linarith)) x y).trans (by linarith)⟩

theorem card_eq_lem_10 (G : ℕ) : ∃ (R : Type) (_ : Monoid R) (_ : Fintype R) (f : aux_sym_5458 G →* R),
    Fintype.card R = (32 ^ (G + G)) ^ (G + G) ∧ ∀ γ, f γ = 1 → AuxNs1940 32 γ.1 1 :=
  ⟨_, _, inferInstance, (AuxNs6879.aux_sym_7793 32).toMonoidHom.comp (symplecticGroup (Fin G) ℤ).subtype,
    (Fintype.card_congr Matrix.of.symm).trans (by simp), fun _ h => AuxNs6879.aux_iff_lem_1224.2 (h.trans (map_one _).symm)⟩

theorem aux_lem_19213 (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (aux_sym_725 : aux_sym_5475.aux_sym_8014) (c0 : aux_sym_5475.AuxNs195) (ci : aux_sym_5475.complexAnalyticDerivDef_5) (c2 : aux_sym_5475.auxDef_11752) (p1 : aux_sym_3096.aux_sym_918)
    (aux_sym_6249 : aux_sym_3096.auxDef_10730) (h3 : aux_sym_3096.aux_sym_5587) (re : aux_sym_6091.auxDef_10561) (aux_sym_2835 : aux_sym_6091.mvpolyPolyRingHomDef_14) (op : aux_sym_6091.auxDef_13882) (aux_sym_10718 : aux_sym_7320.aux_sym_2249) (aux_sym_1654 : aux_sym_3620.finrankDef_29)
    (f2 : aux_sym_2859.aux_sym_4354) (c1 : aux_sym_2859.AuxNs335) (X₀ : B.aux_sym_190) (aux_sym_629 : auxDef_5463) {R₁ : ℕ} (G : AuxNs893.MvpolyComplexNormStruct g M (aux_sym_3620.E 95 M))
    (hT : ∀ U, U ∈ aux_sym_1465 g M ↔ finsetCardDef_52 U) (aux_sym_6174 : AuxNs893.mvpolyComplexFinsetDef_9) (lv : AuxNs893.AuxNs34 6 g M) (aux_sym_8806 : AuxNs893.aux_sym_9622 g r M R₁)
    (lc : AuxNs6270 (g + g) (r + r) M (aux_sym_3620.E 41 R₁)) : AuxNs2428 g r M (aux_sym_3620.E 42 R₁) := fun m n R₀ hR hb hm₀ hn₀ => by
  classical
  obtain ⟨aux_sym_1247, aux_sym_1112, aux_sym_9946, aux_sym_8407⟩ : AuxNs459 ∧ auxDef_12460 ∧ auxDef_13014 ∧ aux_sym_10729 := ⟨X₀.aux_sym_1247, X₀.aux_sym_1112, X₀.aux_sym_9946, X₀.aux_sym_8407⟩
  have aux_sym_1573 := G.good
  have b := X₀.aux_sym_9404 g r M _ _ aux_sym_1573
  have r1 : R₁ ≤ R₀ := (aux_sym_3620.aux_le_lem_6896 _ _).trans hb
  have hg₀ : g ≤ R₀ := (Nat.le_add_right g r).trans (aux_sym_8806.2.trans r1)
  have hr₀ : r ≤ R₀ := (Nat.le_add_left r g).trans (aux_sym_8806.2.trans r1)
  have h_step_7816 : M ≤ R₀ := (aux_sym_3620.aux_le_lem_6896 _ _).trans (aux_sym_8806.1.trans r1)
  have aux_sym_7014 : aux_sym_3620.E 95 M ≤ R₀ := aux_sym_8806.1.trans r1
  have aux_sym_619 : aux_sym_3620.E 4 (aux_sym_3620.E 95 M) ≤ R₀ := ((aux_sym_3620.aux_le_lem_7464 4 aux_sym_8806.1).trans (aux_sym_3620.aux_le_lem_9176 (by norm_num) _)).trans hb
  have aux_sym_2634 : aux_sym_3620.E 41 R₁ ≤ R₀ := (aux_sym_3620.aux_le_lem_9176 (by norm_num) _).trans hb
  have aux_sym_6603 : aux_sym_3620.E 9 R₁ ≤ R₀ := (aux_sym_3620.aux_le_lem_9176 (by norm_num) _).trans hb
  have h_step_14060 := AuxNs893.R.card_le_lem_140 hR hg₀ hr₀ h_step_7816
  have h_step_36088 := AuxNs893.R.card_le_lem_119 hR hg₀
  have h_step_43116 := (AuxNs893.R.card_le_lem_140 (hR.E 1) (AuxNs893.R.aux_sym_5847 hR hg₀ hg₀) (AuxNs893.R.aux_sym_5847 hR hr₀ hr₀) (aux_sym_3620.aux_sym_8093 1 h_step_7816)).trans_eq (aux_sym_3620.aux_eq_lem_9873 1 1 R₀)
  have aux_sym_9415 := aux_lem_10573 (X₀.aux_lem_10573 (r := r) G) aux_sym_1573.base.card
  have lo := matrix_complex_ne_zero_of_finset_lem (m := m) aux_sym_9946 aux_sym_8407 aux_sym_9415 hT
  obtain ⟨aux_sym_2246, aux_sym_8248⟩ := both (m := m) b hT
  have ar := finrank_ring_hom_ne_zero_of_card_lem (m := m) aux_sym_1247 aux_sym_10718 f2 c1 aux_sym_1112 aux_sym_9946 aux_sym_629 aux_sym_8407 aux_sym_1573 b (aux_sym_1654 g M _ G.pure.1.1) aux_sym_9415 (le_of_card_lem_15 X₀.aux_sym_3185 rfl) lc (Fintype.card_prod _ _)
  choose 𝓔 aux_sym_5432 E2 using aux_sym_6174 g M lv r R₁ aux_sym_8806
  have aux_sym_10280 := fun c₀ T h h' f hf => (aux_sym_5432 c₀ f hf).2 T h h'
  replace aux_sym_5432 := fun c₀ f hf => (aux_sym_5432 c₀ f hf).1
  have h_step_38197 : aux_sym_3824 g (aux_sym_3620.E 95 M) * 4 ^ g ≤ aux_sym_3620.E 1 R₀ := aux_sym_3620.aux_sym_302 (k := 0) hR (by
    unfold aux_sym_3824
    generalize aux_sym_3620.E 95 M = y at aux_sym_7014
    repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow) | (apply aux_sym_3620.Le.aux_lem_283; decide))
  generalize aux_sym_3824 g (aux_sym_3620.E 95 M) * 4 ^ g = y₁, aux_sym_3620.E 4 (aux_sym_3620.E 95 M) = y₂, aux_sym_3620.E 41 R₁ = e, aux_sym_3620.E 9 R₁ = y₄,
    Fintype.card (aux_sym_3063 g r M) = y₅, Fintype.card (aux_sym_6975 g) = y₆, Fintype.card (aux_sym_3063 (g + g) (r + r) M) = y₇ at lo ar aux_sym_5432 aux_sym_619 aux_sym_2634 aux_sym_6603 h_step_14060 h_step_36088 h_step_43116 h_step_38197
  obtain ⟨C, hC⟩ : ∃ C, C = 8 * (r * y₁) + 1 := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C', C' = 2 * (r * y₁) * (y₅ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨aux_sym_6164, aux_sym_2909⟩ : ∃ aux_sym_6164, aux_sym_6164 = (y₆ ^ 3 + y₆ ^ 2 + y₆ + 4) * (y₂ + y₁ + 1) + (2 * (y₇ * y₇) + 2) := ⟨_, rfl⟩
  rw [← hC, ← hC'] at lo
  rw [← aux_sym_2909] at ar
  have C0 : 0 < C := hC ▸ Nat.succ_pos _
  obtain ⟨e', aux_sym_7719, he⟩ := aux_sym_6091.R.aux_le_lem_5849 m 0 aux_sym_6164
  rw [Nat.ceil_natCast] at aux_sym_7719
  obtain ⟨aux_sym_2847, b₁, R⟩ := re m R₀ hR hm₀
  obtain ⟨c, b₂, Eq⟩ := aux_sym_2835 n m R₀ hR hn₀ hm₀
  obtain ⟨k, e₁, hk⟩ : ∃ k, k = y₄ + 8 * M ^ 2 + 1 ∧ ∀ Y ≥ k, aux_sym_4958 (MvPolynomial.X (none : Option (aux_sym_3063 g r M)) ^ (8 * M ^ 2) - 1) Y
      (2 ^ Y) ∧ ∀ c₀, ∀ f ∈ 𝓔 c₀, aux_sym_4958 f Y (2 ^ Y) := ⟨_, rfl, fun Y hY => ⟨aux_sym_3620.mvpoly_lem_94 _ (by omega), fun c₀ f hf =>
        aux_sym_3620.aux_sym_2248 (aux_sym_5432 c₀ f hf) (by omega)⟩⟩
  obtain ⟨R', _, _, f, h_step_6174, hf⟩ := card_eq_lem_10 (aux_sym_4202 g r)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = n + 2 + (c + 1) + (m + Fintype.card R') + (k + 1) * aux_sym_2847 +
    (C' * 2 + 1) + e' * e + e' := ⟨_, rfl⟩
  refine ⟨C, ν, aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 2) hR (by rw [hC]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow) | (apply aux_sym_3620.Le.aux_lem_283; decide))),
    aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 2) hR (by rw [hν, h_step_6174, e₁, hC', aux_sym_7719, aux_sym_2909, aux_sym_4202]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow) | (apply aux_sym_3620.Le.aux_lem_283; decide))),
    fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D aux_sym_2072 aux_sym_5944 => ?_⟩
  clear aux_sym_7014 aux_sym_619 aux_sym_2634 aux_sym_6603 h_step_14060 h_step_36088 h_step_43116 h_step_38197 hC hC' aux_sym_2909 aux_sym_7719 e₁ h_step_6174 b₁ b₂ aux_sym_5432 aux_sym_9415 r1 hg₀ hr₀ h_step_7816 hb hm₀ hn₀
  have aux_sym_9368 := D.two
  have aux_sym_1403 : ∀ {a}, a ≤ ν → X ^ a ≤ X ^ ν := Nat.pow_le_pow_right (by omega)
  have a1 := aux_mem_lem_80 D.mod
  have h_step_22281 := aux_sym_2072.2.2.2.2.1
  obtain ⟨aux_sym_2778, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self aux_sym_9368).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : aux_sym_3063 g r M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (aux_sym_9368.trans xl) xl
    (pow_mul X _ aux_sym_2847 ▸ (aux_sym_1403 (by omega)).trans aux_sym_5944) _ (of_mvpoly_lem_49 (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065, aux_sym_3922⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le aux_sym_9368 fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      aux_sym_2988 D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have aux_sym_10735 : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.mul_le_mul_left (X ^ c) aux_sym_9368
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; omega
  have h_step_35026 := fun Y (h : X ^ (c + 1) ≤ Y) => ((aux_sym_4958.X 0).mul aux_sym_1492).mono (aux_sym_10735.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  obtain ⟨A, aux_sym_10648⟩ := aux_sym_3679 D J
  obtain ⟨𝒮, Γ, ρ, s1, s2, aux_sym_7098, aux_sym_9858, aux_sym_4813, aux_sym_2697⟩ := aux_sym_229 aux_sym_1247 aux_sym_4350 h_step_14905 aux_sym_725 c0 ci c2 aux_sym_1112 aux_sym_9946 aux_sym_629 aux_sym_8407 b hf aux_sym_4257 aux_sym_9620 (aux_decl_33 aux_sym_6249 op D.mod
    (fun φ i => aux_sym_4065 φ i _ (by simp [aux_sym_3096.aux_lem_585 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) (K := 8 * M ^ 2)
    (by have := aux_sym_1573.aux_sym_5190.1; positivity) (sub_eq_zero.1 (by
      simpa using R I.u _ aux_sym_2778 (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_1573.aux_sym_5190.1.ne'
        simp only [map_sub, map_pow, MvPolynomial.rename_X, map_one, MvPolynomial.aeval_X, Option.elim, h_step_22281,
          aux_sym_7288.aux_sym_9820, aux_sym_10572.aux_lem_4512, sub_eq_zero]
        convert AuxNs6879.aux_lem_5761 1 using 2
        push_cast
        field_simp)))) (fun p hp h => by
      obtain ⟨n1, aux_sym_6544, -⟩ := aux_sym_10648 p hp.2 h
      choose U u1 aux_sym_8753 aux_sym_10939 using fun j => E2 (none, c₀) (p.2 ∘ cond j I.u' I.u) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 _ f hf) (by
          rw [MvPolynomial.aeval_rename, ← aux_sym_10280 _ _ (ne_zero_of_complex_lem_96 aux_sym_2072 j).1 (ne_zero_of_complex_lem_96 aux_sym_2072 j).2.1 f hf, (ne_zero_of_complex_lem_96 aux_sym_2072 j).2.2, ← h_step_22281]
          exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [aux_sym_3096.aux_sym_10227 φ a1, ← funext h2, aux_sym_3096.aux_sym_290, MvPolynomial.aeval_rename] at this
        rw [← this, ← h_step_22281, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) (by
          obtain ⟨U, μ, ⟨⟨U₀, v1, v2⟩, v3⟩, -, aux_sym_5719, -⟩ := aux_sym_16 n1 C0 aux_sym_6544 (norm_nonneg p.2) (fun i =>
            (norm_le_pi_norm _ i).trans (by linarith [Real.add_one_le_exp ‖p.2‖])) j
          exact ⟨⟨U₀, (hT _).2 v1, Finset.prod_ne_zero_iff.2 fun c hc => (aux_sym_5719 _ (v2 c hc)).1⟩,
            fun o => (v3 o).imp fun c hc => (aux_sym_5719 _ hc).1⟩)
      exact ⟨U false, U true, u1 _, u1 _, aux_sym_8753 _, aux_sym_8753 _, hp.1.trans h_step_22281, fun c =>
        ⟨(congrFun (aux_sym_10939 false) c).symm, (congrFun (aux_sym_10939 true) c).symm⟩⟩)
    ⟨rfl, ev, rfl, fun i => (D.mod.aux_sym_4299 i).symm⟩ (fun h => aux_sym_1323 (by
      rw [(mul_eq_zero.1 (D.mod.indep _ (h_step_35026 Z ((aux_sym_1403 (by omega)).trans aux_sym_5944)) ((mvpoly_aeval_eq_of_complex_lem_8 _ J).symm.trans
        h))).resolve_left (MvPolynomial.X_ne_zero 0)]
      exact dvd_zero _)) aux_sym_2072
  clear R aux_sym_2778 y2 aux_sym_10280 E2 hk Eq aux_sym_4065
  replace aux_sym_10648 := fun p hp => aux_sym_10648 _ (aux_sym_4813 p hp).1.2 (s1.mem p hp).1
  have aux_sym_6077 : ∀ j (v : complexDef_360 (aux_sym_4202 g r)), cond j (aux_sym_2646 true v) (aux_sym_2646 false v) = aux_sym_2646 j v := fun j v => j.rec rfl rfl
  have aux_sym_10368 := fun p hp j => aux_sym_6077 j _ ▸ ne_zero_of_complex_lem_96 (aux_sym_4813 p hp).2.2 j
  have aux_sym_5471 : (2 : ℝ) ≤ X := Nat.ofNat_le_cast.2 aux_sym_9368
  have one : ∀ {R : ℝ}, 1 ≤ R → 1 ≤ 2 * X * R := fun h => one_le_mul_of_one_le_of_one_le (by linarith) h
  refine ⟨J, 𝒮, Γ, ρ, ⟨aux_sym_1323, ⟨size p1 (of_mvpoly_lem_49 (h_step_35026 _ le_rfl) _) (le_trans ?_ (aux_sym_1403 (a := n + 2 + (c + 1)) (by omega))),
    s1, s2, fun p hp => ⟨(aux_sym_4813 p hp).2.1 ▸ ((aux_sym_629 g r g r).1 _ _).1.2 ⟨(aux_sym_10368 p hp _).1, (aux_sym_10368 p hp _).1⟩, (aux_sym_4813 p hp).2.1⟩,
    fun γ => ⟨(aux_sym_9858 γ).1, (aux_sym_9858 γ).2.1, fun j => ((b.mem _).1 ((aux_sym_9858 γ).2.2 j).1).1⟩, fun w => (aux_sym_7098 w).imp fun F h =>
      ⟨h.1.trans (Nat.cast_le.2 ((Nat.mul_le_mul_left _ (Nat.lt_pow_self aux_sym_9368).le).trans
        ((pow_add _ _ _).ge.trans (aux_sym_1403 (by omega))))), h.2⟩, fun p hp R hR hw j => lo I X t _ _ _ j _ _ (aux_sym_10368 p hp j).1
      (aux_sym_10648 p hp).1 (aux_sym_10648 p hp).2.1 (one hR) ((aux_sym_10648 p hp).2.2 R hR hw).1 (aux_sym_10368 p hp j).2.1 (aux_sym_10368 p hp j).2.2 ?_,
    ⟨aux_sym_2246 * (2 * X + X * A), fun p hp R hR hw hh j i i' => (aux_sym_8248 I C X t _ _ _ j _ _ (aux_sym_10368 p hp j).1 (aux_sym_10648 p hp).1 C0
      (aux_sym_10648 p hp).2.1 (one hR) ((aux_sym_10648 p hp).2.2 R hR hw).1 (aux_sym_10368 p hp j).2.1 (aux_sym_10368 p hp j).2.2
      (((aux_sym_10648 p hp).2.2 R hR hw).2 hh) i i').trans_eq (by ring)⟩, fun W hW p hp h => ?_⟩,
    fun j γ => (aux_sym_9858 γ).2.2 j, fun p hp => ⟨(aux_sym_4813 p hp).2.2, (aux_sym_4813 p hp).1.2⟩, aux_sym_3922⟩, aux_sym_2697⟩
  · rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self aux_sym_9368).le
  · rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hR)
    exact_mod_cast (Nat.mul_le_mul_right X (Nat.lt_pow_self aux_sym_9368).le).trans ((pow_succ _ _).ge.trans
      (aux_sym_1403 (a := C' * 2 + 1) (by omega)))
  · obtain ⟨⟨-, φ, e1, e2⟩, aux_sym_7858, aux_sym_755⟩ := aux_sym_4813 p hp
    obtain ⟨k, d, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := aux_lem_7882 p1 h3 D.mod φ hW (e1 ▸ h)
    have aux_sym_1504 := (pow_one X).ge.trans (aux_sym_1403 (by omega))
    have aux_sym_4170 : (1 : ℝ) ≤ (X ^ ν : ℕ) + W := le_add_of_le_of_nonneg (Nat.one_le_cast.2 (by omega)) hW
    obtain ⟨⟨N', r1, r2⟩, aux_sym_1252⟩ := ar I c₀ _ _ _ k d _ _ aux_sym_755 aux_sym_3657 (le_add_of_le_of_nonneg (by linarith) (by positivity))
      (fun i => (e2 i : p.2.2 i = _).symm ▸ aux_sym_9236 i) (he X _ _ W aux_sym_9368 aux_sym_1504 hW aux_sym_5555).2
    simp only [aux_sym_6077] at aux_sym_1252
    refine ⟨⟨N', aux_sym_7858 ▸ r1, r2.trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ aux_sym_4170 (by omega)))⟩, fun j =>
      (aux_sym_1252 j).imp fun α h => ⟨h.1, fun x y => (h.2 x y).trans ((pow_le_pow_right₀ aux_sym_4170 (by omega)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))⟩⟩

end aux_sym_2832.aux_sym_1874
