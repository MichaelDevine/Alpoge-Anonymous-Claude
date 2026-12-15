import Proofs.ArtinGalois.SharpFormLogPrimeEq

noncomputable section
namespace Arithmetic2.V.SharpForm
open NumberField Module Arithmetic2.V.EffectiveForm Arithmetic2.CompleteVarieties
open AbcStatement (tower)

namespace CoreArithmeticNs3326

private theorem abelian_heights_prop_lem_178 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem core_arithmetic_prop_lem_3098 {e e' : ℕ → ℕ → ℕ} {err err' : ℕ → ℕ → ℝ → ℝ} (h : IsCoreArithmeticLePred134 e err)
    (he : ∀ g d, e g d ≤ e' g d) (h_sum_hyp_8 : ∀ g d L, 1 ≤ d → 0 ≤ L → err g d L ≤ err' g d L) :
    IsCoreArithmeticLePred134 e' err' := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  rcases h g k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP with hx | hb
  · exact Or.inl (abelian_heights_prop_lem_178 (he _ _) hx)
  · refine Or.inr fun c T D hh hc hD =>
      (hb c T D hh hc hD).trans (add_le_add le_rfl (h_sum_hyp_8 _ _ _ ?_ ?_))
    · exact Module.finrank_pos
    · apply Real.log_nonneg
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem core_arithmetic_prop_lem_2752 {e e' : ℕ → ℕ → ℕ → ℕ} {err err' : ℕ → ℕ → ℕ → ℝ → ℝ} (h : CoreArithmeticNs2792 e err)
    (he : ∀ g j d, e g j d ≤ e' g j d) (h_sum_hyp_8 : ∀ g j d L, 1 ≤ d → 0 ≤ L → err g j d L ≤ err' g j d L) :
    CoreArithmeticNs2792 e' err' := by
  intro g j k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  rcases h g j k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP with hx | hb
  · exact Or.inl (abelian_heights_prop_lem_178 (he _ _ _) hx)
  · refine Or.inr fun c T D hh hc hD =>
      (hb c T D hh hc hD).trans (add_le_add le_rfl (h_sum_hyp_8 _ _ _ _ ?_ ?_))
    · exact Module.finrank_pos
    · apply Real.log_nonneg
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem abs_le_lem_304 (n : ℕ) : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le

private theorem core_arithmetic_le_lem_5752 {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    2 ^ x + 2 ^ y ≤ 2 ^ (x + y) := by
  have h1 : 2 ≤ 2 ^ x := by simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) hx
  have h2 : 2 ≤ 2 ^ y := by simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) hy
  rw [pow_add]
  nlinarith

private theorem core_arithmetic_le_lem_5170 : ∀ (h x : ℕ), x ≤ tower h x
  | 0, _ => le_rfl
  | h + 1, x => (core_arithmetic_le_lem_5170 h x).trans (abs_le_lem_304 _)

private theorem core_arithmetic_le_lem_5722 : ∀ (h : ℕ) {x y : ℕ}, x ≤ y → tower h x ≤ tower h y
  | 0, _, _, hxy => hxy
  | h + 1, _, _, hxy => Nat.pow_le_pow_right (by norm_num) (core_arithmetic_le_lem_5722 h hxy)

private theorem abs_le_lem_2044 :
    ∀ (h : ℕ) {x y : ℕ}, 1 ≤ x → 1 ≤ y → tower h x + tower h y ≤ tower h (x + y)
  | 0, _, _, _, _ => le_rfl
  | h + 1, x, y, hx, hy =>
    (core_arithmetic_le_lem_5752 (hx.trans (core_arithmetic_le_lem_5170 h x)) (hy.trans (core_arithmetic_le_lem_5170 h y))).trans
      (Nat.pow_le_pow_right (by norm_num) (abs_le_lem_2044 h hx hy))

private theorem core_arithmetic_le_lem_2384 (h : ℕ) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    tower (h + 1) x * tower (h + 1) y ≤ tower (h + 1) (x + y) := by
  change 2 ^ tower h x * 2 ^ tower h y ≤ 2 ^ tower h (x + y)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (abs_le_lem_2044 h hx hy)

private theorem mono_abs_le_lem_16 (h x : ℕ) : tower (h + 1) x = tower h (2 ^ x) := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg (2 ^ ·) ih

private theorem core_arithmetic_le_lem_1242 (x : ℕ) : tower 5 x = tower 4 (2 ^ x) := mono_abs_le_lem_16 4 x

private theorem polynomial_rings_le_lem_1688 (g k : ℕ) : 1 ≤ sumDef_256 g k := by
  have : 0 < sumDef_256 g k := by unfold sumDef_256; positivity
  omega

private theorem sum_le_lem_1490 {g b : ℕ} (h : g ≤ b) :
    10 ^ 4 * (b + 1) ^ 3 + sumDef_256 g 5 + sumDef_256 g 4 + 2 * b + 160 ≤ 2 * 10 ^ 15 * (b + 1) ^ 5 := by
  unfold sumDef_256
  have hq : 1000 * (g + 1) ≤ 1000 * (b + 1) := by omega
  have hb : b ≤ b + 1 := by omega
  have hp : 1 ≤ b + 1 := by omega
  generalize b + 1 = p at hq hb hp ⊢
  have h5 : (1000 * (g + 1)) ^ 5 ≤ 1000 ^ 5 * p ^ 5 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hq 5
  have h4 : (1000 * (g + 1)) ^ 4 ≤ 1000 ^ 4 * p ^ 4 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hq 4
  have h_le_hyp_3688 : p ^ 4 ≤ p ^ 5 := Nat.pow_le_pow_right hp (by norm_num)
  have h_step_hyp_20874 : p ^ 3 ≤ p ^ 5 := Nat.pow_le_pow_right hp (by norm_num)
  have h_norm_lt_hyp_10 : p ≤ p ^ 5 := by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 5 by norm_num)
  nlinarith

private theorem core_arithmetic_le_lem_5040 {z z' x y j n : ℕ} (hz : 1 ≤ z) (hz' : 1 ≤ z') (he : z + z' = Nat.log 2 (j + 1) * x + y)
    (h : x + y ≤ n) : tower 4 z + tower 4 z' ≤ tower 3 ((j + 2) ^ n) := by
  have hl : 2 ^ Nat.log 2 (j + 1) ≤ j + 2 := (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
  refine (abs_le_lem_2044 4 hz hz').trans ?_
  rw [he, mono_abs_le_lem_16 3]
  refine core_arithmetic_le_lem_5722 3 (le_trans ?_ (Nat.pow_le_pow_right (by omega) h))
  rw [pow_add, pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hl _) (Nat.pow_le_pow_left (by omega) _)

private theorem core_arithmetic_le_lem_2642 {u c e y j : ℕ} (he : 1 ≤ e) (h : u + (c + 2) + e ≤ y) :
    tower 4 (2 ^ u * (2 ^ c + (Nat.log 2 (j + 1) + 1) + 1)) + tower 4 e ≤ tower 3 ((j + 2) ^ 2 ^ y) := by
  refine core_arithmetic_le_lem_5040 (x := 2 ^ u) (y := 2 ^ u * (2 ^ c + 2) + e) (Nat.one_le_iff_ne_zero.mpr (by positivity)) he
    (by ring) ?_
  have h1 : 2 ^ u + 2 ^ u * (2 ^ c + 2) ≤ 2 ^ (u + (c + 2)) := by
    have : 0 < 2 ^ c := by positivity
    rw [pow_add, pow_add]
    nlinarith [Nat.zero_le (2 ^ u), Nat.mul_le_mul_left (2 ^ u) this]
  calc _ ≤ 2 ^ (u + (c + 2)) + 2 ^ e := by
        have := abs_le_lem_304 e
        omega
    _ ≤ 2 ^ (u + (c + 2) + e) := core_arithmetic_le_lem_5752 (by omega) he
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h

private theorem core_arithmetic_le_lem_5244 (g j d : ℕ) :
    wittSubspaceDef_220 (g + d) (artinGaloisDef_780 g j) + (d + 1) * tower 4 (sumDef_256 g 4) ≤ threeFold (g + d) j := by
  have h4 := polynomial_rings_le_lem_1688 g 4
  have hm : (d + 1) * tower 4 (sumDef_256 g 4) ≤ tower 4 (d + 1 + sumDef_256 g 4) :=
    (Nat.mul_le_mul_right _ (core_arithmetic_le_lem_5170 4 (d + 1))).trans (core_arithmetic_le_lem_2384 3 (by omega) h4)
  have hs := sum_le_lem_1490 (show g ≤ g + d by omega)
  rw [wittSubspaceDef_220, artinGaloisDef_780, threeFold]
  generalize 10 ^ 4 * (g + d + 1) ^ 3 = u at hs ⊢
  generalize 2 * 10 ^ 15 * (g + d + 1) ^ 5 = y at hs ⊢
  generalize sumDef_256 g 5 = c at hs ⊢
  generalize sumDef_256 g 4 = e at hs h4 hm ⊢
  exact (Nat.add_le_add_left hm _).trans (core_arithmetic_le_lem_2642 (by omega) (by omega))

private theorem core_arithmetic_le_lem_5140 {b j : ℕ} (h : j ≤ b) : threeFold b j ≤ fiveExponentials b := by
  have hs : j + 2 + 2 * 10 ^ 15 * (b + 1) ^ 5 ≤ 10 ^ 16 * (b + 1) ^ 5 := by
    have : b + 1 ≤ (b + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
    generalize (b + 1) ^ 5 = q at this ⊢
    omega
  rw [threeFold, fiveExponentials]
  generalize 2 * 10 ^ 15 * (b + 1) ^ 5 = y at hs ⊢
  generalize 10 ^ 16 * (b + 1) ^ 5 = z at hs ⊢
  rw [core_arithmetic_le_lem_1242, mono_abs_le_lem_16 3]
  refine core_arithmetic_le_lem_5722 3 ((Nat.pow_le_pow_left (abs_le_lem_304 _) _).trans ?_)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right (by norm_num) ((Nat.mul_le_mul_right _ (abs_le_lem_304 _)).trans ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) hs

private theorem core_arithmetic_le_lem_6782 (g : ℕ) : tower 3 (sumDef_256 g 3) ≤ tower 4 (sumDef_256 g 4) := by
  have h : sumDef_256 g 3 ≤ sumDef_256 g 4 := by
    unfold sumDef_256
    exact Nat.pow_le_pow_right (by positivity) (by norm_num)
  exact (core_arithmetic_le_lem_5722 3 h).trans (abs_le_lem_304 _)

private theorem core_arithmetic_le_lem_6312 {A B C E d : ℕ} (hB : B ≤ C) (h : A + (d + 1) * C ≤ E) :
    A + B ≤ E ∧ ∀ L : ℝ, L + A + ((d * C : ℕ) : ℝ) ≤ L + E := by
  rw [add_mul, one_mul] at h
  refine ⟨by omega, fun L => ?_⟩
  have h' : ((A + d * C : ℕ) : ℝ) ≤ (E : ℝ) := Nat.cast_le.2 (by omega)
  rw [Nat.cast_add] at h'
  linarith

end CoreArithmeticNs3326

open CoreArithmeticNs3326 in
theorem core_arithmetic_eq_lem_18358 : CoreArithmeticNs3326 := by
  intro hAD h_step_hyp_27566 hBC
  have h : IsCoreArithmeticEqPred600 :=
    core_arithmetic_prop_lem_2752 (hAD (fun n β d => wittSubspaceDef_220 (n + d) β) (fun n β d L => L + wittSubspaceDef_220 (n + d) β) h_step_hyp_27566)
      (fun g j d => (core_arithmetic_le_lem_6312 (core_arithmetic_le_lem_6782 g) (core_arithmetic_le_lem_5244 g j d)).1)
      fun g j d L _ _ => (core_arithmetic_le_lem_6312 (core_arithmetic_le_lem_6782 g) (core_arithmetic_le_lem_5244 g j d)).2 L
  refine ⟨h, core_arithmetic_prop_lem_3098 h.core_arithmetic_eq_lem_10550 (fun g d => ?_) fun g d _ _ _ =>
    add_le_add le_rfl (Nat.cast_le.2 (core_arithmetic_le_lem_5140 (Nat.le_add_right g d))), hBC⟩
  rw [wittSubspaceDef_390]
  exact core_arithmetic_le_lem_5140 (Nat.le_add_right g d)

end Arithmetic2.V.SharpForm
