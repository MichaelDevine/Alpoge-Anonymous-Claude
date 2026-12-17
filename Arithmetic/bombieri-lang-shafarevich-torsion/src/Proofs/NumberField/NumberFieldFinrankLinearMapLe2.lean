import Mathlib

set_option autoImplicit false
namespace aux_sym_4033.aux_sym_7037.aux_sym_3454
open NumberField Module

lemma aux_sym_4293 (K : Type) [Field K] [NumberField K] (H : ℝ) (m : ℕ) (h1 : 1 ≤ H) (hm : 2 * H ^ 2 < m) (S : Set K)
    (hS : ∀ x ∈ S, (∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ H ∧ IsIntegral ℤ ((b : K) * x)) ∧ ∀ ι : K →+* ℂ, ‖ι x‖ ≤ H) :
    ∃ T : Finset K, T.card ≤ m ^ (finrank ℚ K + 1) ∧ ∀ x ∈ S, x ∈ T := by
  classical
  choose b aux_sym_3389 aux_sym_3176 bi using fun x : S => (hS x x.2).1
  have aux_sym_2756 : ∀ x, b x < m := fun x => by
    have : (b x : ℝ) < m := by nlinarith [aux_sym_3176 x]
    exact_mod_cast this
  have m0 : (0 : ℝ) < m := by nlinarith
  have : NeZero m := ⟨(Nat.cast_pos.1 m0).ne'⟩
  obtain ⟨y, hy⟩ : ∃ y : S → 𝓞 K, ∀ x, (y x : K) = b x * x := ⟨fun x => ⟨_, bi x⟩, fun _ => rfl⟩
  have ny : ∀ x (σ : K →+* ℂ), ‖σ (y x)‖ ≤ H ^ 2 := fun x σ => by
    rw [hy, map_mul, map_natCast, norm_mul, Complex.norm_natCast, sq]
    exact mul_le_mul (aux_sym_3176 x) ((hS x x.2).2 σ) (norm_nonneg _) (zero_le_one.trans h1)
  let β := RingOfIntegers.basis K
  let f : S → Fin m × (Free.ChooseBasisIndex ℤ (𝓞 K) → ZMod m) := fun x => (⟨b x, aux_sym_2756 x⟩, fun i => (β.repr (y x) i : ZMod m))
  have inj : Function.Injective f := fun x x' e => by
    have e1 : b x = b x' := congrArg (fun p => p.1.1) e
    choose q hq using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrArg Prod.snd e) i)
    have e2 : y x' - y x = (m : ℤ) • β.equivFun.symm q := β.equivFun.injective (by
      rw [map_smul, LinearEquiv.apply_symm_apply, map_sub]
      exact funext hq)
    by_cases z : β.equivFun.symm q = 0
    · rw [z, smul_zero, sub_eq_zero] at e2
      have aux_sym_7858 := (hy x).symm.trans ((congrArg (fun a : 𝓞 K => (a : K)) e2.symm).trans (hy x'))
      rw [← e1] at aux_sym_7858
      exact Subtype.ext (mul_left_cancel₀ (Nat.cast_ne_zero.2 (aux_sym_3389 x).ne') aux_sym_7858)
    · obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm z
      have aux_sym_7858 := congrArg (fun a : 𝓞 K => ‖σ (algebraMap (𝓞 K) K a)‖) e2
      simp only [map_sub, zsmul_eq_mul, map_mul, map_natCast, Int.cast_natCast, norm_mul, Complex.norm_natCast] at aux_sym_7858
      have aux_sym_755 := (norm_sub_le _ _).trans (add_le_add (ny x' σ) (ny x σ))
      have aux_sym_6595 := mul_le_mul_of_nonneg_left hσ m0.le
      have aux_sym_8197 := aux_sym_6595.trans (aux_sym_7858.ge.trans aux_sym_755)
      linarith
  have := Finite.of_injective f inj
  refine ⟨(Set.toFinite S).toFinset, ?_, fun x hx => (Set.Finite.mem_toFinset _).2 hx⟩
  rw [← Set.ncard_eq_toFinset_card S, ← Nat.card_coe_set_eq]
  refine (Nat.card_le_card_of_injective f inj).trans (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card,
    ← finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, pow_succ']

lemma aux_sym_373 {B : ℝ} (hB : 1 ≤ B) {r : ℕ} (hr : 0 < r) :
    ∃ m : ℕ, 2 * Real.exp B ^ 2 < m ∧ ((m ^ (r + 1) : ℕ) : ℝ) ≤ Real.exp (16 * r ^ 2 * B) := by
  have h1 : 2 ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
  have h2 : (4 : ℝ) ≤ Real.exp B ^ 2 := by nlinarith
  have h3 : ((⌊2 * Real.exp B ^ 2⌋₊ + 1 : ℕ) : ℝ) ≤ Real.exp B ^ 4 := by
    have := Nat.floor_le (show 0 ≤ 2 * Real.exp B ^ 2 by positivity)
    push_cast
    nlinarith
  refine ⟨⌊2 * Real.exp B ^ 2⌋₊ + 1, by exact_mod_cast Nat.lt_floor_add_one _, ?_⟩
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h3 _).trans ?_
  rw [← pow_mul, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hB))
  have : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
  push_cast
  nlinarith

end aux_sym_4033.aux_sym_7037.aux_sym_3454
