import Proofs.WittSubspace.ConeConvexMeasureNs16
import Proofs.ArtinGalois.ConePlace

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open MvPolynomial NumberField Height Module Real Arithmetic2.V.EffectiveForm PolynomialRingsNs966 MatrixLinearNs110

private theorem abelian_heights_prop_lem_178 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem artin_galois_prop_lem_3028 {g g' : ℕ} {ι K : Type} [CommRing K] {y : ι → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  abelian_heights_prop_lem_178 h hx

private theorem polynomial_rings_prop_lem_384 {n : ℕ} {X : CoreArithmeticNs2252 n} {E : Type} [Field E] {z : ArtinGaloisDefsNs6 X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.ArtinGaloisNs1996 z e') : X.ArtinGaloisNs1996 z e :=
  fun f hf => hz f (artin_galois_prop_lem_3028 h hf)

private theorem artin_galois_le_lem_3516 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b + b + 2 ≤ G b ∧ b * b ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  constructor <;> nlinarith

private theorem artin_galois_eq_zero_lem_658 {K F : Type} [Field K] [Field F] (z : ArtinGaloisDefsNs6 K F) : z.val 1 = 1 := by
  unfold ArtinGaloisDefsNs6.val
  split_ifs with h
  · exact z.φ.map_one
  · exact absurd z.A.one_mem h

private theorem artin_galois_le_lem_548 {E : Type} [Field E] [NumberField E] (w : Place E) : w.norm 1 = 1 := by
  cases w <;> simp [Place.norm]

private theorem artin_galois_le_lem_3534 (hP : WittSubspaceNs188) {E : Type} [Field E] [NumberField E] (w : Place E)
    {a b : ℕ} (h : a ≤ b) : log (w.bound (factorial_2 a)) ≤ log (w.bound (factorial_2 b)) := by
  have hk : 0 < b.factorial / a.factorial := Nat.div_pos (Nat.factorial_le h) a.factorial_pos
  have he : factorial_2 b = factorial_2 a * ⟨_, hk⟩ := by
    apply PNat.eq
    simp only [PNat.mk_coe, factorial_2]
    exact (Nat.mul_div_cancel' (Nat.factorial_dvd_factorial h)).symm
  obtain ⟨h1, hm, -⟩ := (hP E).2.1 w (factorial_2 a) ⟨_, hk⟩
  obtain ⟨h2, -⟩ := (hP E).2.1 w ⟨_, hk⟩ 1
  rw [he, hm]
  apply Real.log_le_log (by linarith)
  nlinarith

theorem artin_galois_eq_lem_5318 : IsArtinGaloisEqPred1184 := by
  intro hP h_step_hyp_55808 G G' hL hV h_le_hyp_15198 hF s n X E _ _ z hS hd hz ℓ hℓ hfr
  have hG := hL.1
  obtain ⟨d, y, T, hinj, hy0, hy1, hgen, hyT, polynomial_rings_eq_lem_5492⟩ := (h_step_hyp_55808 n X).2 s hS
  set IsConvexMeasureEqPred148 := finrank ℚ E with h_finrank_lt_hyp_2
  set s₀ := (s + 1) * G (2 * s + 2) with hs₀
  have hb := artin_galois_le_lem_3516 hG
  have mvpoly_poly_eq_lem_1986 : 2 * s + 2 ≤ G s := by have := hb s; omega
  have polynomial_rings_eq_lem_4406 : G (2 * s + 2) ≤ G (G s) := hG.1 mvpoly_poly_eq_lem_1986
  have hAB : G s ≤ G (G s) := by have := hb (G s); omega
  have hBC : G (G s) ≤ G (G (G s)) := by have := hb (G (G s)); omega
  have polynomial_rings_eq_lem_3516 : s₀ ≤ G (G (G s)) :=
    (Nat.mul_le_mul (show s + 1 ≤ G (G s) by omega) polynomial_rings_eq_lem_4406).trans (hb (G (G s))).2
  have polynomial_rings_exists_lem_690 : s₀ + IsConvexMeasureEqPred148 ≤ G (G (G (G s))) := by have := hb (G (G (G s))); omega
  have core_arithmetic_le_lem_4402 : G (s₀ + IsConvexMeasureEqPred148) ≤ G (G (G (G (G s)))) := hG.1 polynomial_rings_exists_lem_690
  have val_fld_2500 : G (G (s₀ + IsConvexMeasureEqPred148)) ≤ G^[6] s := hG.1 core_arithmetic_le_lem_4402
  have h_step_hyp_3500 : IsConvexMeasureEqPred148 + G (s₀ + IsConvexMeasureEqPred148) ≤ G^[6] s := by
    change _ ≤ G (G (G (G (G (G s)))))
    have := hb s; have := hb (G (G (G s))); have := hb (G (G (G (G s)))); have := hb (G (G (G (G (G s))))); omega
  have core_arithmetic_eq_lem_23628 : G^[6] s ≤ G' s :=
    (hG.1.monotone_iterate_of_le_map (by have := hb s; omega) (by norm_num : 6 ≤ 99)).trans (hL.2 s)
  have h_step_hyp_21040 : G (s₀ + IsConvexMeasureEqPred148) ≤ G^[6] s := by have := hb (G (G (G (G (G s))))); change _ ≤ G _; omega
  have h_eq_hyp_4788 : G (2 * s + 2) ≤ G^[6] s := by
    have := hb (G (G (G (G (G s))))); have := hb (G (G (G (G s)))); have := hb (G (G (G s)))
    change _ ≤ G _; omega
  have h_lt_hyp_2122 : 2 * s + 2 < G (2 * s + 2) := by have := hb (2 * s + 2); omega
  have hss : 2 * s + 2 ≤ s₀ := by
    have : G (2 * s + 2) ≤ s₀ := Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
    omega
  have matrix_linear_eq_lem_13028 : X.ArtinGaloisNs1996 z (G (s₀ + IsConvexMeasureEqPred148)) := polynomial_rings_prop_lem_384 (h_step_hyp_21040.trans core_arithmetic_eq_lem_23628) hz
  have hz2 : X.ArtinGaloisNs1996 z (G (G (s₀ + IsConvexMeasureEqPred148))) := polynomial_rings_prop_lem_384 (val_fld_2500.trans core_arithmetic_eq_lem_23628) hz
  have hz3 : X.ArtinGaloisNs1996 z (G (2 * s + 2)) := polynomial_rings_prop_lem_384 (h_eq_hyp_4788.trans core_arithmetic_eq_lem_23628) hz
  let x : Fin (d + 1) → X.K := fun b => y b.succ
  have hx0 : x 0 = 1 := by simp [x, ← hy1, Fin.succ_zero_eq_one]
  have h_step_hyp_18298 : ∀ b, x b ≠ 0 := fun b h => Fin.succ_ne_zero b (hinj (h.trans hy0.symm))
  have h_mem_hyp_14 : gen x = ⊤ := by
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => rw [hy0]; exact zero_mem _
    | succ b => exact IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩
  have hτ : ∀ l, ∃ b, x b = X.τ l := by
    intro l
    have hT : T l ≠ 0 := by
      intro h
      apply hS.1.ne_zero l
      rw [← hyT]
      simp [h, hy0]
    exact ⟨(T l).pred hT, by simp [x, ← hyT]⟩
  have hxF : X.ConvexMeasureNs1988 s₀ x := ⟨by have := polynomial_rings_eq_lem_5492.1; omega, fun b => artin_galois_prop_lem_3028 hss (polynomial_rings_eq_lem_5492.2 b.succ)⟩
  have hn : n ≤ G (s₀ + IsConvexMeasureEqPred148) := by have := hS.2.1; have := hb (s₀ + IsConvexMeasureEqPred148); omega
  have h_eq_hyp_1326 := (hF s₀ n d X x hx0 h_step_hyp_18298 h_mem_hyp_14 hτ hxF E z matrix_linear_eq_lem_13028).resolve_left (hV _ n X E z hn hz2).1 ℓ hℓ
    (fun w => by
      obtain ⟨u, ⟨hu1, hu2⟩, hw⟩ := hfr w
      exact ⟨u, ⟨fun l => artin_galois_prop_lem_3028 (by omega) (hu1 l), hu2⟩,
        hw.trans (by linarith [artin_galois_le_lem_3534 hP w (show s ≤ s₀ by omega)])⟩)
  obtain ⟨c, h_fin_place_supp_eq_hyp_10, h_step_hyp_54984, hc⟩ := h_le_hyp_15198 (2 * s + 2) n X E z (by have := hS.2.1; omega) hz3
  have hx1 : (z.val ∘ x) ≠ 0 := fun h => by
    have := congrFun h 0
    simp [hx0, artin_galois_eq_zero_lem_658] at this
  have h_abs_hyp_36 : ∀ w : Place E, 0 ≤ log (⨆ i, w.norm ((z.val ∘ x) i)) ∧
      log (⨆ i, w.norm ((z.val ∘ x) i)) ≤ c w := by
    intro w
    have h1 : 1 ≤ ⨆ i, w.norm ((z.val ∘ x) i) := by
      have h0 : w.norm ((z.val ∘ x) 0) = 1 := by simp [hx0, artin_galois_eq_zero_lem_658, artin_galois_le_lem_548]
      exact h0 ▸ le_ciSup (f := fun i => w.norm ((z.val ∘ x) i)) (Set.finite_range _).bddAbove 0
    refine ⟨Real.log_nonneg h1, ?_⟩
    rw [Real.log_le_iff_le_exp (by linarith)]
    refine ciSup_le fun i => ?_
    rcases ((hP E).1 w ((z.val ∘ x) i) 0).2.2.1.eq_or_lt with h0 | hpos
    · rw [← h0]; exact (Real.exp_pos _).le
    · rw [← Real.log_le_iff_le_exp hpos]
      exact (hc w).2 _ (polynomial_rings_eq_lem_5492.2 i.succ)
  have h_step_hyp_14410 : logHeight (z.val ∘ x) ≤ ∑ᶠ w, c w := by
    rw [(hP E).2.2.2.2 (Fin (d + 1)) (z.val ∘ x) hx1]
    refine finsum_le_finsum (h_fin_place_supp_eq_hyp_10.subset fun w hw => ?_) h_fin_place_supp_eq_hyp_10 fun w => (h_abs_hyp_36 w).2
    simp only [Function.mem_support] at hw ⊢
    intro h_step_hyp_22396
    exact hw (le_antisymm (h_step_hyp_22396 ▸ (h_abs_hyp_36 w).2) (h_abs_hyp_36 w).1)
  have h_sum_le_hyp_64 : 0 ≤ ∑ᶠ w, c w := finsum_nonneg fun w => (hc w).1
  have h_mem_hyp_3442 : (0 : ℝ) < G (2 * s + 2) := by exact_mod_cast (Nat.zero_lt_of_lt h_lt_hyp_2122)
  have hdr : (IsConvexMeasureEqPred148 : ℝ) ≤ s := by exact_mod_cast hd
  have h_eq_hyp_6942 : 0 ≤ (IsConvexMeasureEqPred148 : ℝ) + X.height_2 z := by
    by_contra hneg
    have hneg := not_le.mp hneg
    have : (G (2 * s + 2) : ℝ) * (IsConvexMeasureEqPred148 + X.height_2 z) < 0 := mul_neg_of_pos_of_neg h_mem_hyp_3442 hneg
    linarith
  have h_eq_hyp_2384 : ((s₀ : ℕ) : ℝ) = (s + 1) * G (2 * s + 2) := by simp [hs₀]
  have h_eq_hyp_322 : 1 / ((s₀ : ℝ) + 1) * logHeight (z.val ∘ x) ≤ X.height_2 z / (s + 1) + IsConvexMeasureEqPred148 := by
    have hpos : (0 : ℝ) < (s + 1) * G (2 * s + 2) := by positivity
    calc 1 / ((s₀ : ℝ) + 1) * logHeight (z.val ∘ x)
        ≤ 1 / ((s₀ : ℝ) + 1) * (G (2 * s + 2) * (IsConvexMeasureEqPred148 + X.height_2 z)) := by
          apply mul_le_mul_of_nonneg_left (h_step_hyp_14410.trans h_step_hyp_54984) (by positivity)
      _ ≤ 1 / ((s + 1) * G (2 * s + 2)) * (G (2 * s + 2) * (IsConvexMeasureEqPred148 + X.height_2 z)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [h_eq_hyp_2384]
          exact one_div_le_one_div_of_le hpos (by linarith)
      _ = (IsConvexMeasureEqPred148 + X.height_2 z) / (s + 1) := by field_simp
      _ ≤ X.height_2 z / (s + 1) + IsConvexMeasureEqPred148 := by
          rw [add_div, add_comm]
          have : (IsConvexMeasureEqPred148 : ℝ) / (s + 1) ≤ IsConvexMeasureEqPred148 :=
            div_le_self (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
          linarith
  have hconst : (IsConvexMeasureEqPred148 : ℝ) + G (s₀ + IsConvexMeasureEqPred148) ≤ G' s := by exact_mod_cast h_step_hyp_3500.trans core_arithmetic_eq_lem_23628
  linarith
