import Proofs.Galois.GaloisNumberFieldPlace2
import Proofs.Galois.GaloisIntermediateFieldNumberField23

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open MvPolynomial NumberField Height Module Real aux_sym_5167.V.aux_sym_7037 AuxNs2938 aux_sym_279

private theorem aux_lem_7501 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem aux_sym_10705 {g g' : ℕ} {ι K : Type} [CommRing K] {y : ι → K} {x : K} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x :=
  aux_lem_7501 h hx

private theorem aux_lem_6294 {n : ℕ} {X : aux_sym_6047 n} {E : Type} [Field E] {z : aux_sym_3292 X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.AuxNs4317 z e') : X.AuxNs4317 z e :=
  fun f hf => hz f (aux_sym_10705 h hf)

private theorem aux_le_lem_9999 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b + b + 2 ≤ G b ∧ b * b ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  constructor <;> nlinarith

private theorem aux_eq_lem_11384 {K F : Type} [Field K] [Field F] (z : aux_sym_3292 K F) : z.val 1 = 1 := by
  unfold aux_sym_3292.val
  split_ifs with h
  · exact z.φ.map_one
  · exact absurd z.A.one_mem h

private theorem norm_eq_of_number_field_lem {E : Type} [Field E] [NumberField E] (w : aux_sym_9762 E) : w.norm 1 = 1 := by
  cases w <;> simp [aux_sym_9762.norm]

private theorem log_le_of_number_field_lem_37 (hP : AuxNs1230) {E : Type} [Field E] [NumberField E] (w : aux_sym_9762 E)
    {a b : ℕ} (h : a ≤ b) : log (w.bound (aux_decl_18 a)) ≤ log (w.bound (aux_decl_18 b)) := by
  have hk : 0 < b.factorial / a.factorial := Nat.div_pos (Nat.factorial_le h) a.factorial_pos
  have he : aux_decl_18 b = aux_decl_18 a * ⟨_, hk⟩ := by
    apply PNat.eq
    simp only [PNat.mk_coe, aux_decl_18]
    exact (Nat.mul_div_cancel' (Nat.factorial_dvd_factorial h)).symm
  obtain ⟨h1, hm, -⟩ := (hP E).2.1 w (aux_decl_18 a) ⟨_, hk⟩
  obtain ⟨h2, -⟩ := (hP E).2.1 w ⟨_, hk⟩ 1
  rw [he, hm]
  apply Real.log_le_log (by linarith)
  nlinarith

theorem aux_lem_17057 : auxDef_7707 := by
  intro hP h_step_49430 G G' hL hV h_step_55255 hF s n X E _ _ z hS hd hz ℓ hℓ hfr
  have hG := hL.1
  obtain ⟨d, y, T, hinj, hy0, hy1, hgen, hyT, aux_sym_8175⟩ := (h_step_49430 n X).2 s hS
  set aux_sym_6275 := finrank ℚ E with h_step_9963
  set s₀ := (s + 1) * G (2 * s + 2) with hs₀
  have hb := aux_le_lem_9999 hG
  have aux_sym_8407 : 2 * s + 2 ≤ G s := by have := hb s; omega
  have aux_sym_6691 : G (2 * s + 2) ≤ G (G s) := hG.1 aux_sym_8407
  have hAB : G s ≤ G (G s) := by have := hb (G s); omega
  have hBC : G (G s) ≤ G (G (G s)) := by have := hb (G (G s)); omega
  have aux_sym_5404 : s₀ ≤ G (G (G s)) :=
    (Nat.mul_le_mul (show s + 1 ≤ G (G s) by omega) aux_sym_6691).trans (hb (G (G s))).2
  have aux_sym_9087 : s₀ + aux_sym_6275 ≤ G (G (G (G s))) := by have := hb (G (G (G s))); omega
  have aux_sym_7089 : G (s₀ + aux_sym_6275) ≤ G (G (G (G (G s)))) := hG.1 aux_sym_9087
  have aux_sym_4226 : G (G (s₀ + aux_sym_6275)) ≤ G^[6] s := hG.1 aux_sym_7089
  have h_step_3070 : aux_sym_6275 + G (s₀ + aux_sym_6275) ≤ G^[6] s := by
    change _ ≤ G (G (G (G (G (G s)))))
    have := hb s; have := hb (G (G (G s))); have := hb (G (G (G (G s)))); have := hb (G (G (G (G (G s))))); omega
  have aux_sym_10106 : G^[6] s ≤ G' s :=
    (hG.1.monotone_iterate_of_le_map (by have := hb s; omega) (by norm_num : 6 ≤ 99)).trans (hL.2 s)
  have h_step_18615 : G (s₀ + aux_sym_6275) ≤ G^[6] s := by have := hb (G (G (G (G (G s))))); change _ ≤ G _; omega
  have h_step_27774 : G (2 * s + 2) ≤ G^[6] s := by
    have := hb (G (G (G (G (G s))))); have := hb (G (G (G (G s)))); have := hb (G (G (G s)))
    change _ ≤ G _; omega
  have h_step_51548 : 2 * s + 2 < G (2 * s + 2) := by have := hb (2 * s + 2); omega
  have hss : 2 * s + 2 ≤ s₀ := by
    have : G (2 * s + 2) ≤ s₀ := Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
    omega
  have aux_sym_10234 : X.AuxNs4317 z (G (s₀ + aux_sym_6275)) := aux_lem_6294 (h_step_18615.trans aux_sym_10106) hz
  have hz2 : X.AuxNs4317 z (G (G (s₀ + aux_sym_6275))) := aux_lem_6294 (aux_sym_4226.trans aux_sym_10106) hz
  have hz3 : X.AuxNs4317 z (G (2 * s + 2)) := aux_lem_6294 (h_step_27774.trans aux_sym_10106) hz
  let x : Fin (d + 1) → X.K := fun b => y b.succ
  have hx0 : x 0 = 1 := by simp [x, ← hy1, Fin.succ_zero_eq_one]
  have h_step_16173 : ∀ b, x b ≠ 0 := fun b h => Fin.succ_ne_zero b (hinj (h.trans hy0.symm))
  have h_step_229 : gen x = ⊤ := by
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
  have hxF : X.AuxStruct302 s₀ x := ⟨by have := aux_sym_8175.1; omega, fun b => aux_sym_10705 hss (aux_sym_8175.2 b.succ)⟩
  have hn : n ≤ G (s₀ + aux_sym_6275) := by have := hS.2.1; have := hb (s₀ + aux_sym_6275); omega
  have h_step_7688 := (hF s₀ n d X x hx0 h_step_16173 h_step_229 hτ hxF E z aux_sym_10234).resolve_left (hV _ n X E z hn hz2).1 ℓ hℓ
    (fun w => by
      obtain ⟨u, ⟨hu1, hu2⟩, hw⟩ := hfr w
      exact ⟨u, ⟨fun l => aux_sym_10705 (by omega) (hu1 l), hu2⟩,
        hw.trans (by linarith [log_le_of_number_field_lem_37 hP w (show s ≤ s₀ by omega)])⟩)
  obtain ⟨c, h_step_54472, h_step_48676, hc⟩ := h_step_55255 (2 * s + 2) n X E z (by have := hS.2.1; omega) hz3
  have hx1 : (z.val ∘ x) ≠ 0 := fun h => by
    have := congrFun h 0
    simp [hx0, aux_eq_lem_11384] at this
  have h_step_12338 : ∀ w : aux_sym_9762 E, 0 ≤ log (⨆ i, w.norm ((z.val ∘ x) i)) ∧
      log (⨆ i, w.norm ((z.val ∘ x) i)) ≤ c w := by
    intro w
    have h1 : 1 ≤ ⨆ i, w.norm ((z.val ∘ x) i) := by
      have h0 : w.norm ((z.val ∘ x) 0) = 1 := by simp [hx0, aux_eq_lem_11384, norm_eq_of_number_field_lem]
      exact h0 ▸ le_ciSup (f := fun i => w.norm ((z.val ∘ x) i)) (Set.finite_range _).bddAbove 0
    refine ⟨Real.log_nonneg h1, ?_⟩
    rw [Real.log_le_iff_le_exp (by linarith)]
    refine ciSup_le fun i => ?_
    rcases ((hP E).1 w ((z.val ∘ x) i) 0).2.2.1.eq_or_lt with h0 | hpos
    · rw [← h0]; exact (Real.exp_pos _).le
    · rw [← Real.log_le_iff_le_exp hpos]
      exact (hc w).2 _ (aux_sym_8175.2 i.succ)
  have h_step_12701 : logHeight (z.val ∘ x) ≤ ∑ᶠ w, c w := by
    rw [(hP E).2.2.2.2 (Fin (d + 1)) (z.val ∘ x) hx1]
    refine finsum_le_finsum (h_step_54472.subset fun w hw => ?_) h_step_54472 fun w => (h_step_12338 w).2
    simp only [Function.mem_support] at hw ⊢
    intro h_step_19795
    exact hw (le_antisymm (h_step_19795 ▸ (h_step_12338 w).2) (h_step_12338 w).1)
  have h_step_26051 : 0 ≤ ∑ᶠ w, c w := finsum_nonneg fun w => (hc w).1
  have h_step_44704 : (0 : ℝ) < G (2 * s + 2) := by exact_mod_cast (Nat.zero_lt_of_lt h_step_51548)
  have hdr : (aux_sym_6275 : ℝ) ≤ s := by exact_mod_cast hd
  have h_step_39816 : 0 ≤ (aux_sym_6275 : ℝ) + X.aux_decl_136 z := by
    by_contra hneg
    have hneg := not_le.mp hneg
    have : (G (2 * s + 2) : ℝ) * (aux_sym_6275 + X.aux_decl_136 z) < 0 := mul_neg_of_pos_of_neg h_step_44704 hneg
    linarith
  have h_step_13576 : ((s₀ : ℕ) : ℝ) = (s + 1) * G (2 * s + 2) := by simp [hs₀]
  have h_step_2030 : 1 / ((s₀ : ℝ) + 1) * logHeight (z.val ∘ x) ≤ X.aux_decl_136 z / (s + 1) + aux_sym_6275 := by
    have hpos : (0 : ℝ) < (s + 1) * G (2 * s + 2) := by positivity
    calc 1 / ((s₀ : ℝ) + 1) * logHeight (z.val ∘ x)
        ≤ 1 / ((s₀ : ℝ) + 1) * (G (2 * s + 2) * (aux_sym_6275 + X.aux_decl_136 z)) := by
          apply mul_le_mul_of_nonneg_left (h_step_12701.trans h_step_48676) (by positivity)
      _ ≤ 1 / ((s + 1) * G (2 * s + 2)) * (G (2 * s + 2) * (aux_sym_6275 + X.aux_decl_136 z)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [h_step_13576]
          exact one_div_le_one_div_of_le hpos (by linarith)
      _ = (aux_sym_6275 + X.aux_decl_136 z) / (s + 1) := by field_simp
      _ ≤ X.aux_decl_136 z / (s + 1) + aux_sym_6275 := by
          rw [add_div, add_comm]
          have : (aux_sym_6275 : ℝ) / (s + 1) ≤ aux_sym_6275 :=
            div_le_self (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
          linarith
  have hconst : (aux_sym_6275 : ℝ) + G (s₀ + aux_sym_6275) ≤ G' s := by exact_mod_cast h_step_3070.trans aux_sym_10106
  linarith
