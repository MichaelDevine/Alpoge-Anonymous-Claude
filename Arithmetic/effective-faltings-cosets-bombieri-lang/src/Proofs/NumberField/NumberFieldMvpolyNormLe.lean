module
public import Proofs.WittVector.WittNumberFieldMvpoly23
public import Proofs.NumberField.NumberFieldMvpolyMatrix6

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs477
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_349

private theorem aux_le_lem_927 {r q : ℕ} (hr : 1 ≤ r) {h o A J : ℝ} {ℓ : AuxNs4792 r → ℝ} (ho : 0 ≤ o)
    (h_step_35954 : o ≤ h) (hA : 0 ≤ A) (h_step_37499 : A ≤ q * h + o) (aux_sym_5952 : 10 * (q + 2) * h ≤ J) (h_step_35628 : 0 < J)
    (hℓ : ∀ x, 0 ≤ ℓ x) (aux_sym_3246 : ∀ x, 5 * ℓ x ≤ J) (ha : ℓ AuxNs4792.aux_sym_1845 ≤ h + o) (hb : ℓ AuxNs4792.aux_decl_84 ≤ h + o)
    (hβ : ℓ AuxNs4792.beta ≤ (q * h - A + o) / r) (hc : ℓ AuxNs4792.aux_sym_216 ≤ A + o) (x : AuxNs4792 r) :
    ℓ x ≤ auxDef_10494 q r h o A J (fun y => ℓ y / J) x * J ∧ auxDef_10494 q r h o A J (fun y => ℓ y / J) x ≤ 1 / 5 ∧
      0 ≤ auxDef_10494 q r h o A J (fun y => ℓ y / J) x := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hh : 0 ≤ h := ho.trans h_step_35954
  have h_step_19629 : 0 ≤ q * h := mul_nonneg hq hh
  unfold auxDef_10494
  split_ifs with h1 h2 h3
  · refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ h_step_35628.ne']
      rcases h1 with rfl | rfl <;> assumption
    · rw [div_le_iff₀ h_step_35628]
      linarith
  · subst h2
    refine ⟨?_, ?_, div_nonneg (by linarith) (by positivity)⟩
    · have e : (q * h - A + o) / (r * J) * J = (q * h - A + o) / r := by field_simp
      rw [e]
      exact hβ
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hr') h_step_35628.le]
  · subst h3
    refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ h_step_35628.ne']
      exact hc
    · rw [div_le_iff₀ h_step_35628]
      linarith
  · refine ⟨by rw [div_mul_cancel₀ _ h_step_35628.ne'], ?_, div_nonneg (hℓ x) h_step_35628.le⟩
    rw [div_le_iff₀ h_step_35628]
    linarith [aux_sym_3246 x]

theorem aux_lem_28072 : auxDef_2728 := by
  intro h_step_52494 h_step_26416 h_step_2522 h_step_30612 h_step_51366 h_step_21295 h_step_45461 h_step_33883 cF hF hA hR s m κ d q t J₀ Q hd hq hc hO F _ _ h_step_55963 G hG hsq B hB a b
    hb hy h_step_37854
  by_contra hcon
  obtain ⟨hgk, -, h_step_45680, -, -, aux_sym_8921, aux_sym_4352, hl, -⟩ := h_step_2522 s m κ d q t hd hq
  have hB0 : 0 ≤ B := (aux_le_lem_8466 _).trans (hB 0)
  have hL := aux_le_lem_4573 F
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hk' : (5 : ℝ) ≤ auxDef_2581 s m κ d q t := by exact_mod_cast h_step_45680
  have aux_sym_9449 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = cF d q (auxDef_4097 q t) * (aux_sym_7133 F + B) := ⟨_, rfl⟩
  have h_step_6475 : 0 ≤ o := by rw [ho]; positivity
  have hK0 : (0 : ℝ) ≤ auxDef_10147 q s (auxDef_3824 s q t) m * o := mul_nonneg (Nat.cast_nonneg _) h_step_6475
  have h_step_17208 : (0 : ℝ) ≤ Q * o := mul_nonneg (Nat.cast_nonneg _) h_step_6475
  have aux_sym_6653 : (0 : ℝ) ≤ d * o := mul_nonneg (by linarith) h_step_6475
  have h_step_7003 : (3 * auxDef_10147 q s (auxDef_3824 s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o + J₀ + Q + 1 ≤
      aux_sym_4157.ht ((a : F) / b) := by
    have e : (auxDef_26 cF s m d q t J₀ Q : ℝ) * (aux_sym_7133 F + B) =
        (3 * auxDef_10147 q s (auxDef_3824 s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o + (J₀ + Q + 1) * (aux_sym_7133 F + B) := by
      rw [ho, auxDef_26]
      push_cast
      ring
    have := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ J₀ + Q + 1) (by linarith : 1 ≤ aux_sym_7133 F + B)
    linarith
  have h_step_52295 : (Q : ℝ) * aux_sym_7133 F ≤ aux_sym_4157.ht ((a : F) / b) := by
    have e : (auxDef_26 cF s m d q t J₀ Q : ℝ) * (aux_sym_7133 F + B) =
        (3 * auxDef_10147 q s (auxDef_3824 s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o + (J₀ + Q + 1) * (aux_sym_7133 F + B) := by
      rw [ho, auxDef_26]
      push_cast
      ring
    have h1 : (Q : ℝ) * aux_sym_7133 F ≤ Q * (aux_sym_7133 F + B) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg Q)
    have h2 : (0 : ℝ) ≤ (J₀ + 1) * (aux_sym_7133 F + B) := mul_nonneg (by positivity) (by linarith)
    have h3 : (0 : ℝ) ≤ (3 * auxDef_10147 q s (auxDef_3824 s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o :=
      mul_nonneg (by positivity) h_step_6475
    linarith
  obtain ⟨h, G', s₀, n₀, M, Δ, A, z, hh, fd⟩ := hF F d q (auxDef_4097 q t) (auxDef_2895 q m) h_step_55963 hq aux_sym_4352 G hG hsq B hB0
    hB a b hb hy (by rw [← ho]; linarith)
  rw [← ho] at fd
  have h_step_35954 := fd.small.2
  have h_step_23650 : 1 ≤ h := by linarith
  have h_step_40860 : (3 * auxDef_10147 q s (auxDef_3824 s q t) m + 8 * d : ℝ) * o ≤ h := by linarith
  have h_step_21241 : 8 * d * o ≤ h := by linarith
  have h_step_3913 : Q * (2 * o) ≤ h := by linarith
  have hN : mvpolyFinrankIdealDef_2 q G a b ≤ ((q : ℝ) - 2 - 1 / (t + 1)) * h := by
    have hδ : 1 / ((t : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have := mul_le_mul_of_nonneg_left hh (by linarith : (0 : ℝ) ≤ q - 2 - 1 / (t + 1))
    linarith [not_le.1 hcon]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 * (auxDef_2895 q m : ℝ) + 9 * d * q := ⟨_, rfl⟩
  have h_step_42711 : aux_decl_797 d q m h = 10 * d * P * h := by rw [hP, aux_decl_797]
  have aux_sym_8602 : (0 : ℝ) ≤ h := by linarith
  have hP1 : q + 2 ≤ P := by
    have : (0 : ℝ) ≤ auxDef_2895 q m := Nat.cast_nonneg _
    have : (q : ℝ) ≤ d * q := le_mul_of_one_le_left (by linarith) hd'
    rw [hP]
    linarith
  have h_step_35345 : 0 ≤ P * h := mul_nonneg (by linarith) aux_sym_8602
  have hdP : 10 * P * h ≤ aux_decl_797 d q m h := by
    rw [h_step_42711]
    linarith [mul_nonneg (sub_nonneg.2 hd') h_step_35345]
  have h_step_53698 : 6 * d * h ≤ aux_decl_797 d q m h := by
    rw [h_step_42711]
    have : (0 : ℝ) ≤ d * h := mul_nonneg (by linarith) aux_sym_8602
    linarith [mul_nonneg this (by linarith : (0 : ℝ) ≤ P - 1)]
  have h_step_35628 : 0 < aux_decl_797 d q m h := by
    have : (0 : ℝ) < d * h := mul_pos (by linarith) (by linarith)
    linarith
  have aux_sym_3246 : ∀ x, aux_sym_2211 (z x) ≤ P * h := fun x => by rw [hP]; exact fd.all x
  have aux_sym_10707 : ∀ x, aux_sym_17 (Algebra.norm ℤ (z x)) ≤ d * aux_sym_2211 (z x) := fun x => by
    have := finrank_norm_le_lem (z x)
    rwa [h_step_55963] at this
  have h_step_43330 : 10 * ((q : ℝ) + 2) * h ≤ aux_decl_797 d q m h := by
    linarith [mul_le_mul_of_nonneg_right hP1 aux_sym_8602]
  have hwt := aux_le_lem_927 (q := q) (J := aux_decl_797 d q m h) (ℓ := fun x => aux_sym_2211 (z x)) (by omega) h_step_6475 h_step_35954
    fd.mean.1 fd.mean.2 h_step_43330 h_step_35628 (fun x => aux_le_lem_8466 _) (fun x => by linarith [aux_sym_3246 x])
    fd.point.1 fd.point.2 fd.beta fd.core
  have h_step_35422 : h ≤ d * h := le_mul_of_one_le_left aux_sym_8602 hd'
  beta_reduce at hwt
  obtain ⟨τ, hτ⟩ : ∃ τ : AuxNs4792 (auxDef_4097 q t) → ℝ, τ = auxDef_10494 q (auxDef_4097 q t) h o A (aux_decl_797 d q m h)
      (fun y => aux_sym_2211 (z y) / aux_decl_797 d q m h) := ⟨_, rfl⟩
  rw [← hτ] at hwt
  have h_step_14453 : ∀ x, Real.log (max 1 (house ((z x : 𝓞 F) : F))) ≤ τ x * aux_decl_797 d q m h ∧ τ x ≤ 1 / 5 :=
    fun x => ⟨(hwt x).1, (hwt x).2.1⟩
  have h_step_40641 : ∀ x, aux_sym_17 (Algebra.norm ℤ (z x)) ≤ aux_decl_797 d q m h / 5 := fun x => by
    have h1 := mul_le_mul_of_nonneg_left (aux_sym_3246 x) (by linarith : (0 : ℝ) ≤ d)
    have h2 := aux_sym_10707 x
    have h3 : (0 : ℝ) ≤ d * (P * h) := mul_nonneg (by linarith) h_step_35345
    rw [h_step_42711]
    linarith
  have hrel : ∀ i, (aux_sym_282 (𝓞 F) (auxDef_4097 q t) (auxDef_2895 q m) G' s₀ n₀ M i).totalDegree ≤
        auxDef_2581 s m κ d q t ∧
      (∀ c, (Q : ℝ) * Real.log (max 1 (house
        ((((aux_sym_282 (𝓞 F) (auxDef_4097 q t) (auxDef_2895 q m) G' s₀ n₀ M i).coeff c : 𝓞 F) : F)))) ≤
          aux_decl_797 d q m h) ∧
      eval z (aux_sym_282 (𝓞 F) (auxDef_4097 q t) (auxDef_2895 q m) G' s₀ n₀ M i) = 0 := fun i =>
    ⟨(h_step_30612 (𝓞 F) q (auxDef_4097 q t) (auxDef_2895 q m) G' s₀ n₀ M aux_sym_4352 fd.aux_sym_5556 i).trans aux_sym_8921, fun c => by
      have h1 := h_step_51366 F (auxDef_4097 q t) (auxDef_2895 q m) G' s₀ n₀ M o aux_sym_4352 h_step_6475 fd.coeff fd.const.1 fd.const.2.1
        fd.const.2.2.1 i c
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)
      change (Q : ℝ) * aux_sym_2211 _ ≤ _
      linarith, fd.rel i⟩
  have hst : ∀ j < d + 1, auxDef_4798 d q s (auxDef_3824 s q t) m κ j ≤ auxDef_2581 s m κ d q t ∧
      aux_sym_17 (Algebra.norm ℤ (z (aux_sym_195 (auxDef_4097 q t) j))) ≤ aux_decl_797 d q m h / 5 ∧
      0 ≤ auxDef_13068 d q (auxDef_4097 q t) s (auxDef_3824 s q t) m κ τ j ∧
      auxDef_13068 d q (auxDef_4097 q t) s (auxDef_3824 s q t) m κ τ j + 1 / (auxDef_2581 s m κ d q t : ℝ) ≤
        auxDef_4798 d q s (auxDef_3824 s q t) m κ j *
          (aux_sym_17 (Algebra.norm ℤ (z (aux_sym_195 (auxDef_4097 q t) j))) / aux_decl_797 d q m h) := by
    intro j hj
    refine ⟨hgk j (by omega), h_step_40641 _, ?_⟩
    cases j with
    | zero =>
      obtain ⟨aux_sym_6713, g1⟩ := h_step_52494 d q t s m κ h o A (mvpolyFinrankIdealDef_2 q G a b) (fun y => aux_sym_2211 (z y) / aux_decl_797 d q m h)
        hd hq (by linarith) h_step_6475 h_step_40860 fd.mean.1 fd.mean.2 hN
      rw [← hτ] at aux_sym_6713 g1
      exact ⟨aux_sym_6713, g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right fd.lead h_step_35628.le)
        (Nat.cast_nonneg _))⟩
    | succ j =>
      obtain ⟨aux_sym_6713, g1⟩ := h_step_26416 d q t s m κ h o A (fun y => aux_sym_2211 (z y) / aux_decl_797 d q m h) hd hq (by linarith) h_step_6475 h_step_21241
        fd.mean.1 fd.mean.2 (j + 1) (by omega) (by omega)
      rw [← hτ] at aux_sym_6713 g1
      exact ⟨aux_sym_6713, g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right fd.norm_a h_step_35628.le)
        (Nat.cast_nonneg _))⟩
  obtain ⟨hs₀, hn₀, hM, hΔ, h_step_18726⟩ := fd.ne
  have h_step_22929 : s₀ * n₀ * M * Algebra.norm ℤ Δ * Algebra.norm ℤ (z AuxNs4792.aux_sym_1845) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs₀ hn₀) hM) (Algebra.norm_ne_zero_iff.2 hΔ))
      (Algebra.norm_ne_zero_iff.2 h_step_18726)
  have h_step_47385 : aux_sym_17 (s₀ * n₀ * M * Algebra.norm ℤ Δ * Algebra.norm ℤ (z AuxNs4792.aux_sym_1845)) ≤
      auxDef_2581 s m κ d q t * aux_decl_797 d q m h := by
    have e1 := aux_le_lem_3195 (s₀ * n₀ * M * Algebra.norm ℤ Δ) (Algebra.norm ℤ (z AuxNs4792.aux_sym_1845))
    have e2 := aux_le_lem_3195 (s₀ * n₀ * M) (Algebra.norm ℤ Δ)
    have aux_sym_7858 := aux_le_lem_3195 (s₀ * n₀) M
    have aux_sym_755 := aux_le_lem_3195 s₀ n₀
    obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046⟩ := fd.const
    have h_step_11167 : (1 : ℝ) ≤ auxDef_4097 q t := by exact_mod_cast (by omega : 1 ≤ auxDef_4097 q t)
    have h_step_17152 : aux_sym_17 s₀ ≤ auxDef_4097 q t * aux_sym_17 s₀ := le_mul_of_one_le_left (aux_le_lem_8631 _) h_step_11167
    have h_step_254 : aux_sym_17 (Algebra.norm ℤ Δ) ≤ d * aux_sym_2211 Δ := by
      have := finrank_norm_le_lem Δ
      rwa [h_step_55963] at this
    have h_step_30101 : d * aux_sym_2211 Δ ≤ d * o := mul_le_mul_of_nonneg_left aux_sym_10046 (by linarith)
    have aux_sym_4544 : d * aux_sym_2211 (z AuxNs4792.aux_sym_1845) ≤ d * (h + o) := mul_le_mul_of_nonneg_left fd.point.1 (by linarith)
    have h_step_12727 : d * o ≤ d * h := mul_le_mul_of_nonneg_left h_step_35954 (by linarith)
    have h_step_27728 : aux_decl_797 d q m h ≤ auxDef_2581 s m κ d q t * aux_decl_797 d q m h :=
      le_mul_of_one_le_left h_step_35628.le (by linarith)
    linarith [aux_sym_10707 AuxNs4792.aux_sym_1845]
  obtain ⟨p, hp, σ, h_step_41104, hkp, hσ, h_step_12634⟩ := hO F h_step_55963 (aux_decl_797 d q m h) z
    (aux_sym_282 (𝓞 F) (auxDef_4097 q t) (auxDef_2895 q m) G' s₀ n₀ M) (aux_sym_195 (auxDef_4097 q t))
    (auxDef_4798 d q s (auxDef_3824 s q t) m κ) τ (auxDef_13068 d q (auxDef_4097 q t) s (auxDef_3824 s q t) m κ τ) _
    (by linarith) (by change (Q : ℝ) * aux_sym_7133 F ≤ _; linarith) h_step_14453 hrel hst h_step_22929 h_step_47385
  obtain ⟨h_step_54303, u, w, h_step_4843, h_step_20222⟩ := fd.aux_sym_8326
  obtain ⟨aux_sym_9593, aux_sym_4336, hconst⟩ := h_step_45461 hR F p d q σ hσ G' s₀ n₀ M Δ h_step_54303 u w (by omega) fd.aux_sym_5556 h_step_4843 h_step_20222
    (fun hdvd => h_step_41104 (hdvd.mul_right _))
  obtain ⟨e, he⟩ := hA q s (auxDef_3824 s q t) m κ d (auxDef_4097 q t) (auxDef_2581 s m κ d q t) hc hd hq aux_sym_4352 hl le_rfl p
    hkp aux_sym_9593 τ (fun x => (hwt x).2.2)
  have h_step_33053 := h_step_21295 F p (aux_sym_1256.aux_sym_7932 p) d q (auxDef_4097 q t) m (auxDef_2895 q m) σ G' s₀ n₀ M aux_sym_9593 aux_sym_4336 hconst
  rw [wittMvpolySubmoduleDef_25, ← h_step_33053] at he
  exact h_step_33883 F p d (auxDef_4097 q t) m σ z e hσ (fun hdvd => h_step_41104 (hdvd.mul_left _)) (h_step_12634 _ he)

end aux_sym_5167.AuxNs477
