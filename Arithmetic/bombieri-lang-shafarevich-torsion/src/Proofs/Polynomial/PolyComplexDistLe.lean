import Mathlib
import Proofs.Calculus.ComplexDerivCompactLt
import Proofs.Polynomial.PolyComplexDist
import Proofs.General.ExpLogCardLt
import Proofs.Calculus.ComplexDerivDistLt
import Proofs.Calculus.ComplexDerivDistEqZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.A.AuxNs6252

open Metric aux_sym_1422.A.AuxNs1248

theorem log_le_lem_830 (Y η A : ℝ) (δ : ℕ) (hY : 2 ≤ Y) (h_step_25833 : 0 < η) (h_step_21851 : η ≤ 1 / 4) (hA : 4 ≤ A) :
    2 ≤ Real.log (Y / η) ∧ 0 ≤ Real.log (1 / η) ∧ Real.log (1 / η) ≤ Real.log (Y / η) ∧
      Real.log (Y + 1) ≤ Real.log (Y / η) ∧ 0 ≤ Real.log (A * (Y + 2) ^ (2 * δ) / η) ∧
      Real.log (A * (Y + 2) ^ (2 * δ) / η) ≤ (A + 2 * δ + 1) * Real.log (Y / η) := by
  have hi : 4 ≤ 1 / η := by rw [le_div_iff₀ h_step_25833]; linarith
  have h_step_55009 : Y / η = Y * (1 / η) := by ring
  have h_step_21241 : 4 * Y ≤ Y / η := by rw [h_step_55009]; nlinarith
  have hℓ : 2 ≤ Real.log (Y / η) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos 1]
  have h1 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by linarith)
  have h2 : Real.log (1 / η) ≤ Real.log (Y / η) :=
    Real.log_le_log (by positivity) (by rw [h_step_55009]; nlinarith)
  have h3 : Real.log (Y + 1) ≤ Real.log (Y / η) := Real.log_le_log (by linarith) (by linarith)
  have hp1 : (1 : ℝ) ≤ (Y + 2) ^ (2 * δ) := one_le_pow₀ (by linarith)
  have aux_sym_9303 : 1 ≤ A * (Y + 2) ^ (2 * δ) / η := by
    rw [le_div_iff₀ h_step_25833]
    nlinarith
  refine ⟨hℓ, h1, h2, h3, Real.log_nonneg aux_sym_9303, ?_⟩
  have hle : A * (Y + 2) ^ (2 * δ) / η ≤ A * (Y / η) ^ (2 * δ + 1) := by
    rw [pow_succ, div_eq_mul_one_div (A * _), mul_assoc]
    have : (Y + 2) ^ (2 * δ) ≤ (Y / η) ^ (2 * δ) := pow_le_pow_left₀ (by linarith) (by linarith) _
    have : 1 / η ≤ Y / η := by rw [h_step_55009]; nlinarith
    gcongr
  refine (Real.log_le_log (by linarith) hle).trans ?_
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  have : Real.log A ≤ A - 1 := Real.log_le_sub_one_of_pos (by linarith)
  push_cast
  nlinarith


theorem aux_le_lem_1814 {D C1 AuxNs5577 E ℓ aux_sym_7689 Λ lL aux_sym_4378 aux_sym_1149 aux_sym_1100 aux_sym_7755 c2 aux_sym_3199 aux_sym_2312 aux_sym_7328 G : ℝ} (hD : 0 ≤ D) (h_step_2433 : 0 ≤ aux_sym_7689)
    (h_step_24673 : 0 ≤ Λ) (h_step_22425 : Λ ≤ D * aux_sym_7689 * ℓ) (h_step_44469 : 2 ≤ ℓ) (h_step_13491 : 0 ≤ C1 + 1) (h_step_25820 : 0 ≤ lL)
    (h_step_40477 : lL ≤ C1 * ℓ) (aux_sym_514 : c2 ≤ aux_sym_3199) (h_step_33191 : 0 ≤ c2) (hcz : aux_sym_7755 = aux_sym_1100) (h_step_5775 : aux_sym_1100 ≤ AuxNs5577)
    (h_step_1054 : 0 ≤ aux_sym_1100) (h_step_19372 : aux_sym_2312 ≤ aux_sym_7328) (h_step_16457 : 0 ≤ aux_sym_2312) (hG : G ≤ E * aux_sym_7689) (h_step_41509 : 0 ≤ G)
    (h_step_40752 : aux_sym_4378 / aux_sym_1149 + 2 ≤ 3 * ℓ) (h_step_33655 : 0 ≤ aux_sym_4378 / aux_sym_1149 + 2) :
    (max (lL / (2 * Real.pi) - 0) 0 + 2) * Λ + c2 * ((lL / Real.pi + 2) * Λ) + aux_sym_7755 * (4 * Λ) +
      aux_sym_1100 * (aux_sym_4378 / aux_sym_1149 + 2) * aux_sym_2312 * G ≤
      ((C1 + 1) * D + aux_sym_3199 * (C1 + 1) * D + 2 * AuxNs5577 * D + 2 * AuxNs5577 * aux_sym_7328 * E) * aux_sym_7689 * ℓ ^ 2 := by
  have hπ := Real.pi_gt_three
  have h_step_26334 : lL / Real.pi ≤ lL := div_le_self h_step_25820 (by linarith)
  have h_step_2876 : lL / (2 * Real.pi) ≤ lL := div_le_self h_step_25820 (by linarith)
  have h_step_34518 : 0 ≤ AuxNs5577 := h_step_1054.trans h_step_5775
  have h_step_3064 : 0 ≤ D * aux_sym_7689 := mul_nonneg hD h_step_2433
  have h_step_8071 : 0 ≤ (C1 + 1) * ℓ := mul_nonneg h_step_13491 (by linarith)
  have hm : lL / Real.pi + 2 ≤ (C1 + 1) * ℓ := by nlinarith
  have t1 : (max (lL / (2 * Real.pi) - 0) 0 + 2) * Λ ≤ (C1 + 1) * D * aux_sym_7689 * ℓ ^ 2 := by
    have hm1 : max (lL / (2 * Real.pi) - 0) 0 + 2 ≤ (C1 + 1) * ℓ := by
      rw [sub_zero, max_eq_left (div_nonneg h_step_25820 (by positivity))]
      nlinarith
    calc _ ≤ ((C1 + 1) * ℓ) * (D * aux_sym_7689 * ℓ) := mul_le_mul hm1 h_step_22425 h_step_24673 h_step_8071
      _ = _ := by ring
  have t2 : c2 * ((lL / Real.pi + 2) * Λ) ≤ aux_sym_3199 * (C1 + 1) * D * aux_sym_7689 * ℓ ^ 2 := by
    have : (lL / Real.pi + 2) * Λ ≤ ((C1 + 1) * ℓ) * (D * aux_sym_7689 * ℓ) := mul_le_mul hm h_step_22425 h_step_24673 h_step_8071
    calc _ ≤ aux_sym_3199 * (((C1 + 1) * ℓ) * (D * aux_sym_7689 * ℓ)) :=
          mul_le_mul aux_sym_514 this (by positivity) (h_step_33191.trans aux_sym_514)
      _ = _ := by ring
  have aux_sym_9222 : aux_sym_7755 * (4 * Λ) ≤ 2 * AuxNs5577 * D * aux_sym_7689 * ℓ ^ 2 := by
    rw [hcz]
    have h4 : 4 * ℓ ≤ 2 * ℓ ^ 2 := by nlinarith
    have : 4 * Λ ≤ 2 * (D * aux_sym_7689 * ℓ ^ 2) := by
      have := mul_le_mul_of_nonneg_left h4 h_step_3064
      nlinarith
    calc _ ≤ AuxNs5577 * (2 * (D * aux_sym_7689 * ℓ ^ 2)) := mul_le_mul h_step_5775 this (by positivity) h_step_34518
      _ = _ := by ring
  have aux_sym_8421 : aux_sym_1100 * (aux_sym_4378 / aux_sym_1149 + 2) * aux_sym_2312 * G ≤ 2 * AuxNs5577 * aux_sym_7328 * E * aux_sym_7689 * ℓ ^ 2 := by
    have h_step_8052 : 3 * ℓ ≤ 2 * ℓ ^ 2 := by nlinarith
    calc _ ≤ AuxNs5577 * (2 * ℓ ^ 2) * aux_sym_7328 * (E * aux_sym_7689) := by
          refine mul_le_mul ?_ hG h_step_41509 (mul_nonneg (mul_nonneg h_step_34518 (by positivity)) (h_step_16457.trans h_step_19372))
          refine mul_le_mul ?_ h_step_19372 h_step_16457 (mul_nonneg h_step_34518 (by positivity))
          exact mul_le_mul h_step_5775 (h_step_40752.trans h_step_8052) h_step_33655 h_step_34518
      _ = _ := by ring
  have : ((C1 + 1) * D + aux_sym_3199 * (C1 + 1) * D + 2 * AuxNs5577 * D + 2 * AuxNs5577 * aux_sym_7328 * E) * aux_sym_7689 * ℓ ^ 2 =
      (C1 + 1) * D * aux_sym_7689 * ℓ ^ 2 + aux_sym_3199 * (C1 + 1) * D * aux_sym_7689 * ℓ ^ 2 + 2 * AuxNs5577 * D * aux_sym_7689 * ℓ ^ 2 +
        2 * AuxNs5577 * aux_sym_7328 * E * aux_sym_7689 * ℓ ^ 2 := by ring
  linarith

end aux_sym_1422.A.AuxNs6252

namespace aux_sym_1422.A

open Metric aux_sym_1422.A.AuxNs1248 aux_sym_1422.A.AuxNs6252

set_option maxHeartbeats 400000 in
theorem aux_lem_18886 (aux_sym_10106 : aux_sym_5345) (h7 : complexDerivDistDef_17) : complexDerivDistDef_9 := by
  intro N δ g m p hg
  classical
  obtain ⟨K, aux_sym_9258, h_step_20556, hT⟩ := aux_lem_7633 N δ g hg
  obtain ⟨D, hD, h_step_13266⟩ := complex_log_ne_zero_of_deriv_lem aux_sym_10106 h7 N δ g m p hg
  set A : ℝ := max 4 ((aux_sym_9258 + K) * m * (δ + 1) * 2 ^ δ) with h_step_53407
  have aux_sym_9466 : 4 ≤ A := le_max_left _ _
  set C1 : ℝ := A + 2 * δ + 1 with aux_sym_9197
  set AuxNs5577 : ℝ := 1 + p * m * (K + 1) * δ with h_step_24546
  set E : ℝ := (8 / (1 / (2 * (δ : ℝ) + 2)) + 1) ^ 2 with hE
  refine ⟨(C1 + 1) * D + p * (K + 1) ^ 2 * (C1 + 1) * D + 2 * AuxNs5577 * D + 2 * AuxNs5577 * (K + 1) ^ p * E, ?_⟩
  intro ι _ J _ c w r η Y hι aux_sym_5952 hc aux_sym_8036 hr0 hr1 h_step_25833 h_step_21851 hY
  set L : ℝ := A * (Y + 2) ^ (2 * δ) / η with h_step_47527
  obtain ⟨h_step_44469, h_step_30162, h_step_44553, h_step_30734, h_step_25820, h_step_40477⟩ := log_le_lem_830 Y η A δ hY h_step_25833 h_step_21851 aux_sym_9466
  set ℓ := Real.log (Y / η) with h_step_46911
  have hp1 : (1 : ℝ) ≤ (Y + 2) ^ (2 * δ) := one_le_pow₀ (by linarith)
  have h_step_44797 : η * L = A * (Y + 2) ^ (2 * δ) := by rw [h_step_47527]; field_simp
  have aux_sym_2854 : 4 ≤ L := by
    have : 4 * η ≤ A * (Y + 2) ^ (2 * δ) := by nlinarith
    rw [h_step_47527, le_div_iff₀ h_step_25833]
    linarith
  have h_step_17536 : (aux_sym_9258 + K) * m * (δ + 1) * 2 ^ δ * (Y + 2) ^ (2 * δ) ≤ η * L := by
    rw [h_step_44797]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hne' : ∀ a, ∃ α, complexDef_572 K g (w a α) ≠ 0 := by
    intro a
    obtain ⟨α, u, hu, aux_sym_8036⟩ := aux_sym_8036 a
    exact ⟨α, (hT (w a α)).2 ⟨u, hu, by rwa [← hc a α u hu]⟩⟩
  have hH := log_card_of_complex_lem aux_lem_31797 g c w r η L aux_sym_9258 Y m hr0 h_step_25833.le aux_sym_2854 h_step_20556 (by linarith) aux_sym_5952 h_step_17536
    (fun a α => (hT (w a α)).1) hne' hc
  have aux_sym_989 : ∀ a l, 0 ≤ aux_sym_2422 K g w a l := fun a l =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hinj : Function.Injective (aux_sym_6166 K) := fun x y h => Fin.ext (by simpa [aux_sym_6166] using h)
  have hA2 := fun a => aux_lem_10508 (Fin (K + 1)) (aux_sym_2422 K g w a) (aux_sym_6166 K) L (aux_sym_989 a) hinj (by linarith)
  choose cs hcs using hA2
  have hfin : ∀ (T : Type) [Fintype T] (U : T → Set ℂ) (M : ℝ), (∀ t, AuxNs2555 c r η (U t) M) →
      AuxNs2555 c r η (⋃ t, U t) (Fintype.card T * M) := by
    intro T _ U M hU
    have := aux_lem_25530 ι J c r η (Fintype.card T) (fun j => U ((Fintype.equivFin T).symm j))
      (fun _ => M) (fun j => hU _)
    refine of_complex_lem_774 c r η this ?_ (by simp)
    intro u hu
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hu
    exact Set.mem_iUnion.2 ⟨Fintype.equivFin T t, by simpa using ht⟩
  have h_step_37925 := h_step_13266 ι J c w r η hι aux_sym_5952 hc aux_sym_8036 hr0 hr1 h_step_25833 h_step_21851
  set Λ := D * r⁻¹ ^ 2 * Real.log (1 / η) with hΛ
  have hπ : 0 < Real.pi := Real.pi_pos
  have h1 := h_step_37925 0 (Real.log L / (2 * Real.pi))
  have h2 := hfin (ι × Fin (Fintype.card (Fin (K + 1)) ^ 2))
    (fun x => R ∩ {u | (-cs x.1 x.2 - Real.log L) / (2 * Real.pi) ≤ u.im ∧
      u.im ≤ (-cs x.1 x.2 + Real.log L) / (2 * Real.pi)})
    ((Real.log L / Real.pi + 2) * Λ) (fun x => of_complex_lem_774 c r η (h_step_37925 _ _) le_rfl (by
      apply le_of_eq
      congr 1
      rw [show (-cs x.1 x.2 + Real.log L) / (2 * Real.pi) - (-cs x.1 x.2 - Real.log L) / (2 * Real.pi)
        = Real.log L / Real.pi by field_simp; ring, max_eq_left (div_nonneg h_step_25820 hπ.le)]))
  have h3 := hfin {z // z ∈ aux_sym_926 K g w}
    (fun z => R ∩ {u | (z : ℂ).im - 1 ≤ u.im ∧ u.im ≤ (z : ℂ).im + 1}) (4 * Λ)
    (fun z => of_complex_lem_774 c r η (h_step_37925 _ _) le_rfl (by
      apply le_of_eq
      rw [show (z : ℂ).im + 1 - ((z : ℂ).im - 1) = 2 by ring]
      norm_num))
  have aux_sym_3246 := of_complex_lem_377 c r η (of_complex_lem_377 c r η (of_complex_lem_377 c r η h1 h2) h3) hH
  refine of_complex_lem_774 c r η aux_sym_3246 ?_ ?_
  ·
    rintro u ⟨hR, h_step_21911⟩
    have h_step_25725 : 1 ≤ u.im := hR.2.2
    by_cases hq : L * ‖aux_sym_2758 u‖ ≤ 1
    · by_cases hg' : ∀ a, aux_sym_8606 (aux_sym_2422 K g w a) (aux_sym_6166 K) L (-2 * Real.pi * u.im)
      · by_cases hz : ∀ z ∈ aux_sym_926 K g w, 1 ≤ ‖u - z‖
        · exact Or.inr ⟨hR, h_step_21911, hq, hg', hz⟩
        · push Not at hz
          obtain ⟨z, h_step_1294, aux_sym_10234⟩ := hz
          refine Or.inl (Or.inr (Set.mem_iUnion.2 ⟨⟨z, h_step_1294⟩, hR, ?_⟩))
          have := Complex.abs_im_le_norm (u - z)
          rw [Complex.sub_im, abs_le] at this
          constructor <;> simp only <;> linarith
      · push Not at hg'
        obtain ⟨a, ha⟩ := hg'
        obtain ⟨j, hj⟩ := hcs a _ ha
        refine Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨(a, j), hR, ?_⟩)))
        rw [abs_lt] at hj
        constructor
        · rw [div_le_iff₀ (by positivity)]; nlinarith
        · rw [le_div_iff₀ (by positivity)]; nlinarith
    · refine Or.inl (Or.inl (Or.inl ⟨hR, by linarith, ?_⟩))
      push Not at hq
      rw [norm_eq_lem_101] at hq
      have aux_sym_5417 := Real.log_pos hq
      rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at aux_sym_5417
      rw [le_div_iff₀ (by positivity)]
      nlinarith
  ·
    have h_step_2433 : 0 ≤ r⁻¹ ^ 2 := by positivity
    have h_step_22425 : Λ ≤ D * r⁻¹ ^ 2 * ℓ := by
      rw [hΛ]
      exact mul_le_mul_of_nonneg_left h_step_44553 (by positivity)
    have h_step_24673 : 0 ≤ Λ := by rw [hΛ]; positivity
    have h_step_26334 : Real.log L / Real.pi ≤ Real.log L := div_le_self h_step_25820 (by linarith [Real.pi_gt_three])
    have h_step_2876 : Real.log L / (2 * Real.pi) ≤ Real.log L :=
      div_le_self h_step_25820 (by linarith [Real.pi_gt_three])
    have h_step_5775 : ((aux_sym_926 K g w).card : ℝ) ≤ AuxNs5577 := by
      have hn : (aux_sym_926 K g w).card ≤ 1 + p * m * (K + 1) * δ := by
        unfold aux_sym_926
        refine (Finset.card_insert_le _ _).trans ?_
        have hs : (Finset.univ.biUnion fun x : (Σ a, J a × Fin (K + 1)) =>
            (aux_sym_1448 K g w x.1 x.2.1 x.2.2).roots.toFinset).card ≤
            Fintype.card (Σ a, J a × Fin (K + 1)) * δ := by
          refine Finset.card_biUnion_le.trans ?_
          refine (Finset.sum_le_sum fun x _ => (Multiset.toFinset_card_le _).trans
            ((Polynomial.card_roots' _).trans (poly_le_of_complex_lem_4 _))).trans ?_
          simp
        have hc : Fintype.card (Σ a, J a × Fin (K + 1)) ≤ p * m * (K + 1) := by
          rw [Fintype.card_sigma]
          simp only [Fintype.card_prod, Fintype.card_fin]
          calc ∑ a, Fintype.card (J a) * (K + 1) ≤ ∑ _a : ι, m * (K + 1) :=
                Finset.sum_le_sum fun a _ => Nat.mul_le_mul_right _ (aux_sym_5952 a)
            _ = Fintype.card ι * (m * (K + 1)) := by simp
            _ ≤ p * (m * (K + 1)) := Nat.mul_le_mul_right _ hι
            _ = p * m * (K + 1) := by ring
        have := Nat.mul_le_mul_right δ hc
        omega
      rw [h_step_24546]
      exact_mod_cast hn
    have h_step_1054 : (0 : ℝ) ≤ (aux_sym_926 K g w).card := by positivity
    have h_step_34518 : 0 ≤ AuxNs5577 := h_step_1054.trans h_step_5775
    have aux_sym_514 : (Fintype.card (ι × Fin (Fintype.card (Fin (K + 1)) ^ 2)) : ℝ) ≤ p * (K + 1) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hι) (by positivity)
    have h_step_19372 : ((K : ℝ) + 1) ^ Fintype.card ι ≤ ((K : ℝ) + 1) ^ p :=
      pow_le_pow_right₀ (by linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]) hι
    have h_step_7814 : (8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2) ^ 2 ≤ E * r⁻¹ ^ 2 := by
      have hri : 4 ≤ r⁻¹ := by rw [le_inv_comm₀ (by norm_num) hr0]; linarith
      have : 8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2 ≤ (8 / (1 / (2 * (δ : ℝ) + 2)) + 1) * r⁻¹ := by
        rw [show 8 / (r * (1 / (2 * (δ : ℝ) + 2))) = 8 / (1 / (2 * (δ : ℝ) + 2)) * r⁻¹ by
          field_simp]
        linarith
      rw [hE, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) this 2
    have h_step_11388 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h_step_40752 : Real.log (Y + 1) / Real.log 2 + 2 ≤ 3 * ℓ := by
      have h_step_11716 : ℓ ≤ 2 * ℓ * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left h_step_11388 (show 0 ≤ 2 * ℓ by linarith)
        linarith
      have : Real.log (Y + 1) / Real.log 2 ≤ 2 * ℓ := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    have h_step_13491 : 0 ≤ C1 + 1 := by rw [aux_sym_9197]; linarith [aux_sym_9466, (δ.cast_nonneg : (0 : ℝ) ≤ δ)]
    exact aux_le_lem_1814 hD h_step_2433 h_step_24673 h_step_22425 h_step_44469 h_step_13491 h_step_25820 h_step_40477 aux_sym_514 (by positivity) (by rw [Fintype.card_coe]) h_step_5775
      h_step_1054 h_step_19372 (by positivity) h_step_7814 (by positivity) h_step_40752
      (by have := Real.log_nonneg (show (1 : ℝ) ≤ Y + 1 by linarith); positivity)

end aux_sym_1422.A
