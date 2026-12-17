import Proofs.NumberField.NumberFieldMvpolyPoly129
import Proofs.General.AuxLeLemmas153
import Proofs.General.AuxLeLemmas157
import Proofs.WittVector.WittNumberFieldMvpolyLe12
import Proofs.NumberField.NumberFieldPlaceMvpolyEq37
import Proofs.WittVector.WittNumberFieldMvpoly70
import Proofs.NumberField.NumberFieldMvpolyMatrix116
import Proofs.NumberField.NumberFieldPlaceFinrankNe4
import Proofs.MvPolynomial.MvpolySubmodulePrime22
import Proofs.General.AuxLemmas1365
import Proofs.WittVector.WittMvpolySubmodule110
import Proofs.NumberField.NumberFieldMvpolyFinrank133

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs21
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477 AuxNs781

private def auxDef_5871 (q r : ℕ) (h o A J c : ℝ) (x : auxDef_13814 r) : ℝ :=
  if x = .inl 0 ∨ x = .inl 1 then (h + o) / J
  else if x = .inl 2 then (q * h - A + o) / (r * J)
  else if x = .inl 3 then (A + o) / J else c

private theorem aux_eq_lem_11514 (q r : ℕ) (h o A J c : ℝ) :
    auxDef_5871 q r h o A J c ∘ auxDef_8719 r = auxDef_10494 q r h o A J (fun _ => c) := by
  funext x
  rcases x with i | j
  · fin_cases i <;> simp (config := {decide := true}) [auxDef_5871, auxDef_10494, auxDef_8719]
  · simp [auxDef_5871, auxDef_10494, auxDef_8719]

private theorem aux_le_lem_10602 {r q K : ℕ} (hr : 1 ≤ r) {h o A J : ℝ} {ℓ : auxDef_13814 r → ℝ}
    (ho : 0 ≤ o)
    (h_step_35954 : o ≤ h) (hA : 0 ≤ A) (h_step_37499 : A ≤ q * h + o) (h_step_35628 : 0 < J) (aux_sym_5952 : 8 * ((K + q + 1) * h) ≤ J)
    (ha : ℓ (.inl 0) ≤ h + o) (hb : ℓ (.inl 1) ≤ h + o) (hβ : r * ℓ (.inl 2) ≤ q * h - A + o)
    (hc : ℓ (.inl 3) ≤ A + o) (aux_sym_3246 : ∀ x, ℓ x ≤ (K + q + 1) * (h + o)) (x : auxDef_13814 r) :
    ℓ x ≤ auxDef_5871 q r h o A J ((K + q + 1) * (h + o) / J) x * J ∧
      auxDef_5871 q r h o A J ((K + q + 1) * (h + o) / J) x ≤ 1 / 4 ∧
      0 ≤ auxDef_5871 q r h o A J ((K + q + 1) * (h + o) / J) x := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hh : 0 ≤ h := ho.trans h_step_35954
  have h_step_19629 : 0 ≤ q * h := mul_nonneg hq hh
  have h_step_29070 : 0 ≤ K * h := mul_nonneg hK hh
  have hJ' : 8 * (K * h) + 8 * (q * h) + 8 * h ≤ J := by linarith
  unfold auxDef_5871
  split_ifs with h1 h2 h3
  · refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ h_step_35628.ne']
      rcases h1 with rfl | rfl <;> assumption
    · rw [div_le_iff₀ h_step_35628]
      linarith
  · subst h2
    refine ⟨?_, ?_, div_nonneg (by linarith) (by positivity)⟩
    · have e : (q * h - A + o) / (r * J) * J = (q * h - A + o) / r := by field_simp
      rw [e, le_div_iff₀ (by linarith)]
      linarith
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hr') h_step_35628.le]
  · subst h3
    refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ h_step_35628.ne']
      exact hc
    · rw [div_le_iff₀ h_step_35628]
      linarith
  · refine ⟨by rw [div_mul_cancel₀ _ h_step_35628.ne']; exact aux_sym_3246 x, ?_, by positivity⟩
    rw [div_le_iff₀ h_step_35628]
    have : (K + q + 1) * (h + o) ≤ (K + q + 1) * (2 * h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

theorem aux_lem_1383 {e₀ : ℕ} (he : 1 ≤ e₀) (h_step_10328 : numberFieldMvpolyExpDef) (B : ℕ → ℕ) (s : ℕ)
    (aux_sym_2417 kf : ℕ → ℕ) (q n : ℕ) (hq : 3 ≤ q)
    (h_step_35614 : auxDef_4770 q s aux_sym_2417 kf) (hB : numberFieldCardDef_3 (fun F _ _ ι κ _ _ => auxDef_7476 F ι κ) e₀
        (aux_sym_2417 (auxDef_3824 s q n) + 1)
      (max (auxDef_4097 q n ^ 2 + 11) (aux_sym_2417 (auxDef_3824 s q n) + 1)) B) :
    numberFieldMvpolyAlgHomDef_2 q (1 / (n + 1)) e₀ (auxDef_3758 B s aux_sym_2417 kf q n) := by
  intro F _ _ G H hG hsq hH hHG a b hb hy h_step_7003
  by_contra hcon
  unfold auxDef_3758 auxDef_2130 at h_step_7003
  obtain ⟨hgk, -, h_step_45680, aux_sym_969, aux_sym_1068, aux_sym_8921, aux_sym_4352, h_step_20083, h_step_27728⟩ :=
    aux_lem_3891 s (aux_sym_2417 (auxDef_3824 s q n)) (kf (auxDef_3824 s q n)) 1 q n le_rfl hq
  set l := auxDef_3824 s q n
  set m := aux_sym_2417 l
  set κ := kf l
  set r := auxDef_4097 q n
  set k := auxDef_2581 s m κ 1 q n
  set Q := B k
  set Φ := 100 * (q + r) ^ 5 * (3 * auxDef_10147 q s l m + 9 + Q) + Q with hΦ
  set hgt := aux_sym_4157.ht ((a : F) / b)
  set N := numberFieldMvpolyFinrankDef_55 q G a b
  set o := numberFieldFinrankLogDef_23 q r F H
  obtain ⟨h_step_12408, hmono, -, aux_sym_5406, -⟩ := aux_sym_6226 e₀ F
  have aux_sym_1538 : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hL : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := by linarith [Real.log_nonneg aux_sym_1538]
  have h_step_36402 : 1 ≤ (1 + Real.log (Module.finrank ℚ F) + numberFieldFinrankLogDef_102 F) := by linarith
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hqr : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have h_step_23859 : o = 100 * ((q : ℝ) + r) ^ 5 *
      (H + (1 + Real.log (Module.finrank ℚ F) + numberFieldFinrankLogDef_102 F)) := rfl
  have h_step_6791 : 100 ≤ o := by
    have hX : 1 ≤ H + (1 + Real.log (Module.finrank ℚ F) + numberFieldFinrankLogDef_102 F) := by linarith
    have := mul_le_mul hqr hX zero_le_one (by linarith)
    rw [h_step_23859]
    linarith
  have h_step_16030 := aux_sym_5406 Φ 1 he
  have h_step_51000 : (Φ : ℝ) = 100 * ((q : ℝ) + r) ^ 5 * (3 * auxDef_10147 q s l m + 9 + Q) + Q := by
    rw [hΦ]
    push_cast
    ring
  have h_step_17208 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have h_step_52434 : (0 : ℝ) ≤ auxDef_10147 q s l m := Nat.cast_nonneg _
  have h_step_51372 : (3 * (auxDef_10147 q s l m : ℝ) + 9 + Q) * o ≤ hgt := by
    have e : (Φ : ℝ) * H + Φ * ((1 + Real.log (Module.finrank ℚ F)) ^ 1 + numberFieldFinrankLogDef_102 F) =
        (3 * (auxDef_10147 q s l m : ℝ) + 9 + Q) * o + Q *
            (H + (1 + Real.log (Module.finrank ℚ F) + numberFieldFinrankLogDef_102 F)) := by
      rw [h_step_51000, h_step_23859]
      ring
    have : (0 : ℝ) ≤ Q * (H + (1 + Real.log (Module.finrank ℚ F) + numberFieldFinrankLogDef_102 F)) :=
      mul_nonneg h_step_17208 (by linarith)
    linarith
  have h_step_13509 : aux_sym_217 e₀ Q F ≤ hgt := by
    have h1 := hmono Q Φ (Nat.le_add_left _ _)
    have h2 : (0 : ℝ) ≤ Φ * H := mul_nonneg (Nat.cast_nonneg _) hH
    linarith
  have h_step_6475 : 0 ≤ o := by linarith
  have h_step_35954 : o ≤ hgt := (le_mul_of_one_le_left h_step_6475 (by linarith)).trans h_step_51372
  have h_step_40860 : (3 * (auxDef_10147 q s l m : ℝ) + 8) * o ≤ hgt :=
      (mul_le_mul_of_nonneg_right (by linarith) h_step_6475).trans h_step_51372
  have h_step_3913 : (Q : ℝ) * o ≤ hgt := (mul_le_mul_of_nonneg_right (by linarith) h_step_6475).trans h_step_51372
  have aux_sym_8602 : 0 < hgt := by linarith
  obtain ⟨j, A, z, s₀, n₀, M, fd⟩ := h_step_10328 F q r (auxDef_2895 q m) G H a b aux_sym_4352 hG hH hHG hb hy h_step_35954
  set G' := mvpolyAevalDef_6 j G
  replace fd : MvpolyCoeffEvalStruct q r (auxDef_2895 q m) G' hgt N A o z s₀ n₀ M := fd
  have h_step_52989 : G'.IsHomogeneous q := (aux_lem_23338 (𝓞 F) (j : 𝓞 F) G).1 q hG
  obtain ⟨h_step_54303, u₀, w₀, h_step_46560, h_step_20222, h_step_54136⟩ :=
      aux_lem_21113 F q j G o (by omega) hG hsq fd.lead h_step_6475 fd.aux_sym_4420.2.2.2
  set J := aux_decl_797 1 q m hgt with aux_sym_5952
  have h_step_42711 : J = 10 * (2 * (auxDef_2895 q m : ℝ) + 9 * q) * hgt := by
    rw [aux_sym_5952, aux_decl_797]
    push_cast
    ring
  have hK0 : (0 : ℝ) ≤ auxDef_2895 q m := Nat.cast_nonneg _
  have h_step_29070 : 0 ≤ (auxDef_2895 q m : ℝ) * hgt := mul_nonneg hK0 aux_sym_8602.le
  have h_step_19629 : 3 * hgt ≤ q * hgt := mul_le_mul_of_nonneg_right hq' aux_sym_8602.le
  have h_step_35628 : 0 < J := by rw [h_step_42711]; positivity
  have h_step_666 : 8 * (((auxDef_2895 q m : ℝ) + q + 1) * hgt) ≤ J := by rw [h_step_42711]; linarith
  have h_step_7122 : 90 * q * hgt ≤ J := by rw [h_step_42711]; linarith
  have hJ2 : 2 * hgt ≤ J := by linarith
  set c := ((auxDef_2895 q m : ℝ) + q + 1) * (hgt + o) / J
  set τ := auxDef_5871 q r hgt o A J c
  have hwt := aux_le_lem_10602 (K := auxDef_2895 q m) (ℓ := fun x => aux_sym_2211 (z x))
      (by omega : 1 ≤ r) h_step_6475 h_step_35954
    fd.range.1 fd.range.2 h_step_35628 h_step_666 fd.point.1 fd.point.2.1 fd.unit.1 fd.unit.2 fd.all
  have h_step_1097 : τ ∘ auxDef_8719 r = auxDef_10494 q r hgt o A J (fun _ => c) :=
      aux_eq_lem_11514 q r hgt o A J c
  set γ := auxDef_13068 1 q r s l m κ (τ ∘ auxDef_8719 r)
  have hN' : N ≤ ((q : ℝ) - 2 - 1 / (n + 1)) * hgt := (not_le.1 hcon).le
  obtain ⟨aux_sym_6713, g1⟩ := aux_lem_24046 1 q n s m κ hgt o A N (fun _ => c) le_rfl hq aux_sym_8602 h_step_6475
    (by rw [Nat.cast_one, mul_one]; exact h_step_40860) fd.range.1 fd.range.2 hN'
  obtain ⟨g2, aux_sym_8244⟩ := aux_lem_8415 1 q n s m κ hgt o A (fun _ => c) le_rfl hq aux_sym_8602 h_step_6475
    (by rw [Nat.cast_one, mul_one]; exact (mul_le_mul_of_nonneg_right (by linarith) h_step_6475).trans h_step_51372)
    fd.range.1 fd.range.2 1 le_rfl le_rfl
  rw [← h_step_1097] at aux_sym_6713 g1 g2 aux_sym_8244
  have hcard : r ^ 2 + 11 ≤ k := by
    have h4 : 2 * 2 ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul aux_sym_4352 aux_sym_4352
    have e : r ^ 4 = r ^ 2 * r ^ 2 := by ring
    have : 4 * r ^ 2 ≤ r ^ 2 * r ^ 2 := Nat.mul_le_mul_right _ h4
    rw [e] at aux_sym_8921
    omega
  have hC := hB F (auxDef_13814 r) (Fin 5) 2 k J
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
        (by simp only [Fintype.card_fin]; omega) (by omega)
    (max_le hcard aux_sym_1068)
    (by linarith)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have h_step_47702 : ∀ x, aux_sym_2211 (z x) ≤ τ x * J ∧ τ x ≤ 1 / 4 := fun x => ⟨(hwt x).1, (hwt x).2.1⟩
  have h_step_26619 : ∀ i, numberFieldMvpolyCoeffDef_7 k Q J (mvpolyDef_215 r (auxDef_2895 q m) G' s₀ n₀ M i) ∧
      eval z (mvpolyDef_215 r (auxDef_2895 q m) G' s₀ n₀ M i) = 0 := fun i => by
    obtain ⟨d1, d2⟩ := aux_decl_676 F q r
        (auxDef_2895 q m) G' s₀ n₀ M o aux_sym_4352 h_step_52989 h_step_6475 fd.aux_sym_4420.2.2.2 fd.aux_sym_4420.1 fd.aux_sym_4420.2.1
      fd.aux_sym_4420.2.2.1 i
    refine ⟨⟨d1.trans aux_sym_8921, fun e => ?_⟩, fd.rel i⟩
    have := mul_le_mul_of_nonneg_left (d2 e) h_step_17208
    linarith
  have h_step_25017 : ∀ i < 2, auxDef_10827 q s l m κ i ≤ k ∧ z (auxDef_11101 r i) ≠ 0 ∧ 0 ≤ γ i ∧
      γ i + 1 / (k : ℝ) ≤ auxDef_10827 q s l m κ i * (aux_sym_4393 (z (auxDef_11101 r i)) / J) := by
    intro i hi
    interval_cases i
    · have hg : ((1 : ℕ) : ℝ) * ((auxDef_2895 q m : ℝ) * (hgt - o) + (1 - 2 / (r : ℝ)) * A - N - o) ≤
          aux_sym_4393 (z (auxDef_11101 r 0)) := by
        have h_step_9445 : (auxDef_2895 q m : ℝ) * (hgt - o) + ((1 - 2 / (r : ℝ)) * A - N - o) ≤
            aux_sym_4393 (z (.inl 7)) :=
          fd.aux_sym_5421
        show _ ≤ aux_sym_4393 (z (.inl 7))
        rw [Nat.cast_one, one_mul]
        linarith
      exact ⟨hgk 0 (by omega), fd.ne.2.2.2.2, aux_sym_6713,
        g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg h_step_35628.le)
            (Nat.cast_nonneg _))⟩
    · have hg : ((1 : ℕ) : ℝ) * (hgt - o) ≤ aux_sym_4393 (z (auxDef_11101 r 1)) := by
        rw [Nat.cast_one, one_mul]
        exact fd.point.2.2
      exact ⟨hgk 1 le_rfl, fd.ne.2.2.2.1, g2,
        aux_sym_8244.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg h_step_35628.le)
            (Nat.cast_nonneg _))⟩
  have h_step_392 : s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * h_step_54303 ≠ 0 := by
    obtain ⟨e1, e2, aux_sym_7858, aux_sym_755, -⟩ := fd.ne
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero e1 e2) aux_sym_7858) aux_sym_755)
        fd.lead) h_step_46560
  have h_step_28644 : aux_sym_4393 (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * h_step_54303) ≤ k * J := by
    have e0 := (aux_sym_8249 F (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * h_step_54303) 1).2
    have e1 := (aux_sym_8249 F (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G') h_step_54303).1
    have e2 := (aux_sym_8249 F (s₀ * n₀ * M * z (.inl 0)) (eval ![0, 1] G')).1
    have aux_sym_7858 := (aux_sym_8249 F (s₀ * n₀ * M) (z (.inl 0))).1
    have aux_sym_755 := (aux_sym_8249 F (s₀ * n₀) M).1
    have aux_sym_6595 := (aux_sym_8249 F s₀ n₀).1
    have hs0 : aux_sym_2211 s₀ ≤ o := (le_mul_of_one_le_left (aux_le_lem_8466 _) hr1).trans fd.aux_sym_4420.1
    have aux_sym_3145 : aux_sym_2211 (eval ![0, 1] G') ≤ o := by
      rw [show eval ![0, 1] G' = G'.coeff
          (Finsupp.single 1 q) from AuxNs4149.coeff_finsupp_eq_of_mvpoly_lem_34 h_step_52989]
      exact fd.aux_sym_4420.2.2.2 _
    have h_step_1721 : (90 : ℝ) * q ≤ k := by
      have : 90 * q ≤ k := by omega
      exact_mod_cast this
    have aux_sym_5010 : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by
      rw [sq]
      linarith [mul_le_mul hq' hq' (by norm_num) (by linarith)]
    have t1 : 90 * q * J ≤ k * J := mul_le_mul_of_nonneg_right h_step_1721 h_step_35628.le
    have t2 : 90 * q * (90 * q * hgt) ≤ 90 * q * J := mul_le_mul_of_nonneg_left h_step_7122 (by positivity)
    have aux_sym_9222 : 9 * hgt ≤ (q : ℝ) ^ 2 * hgt := mul_le_mul_of_nonneg_right aux_sym_5010 aux_sym_8602.le
    have aux_sym_8421 : 8 * (q : ℝ) ^ 2 * (o + 1) ≤ 8 * (q : ℝ) ^ 2 * (2 * hgt) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [fd.aux_sym_4420.2.1, fd.aux_sym_4420.2.2.1, fd.point.1]
  obtain ⟨p, hp, σ, h_step_52627, hkp, h_step_12634⟩ := hC z (mvpolyDef_215 r (auxDef_2895 q m) G' s₀ n₀ M) (auxDef_11101 r)
    (auxDef_10827 q s l m κ) τ γ _ h_step_47702 h_step_26619 h_step_25017 h_step_392 h_step_28644
  simp only [map_mul, IsUnit.mul_iff] at h_step_52627
  obtain ⟨⟨⟨⟨⟨us, un⟩, aux_sym_3999⟩, aux_sym_692⟩, h_step_20917⟩, h_step_31163⟩ := h_step_52627
  obtain ⟨θ, hθ, h_step_35406⟩ := aux_lem_31804 F p σ q G' h_step_54303 u₀ w₀ (by omega) h_step_52989 h_step_20222 h_step_20917 h_step_31163
  obtain ⟨E, hE⟩ := aux_sym_9507.aux_lem_31665 q s l m κ r k (h_step_35614 l) (by omega) aux_sym_4352 h_step_20083 le_rfl p hkp
      (σ (eval ![0, 1] G')) θ (σ s₀)
    (σ n₀) (σ M) h_step_20917 hθ us un aux_sym_3999 τ (fun x => (hwt x).2.2)
  have hρ : (fun i => MvPolynomial.map σ (mvpolyDef_215 r (auxDef_2895 q m) G' s₀ n₀ M i)) =
      mvpolyDef_215 r (auxDef_2895 q m) (auxDef_4955 (σ (eval ![0, 1] G')) θ) (σ s₀) (σ n₀) (σ M) := by
    funext i
    rw [aux_lem_20208, h_step_35406]
  rw [← hρ] at hE
  exact aux_lem_10785 p (m + 1) (fun x => σ (z x)) (.inl 0) E (Nat.succ_pos m) aux_sym_692 (h_step_12634 _ hE)

end aux_sym_5167.aux_sym_10058.AuxNs21
