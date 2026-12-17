import Proofs.MvPolynomial.MvpolySubmodulePrime11
import Proofs.MvPolynomial.MvpolyPrimeNnrealLe

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs2501

theorem aux_eq_zero_lem_2130 : aux_sym_17 0 = 0 := by simp [aux_sym_17]

theorem log_le_lem_481 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    aux_sym_17 (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have h_step_13424 : (a:ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ ((B:ℝ) + 2) * (k + 1) := by nlinarith
  have aux_sym_5417 : 0 ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_nonneg h1
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B:ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]
    nlinarith
  have h2 : aux_sym_17 (a : ℤ) ≤ Real.log (((B:ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  nlinarith

theorem aux_sym_3465 (h_step_11541 : logDef_131) {k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    (24 : ℝ) ≤ aux_sym_5464 k ∧ 2 / (aux_sym_5464 k : ℝ) ≤ aux_sym_2158 k / k ∧ aux_sym_2158 k / k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((aux_sym_9892 d n k s + 2) * (k + 1)) + 2 ≤ aux_sym_2158 k / k * aux_sym_5464 k := by
  obtain ⟨-, -, -, -, hg, -, hlast⟩ := h_step_11541 k s hk hs
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hR1 : (1:ℝ) ≤ aux_sym_5464 k := by exact_mod_cast aux_le_lem_8492 k
  have aux_sym_9068 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : aux_sym_2158 k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold aux_sym_2158; ring
  have h_step_28299 : 0 ≤ Real.log (aux_sym_5464 k : ℝ) := Real.log_nonneg hR1
  have h_step_11388 : 0 ≤ Real.log ((k:ℝ) + 1) := Real.log_nonneg (by linarith)
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have h2 : 2 ≤ (aux_sym_5464 k : ℝ) / (12 * (k:ℝ) ^ 3) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k) h_step_28299, mul_nonneg (by linarith : (0:ℝ) ≤ k) h_step_11388]
  have h_step_43846 : 24 * (k:ℝ) ^ 3 ≤ aux_sym_5464 k := by rw [le_div_iff₀ hpos] at h2; linarith
  refine ⟨by nlinarith, ?_, ?_, (hg d n hd hn).2.1⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith

theorem aux_decl_275 {t R J : ℝ} (aux_sym_5952 : 0 ≤ J) (ht : 1 / R ≤ t) : aux_sym_17 0 ≤ (t - 1 / R) * J := by
  rw [aux_eq_zero_lem_2130]; exact mul_nonneg (by linarith) aux_sym_5952

theorem aux_decl_362 {a τ t e R J : ℝ} (aux_sym_5952 : 0 ≤ J) (ha : a ≤ τ * J) (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J := by
  have h := mul_le_mul_of_nonneg_right (show τ ≤ t - 1 / R by linarith) aux_sym_5952
  linarith

theorem aux_decl_67 {a t R J : ℝ} (ht : t = 1) (aux_sym_5952 : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 aux_sym_5952
  nlinarith

theorem aux_le_lem_567 {a t R J : ℝ} (ht : t = 1) (aux_sym_5952 : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 aux_sym_5952
  nlinarith

theorem aux_decl_396 {a L t τ e R J : ℝ} (ha : a ≤ L) (hL : L + 2 ≤ e * R) (ht : τ + e ≤ t) (hτ : 0 ≤ τ)
    (he : 2 / R ≤ e) (hR : 0 < R) (h_step_31368 : R ≤ J) : a ≤ (t - 1 / R) * J := by
  have hr : 0 < 1 / R := by positivity
  have h2 : 2 * (1 / R) ≤ e := by rw [show 2 * (1 / R) = 2 / R by ring]; exact he
  have h1 : 0 ≤ e - 1 / R := by linarith
  have h3 : (e - 1 / R) * R ≤ (t - 1 / R) * J := mul_le_mul (by linarith) h_step_31368 hR.le (by linarith)
  have h4 : (e - 1 / R) * R = e * R - 1 := by rw [sub_mul, one_div, inv_mul_cancel₀ hR.ne']
  linarith

theorem aux_sym_6438 {a t L Q' R J e : ℝ} (ht : t = 1) (ha : a ≤ J / Q' + L) (hQ' : R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (h_step_31368 : R ≤ J) : a ≤ (t - 1 / R) * J := by
  subst ht
  have h_step_8789 : 0 < R := by linarith
  have h_step_35628 : 0 ≤ J := by linarith
  have h1 : J / Q' ≤ J / R := div_le_div_of_nonneg_left h_step_35628 h_step_8789 hQ'
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left h_step_35628 (by norm_num) hR
  have h3 : e * R ≤ R / 12 := by nlinarith
  have h4 : (1 - 1 / R) * J = J - J / R := by ring
  rw [h4]; linarith

theorem aux_decl_149 {Q J : ℝ} (aux_sym_5952 : 0 ≤ J) : Q * aux_sym_17 0 ≤ J := by rw [aux_eq_zero_lem_2130, mul_zero]; exact aux_sym_5952

theorem aux_decl_399 {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hR : 0 < R) (aux_sym_5952 : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hQ
  nlinarith

theorem aux_decl_131 {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L) (hQ' : (Q + 1) * R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (aux_sym_5952 : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h_step_8789 : 0 < R := by linarith
  have h_step_35628 : 0 ≤ J := by nlinarith
  have h_step_23059 : 0 < Q' := by nlinarith
  have h1 : Q / Q' ≤ 1 / R := by rw [div_le_div_iff₀ h_step_23059 h_step_8789]; nlinarith
  have h_step_48525 : Q * (J / Q') ≤ J / R := by
    have := mul_le_mul_of_nonneg_right h1 h_step_35628
    calc Q * (J / Q') = Q / Q' * J := by ring
      _ ≤ 1 / R * J := this
      _ = J / R := by ring
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left h_step_35628 (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hQ
  have h5 := mul_le_mul_of_nonneg_left ha hQ
  have aux_sym_10106 : Q * R ≤ J := by nlinarith
  nlinarith

end AuxNs2501

open AuxNs2501 in
theorem aux_lem_2891 : mvpolyCardEvalDef_2 := by
  intro h_step_48768 h_step_11541 ι κ φ _ _ _ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 Q J z ρ u g τ γ x aux_sym_5952 hH hA h_step_3314
  have hk : 1 ≤ k := by omega
  obtain ⟨h_step_7985, aux_sym_5187, h_step_9922, hL⟩ := aux_sym_3465 h_step_11541 (d := Fintype.card ι) (n := n) hk aux_sym_6327 c1 aux_sym_4544
  have h_step_8789 : (0:ℝ) < aux_sym_5464 k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (aux_sym_5464 k : ℝ) ≤ J := by exact_mod_cast aux_sym_5952
  have h_step_17208 : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have h_step_31368 : (aux_sym_5464 k : ℝ) ≤ J := by nlinarith
  have h_step_15765 : (0:ℝ) < J := by linarith
  have h_step_35628 : (0:ℝ) ≤ J := h_step_15765.le
  have he1 : 1 / (aux_sym_5464 k : ℝ) ≤ aux_sym_2158 k / k := by
    have : 1 / (aux_sym_5464 k : ℝ) ≤ 2 / (aux_sym_5464 k : ℝ) := by gcongr; norm_num
    linarith
  have h_step_40117 : (aux_sym_5464 k : ℝ) ≤ (((Q + 1) * aux_sym_5464 k : ℕ) : ℝ) := by push_cast; nlinarith
  have h_step_17596 : ((Q:ℝ) + 1) * (aux_sym_5464 k : ℝ) ≤ (((Q + 1) * aux_sym_5464 k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have h_step_18664 : 0 < (Q + 1) * aux_sym_5464 k := Nat.mul_pos (Nat.succ_pos Q) (aux_le_lem_8492 k)
  obtain ⟨hz, hρ, hu⟩ := hH
  have h_step_31128 : ∀ l, 0 ≤ τ l := fun l => by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ aux_sym_17 (z l) := Real.log_nonneg (le_max_left _ _)
    have : τ l * J < 0 := mul_neg_of_neg_of_pos h h_step_15765
    linarith [(hz l).1]
  obtain ⟨-, hA2, -⟩ := hA
  have h_step_14942 : ∀ m, 1 / (aux_sym_5464 k : ℝ) ≤ (nnrealDef_175 x m : ℝ) := fun m => by linarith [(hA2 m).1, h_step_31128 m]
  have htT : ∀ l, 1 / (aux_sym_5464 k : ℝ) ≤ (auxDef_709 (κ := κ) x l : ℝ) := by
    have h1 : 1 / (aux_sym_5464 k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one h_step_8789]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact h_step_14942 m
    · exact h1
    · exact h1
    · exact h_step_14942 m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (aux_sym_1120 ι n s k + 1)) m, ((gp m : ℕ)) ≤ aux_sym_9892 (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change aux_sym_17 (aux_sym_5721 (s := s) (k := k) n z ρ u v l) ≤ ((auxDef_709 (κ := κ) x l : ℝ) - 1 / (aux_sym_5464 k : ℝ)) * J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact aux_decl_275 h_step_35628 (htT _)
    · exact aux_decl_275 h_step_35628 (htT _)
    · exact aux_decl_275 h_step_35628 (htT _)
    · exact aux_decl_275 h_step_35628 (htT _)
    · exact aux_decl_275 h_step_35628 (htT _)
    · exact aux_decl_362 h_step_35628 (hz m).1 (hA2 m).1 he1
    · exact aux_decl_275 h_step_35628 (htT _)
    · exact aux_decl_67 NNReal.coe_one h_step_35628 ((hu j j.2).1 f).2.2.2 h_step_7985
    · by_cases hji : j ≤ i
      · have aux_sym_6589 : aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = z m :=
          if_pos hji
        rw [aux_sym_6589]; exact aux_decl_362 h_step_35628 (hz m).1 (hA2 m).1 he1
      · have aux_sym_6589 : aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        rw [aux_sym_6589]; exact aux_decl_275 h_step_35628 (htT _)
    · exact aux_decl_275 h_step_35628 (htT _)
    · exact aux_decl_396 (log_le_lem_481 k (hgp gp m)) hL (hA2 m).1 (h_step_31128 m) aux_sym_5187 h_step_8789 h_step_31368
    · exact aux_sym_6438 NNReal.coe_one (h_step_48768 ι k _ (aux_sym_9892 (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1 h_step_18664
        (hgp gp) (hρ c).1) h_step_40117 h_step_7985 hL h_step_9922 h_step_31368
    · exact aux_sym_6438 NNReal.coe_one (h_step_48768 ι k _ (aux_sym_9892 (Fintype.card ι) n k s) J (u j f) (fun m => (gp m : ℕ)) c1 h_step_18664
        (hgp gp) ((hu j j.2).1 f).1) h_step_40117 h_step_7985 hL h_step_9922 h_step_31368
    · by_cases hji : j ≤ i
      · have aux_sym_6589 : aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : ℤ) := if_pos hji
        rw [aux_sym_6589]; exact aux_decl_396 (log_le_lem_481 k (hgp gp m)) hL (hA2 m).1 (h_step_31128 m) aux_sym_5187 h_step_8789 h_step_31368
      · have aux_sym_6589 : aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        rw [aux_sym_6589]; exact aux_decl_275 h_step_35628 (htT _)
    · exact aux_decl_275 h_step_35628 (htT _)
  · intro v aux_sym_6589 l
    change (Q : ℝ) * aux_sym_17 (aux_sym_5721 (s := s) (k := k) n z ρ u v l) ≤ J
    rcases v with _ | i | ⟨i, gp⟩
    · exact aux_decl_149 h_step_35628
    · exact absurd rfl (aux_sym_6589 i)
    · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact aux_decl_399 h_step_17208 (log_le_lem_481 k (hgp gp m)) hL h_step_9922 h_step_8789 hJ'
      · exact aux_decl_131 h_step_17208 (h_step_48768 ι k _ (aux_sym_9892 (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1 h_step_18664
          (hgp gp) (hρ c).1) h_step_17596 h_step_7985 hL h_step_9922 hJ'
      · exact aux_decl_131 h_step_17208 (h_step_48768 ι k _ (aux_sym_9892 (Fintype.card ι) n k s) J (u j f) (fun m => (gp m : ℕ)) c1 h_step_18664
          (hgp gp) ((hu j j.2).1 f).1) h_step_17596 h_step_7985 hL h_step_9922 hJ'
      · by_cases hji : j ≤ i
        · have aux_sym_6589 : aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
              ((gp m : ℕ) : ℤ) := if_pos hji
          rw [aux_sym_6589]; exact aux_decl_399 h_step_17208 (log_le_lem_481 k (hgp gp m)) hL h_step_9922 h_step_8789 hJ'
        · have aux_sym_6589 : aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
            if_neg hji
          rw [aux_sym_6589]; exact aux_decl_149 h_step_35628
      · exact aux_decl_149 h_step_35628
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change nnrealDef_227 κ x i l = auxDef_709 (κ := κ) x l ∨ (nnrealDef_227 κ x i l = 0 ∧ aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inl i)) l = 0)
    unfold nnrealDef_227
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [aux_sym_6772]) hl
      · exact absurd (by simp [aux_sym_6772]) hl
      · exact absurd (by simp [aux_sym_6772]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [aux_sym_6772, h])
        exact if_neg hji
      · exact absurd (by simp [aux_sym_6772]) hl
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, ?_⟩
    · intro pf hpf
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hpf
      have hfi : x.2.2.2 i f = true := (List.mem_filter.1 hf).2
      have hf' := (hu i i.2).1 f
      have aux_sym_7472 := h_step_3314 i f hfi
      rw [le_div_iff₀ h_step_15765] at aux_sym_7472
      change 0 < eval z (u i f) ∧ J / (aux_sym_5464 k : ℝ) ≤ aux_sym_17 (eval z (u i f)) ∧
        2 * aux_sym_17 (eval z (u i f)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (aux_sym_5464 k : ℝ)) * J
      refine ⟨hf'.2.2.1, ?_, aux_le_lem_567 NNReal.coe_one h_step_35628 hf'.2.2.2 h_step_7985⟩
      have : J / (aux_sym_5464 k : ℝ) = 1 / (aux_sym_5464 k : ℝ) * J := by ring
      rw [this]; exact aux_sym_7472
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hu i i.2).2.1 hab) (List.Nodup.filter _ (Finset.nodup_toList _))

end aux_sym_5167.aux_sym_10514
