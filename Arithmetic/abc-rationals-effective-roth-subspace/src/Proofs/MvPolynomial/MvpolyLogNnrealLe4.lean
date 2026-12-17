import Proofs.MvPolynomial.MvpolyLogNnrealLe5
import Proofs.General.LogLe36

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs6241
open aux_sym_5167 aux_sym_5167.aux_sym_10514
open aux_sym_4249 MvPolynomial

variable [AuxNs32]

private theorem aux_le_lem_4148 {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (aux_sym_5952 : 0 ≤ J)
    (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

theorem aux_lem_6242 : mvpolyLogCardDef_3 := by
  intro h_step_48768 ι κ φ _ _ _ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 h_step_48459 Q J pl w g τ γ M q y e ρ x aux_sym_5952 hτ hw
      h_step_44009 h_step_25185 hρ
      h_step_16510 hA
  have hk : 1 ≤ k := by omega
  obtain ⟨h_step_7985, aux_sym_5187, h_step_9922, hL⟩ := log_card_le_lem_70 h_step_48459 hk
  have h_step_8789 : (0:ℝ) < AuxNs32.sz k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (AuxNs32.sz k : ℝ) ≤ J := by exact_mod_cast aux_sym_5952
  have h_step_17208 : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have h_step_31368 : (AuxNs32.sz k : ℝ) ≤ J := by nlinarith
  have h_step_15765 : (0:ℝ) < J := by linarith
  have h_step_35628 : (0:ℝ) ≤ J := h_step_15765.le
  have he1 : 1 / (AuxNs32.sz k : ℝ) ≤ aux_sym_319.auxDef_13324 k / k := by
    have : 1 / (AuxNs32.sz k : ℝ) ≤ 2 / (AuxNs32.sz k : ℝ) := by gcongr; norm_num
    linarith
  have h_step_17596 : ((Q:ℝ) + 1) * (AuxNs32.sz k : ℝ) ≤ (((Q + 1) * AuxNs32.sz k : ℕ) : ℝ) :=
      by push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * AuxNs32.sz k : ℕ) : ℝ) := by nlinarith
  have h_step_18664 : 0 < (Q + 1) * AuxNs32.sz k := Nat.mul_pos (Nat.succ_pos Q)
      (by have := AuxNs32.aux_sym_7269 k; omega)
  have h_step_31128 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have h_step_14942 : ∀ m, 1 / (AuxNs32.sz k : ℝ) ≤ (nnrealDef_118 x m : ℝ) := fun m =>
      by linarith [(hA2 m).1, h_step_31128 m]
  have htT : ∀ l, 1 / (AuxNs32.sz k : ℝ) ≤ (aux_sym_7156 (κ := κ) x l : ℝ) := by
    have h1 : 1 / (AuxNs32.sz k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one h_step_8789]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact h_step_14942 m
    · exact h1
    · exact h1
    · exact h_step_14942 m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (aux_sym_319.auxDef_4559 ι n s k + 1)) m, ((gp m : ℕ)) ≤
      aux_sym_319.aux_sym_9927 (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  have aux_sym_2965 : ∀ l, (Q:ℝ) * (aux_sym_17 (y l) - e l * Real.log q) ≤ J := fun l =>
    aux_le_lem_4148 h_step_17208 hQQ' h_step_35628 (h_step_25185 l).2
  have h_step_18726 : ∀ l : aux_sym_319.AuxNs6835 ι κ φ s, ((0:ℕ):ℝ) * Real.log q ≤
      ((aux_sym_7156 (κ := κ) x l : ℝ) - 1 /
      (AuxNs32.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) h_step_35628
  have hs0 : ∀ a : ℤ, (Q:ℝ) * aux_sym_17 a ≤ J → (Q:ℝ) * (aux_sym_17 a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h =>
      by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have aux_sym_7039 : ∀ (j : Fin s) (f : φ), (e (pl j f) : ℝ) * Real.log q ≤ J / 4 := fun j f => by
    have h1 := (h_step_25185 (pl j f)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j f)).2 h_step_35628
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((AuxNs6789.auxDef_7049 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) :
        ℝ) * Real.log q ≤
        ((aux_sym_7156 (κ := κ) x l : ℝ) - 1 / (AuxNs32.sz k : ℝ)) * J ∧
      (Q : ℝ) * (aux_sym_17 (AuxNs6789.mvpolyDef_30 (s := s) (k := k) n y w ρ pl v l) -
        ((AuxNs6789.auxDef_7049 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) :
            ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨h_step_18726 _, hs0 _ (aux_sym_319.aux_le_lem_10561 h_step_35628)⟩
    · exact ⟨h_step_18726 _, hs0 _ (aux_sym_319.aux_le_lem_10561 h_step_35628)⟩
    · exact ⟨h_step_18726 _, hs0 _ (aux_sym_319.aux_le_lem_10561 h_step_35628)⟩
    · exact ⟨h_step_18726 _, hs0 _ (aux_sym_319.aux_le_lem_10561 h_step_35628)⟩
    · exact ⟨h_step_18726 _, hs0 _ (aux_sym_319.aux_le_lem_10561 h_step_35628)⟩
    · exact ⟨aux_sym_319.aux_le_lem_8901 h_step_35628 (h_step_25185 m).1 (hA2 m).1 he1, aux_sym_2965 m⟩
    · exact ⟨h_step_18726 _, hs0 _ (aux_sym_319.aux_le_lem_10561 h_step_35628)⟩
    · refine ⟨aux_sym_319.aux_le_lem_478 NNReal.coe_one h_step_35628 (aux_sym_7039 j f) h_step_7985, ?_⟩
      have h := aux_sym_2965 (pl j f)
      rw [h_step_16510 j j.2 f] at h
      exact h
    · by_cases hji : j ≤ i
      · have aux_sym_6589 : AuxNs6789.mvpolyDef_30 (s := s) (k := k) n y w ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j,
          m))))) = y m :=
          if_pos hji
        have aux_sym_398 : AuxNs6789.auxDef_7049 (κ := κ) (s := s) (k := k) n e pl
            (.inr (.inl i)) (.inr (.inr (.inr (.inl
            (j, m))))) =
            e m := if_pos hji
        rw [aux_sym_6589, aux_sym_398]; exact ⟨aux_sym_319.aux_le_lem_8901 h_step_35628 (h_step_25185 m).1 (hA2 m).1 he1, aux_sym_2965 m⟩
      · have aux_sym_6589 : AuxNs6789.mvpolyDef_30 (s := s) (k := k) n y w ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j,
          m))))) = 0 :=
          if_neg hji
        have aux_sym_398 : AuxNs6789.auxDef_7049 (κ := κ) (s := s) (k := k) n e pl
            (.inr (.inl i)) (.inr (.inr (.inr (.inl
            (j, m))))) =
            0 := if_neg hji
        rw [aux_sym_6589, aux_sym_398]; exact ⟨h_step_18726 _, hs0 _ (aux_sym_319.aux_le_lem_10561 h_step_35628)⟩
    · exact ⟨h_step_18726 _, hs0 _ (aux_sym_319.aux_le_lem_10561 h_step_35628)⟩
    · exact ⟨h_step_18726 _, hs0 _ (aux_sym_319.aux_le_lem_9757 h_step_17208
          (aux_sym_319.log_le_lem_678 k (hgp gp m)) hL h_step_9922 h_step_8789 hJ')⟩
    · exact ⟨h_step_18726 _, hs0 _ (aux_sym_319.aux_le_lem_1169 h_step_17208
          (h_step_48768 ι k _ (aux_sym_319.aux_sym_9927 (Fintype.card ι) n k s) J (ρ c)
          (fun m =>
        (gp m : ℕ)) c1
        h_step_18664 (hgp gp) (hρ c)) h_step_17596 h_step_7985 hL h_step_9922 hJ')⟩
    · have aux_sym_6589 : AuxNs6789.mvpolyDef_30 (s := s) (k := k) n y w ρ pl
          (.inr (.inr (i, gp))) (.inr (.inr (.inl (j, f)))) =
          ((gp (pl j f) : ℕ) : ℤ) := by
        show eval (fun m => ((gp m : ℕ) : ℤ)) (X (pl j f) : MvPolynomial ι ℤ) = _
        rw [MvPolynomial.eval_X]
      rw [aux_sym_6589]
      exact ⟨h_step_18726 _, hs0 _ (aux_sym_319.aux_le_lem_9757 h_step_17208
          (aux_sym_319.log_le_lem_678 k (hgp gp _)) hL h_step_9922 h_step_8789 hJ')⟩
    · by_cases hji : j ≤ i
      · have aux_sym_6589 : AuxNs6789.mvpolyDef_30 (s := s) (k := k) n y w ρ pl
            (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl
          (j, m))))) =
            ((gp m : ℕ) : ℤ) := if_pos hji
        rw [aux_sym_6589]; exact ⟨h_step_18726 _, hs0 _ (aux_sym_319.aux_le_lem_9757 h_step_17208
            (aux_sym_319.log_le_lem_678 k (hgp gp m)) hL h_step_9922 h_step_8789 hJ')⟩
      · have aux_sym_6589 : AuxNs6789.mvpolyDef_30 (s := s) (k := k) n y w ρ pl
            (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl
          (j, m))))) =
            0 := if_neg hji
        rw [aux_sym_6589]; exact ⟨h_step_18726 _, hs0 _ (aux_sym_319.aux_le_lem_10561 h_step_35628)⟩
    · exact ⟨h_step_18726 _, hs0 _ (aux_sym_319.aux_le_lem_10561 h_step_35628)⟩
  · intro v aux_sym_6589
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (aux_sym_6589 i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change nnrealDef_105 κ x i l = aux_sym_7156 (κ := κ) x l ∨
      (nnrealDef_105 κ x i l = 0 ∧ AuxNs6789.mvpolyDef_30 (s := s) (k := k) n y w ρ pl
          (.inr (.inl i)) l = 0)
    unfold nnrealDef_105
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [aux_sym_319.aux_sym_7844]) hl
      · exact absurd (by simp [aux_sym_319.aux_sym_7844]) hl
      · exact absurd (by simp [aux_sym_319.aux_sym_7844]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [aux_sym_319.aux_sym_7844, h])
        exact if_neg hji
      · exact absurd (by simp [aux_sym_319.aux_sym_7844]) hl
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, ?_⟩
    · intro pf hpf
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hpf
      obtain ⟨-, hw0, h_step_43837, h_step_54908⟩ := (hw i i.2).1 f
      change 0 < w i f ∧ ¬ (q : ℤ) ∣ w i f ∧ 2 * aux_sym_17 (w i f) ≤ (((1 : ℝ≥0) : ℝ) - 1 /
          (AuxNs32.sz k : ℝ)) * J
      exact ⟨hw0, fun hq => h_step_44009 (hq.trans h_step_43837),
          aux_sym_319.aux_le_lem_3144 NNReal.coe_one h_step_35628 h_step_54908 h_step_7985⟩
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hw i i.2).2 hab) (List.Nodup.filter _
          (Finset.nodup_toList _))

end aux_sym_4781.AuxNs6241
