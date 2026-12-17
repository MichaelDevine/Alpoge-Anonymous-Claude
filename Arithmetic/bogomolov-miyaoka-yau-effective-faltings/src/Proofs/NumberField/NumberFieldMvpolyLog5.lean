import Proofs.NumberField.NumberFieldPlaceMvpolyMem5

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module

namespace AuxNs5151

def AuxNs2886 {σ : Type} (P : MvPolynomial σ ℤ) (b : ℕ) : Prop := ∀ m, |P.coeff m| ≤ b

variable {σ τ : Type}

theorem mvpoly_lem_252 (s : σ) : AuxNs2886 (X s : MvPolynomial σ ℤ) 1 := fun m => by
  classical
  rw [coeff_X']; split_ifs <;> simp

theorem AuxNs2886.mono {P : MvPolynomial σ ℤ} {b c : ℕ} (h : AuxNs2886 P b) (hbc : b ≤ c) : AuxNs2886 P c :=
  fun m => (h m).trans (by exact_mod_cast hbc)

theorem AuxNs2886.add {P Q : MvPolynomial σ ℤ} {b c : ℕ} (hP : AuxNs2886 P b) (hQ : AuxNs2886 Q c) :
    AuxNs2886 (P + Q) (b + c) := fun m => by
  rw [MvPolynomial.coeff_add]; push_cast; exact (abs_add_le _ _).trans (add_le_add (hP m) (hQ m))

theorem AuxNs2886.aux_sym_60 {P Q : MvPolynomial σ ℤ} {b c : ℕ} (hP : AuxNs2886 P b) (hQ : AuxNs2886 Q c) :
    AuxNs2886 (P - Q) (b + c) := fun m => by
  rw [MvPolynomial.coeff_sub]; push_cast; exact (abs_sub _ _).trans (add_le_add (hP m) (hQ m))

theorem AuxNs2886.aux_lem_387 {P : MvPolynomial σ ℤ} {b : ℕ} (s : σ) (hP : AuxNs2886 P b) : AuxNs2886 (X s * P) b := fun m => by
  classical
  rw [coeff_X_mul']; split_ifs
  · exact hP _
  · simp

theorem AuxNs2886.aux_sym_39 {α : Type} (s : Finset α) (P : α → MvPolynomial σ ℤ) (b : ℕ) (h : ∀ i, AuxNs2886 (P i) b) :
    AuxNs2886 (∑ i ∈ s, P i) (s.card * b) := fun m => by
  rw [MvPolynomial.coeff_sum]
  calc |∑ i ∈ s, (P i).coeff m| ≤ ∑ i ∈ s, |(P i).coeff m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, (b : ℤ) := Finset.sum_le_sum fun i _ => h i m
    _ = ((s.card * b : ℕ) : ℤ) := by simp

theorem AuxNs2886.rename {P : MvPolynomial σ ℤ} {b : ℕ} {f : σ → τ} (hf : Function.Injective f) (hP : AuxNs2886 P b) :
    AuxNs2886 (rename f P) b := fun m => by
  by_cases h : ∃ u ∈ P.support, u.mapDomain f = m
  · obtain ⟨u, -, rfl⟩ := h
    rw [coeff_rename_mapDomain f hf]
    exact hP u
  · push_neg at h
    rw [coeff_rename_eq_zero f P m fun u hu => by
      by_contra hc; exact h u (mem_support_iff.mpr hc) hu]
    simp

theorem card_of_mvpoly_finset_lem_3 {ι κ Φ Ψ : Type} [Fintype Φ] (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (hρ : ∀ i, AuxNs2886 (ρ i) (2 ^ k))
    (hΛ : ∀ f, AuxNs2886 (Λ f) (2 ^ k)) (hμ : ∀ f, ∀ ψ ∈ use f, AuxNs2886 (μ f ψ) (2 ^ k))
    (j : κ ⊕ Unit ⊕ Φ × Ψ × Bool) :
    AuxNs2886 (mvpolyFinsetSumDef_13 ρ Λ μ use j) ((2 * Fintype.card Φ + 3) * 2 ^ k) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rcases j with i | u | ⟨f, ψ, b⟩
  · exact ((hρ i).rename Sum.inl_injective).mono (Nat.le_mul_of_pos_left _ (by omega))
  · simp only [mvpolyFinsetSumDef_13]
    have hs : ∀ b : Bool, AuxNs2886 (∑ f, X (Sum.inr (Sum.inr (Sum.inl (f, b)))) * rename Sum.inl (Λ f) :
        MvPolynomial (Ext ι Φ Ψ) ℤ) (Finset.univ.card * 2 ^ k) := fun b =>
      AuxNs2886.aux_sym_39 _ _ _ fun f => ((hΛ f).rename Sum.inl_injective).aux_lem_387 _
    refine ((((hs false).aux_lem_387 _).aux_sym_60 ((mvpoly_lem_252 _).aux_lem_387 _)).aux_sym_60 (hs true)).mono ?_
    rw [Finset.card_univ]; nlinarith
  · cases b
    · simp only [mvpolyFinsetSumDef_13]
      split_ifs with hψ
      · rw [add_mul, one_mul, mul_assoc]
        refine (((mvpoly_lem_252 _).add (((mvpoly_lem_252 _).aux_lem_387 _).aux_lem_387 _)).aux_sym_60
          (((hμ f ψ hψ).rename Sum.inl_injective).aux_lem_387 _)).mono ?_
        nlinarith
      · exact fun m => by simp; positivity
    · simp only [mvpolyFinsetSumDef_13]
      split_ifs with hψ
      · refine ((((hμ f ψ hψ).rename Sum.inl_injective).aux_lem_387 _).aux_sym_60 ((mvpoly_lem_252 _).aux_lem_387 _)).mono ?_
        nlinarith
      · exact fun m => by simp; positivity

theorem mvpoly_le_lem_225 {P : MvPolynomial σ ℤ} {d : ℕ} (s : σ) (h : P.totalDegree ≤ d) :
    (X s * P).totalDegree ≤ d + 1 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)

theorem mvpoly_le_of_finset_lem {ι κ Φ Ψ : Type} [Fintype Φ] (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (hρ : ∀ i, (ρ i).totalDegree ≤ k)
    (hΛ : ∀ f, (Λ f).totalDegree ≤ k) (hμ : ∀ f, ∀ ψ ∈ use f, (μ f ψ).totalDegree ≤ k)
    (j : κ ⊕ Unit ⊕ Φ × Ψ × Bool) : (mvpolyFinsetSumDef_13 ρ Λ μ use j).totalDegree ≤ k + 3 := by
  have h_step_55918 : ∀ P : MvPolynomial ι ℤ, P.totalDegree ≤ k →
      (rename (Sum.inl : ι → Ext ι Φ Ψ) P).totalDegree ≤ k := fun P hP => (totalDegree_rename_le _ _).trans hP
  have h_step_26865 : ∀ s t : Ext ι Φ Ψ, (X s * X t : MvPolynomial (Ext ι Φ Ψ) ℤ).totalDegree ≤ 2 := fun s t =>
    mvpoly_le_lem_225 s (by rw [totalDegree_X])
  rcases j with i | u | ⟨f, ψ, b⟩
  · exact (h_step_55918 _ (hρ i)).trans (by omega)
  · simp only [mvpolyFinsetSumDef_13]
    have hs : ∀ b : Bool, (∑ f, X (Sum.inr (Sum.inr (Sum.inl (f, b)))) * rename Sum.inl (Λ f) :
        MvPolynomial (Ext ι Φ Ψ) ℤ).totalDegree ≤ k + 1 := fun b =>
      (totalDegree_finset_sum _ _).trans (Finset.sup_le fun f _ => mvpoly_le_lem_225 _ (h_step_55918 _ (hΛ f)))
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
    · exact (mvpoly_le_lem_225 _ (hs false)).trans (by omega)
    · exact (h_step_26865 _ _).trans (by omega)
    · exact (hs true).trans (by omega)
  · cases b
    · simp only [mvpolyFinsetSumDef_13]
      split_ifs with hψ
      · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [add_mul, one_mul, mul_assoc]
          refine (totalDegree_add _ _).trans (max_le ?_ ?_)
          · rw [totalDegree_X]; omega
          · exact (mvpoly_le_lem_225 _ (h_step_26865 _ _)).trans (by omega)
        · exact (mvpoly_le_lem_225 _ (h_step_55918 _ (hμ f ψ hψ))).trans (by omega)
      · simp
    · simp only [mvpolyFinsetSumDef_13]
      split_ifs with hψ
      · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · exact (mvpoly_le_lem_225 _ (h_step_55918 _ (hμ f ψ hψ))).trans (by omega)
        · exact (h_step_26865 _ _).trans (by omega)
      · simp

theorem log_le_lem_758 {c : ℤ} {b : ℕ} (hb : 1 ≤ b) (h : |c| ≤ b) : aux_sym_5167.aux_sym_17 c ≤ Real.log b := by
  unfold aux_sym_5167.aux_sym_17
  apply Real.log_le_log (by positivity)
  refine max_le (by exact_mod_cast hb) ?_
  rw [← Int.cast_abs]; exact_mod_cast h

theorem log_le_lem_220 (k : ℕ) (hk : 3 ≤ k) : Real.log (((2 * k + 3) * 2 ^ k : ℕ) : ℝ) ≤ 4 * k := by
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * k + 3 by positivity)
  have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem log_le_lem_570 (k Q : ℕ) (θ : ℝ) (hk : 3 ≤ k) (hθ : (((100 * aux_sym_5667 k * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ θ)
    (q : ℕ) (hq : 2 ≤ q) (h_step_43330 : (q : ℝ) ≤ 2 * ((aux_sym_5667 k : ℝ) * θ) ^ 10) :
    Real.log q ≤ θ ∧ (Q : ℝ) * (20 * k ^ 3 * Real.log q) ≤ aux_sym_5667 k * θ := by
  set K : ℝ := ((aux_sym_5667 k : ℕ) : ℝ) with hK
  have hK1 : (1000 : ℝ) * (k : ℝ) ^ 4 = K := by simp [hK, aux_sym_5667]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_30515 : (81000 : ℝ) ≤ K := by rw [← hK1]; nlinarith [pow_le_pow_left₀ (by norm_num) hk' 4]
  set s : ℝ := 100 * K * (Q + 1) with hs
  have h_step_23956 : s ^ 2 ≤ θ := by rw [hs, hK]; exact_mod_cast hθ
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hs1 : 100 * K ≤ s := by rw [hs]; nlinarith
  set r : ℝ := Real.sqrt θ with hr
  have h_step_54337 : 0 ≤ θ := le_trans (sq_nonneg _) h_step_23956
  have aux_sym_4352 : r ^ 2 = θ := Real.sq_sqrt h_step_54337
  have hsr : s ≤ r := Real.le_sqrt_of_sq_le h_step_23956
  have hr0 : 0 < r := by linarith
  have h_step_8588 : K * θ ≤ r ^ 3 := by rw [← aux_sym_4352]; nlinarith
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have aux_sym_5417 : Real.log q ≤ 31 * r := by
    have e1 : Real.log q ≤ Real.log (2 * (K * θ) ^ 10) := Real.log_le_log aux_sym_2439 h_step_43330
    have h_step_21439 : 0 < K * θ := lt_of_lt_of_le (by positivity) (show K * θ ≥ K * s ^ 2 by
      exact mul_le_mul_of_nonneg_left h_step_23956 (by linarith)) |>.trans_le' (by positivity)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at e1
    have e2 : Real.log (K * θ) ≤ Real.log (r ^ 3) := Real.log_le_log h_step_21439 h_step_8588
    rw [Real.log_pow] at e2
    have aux_sym_7858 := Real.log_le_sub_one_of_pos hr0
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
    push_cast at e1 e2
    nlinarith
  constructor
  · nlinarith
  · have aux_sym_4030 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have aux_sym_9068 : (20 : ℝ) * k ^ 3 * 31 ≤ 100 * K * K := by
      nlinarith
    have : (Q : ℝ) * (20 * k ^ 3 * Real.log q) ≤ Q * (20 * k ^ 3 * (31 * r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity)) hQ
    have h_step_37700 : (Q : ℝ) * (100 * K) ≤ r := by nlinarith
    have h_step_11051 : (0 : ℝ) ≤ Q * r := by positivity
    calc (Q : ℝ) * (20 * k ^ 3 * Real.log q) ≤ Q * (20 * k ^ 3 * (31 * r)) := this
      _ = (20 * k ^ 3 * 31) * (Q * r) := by ring
      _ ≤ (100 * K * K) * (Q * r) := mul_le_mul_of_nonneg_right aux_sym_9068 h_step_11051
      _ = K * r * ((Q : ℝ) * (100 * K)) := by ring
      _ ≤ K * r * r := mul_le_mul_of_nonneg_left h_step_37700 (by positivity)
      _ = K * θ := by rw [← aux_sym_4352]; ring

end AuxNs5151
end aux_sym_5167.Flat
