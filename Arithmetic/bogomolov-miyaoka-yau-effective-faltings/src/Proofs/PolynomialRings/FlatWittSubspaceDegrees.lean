import Proofs.WittSubspace.FlatExt

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module

namespace WittSubspaceNs890

def WittSubspaceDegreesNs4 {σ : Type} (P : MvPolynomial σ ℤ) (b : ℕ) : Prop := ∀ m, |P.coeff m| ≤ b

variable {σ τ : Type}

theorem mvpoly_poly_coeff_le_lem_134 (s : σ) : WittSubspaceDegreesNs4 (X s : MvPolynomial σ ℤ) 1 := fun m => by
  classical
  rw [coeff_X']; split_ifs <;> simp

theorem WittSubspaceDegreesNs4.mono {P : MvPolynomial σ ℤ} {b c : ℕ} (h : WittSubspaceDegreesNs4 P b) (hbc : b ≤ c) : WittSubspaceDegreesNs4 P c :=
  fun m => (h m).trans (by exact_mod_cast hbc)

theorem WittSubspaceDegreesNs4.add {P Q : MvPolynomial σ ℤ} {b c : ℕ} (hP : WittSubspaceDegreesNs4 P b) (hQ : WittSubspaceDegreesNs4 Q c) :
    WittSubspaceDegreesNs4 (P + Q) (b + c) := fun m => by
  rw [MvPolynomial.coeff_add]; push_cast; exact (abs_add_le _ _).trans (add_le_add (hP m) (hQ m))

theorem WittSubspaceDegreesNs4.core_arithmetic_prop_lem_12 {P Q : MvPolynomial σ ℤ} {b c : ℕ} (hP : WittSubspaceDegreesNs4 P b) (hQ : WittSubspaceDegreesNs4 Q c) :
    WittSubspaceDegreesNs4 (P - Q) (b + c) := fun m => by
  rw [MvPolynomial.coeff_sub]; push_cast; exact (abs_sub _ _).trans (add_le_add (hP m) (hQ m))

theorem WittSubspaceDegreesNs4.polynomial_rings_prop_of_mvpoly_poly_lem_10 {P : MvPolynomial σ ℤ} {b : ℕ} (s : σ) (hP : WittSubspaceDegreesNs4 P b) : WittSubspaceDegreesNs4 (X s * P) b := fun m => by
  classical
  rw [coeff_X_mul']; split_ifs
  · exact hP _
  · simp

theorem WittSubspaceDegreesNs4.core_arithmetic_prop_lem_8 {α : Type} (s : Finset α) (P : α → MvPolynomial σ ℤ) (b : ℕ) (h : ∀ i, WittSubspaceDegreesNs4 (P i) b) :
    WittSubspaceDegreesNs4 (∑ i ∈ s, P i) (s.card * b) := fun m => by
  rw [MvPolynomial.coeff_sum]
  calc |∑ i ∈ s, (P i).coeff m| ≤ ∑ i ∈ s, |(P i).coeff m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, (b : ℤ) := Finset.sum_le_sum fun i _ => h i m
    _ = ((s.card * b : ℕ) : ℤ) := by simp

theorem WittSubspaceDegreesNs4.rename {P : MvPolynomial σ ℤ} {b : ℕ} {f : σ → τ} (hf : Function.Injective f) (hP : WittSubspaceDegreesNs4 P b) :
    WittSubspaceDegreesNs4 (rename f P) b := fun m => by
  by_cases h : ∃ u ∈ P.support, u.mapDomain f = m
  · obtain ⟨u, -, rfl⟩ := h
    rw [coeff_rename_mapDomain f hf]
    exact hP u
  · push_neg at h
    rw [coeff_rename_eq_zero f P m fun u hu => by
      by_contra hc; exact h u (mem_support_iff.mpr hc) hu]
    simp

theorem card_prop_of_mvpoly_poly_lem_8 {ι κ Φ Ψ : Type} [Fintype Φ] (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (hρ : ∀ i, WittSubspaceDegreesNs4 (ρ i) (2 ^ k))
    (hΛ : ∀ f, WittSubspaceDegreesNs4 (Λ f) (2 ^ k)) (hμ : ∀ f, ∀ ψ ∈ use f, WittSubspaceDegreesNs4 (μ f ψ) (2 ^ k))
    (j : κ ⊕ Unit ⊕ Φ × Ψ × Bool) :
    WittSubspaceDegreesNs4 (mvpolyPolyAbsDef_66 ρ Λ μ use j) ((2 * Fintype.card Φ + 3) * 2 ^ k) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rcases j with i | u | ⟨f, ψ, b⟩
  · exact ((hρ i).rename Sum.inl_injective).mono (Nat.le_mul_of_pos_left _ (by omega))
  · simp only [mvpolyPolyAbsDef_66]
    have hs : ∀ b : Bool, WittSubspaceDegreesNs4 (∑ f, X (Sum.inr (Sum.inr (Sum.inl (f, b)))) * rename Sum.inl (Λ f) :
        MvPolynomial (Ext ι Φ Ψ) ℤ) (Finset.univ.card * 2 ^ k) := fun b =>
      WittSubspaceDegreesNs4.core_arithmetic_prop_lem_8 _ _ _ fun f => ((hΛ f).rename Sum.inl_injective).polynomial_rings_prop_of_mvpoly_poly_lem_10 _
    refine ((((hs false).polynomial_rings_prop_of_mvpoly_poly_lem_10 _).core_arithmetic_prop_lem_12 ((mvpoly_poly_coeff_le_lem_134 _).polynomial_rings_prop_of_mvpoly_poly_lem_10 _)).core_arithmetic_prop_lem_12 (hs true)).mono ?_
    rw [Finset.card_univ]; nlinarith
  · cases b
    · simp only [mvpolyPolyAbsDef_66]
      split_ifs with hψ
      · rw [add_mul, one_mul, mul_assoc]
        refine (((mvpoly_poly_coeff_le_lem_134 _).add (((mvpoly_poly_coeff_le_lem_134 _).polynomial_rings_prop_of_mvpoly_poly_lem_10 _).polynomial_rings_prop_of_mvpoly_poly_lem_10 _)).core_arithmetic_prop_lem_12
          (((hμ f ψ hψ).rename Sum.inl_injective).polynomial_rings_prop_of_mvpoly_poly_lem_10 _)).mono ?_
        nlinarith
      · exact fun m => by simp; positivity
    · simp only [mvpolyPolyAbsDef_66]
      split_ifs with hψ
      · refine ((((hμ f ψ hψ).rename Sum.inl_injective).polynomial_rings_prop_of_mvpoly_poly_lem_10 _).core_arithmetic_prop_lem_12 ((mvpoly_poly_coeff_le_lem_134 _).polynomial_rings_prop_of_mvpoly_poly_lem_10 _)).mono ?_
        nlinarith
      · exact fun m => by simp; positivity

theorem tot_deg_le_of_mvpoly_poly_lem_246 {P : MvPolynomial σ ℤ} {d : ℕ} (s : σ) (h : P.totalDegree ≤ d) :
    (X s * P).totalDegree ≤ d + 1 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)

theorem tot_deg_le_of_mvpoly_poly_lem_62 {ι κ Φ Ψ : Type} [Fintype Φ] (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (hρ : ∀ i, (ρ i).totalDegree ≤ k)
    (hΛ : ∀ f, (Λ f).totalDegree ≤ k) (hμ : ∀ f, ∀ ψ ∈ use f, (μ f ψ).totalDegree ≤ k)
    (j : κ ⊕ Unit ⊕ Φ × Ψ × Bool) : (mvpolyPolyAbsDef_66 ρ Λ μ use j).totalDegree ≤ k + 3 := by
  have h_eq_hyp_9790 : ∀ P : MvPolynomial ι ℤ, P.totalDegree ≤ k →
      (rename (Sum.inl : ι → Ext ι Φ Ψ) P).totalDegree ≤ k := fun P hP => (totalDegree_rename_le _ _).trans hP
  have h_step_hyp_30444 : ∀ s t : Ext ι Φ Ψ, (X s * X t : MvPolynomial (Ext ι Φ Ψ) ℤ).totalDegree ≤ 2 := fun s t =>
    tot_deg_le_of_mvpoly_poly_lem_246 s (by rw [totalDegree_X])
  rcases j with i | u | ⟨f, ψ, b⟩
  · exact (h_eq_hyp_9790 _ (hρ i)).trans (by omega)
  · simp only [mvpolyPolyAbsDef_66]
    have hs : ∀ b : Bool, (∑ f, X (Sum.inr (Sum.inr (Sum.inl (f, b)))) * rename Sum.inl (Λ f) :
        MvPolynomial (Ext ι Φ Ψ) ℤ).totalDegree ≤ k + 1 := fun b =>
      (totalDegree_finset_sum _ _).trans (Finset.sup_le fun f _ => tot_deg_le_of_mvpoly_poly_lem_246 _ (h_eq_hyp_9790 _ (hΛ f)))
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
    · exact (tot_deg_le_of_mvpoly_poly_lem_246 _ (hs false)).trans (by omega)
    · exact (h_step_hyp_30444 _ _).trans (by omega)
    · exact (hs true).trans (by omega)
  · cases b
    · simp only [mvpolyPolyAbsDef_66]
      split_ifs with hψ
      · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [add_mul, one_mul, mul_assoc]
          refine (totalDegree_add _ _).trans (max_le ?_ ?_)
          · rw [totalDegree_X]; omega
          · exact (tot_deg_le_of_mvpoly_poly_lem_246 _ (h_step_hyp_30444 _ _)).trans (by omega)
        · exact (tot_deg_le_of_mvpoly_poly_lem_246 _ (h_eq_hyp_9790 _ (hμ f ψ hψ))).trans (by omega)
      · simp
    · simp only [mvpolyPolyAbsDef_66]
      split_ifs with hψ
      · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · exact (tot_deg_le_of_mvpoly_poly_lem_246 _ (h_eq_hyp_9790 _ (hμ f ψ hψ))).trans (by omega)
        · exact (h_step_hyp_30444 _ _).trans (by omega)
      · simp

theorem log_le_of_abs_lem_24 {c : ℤ} {b : ℕ} (hb : 1 ≤ b) (h : |c| ≤ b) : Arithmetic2.artinGaloisDef c ≤ Real.log b := by
  unfold Arithmetic2.artinGaloisDef
  apply Real.log_le_log (by positivity)
  refine max_le (by exact_mod_cast hb) ?_
  rw [← Int.cast_abs]; exact_mod_cast h

theorem log_le_lem_448 (k : ℕ) (hk : 3 ≤ k) : Real.log (((2 * k + 3) * 2 ^ k : ℕ) : ℝ) ≤ 4 * k := by
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * k + 3 by positivity)
  have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem log_le_lem_1062 (k Q : ℕ) (θ : ℝ) (hk : 3 ≤ k) (hθ : (((100 * wittSubspaceDef_548 k * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ θ)
    (q : ℕ) (hq : 2 ≤ q) (h_le_hyp_12064 : (q : ℝ) ≤ 2 * ((wittSubspaceDef_548 k : ℝ) * θ) ^ 10) :
    Real.log q ≤ θ ∧ (Q : ℝ) * (20 * k ^ 3 * Real.log q) ≤ wittSubspaceDef_548 k * θ := by
  set K : ℝ := ((wittSubspaceDef_548 k : ℕ) : ℝ) with hK
  have hK1 : (1000 : ℝ) * (k : ℝ) ^ 4 = K := by simp [hK, wittSubspaceDef_548]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h_ideal_norm_ideal_lt_hyp_12 : (81000 : ℝ) ≤ K := by rw [← hK1]; nlinarith [pow_le_pow_left₀ (by norm_num) hk' 4]
  set s : ℝ := 100 * K * (Q + 1) with hs
  have h_step_hyp_27092 : s ^ 2 ≤ θ := by rw [hs, hK]; exact_mod_cast hθ
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hs1 : 100 * K ≤ s := by rw [hs]; nlinarith
  set r : ℝ := Real.sqrt θ with hr
  have h_ne_zero_hyp_2022 : 0 ≤ θ := le_trans (sq_nonneg _) h_step_hyp_27092
  have norm_le_lem_480 : r ^ 2 = θ := Real.sq_sqrt h_ne_zero_hyp_2022
  have hsr : s ≤ r := Real.le_sqrt_of_sq_le h_step_hyp_27092
  have hr0 : 0 < r := by linarith
  have h_le_hyp_2330 : K * θ ≤ r ^ 3 := by rw [← norm_le_lem_480]; nlinarith
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have diff_on_diff_exists_lem_8 : Real.log q ≤ 31 * r := by
    have e1 : Real.log q ≤ Real.log (2 * (K * θ) ^ 10) := Real.log_le_log polynomial_rings_eq_lem_1442 h_le_hyp_12064
    have h_lt_hyp_858 : 0 < K * θ := lt_of_lt_of_le (by positivity) (show K * θ ≥ K * s ^ 2 by
      exact mul_le_mul_of_nonneg_left h_step_hyp_27092 (by linarith)) |>.trans_le' (by positivity)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at e1
    have e2 : Real.log (K * θ) ≤ Real.log (r ^ 3) := Real.log_le_log h_lt_hyp_858 h_le_hyp_2330
    rw [Real.log_pow] at e2
    have matrix_linear_eq_lem_9940 := Real.log_le_sub_one_of_pos hr0
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
    push_cast at e1 e2
    nlinarith
  constructor
  · nlinarith
  · have complex_analytic_lt_lem_12 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have prop_fld_1940 : (20 : ℝ) * k ^ 3 * 31 ≤ 100 * K * K := by
      nlinarith
    have : (Q : ℝ) * (20 * k ^ 3 * Real.log q) ≤ Q * (20 * k ^ 3 * (31 * r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)) hQ
    have h_eq_hyp_6570 : (Q : ℝ) * (100 * K) ≤ r := by nlinarith
    have h_le_hyp_2994 : (0 : ℝ) ≤ Q * r := by positivity
    calc (Q : ℝ) * (20 * k ^ 3 * Real.log q) ≤ Q * (20 * k ^ 3 * (31 * r)) := this
      _ = (20 * k ^ 3 * 31) * (Q * r) := by ring
      _ ≤ (100 * K * K) * (Q * r) := mul_le_mul_of_nonneg_right prop_fld_1940 h_le_hyp_2994
      _ = K * r * ((Q : ℝ) * (100 * K)) := by ring
      _ ≤ K * r * r := mul_le_mul_of_nonneg_left h_eq_hyp_6570 (by positivity)
      _ = K * θ := by rw [← norm_le_lem_480]; ring

end WittSubspaceNs890
end Arithmetic2.Flat
