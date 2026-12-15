module
public import Proofs.WittSubspace.WittSubspaceNs376CoreArithmeticEq

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

namespace WittSubspaceNs376
variable {α β σ φ ι : Type} {κ : ℕ}

theorem log_le_lem_1324 (x : ℤ) : 0 ≤ artinGaloisDef x := Real.log_nonneg (le_max_left _ _)

theorem log_abs_le_lem_66 (x y : ℤ) : artinGaloisDef (x * y) ≤ artinGaloisDef x + artinGaloisDef y := by
  unfold artinGaloisDef
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

def WittSubspaceDegreesNs4 (B : ℝ) (F : MvPolynomial ι ℤ) : Prop := ∀ a, |((F.coeff a : ℤ) : ℝ)| ≤ B

namespace WittSubspaceDegreesNs4
variable {B B' : ℝ} {F G : MvPolynomial ι ℤ}

theorem mono (h : WittSubspaceDegreesNs4 B F) (hB : B ≤ B') : WittSubspaceDegreesNs4 B' F := fun a => (h a).trans hB

theorem add (h : WittSubspaceDegreesNs4 B F) (h' : WittSubspaceDegreesNs4 B' G) : WittSubspaceDegreesNs4 (B + B') (F + G) := fun a => by
  have : (F + G).coeff a = F.coeff a + G.coeff a := by simp
  rw [this, Int.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (h a) (h' a))

theorem core_arithmetic_prop_lem_12 (h : WittSubspaceDegreesNs4 B F) (h' : WittSubspaceDegreesNs4 B' G) : WittSubspaceDegreesNs4 (B + B') (F - G) := fun a => by
  rw [coeff_sub, Int.cast_sub]
  exact (abs_sub _ _).trans (add_le_add (h a) (h' a))

theorem coeff_lt_lem_52 (b : ι →₀ ℕ) : WittSubspaceDegreesNs4 1 (monomial b (1 : ℤ)) := fun a => by
  classical
  rw [coeff_monomial]
  split_ifs <;> simp

theorem inj_coeff_eq_lem (h : WittSubspaceDegreesNs4 B F) (l : ι) : WittSubspaceDegreesNs4 B (F * X l) := fun a => by
  classical
  rw [coeff_mul_X']
  split_ifs
  · exact h _
  · simpa using (abs_nonneg _).trans (h 0)

theorem rename {ι' : Type} {f : ι → ι'} (hf : Function.Injective f) (h : WittSubspaceDegreesNs4 B F) : WittSubspaceDegreesNs4 B (rename f F) := fun a => by
  by_cases h0 : (MvPolynomial.rename f F).coeff a = 0
  · simpa [h0] using (abs_nonneg _).trans (h 0)
  · obtain ⟨b, rfl, -⟩ := coeff_rename_ne_zero f F a h0
    rw [coeff_rename_mapDomain f hf]
    exact h b

theorem exp_coeff_le_lem {k Q : ℕ} {J : ℝ} (h : ArtinGaloisNs60 k (2 * Q + 1) J F) : WittSubspaceDegreesNs4 (Real.exp (J / (2 * Q + 1))) F := fun a => by
  have h₁ : artinGaloisDef (F.coeff a) ≤ J / (2 * Q + 1) := by
    rw [le_div_iff₀' (by positivity)]
    exact_mod_cast h.2 a
  exact (le_max_right 1 _).trans ((Real.log_le_iff_le_exp (by positivity)).1 h₁)

theorem witt_subspace_prop_of_exp_tot_deg_lem {k Q : ℕ} {J : ℝ} (matrix_eq_zero_lem_168 : 4 * Q ≤ J) (hd : F.totalDegree ≤ k) (h : WittSubspaceDegreesNs4 (3 * Real.exp (J / (2 * Q + 1))) F) :
    ArtinGaloisNs60 k Q J F := by
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hx : 0 ≤ J / (2 * Q + 1) := div_nonneg (by linarith) (by positivity)
  refine ⟨hd, fun a => ?_⟩
  have h₁ : artinGaloisDef (F.coeff a) ≤ 2 + J / (2 * Q + 1) := by
    refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by linarith)) ((h a).trans ?_))
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_pos _).le
  have h₂ : (2 * Q + 1) * (J / (2 * Q + 1)) = J := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h₁ hQ]

end WittSubspaceDegreesNs4

theorem mvpoly_poly_inj_le_lem_6 : Function.Injective (core_arithmetic_eq_lem_15082 (α := α) β σ κ) := fun _ _ h => Sum.inl_injective (Sum.inl_injective h)

theorem witt_subspace_prop_of_mvpoly_poly_lem_14 {den : MvPolynomial α ℤ} {num : β → MvPolynomial α ℤ} (e : σ → α) {k E polynomial_rings_eq_lem_5520 Q : ℕ} {J : ℝ} (matrix_eq_zero_lem_168 : 4 * Q ≤ J)
    (hden : ArtinGaloisNs60 k (2 * Q + 1) J den) (hnum : ∀ l, ArtinGaloisNs60 k (2 * Q + 1) J (num l)) (det_ne_zero_fld : k + E + κ + 2 ≤ polynomial_rings_eq_lem_5520) (i : PolynomialRingsNs756 β σ κ) :
    ArtinGaloisNs60 polynomial_rings_eq_lem_5520 Q J (mvpoly_poly_exists_lem_6 κ den num e E i) := by
  have one : 1 ≤ Real.exp (J / (2 * Q + 1)) :=
    Real.one_le_exp (div_nonneg (le_trans (by positivity) matrix_eq_zero_lem_168) (by positivity))
  have mvpoly_poly_coeff_le_lem_128 : ∀ l : WittSubspaceNs764 α β σ κ, WittSubspaceDegreesNs4 1 (X l) := fun l => WittSubspaceDegreesNs4.coeff_lt_lem_52 _
  have dX : ∀ l : WittSubspaceNs764 α β σ κ, (X l : MvPolynomial _ ℤ).totalDegree ≤ 1 := fun l => (totalDegree_X l).le
  have cont_deriv_norm_eq_lem_4 := (WittSubspaceDegreesNs4.exp_coeff_le_lem hden).rename (mvpoly_poly_inj_le_lem_6 (β := β) (σ := σ) (κ := κ))
  have core_arithmetic_lt_lem_528 := (totalDegree_rename_le (core_arithmetic_eq_lem_15082 β σ κ) den).trans hden.1
  rcases i with w | j | ⟨b, i⟩
  · refine WittSubspaceDegreesNs4.witt_subspace_prop_of_exp_tot_deg_lem matrix_eq_zero_lem_168 ((totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_))
      (((cont_deriv_norm_eq_lem_4.inj_coeff_eq_lem _).core_arithmetic_prop_lem_12 ((WittSubspaceDegreesNs4.exp_coeff_le_lem (hnum w)).rename mvpoly_poly_inj_le_lem_6)).mono (by linarith))
    · exact (Nat.add_le_add core_arithmetic_lt_lem_528 (dX _)).trans (by omega)
    · exact ((totalDegree_rename_le _ _).trans (hnum w).1).trans (by omega)
  · rw [mvpoly_poly_exists_lem_6]
    split_ifs
    · exact WittSubspaceDegreesNs4.witt_subspace_prop_of_exp_tot_deg_lem matrix_eq_zero_lem_168 ((totalDegree_sub _ _).trans (max_le ((dX _).trans (by omega)) (core_arithmetic_lt_lem_528.trans (by omega))))
        (((mvpoly_poly_coeff_le_lem_128 _).core_arithmetic_prop_lem_12 cont_deriv_norm_eq_lem_4).mono (by linarith))
    · refine WittSubspaceDegreesNs4.witt_subspace_prop_of_exp_tot_deg_lem matrix_eq_zero_lem_168 ((totalDegree_sub _ _).trans (max_le ((dX _).trans (by omega))
        ((totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ?_))))) ?_
      · exact (Nat.add_le_add (dX _) (totalDegree_X_pow _ _).le).trans (by omega)
      · rw [mul_comm (X _), X_pow_eq_monomial]
        exact ((mvpoly_poly_coeff_le_lem_128 _).core_arithmetic_prop_lem_12 ((WittSubspaceDegreesNs4.coeff_lt_lem_52 0).add ((WittSubspaceDegreesNs4.coeff_lt_lem_52 _).inj_coeff_eq_lem _))).mono (by linarith)
  · refine WittSubspaceDegreesNs4.witt_subspace_prop_of_exp_tot_deg_lem matrix_eq_zero_lem_168 ((totalDegree_sub _ _).trans (max_le ((dX _).trans (by omega))
      ((totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_))))) ?_
    · have : i.1.sum (fun _ => id) = κ := i.2
      exact (Nat.add_le_add (dX _) ((totalDegree_rename_le _ _).trans (totalDegree_monomial_le _ _))).trans (by omega)
    · exact (Nat.add_le_add (dX _) (dX _)).trans (by omega)
    · rw [mvpoly_poly_exists_lem_6, mul_comm (X (coeff_abs_eq_zero_lem b)), rename_monomial]
      exact ((mvpoly_poly_coeff_le_lem_128 _).core_arithmetic_prop_lem_12 (((WittSubspaceDegreesNs4.coeff_lt_lem_52 _).inj_coeff_eq_lem _).add ((mvpoly_poly_coeff_le_lem_128 _).inj_coeff_eq_lem _))).mono (by linarith)

def val_prod_le_lem (z : α ⊕ β → ℤ) (c : Fin 3 → ℤ) (t : DegStruct σ κ → ℤ) (w y : DegStruct σ κ → DegStruct σ κ → ℤ) : WittSubspaceNs764 α β σ κ → ℤ :=
  Sum.elim z (Sum.elim c (Sum.elim t (Sum.elim (Function.uncurry w) (Function.uncurry y))))

def convex_measure_le_of_zmod_lem (τ : α ⊕ β → ℝ) (c c' : ℝ) : WittSubspaceNs764 α β σ κ → ℝ :=
  Sum.elim τ (Sum.elim (fun _ => c) (Sum.elim (fun _ => c) (Sum.elim (fun _ => c) fun _ => c')))

theorem witt_subspace_le_lem_130 {k κ E k' m C a polynomial_rings_eq_lem_5520 : ℕ} (hk : 0 < k) (h : wittSubspaceDef_90 k κ E k' m C a ≤ polynomial_rings_eq_lem_5520) :
    k * k' + κ * k + E * (k ^ 2 + 2) + 4 ≤ polynomial_rings_eq_lem_5520 ∧ k + (k ^ 2 + 2) + C * (k * k' + κ * k + E * (k ^ 2 + 2) + 4) ≤ polynomial_rings_eq_lem_5520 ∧
      4 * m ≤ polynomial_rings_eq_lem_5520 ∧ 2 * (k' + k * E + κ + 1) + 2 ≤ polynomial_rings_eq_lem_5520 ∧ a ≤ polynomial_rings_eq_lem_5520 ∧ k + E + κ + 2 ≤ polynomial_rings_eq_lem_5520 := by
  rw [wittSubspaceDef_90] at h
  obtain ⟨S, hS⟩ : ∃ S, S = k * k' + κ * k + E * (k ^ 2 + 2) + 4 := ⟨_, rfl⟩
  have e : k * k' + κ * k + E * (k ^ 2 + 2) + k + 4 = S + k := by omega
  have hE : k * E ≤ E * (k ^ 2 + 2) := by nlinarith [Nat.mul_le_mul_left E (by nlinarith : k ≤ k ^ 2 + 2)]
  have h4 : 4 ≤ S := by omega
  have h1 : C * S + (k ^ 2 + 2 * k + 1) * (S + k) ≤ (C + 1) * (k + 1) ^ 2 * (S + k) := by
    nlinarith [Nat.zero_le (C * k), Nat.zero_le (C * (k ^ 2 + 2 * k) * (S + k))]
  have h2 : 2 * S + k ^ 2 + 2 * k + 2 ≤ (k ^ 2 + 2 * k + 1) * (S + k) := by
    nlinarith [Nat.mul_le_mul_right S hk, Nat.mul_le_mul_left (k ^ 2) h4, Nat.zero_le (k ^ 2 * k), Nat.mul_le_mul_left k hk]
  rw [e] at h
  rw [← hS]
  omega

theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_64 {den : MvPolynomial α ℤ} {num : β → MvPolynomial α ℤ} {e : σ → α} {E : ℕ} {z : α ⊕ β → ℤ} {a : ℤ}
    {t : DegStruct σ κ → ℤ} {w y : DegStruct σ κ → DegStruct σ κ → ℤ}
    (hrel : ∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l))
    (hy : ∀ b i, y b i = t b * eval (fun s => z (.inl (e s))) (monomial i.1 1) + (1 + a * eval (z ∘ .inl) den ^ E) * w b i)
    (i : PolynomialRingsNs756 β σ κ) :
    eval (val_prod_le_lem z ![eval (z ∘ .inl) den, a, 1 + a * eval (z ∘ .inl) den ^ E] t w y) (mvpoly_poly_exists_lem_6 κ den num e E i) = 0 := by
  rcases i with l | j | ⟨b, i⟩
  · simp only [mvpoly_poly_exists_lem_6, map_sub, map_mul, eval_X, eval_rename]
    exact sub_eq_zero.2 (hrel l)
  · rw [mvpoly_poly_exists_lem_6]
    split_ifs
    · simp only [map_sub, eval_X, eval_rename]
      exact sub_self _
    · simp only [map_sub, map_add, map_mul, map_pow, map_one, eval_X]
      exact sub_self _
  · simp only [mvpoly_poly_exists_lem_6, map_sub, map_add, map_mul, eval_X, eval_rename]
    exact sub_eq_zero.2 (hy b i)

theorem witt_subspace_le_lem_1210 {z : α ⊕ β → ℤ} {c : Fin 3 → ℤ} {t : DegStruct σ κ → ℤ} {w y : DegStruct σ κ → DegStruct σ κ → ℤ} {τ : α ⊕ β → ℝ}
    {x x' J : ℝ} (hz : ∀ l, artinGaloisDef (z l) ≤ τ l * J ∧ τ l ≤ x) (hc : ∀ j, artinGaloisDef (c j) ≤ x * J) (ht : ∀ b, artinGaloisDef (t b) ≤ x * J)
    (hw : ∀ b i, artinGaloisDef (w b i) ≤ x * J) (hy : ∀ b i, artinGaloisDef (y b i) ≤ x' * J) (hx : x' ≤ x) (l : WittSubspaceNs764 α β σ κ) :
    artinGaloisDef (val_prod_le_lem z c t w y l) ≤ convex_measure_le_of_zmod_lem τ x x' l * J ∧ convex_measure_le_of_zmod_lem τ x x' l ≤ x := by
  rcases l with l | j | b | ⟨b, i⟩ | ⟨b, i⟩
  exacts [hz l, ⟨hc j, le_rfl⟩, ⟨ht b, le_rfl⟩, ⟨hw b i, le_rfl⟩, ⟨hy b i, hx⟩]

theorem witt_subspace_prop_of_coprime_sum_lem [Fintype φ] (z : ι → ℤ) (lv : ι) (IsSubmoduleAbsExistsPred58 : φ → ι) {polynomial_rings_eq_lem_5520 Q a : ℕ} {J : ℝ} {γ : ℕ → ℝ} (matrix_eq_zero_lem_168 : 4 * Q ≤ J)
    (h1 : 1 ≤ polynomial_rings_eq_lem_5520) (ha : a ≤ polynomial_rings_eq_lem_5520) (core_arithmetic_eq_lem_15176 : 0 < z lv ∧ artinGaloisDef (z lv) ≤ polynomial_rings_eq_lem_5520 * J) (hu : ∀ f, 0 < z (IsSubmoduleAbsExistsPred58 f) ∧ artinGaloisDef (z (IsSubmoduleAbsExistsPred58 f)) ≤ polynomial_rings_eq_lem_5520 * J)
    (hcop : Pairwise fun f f' => IsCoprime (z (IsSubmoduleAbsExistsPred58 f)) (z (IsSubmoduleAbsExistsPred58 f'))) (hγ : ∀ j, 0 ≤ γ j)
    (matrixLinearDef_936 : γ 0 + 1 / polynomial_rings_eq_lem_5520 ≤ artinGaloisDef (z lv) / J) (g1 : γ 1 + 1 / polynomial_rings_eq_lem_5520 ≤ a * ∑ f, artinGaloisDef (z (IsSubmoduleAbsExistsPred58 f)) / J) (g2 : γ 2 + 1 / polynomial_rings_eq_lem_5520 ≤ artinGaloisDef (z lv) / J) :
    ∀ j < 3, (∀ f, ArtinGaloisNs60 polynomial_rings_eq_lem_5520 Q J (card_le_lem_860 (X lv) (fun f => X (IsSubmoduleAbsExistsPred58 f)) j f) ∧ card_le_lem_860 1 (fun _ => a) j f ≤ polynomial_rings_eq_lem_5520 ∧
        0 < eval z (card_le_lem_860 (X lv) (fun f => X (IsSubmoduleAbsExistsPred58 f)) j f) ∧ artinGaloisDef (eval z (card_le_lem_860 (X lv) (fun f => X (IsSubmoduleAbsExistsPred58 f)) j f)) ≤ polynomial_rings_eq_lem_5520 * J) ∧
      Pairwise (fun f f' => IsCoprime (eval z (card_le_lem_860 (X lv) (fun f => X (IsSubmoduleAbsExistsPred58 f)) j f))
        (eval z (card_le_lem_860 (X lv) (fun f => X (IsSubmoduleAbsExistsPred58 f)) j f'))) ∧ 0 ≤ γ j ∧
      γ j + 1 / polynomial_rings_eq_lem_5520 ≤ ∑ f, (card_le_lem_860 1 (fun _ => a) j f : ℕ) * (artinGaloisDef (eval z (card_le_lem_860 (X lv) (fun f => X (IsSubmoduleAbsExistsPred58 f)) j f)) / J) := by
  have ConvexMeasureNs1902 : 0 ≤ J := le_trans (by positivity) matrix_eq_zero_lem_168
  have h_step_hyp_42950 : ∀ b : ι →₀ ℕ, (monomial b (1 : ℤ)).totalDegree ≤ 1 → ArtinGaloisNs60 polynomial_rings_eq_lem_5520 Q J (monomial b 1) := fun b hb =>
    WittSubspaceDegreesNs4.witt_subspace_prop_of_exp_tot_deg_lem matrix_eq_zero_lem_168 (hb.trans h1) ((WittSubspaceDegreesNs4.coeff_lt_lem_52 b).mono (by
      linarith [Real.one_le_exp (show 0 ≤ J / (2 * Q + 1) by positivity)]))
  have h_step_hyp_17536 : ArtinGaloisNs60 polynomial_rings_eq_lem_5520 Q J (1 : MvPolynomial ι ℤ) := h_step_hyp_42950 0 (by simp)
  have h_step_hyp_12126 : ∀ l, ArtinGaloisNs60 polynomial_rings_eq_lem_5520 Q J (X l : MvPolynomial ι ℤ) := fun l => h_step_hyp_42950 _ (totalDegree_X l).le
  have h_step_hyp_33936 : artinGaloisDef 1 = 0 := by simp [artinGaloisDef]
  have h_le_hyp_14592 : (0 : ℝ) ≤ polynomial_rings_eq_lem_5520 * J := by positivity
  intro j hj
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  all_goals refine ⟨?_, ?_, hγ _, ?_⟩
  · rintro (_ | f) <;> simp [card_le_lem_860, h_step_hyp_17536, h_step_hyp_12126, h1, core_arithmetic_eq_lem_15176, h_step_hyp_33936, h_le_hyp_14592]
  · rintro (_ | f) (_ | f') h <;> simp_all [card_le_lem_860, isCoprime_one_left, isCoprime_one_right]
  · simpa [Fintype.sum_option, card_le_lem_860, h_step_hyp_33936] using matrixLinearDef_936
  · rintro (_ | f) <;> simp [card_le_lem_860, h_step_hyp_17536, h_step_hyp_12126, h1, ha, hu, h_step_hyp_33936, h_le_hyp_14592]
  · rintro (_ | f) (_ | f') h
    · exact absurd rfl h
    · simp [card_le_lem_860, isCoprime_one_left]
    · simp [card_le_lem_860, isCoprime_one_right]
    · simp only [card_le_lem_860, eval_X]
      exact hcop fun e' => h (congrArg some e')
  · simpa [Fintype.sum_option, card_le_lem_860, h_step_hyp_33936, Finset.mul_sum] using g1
  · rintro (_ | f) <;> simp [card_le_lem_860, h_step_hyp_17536, h_step_hyp_12126, h1, core_arithmetic_eq_lem_15176, h_step_hyp_33936, h_le_hyp_14592]
  · rintro (_ | f) (_ | f') h <;> simp_all [card_le_lem_860, isCoprime_one_left, isCoprime_one_right]
  · simpa [Fintype.sum_option, card_le_lem_860, h_step_hyp_33936] using g2

open ArtinGaloisNs264

theorem mvpoly_poly_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {n : ℕ} (lv : ι) (IsSubmoduleAbsExistsPred58 : φ → ι) (a : ℕ) :
    (fun j f => IsPolynomialRingsExistsPred102 p (fun _ => n) (MatrixLinearNs370.AlgClosureLoc6 p) (MvPolynomial.map (Int.castRingHom _)
      (card_le_lem_860 (X lv) (fun f => X (IsSubmoduleAbsExistsPred58 f)) j f)) ^ card_le_lem_860 1 (fun _ => a) j f) =
      card_le_lem_860 (mvpolyPolySubmoduleDef_26 p n _ (X lv)) fun f => mvpolyPolySubmoduleDef_26 p n _ (X (IsSubmoduleAbsExistsPred58 f)) ^ a := by
  funext j f
  rcases j with _ | _ | j <;> rcases f with _ | f <;> simp [card_le_lem_860, mvpoly_poly_eq_lem_720]

theorem witt_subspace_prop_of_mvpoly_poly_lem_262 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) {z : α ⊕ β → ℤ} {den : MvPolynomial α ℤ}
    (hd : ((eval (z ∘ .inl) den : ℤ) : MatrixLinearNs370.AlgClosureLoc6 p) ≠ 0) : coeffDef_64 p (MatrixLinearNs370.AlgClosureLoc6 p) n (β := β) (up p den) ≠ 0 := fun h => by
  have h₁ := witt_subspace_eq_of_witt_mvpoly_lem_26 hn (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) den
  have h₂ := polynomial_rings_eq_of_mvpoly_poly_lem_142 (Int.castRingHom (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (z ∘ .inl) den
  rw [h, map_zero] at h₁
  refine hd ?_
  rw [← map_intCast (wittCoeffPrimeDef p n (MatrixLinearNs370.AlgClosureLoc6 p)), h₁]
  exact congrArg _ h₂

theorem core_arithmetic_eq_zero_of_nat_deg_lem [Fintype (DegStruct σ κ)] [DecidableEq (DegStruct σ κ)] {K : Type} [Field K] {h : MvPolynomial σ K}
    (hh : h.IsHomogeneous κ) {y : DegStruct σ κ → DegStruct σ κ → ℤ} (diff_det_eq_of_matrix_lem_6 : (((Matrix.of y).det : ℤ) : K) ≠ 0)
    (h0 : ∀ b, ∑ i : DegStruct σ κ, h.coeff i.1 * (y b i : K) = 0) : h = 0 := by
  have hc : (fun i : DegStruct σ κ => h.coeff i.1) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero (M := (Int.castRingHom K).mapMatrix (Matrix.of y)) ?_ ?_
    · rw [← RingHom.map_det]
      exact diff_det_eq_of_matrix_lem_6
    · funext b
      rw [Pi.zero_apply, ← h0 b]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  exact (coeff_prop_of_mvpoly_poly_lem_64 hh).trans (Finset.sum_eq_zero fun i _ => by rw [show h.coeff i.1 = 0 from congrFun hc i, zero_smul])

end WittSubspaceNs376
open WittSubspaceNs376 ArtinGaloisNs264

theorem witt_subspace_eq_lem_2258 : IsCardLtPred12 := by
  intro hT h3 hB val_fld_6034 InfPlacePrimeCardStruct α β σ φ _ _ _ _ _ n k t κ E k' m J₁ C₁ polynomial_rings_eq_lem_5520 h_step_hyp_13036 IsAbsExistsPred382 _ _ hn hk hm hAlg h_step_hyp_47336 h_step_hyp_10860 det_ne_zero_fld
    J z den num e u τ γ M matrix_eq_zero_lem_168 he hz hden hnum core_arithmetic_exists_lem_828 hrel hu hcop hγ hsum hM h_matrix_hyp_10 hP
  by_contra hno
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164⟩ := witt_subspace_le_lem_130 hk det_ne_zero_fld
  obtain ⟨a, ha⟩ : ∃ a, a = k * (k * t + 1) := ⟨_, rfl⟩
  rw [← ha] at hAlg combinatoricsGraphDef_290
  push_cast at matrix_eq_zero_lem_168
  have p1 : (0 : ℝ) ≤ h_step_hyp_13036 := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ J₁ := Nat.cast_nonneg _
  have core_arithmetic_ne_zero_lem_70 : (0 : ℝ) ≤ k * Fintype.card α := by positivity
  have matrix_linear_le_lem_512 : (0 : ℝ) ≤ IsAbsExistsPred382 := Nat.cast_nonneg _
  have ConvexMeasureNs1344 : 1 ≤ J := by linarith only [matrix_eq_zero_lem_168, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512]
  have h_le_hyp_11868 : 4 * IsAbsExistsPred382 ≤ J := by linarith only [matrix_eq_zero_lem_168, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512]
  have ConvexMeasureNs1902 : 0 < J := one_pos.trans_le ConvexMeasureNs1344
  have linear_recurrence_eq_lem_476 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have m1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have h_le_hyp_3732 : (k : ℝ) ≤ polynomial_rings_eq_lem_5520 := Nat.cast_le.2 (by omega)
  have abs_mem_lem_412 : ∀ l, artinGaloisDef (z l) ≤ k * J := fun l => (hz l).1.trans (mul_le_mul_of_nonneg_right (hz l).2.2 ConvexMeasureNs1902.le)
  have artinGaloisDef_1498 : artinGaloisDef (eval (z ∘ .inl) den) ≤ (k ^ 2 + 2) * J := by
    have := InfPlacePrimeCardStruct α den (z ∘ .inl) k J (k * J) hden.1 ConvexMeasureNs1902.le (by positivity) (fun b => le_trans
      (le_mul_of_one_le_left (log_le_lem_1324 _) (Nat.one_le_cast.2 (Nat.succ_pos _))) (hden.2 b)) fun l => abs_mem_lem_412 _
    linarith only [this, matrix_eq_zero_lem_168, p1, p2, matrix_linear_le_lem_512]
  obtain ⟨a', v0, h_step_hyp_39746, h_step_hyp_710, h_step_hyp_58008⟩ := val_fld_6034 _ E ((k * k' + κ * k + 2) * J) core_arithmetic_exists_lem_828 (by positivity)
  have witt_subspace_eq_lem_336 : (0 : ℝ) ≤ k * k' * J := by positivity
  have core_arithmetic_exists_lem_182 : (0 : ℝ) ≤ κ * k * J := by positivity
  have matrix_linear_ne_zero_lem_334 : (0 : ℝ) ≤ E * (k ^ 2 + 2) * J := by positivity
  obtain ⟨t', w, y, hy, diff_det_eq_of_matrix_lem_6, h_det_le_hyp_6, log_height_finrank_log_le_lem_8⟩ := h_step_hyp_47336 J (fun s => z (.inl (e s))) _ (by linarith only [matrix_eq_zero_lem_168, p1, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512])
    (fun s => abs_mem_lem_412 _) v0 (by linarith only [h_step_hyp_39746, witt_subspace_eq_lem_336]) hno
  have h_step_hyp_12212 := witt_subspace_eq_zero_of_mvpoly_poly_lem_64 hrel hy
  generalize 1 + a' * eval (z ∘ .inl) den ^ E = v at v0 h_step_hyp_39746 h_step_hyp_710 h_det_le_hyp_6 log_height_finrank_log_le_lem_8 h_step_hyp_12212
  have vS : artinGaloisDef v ≤ (k * k' + κ * k + E * (k ^ 2 + 2) + 4) * J := by
    linarith only [h_step_hyp_710, ConvexMeasureNs1344, mul_le_mul_of_nonneg_left artinGaloisDef_1498 (Nat.cast_nonneg (α := ℝ) E)]
  have CurveReduction : (k * k' + κ * k + E * (k ^ 2 + 2) + 4 : ℝ) * J ≤ polynomial_rings_eq_lem_5520 * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast c1) ConvexMeasureNs1902.le
  have coreArithmeticDef_2404 : artinGaloisDef v ≤ polynomial_rings_eq_lem_5520 * J := vS.trans CurveReduction
  have discrDef_14 : (k ^ 2 + 2 : ℝ) * J ≤ polynomial_rings_eq_lem_5520 * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ^ 2 + 2 ≤ polynomial_rings_eq_lem_5520)) ConvexMeasureNs1902.le
  have val_fld_1812 : 1 / (4 * (m : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [m1])
  have m0 : 0 ≤ 1 / (4 * (m : ℝ)) := by positivity
  have matrix_eq_lem_2474 : k * k' + 2 ≤ artinGaloisDef v / J := (le_div_iff₀ ConvexMeasureNs1902).2 (by linarith only [h_step_hyp_39746, core_arithmetic_exists_lem_182])
  have h_le_hyp_8836 : artinGaloisDef v / J ≤ polynomial_rings_eq_lem_5520 := (div_le_iff₀ ConvexMeasureNs1902).2 coreArithmeticDef_2404
  have h_le_hyp_7074 : (0 : ℝ) ≤ k * k' := by positivity
  have h_step_hyp_62430 : 1 / (polynomial_rings_eq_lem_5520 : ℝ) ≤ 1 / (4 * m) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast matrix_linear_eq_lem_12938)
  have matrix_linear_eq_lem_13958 : (a : ℝ) * (1 / k) = k * t + 1 := by
    rw [ha]
    push_cast
    field_simp
  obtain ⟨γ₂, h_step_hyp_56032⟩ : ∃ x, x = artinGaloisDef v / J - 1 / (4 * m) := ⟨_, rfl⟩
  have g2 : 0 ≤ γ₂ := by linarith only [h_step_hyp_56032, matrix_eq_lem_2474, h_le_hyp_7074, val_fld_1812]
  have h_card_le_hyp_384 : artinGaloisDef v - J / (4 * m) = γ₂ * J := by
    rw [h_step_hyp_56032]
    field_simp
  obtain ⟨G, MatrixLinearNs1222, CoreArithmeticNs3954, G2, CoreArithmeticNs3620⟩ : ∃ G : ℕ → ℝ, G 0 = k * k' ∧ G 1 = a * γ + k * t ∧ G 2 = γ₂ ∧ ∀ j, 0 ≤ G j :=
    ⟨fun j => if j = 0 then k * k' else if j = 1 then a * γ + k * t else γ₂, rfl, rfl, rfl, fun j => by
      dsimp only
      split_ifs <;> positivity⟩
  obtain ⟨p, hp, h_not_hyp_164, hkp, hF⟩ := h_step_hyp_10860 J (val_prod_le_lem z ![eval (z ∘ .inl) den, a', v] t' w y) (mvpoly_poly_exists_lem_6 κ den num e E)
    (card_le_lem_860 (X (mkPlacedTensor 2)) fun f => X (core_arithmetic_eq_lem_15082 β σ κ (u f))) (card_le_lem_860 1 fun _ => a) (convex_measure_le_of_zmod_lem τ polynomial_rings_eq_lem_5520 γ₂) G
    (M * eval (z ∘ .inl) den * (Matrix.of y).det) (by linarith only [matrix_eq_zero_lem_168, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512])
    (witt_subspace_le_lem_1210 (fun l => ⟨(hz l).1, (hz l).2.2.trans h_le_hyp_3732⟩)
      (Fin.forall_fin_succ.2 ⟨artinGaloisDef_1498.trans discrDef_14, Fin.forall_fin_two.2 ⟨h_step_hyp_58008.trans (by linarith only [CurveReduction, matrix_linear_ne_zero_lem_334, ConvexMeasureNs1344]), coreArithmeticDef_2404⟩⟩)
      (fun b => (log_height_finrank_log_le_lem_8 b b).2.1.trans coreArithmeticDef_2404) (fun b i => (log_height_finrank_log_le_lem_8 b i).2.2.trans coreArithmeticDef_2404) (fun b i => (log_height_finrank_log_le_lem_8 b i).1.trans_eq h_card_le_hyp_384)
      (by linarith only [h_step_hyp_56032, h_le_hyp_8836, m0]))
    (fun i => ⟨witt_subspace_prop_of_mvpoly_poly_lem_14 e h_le_hyp_11868 hden hnum polynomial_rings_prop_lem_1164 i, h_step_hyp_12212 i⟩)
    (witt_subspace_prop_of_coprime_sum_lem _ _ _ h_le_hyp_11868 (by omega) combinatoricsGraphDef_290 ⟨v0, coreArithmeticDef_2404⟩ (fun f => ⟨hu f, (abs_mem_lem_412 _).trans (mul_le_mul_of_nonneg_right h_le_hyp_3732 ConvexMeasureNs1902.le)⟩) hcop CoreArithmeticNs3620
      (show _ ≤ artinGaloisDef v / J by linarith only [MatrixLinearNs1222, matrix_eq_lem_2474, h_step_hyp_62430, val_fld_1812])
      (show _ ≤ a * ∑ f, artinGaloisDef (z (.inl (u f))) / J by
        linarith only [CoreArithmeticNs3954, matrix_linear_eq_lem_13958, h_step_hyp_62430, val_fld_1812, mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) a)])
      (show _ ≤ artinGaloisDef v / J by linarith only [G2, h_step_hyp_56032, h_step_hyp_62430]))
    (mul_ne_zero (mul_ne_zero hM core_arithmetic_exists_lem_828) diff_det_eq_of_matrix_lem_6)
    (by
      have : (k + (k ^ 2 + 2) + C₁ * (k * k' + κ * k + E * (k ^ 2 + 2) + 4) : ℝ) * J ≤ polynomial_rings_eq_lem_5520 * J :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast c2) ConvexMeasureNs1902.le
      linarith only [this, h_matrix_hyp_10, artinGaloisDef_1498, h_det_le_hyp_6, log_abs_le_lem_66 (M * eval (z ∘ .inl) den) (Matrix.of y).det,
        log_abs_le_lem_66 M (eval (z ∘ .inl) den), mul_le_mul_of_nonneg_left vS (Nat.cast_nonneg (α := ℝ) C₁)])
  have h_step_hyp_55170 : ∀ x : ℤ, x ∣ M * eval (z ∘ .inl) den * (Matrix.of y).det → (x : MatrixLinearNs370.AlgClosureLoc6 p) ≠ 0 := fun x hx h =>
    h_not_hyp_164 (((CharP.intCast_eq_zero_iff _ p x).1 h).trans hx)
  obtain ⟨P, h_mem_hyp_1184, core_arithmetic_prop_lem_2620⟩ := hP p (by omega) fun h => h_not_hyp_164 ((h.mul_right _).mul_right _)
  have h_step_hyp_39628 : ∀ {F : MvPolynomial α ℤ}, F.totalDegree ≤ k → (up p F).totalDegree ≤ k := fun hF =>
    (Finset.sup_mono (support_map_subset _ _)).trans hF
  obtain ⟨𝒳, out⟩ := hAlg p (by omega) _ α β σ φ _ _ e u P le_rfl he (h_step_hyp_39628 hden.1) (fun l => h_step_hyp_39628 (hnum l).1)
    (witt_subspace_prop_of_mvpoly_poly_lem_262 hn (h_step_hyp_55170 _ ((dvd_mul_left _ _).mul_right _))) core_arithmetic_prop_lem_2620
  obtain ⟨h, h0, hh, h_step_hyp_34084⟩ := witt_subspace_prop_of_mvpoly_poly_lem_366 hT h3 hB hn hk hden.1 out (τ := convex_measure_le_of_zmod_lem τ polynomial_rings_eq_lem_5520 γ₂) (γ := G)
    (fun l => (hz l).2) hγ h_mem_hyp_1184 MatrixLinearNs1222 CoreArithmeticNs3954 (CoreArithmeticNs3620 2) (fun _ _ => G2.ge) combinatoricsGraphDef_634
  rw [mvpoly_poly_eq_of_prime_lem_2] at hF
  refine h0 (core_arithmetic_eq_zero_of_nat_deg_lem hh (h_step_hyp_55170 _ (dvd_mul_left _ _)) fun b => ?_)
  have := hF _ (h_step_hyp_34084 b)
  simp only [map_sum, map_smul, mvpoly_poly_eq_lem_2224, artin_galois_eq_lem_1330 hn, wittDef_82, map_intCast, smul_eq_mul] at this
  exact this

theorem witt_subspace_eq_lem_2806 : IsMvpolyPolyEqPred22 := by
  intro h3 hB val_fld_6034 InfPlacePrimeCardStruct h_step_hyp_47336 h_step_hyp_10860 hSM hT hAlg α β σ φ _ _ _ _ _ n k hn hk
  obtain ⟨t, ht⟩ := hAlg (Fintype.card σ) n k hn
  obtain ⟨κ, E, k', hA⟩ := ht (k * (k * t + 1))
  refine ⟨κ, fun m => ?_⟩
  obtain ⟨J₁, C₁, _, _, hS⟩ := h_step_hyp_47336 hSM σ κ (m + 1) k m.succ_pos
  obtain ⟨polynomial_rings_eq_lem_5520, det_ne_zero_fld⟩ : ∃ polynomial_rings_eq_lem_5520, polynomial_rings_eq_lem_5520 = wittSubspaceDef_90 k κ E k' (m + 1) C₁ (k * (k * t + 1)) + Fintype.card (WittSubspaceNs764 α β σ κ) +
    Fintype.card (PolynomialRingsNs756 β σ κ) + Fintype.card (Option φ) + n + 3 := ⟨_, rfl⟩
  have sq : polynomial_rings_eq_lem_5520 ≤ 4 * polynomial_rings_eq_lem_5520 ^ 2 := by nlinarith
  obtain ⟨J₀, Q, hC⟩ := h_step_hyp_10860 (WittSubspaceNs764 α β σ κ) (PolynomialRingsNs756 β σ κ) (Option φ) n 3 (4 * polynomial_rings_eq_lem_5520 ^ 2) (by omega) (by omega) (by omega) hn
    (by omega) (by omega)
  refine ⟨J₀ + J₁ + k * Fintype.card α + 4 * Q + 1, 2 * Q + 1, fun J z den num e u τ γ M h1 h2 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 h_step_hyp_48100 h_step_hyp_13094 h12 h13 h_step_hyp_27294 h_norm_lt_hyp_10 => ?_⟩
  obtain ⟨H, H0, MatrixLinearNs1188, CoreArithmeticNs1650, MatrixLinearNs2648⟩ := witt_subspace_eq_lem_2258 hT h3 hB val_fld_6034 InfPlacePrimeCardStruct α β σ φ n k t κ E k' (m + 1) J₁ C₁ polynomial_rings_eq_lem_5520 J₀ Q hn hk m.succ_pos hA hS
    (matrix_linear_prop_lem_1884 (by omega) hC) (by omega) J z den num e u τ γ M h1 h2 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 h_step_hyp_48100 h_step_hyp_13094 h12 h13 h_step_hyp_27294 h_norm_lt_hyp_10
  exact ⟨H, H0, MatrixLinearNs1188, ⟨CoreArithmeticNs1650.1, fun b => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 m.le_succ) (log_le_lem_1324 _)).trans (CoreArithmeticNs1650.2 b)⟩, MatrixLinearNs2648⟩

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344
