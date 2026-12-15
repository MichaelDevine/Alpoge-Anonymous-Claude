import Proofs.PolynomialRings.FlatWittSubspaceDegrees
import Proofs.WittSubspace.FlatPolynomialRingsEq
import Proofs.CoreArithmetic.Data2LogAbsEq
import Proofs.WittSubspace.PolynomialRingsNs232CoeffEq564

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module IsDedekindDomain

set_option maxHeartbeats 1600000 in
theorem witt_subspace_le_lem_328 : WittSubspaceNs890 := by
  intro h_step_hyp_38640 h_step_hyp_15928 h_step_hyp_25156 h_step_hyp_46920 E n a B hn ha h_step_hyp_10860
  intro F _ _ ι κ Φ Ψ _ _ _ _ k c M0 hι hκ hΦ hΨ hak prop_fld_1538 h_step_hyp_38180 hθ
  have prop_fld_1940 : 3 ≤ k := ha.trans hak
  have h_step_hyp_674 : Fintype.card Φ ≤ k := hΦ.trans hak
  obtain ⟨H⟩ := h_step_hyp_38640 F ι κ Φ Ψ n k c hn h_step_hyp_674
  have h_step_hyp_54414 := Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.finrank_lt_lem_14 F
  obtain ⟨h_le_hyp_10234, h_le_hyp_6554, h_step_hyp_42362, h_le_hyp_6660⟩ := H.ne
  obtain ⟨-, h_le_hyp_13396, h_step_hyp_36258, h_le_hyp_12830, h_step_hyp_23266⟩ := H.small
  obtain ⟨-, h_le_hyp_14068⟩ := H.place
  have h_ne_zero_hyp_2022 : 0 ≤ c.θ := by linarith
  have schemes_curves_mem_lem_272 : (3 : ℝ) ≤ k := by exact_mod_cast prop_fld_1940
  have h_le_hyp_916 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have core_arithmetic_eq_lem_1694 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_hyp_14932 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_hyp_15042 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have h_le_hyp_9764 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_hyp_478 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  set k' : ℕ := wittSubspaceDef_548 k with hk'
  have h_eq_hyp_6420 : (k' : ℝ) = 1000 * (k : ℝ) ^ 4 := by simp [hk', wittSubspaceDef_548]
  have h_eq_hyp_6186 : (81000 : ℝ) ≤ k' := by rw [h_eq_hyp_6420]; nlinarith
  have h_lt_hyp_1530 : (0 : ℝ) < k' := by linarith
  set J : ℝ := (k' : ℝ) * c.θ with matrix_eq_zero_lem_168
  have h_lt_hyp_600 : 0 < J := mul_pos h_lt_hyp_1530 (by linarith)
  set t : ℝ := c.θ / J with ht
  have htJ : t * J = c.θ := div_mul_cancel₀ _ h_lt_hyp_600.ne'
  have ht' : t = 1 / k' := by rw [ht, matrix_eq_zero_lem_168]; field_simp
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by rw [ht']; positivity
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hX1 : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ E := one_le_pow₀ (by linarith [Real.log_nonneg core_arithmetic_eq_lem_3242])
  have h_eq_hyp_274 : ((wittSubspaceDef_1022 B k : ℕ) : ℝ) ≤ c.θ :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hX1) hθ
  have h_step_hyp_40716 : B k' ≤ wittSubspaceDef_1022 B k := by
    have h1 : B k' + 1 ≤ 100 * k' * (B k' + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (by exact_mod_cast h_lt_hyp_1530))
    exact (Nat.le_succ _).trans (h1.trans (Nat.le_self_pow (by norm_num) _))
  have h_le_hyp_12466 : (B k' : ℝ) ≤ c.θ := le_trans (by exact_mod_cast h_step_hyp_40716) h_eq_hyp_274
  have h_finrank_log_le_hyp : (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E ≤ J :=
    calc (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E
        ≤ (wittSubspaceDef_1022 B k : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_hyp_40716) (le_trans zero_le_one hX1)
      _ ≤ c.θ := hθ
      _ ≤ J := by rw [matrix_eq_zero_lem_168]; nlinarith
  have h_step_hyp_39136 : Fintype.card (Ext ι Φ Ψ) ≤ 5 * a ^ 2 := by
    simp only [Ext, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul hΦ hΨ]
  have h_le_hyp_15204 : Fintype.card (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul hΦ hΨ]
  have h5 : 5 * a ^ 2 ≤ k' := by
    have : a ^ 2 ≤ k ^ 4 := (Nat.pow_le_pow_left hak 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
    simp only [hk', wittSubspaceDef_548]; linarith
  have h1s : 1 ≤ 5 * a ^ 2 := by nlinarith
  let N : Φ → Ψ → ℕ := fun f ψ => 10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)
  have h_step_hyp_11966 : ∀ f ψ, 1 ≤ N f ψ ∧ 4 * N f ψ ≤ k' ∧ c.E + c.lam f ≤ 10 * k ^ 3 := by
    intro f ψ
    have hE := c.size.2.1
    have hl := (c.lead f).1.2.2.2
    have hm := min_le_right (c.mu f ψ) (k ^ 2)
    simp only [N, hk', wittSubspaceDef_548]
    generalize min (c.mu f ψ) (k ^ 2) = m at *
    generalize k ^ 2 = K2 at *
    generalize k ^ 3 = PolynomialRingsNs1298 at *
    generalize k ^ 4 = MatrixLinearNs2844 at *
    omega
  let τ : Ext ι Φ Ψ → ℝ := Sum.elim (fun l => c.w l * t) (Sum.elim (fun j : Fin 4 => if j = 1 then t else 1 / 4)
    (Sum.elim (fun _ => 1 / 4) (fun x : Φ × Ψ × Bool => bif x.2.2 then 1 / 4 else (N x.1 x.2.1 : ℝ) * t)))
  let γ : ℕ → ℝ := fun _ => (((10 * k ^ 3 : ℕ) : ℝ) + 1) * t
  set Θ : 𝓞 F := ∑ f, H.y f * aeval c.z (c.Λ f) with hΘ
  set M' : 𝓞 F := M0 * H.M * Θ * H.U with hM'
  have matrix_eq_lem_1888 : idealFinrankLogDef_2 n F ≤ c.θ := c.size.1
  have h_le_hyp_4748 : 4 * idealFinrankLogDef_2 n F ≤ J := by rw [matrix_eq_zero_lem_168]; nlinarith
  have hq4 : idealFinrankLogDef_2 n F ≤ 1 / 4 * J := by linarith
  have h_le_hyp_7916 : t * k' = 1 := by rw [ht']; field_simp
  have abs_exists_of_submodule_lem_2 : ∀ x : ℝ, 4 * x ≤ k' → x * t ≤ 1 / 4 := fun x hx => by
    nlinarith [mul_le_mul_of_nonneg_right hx matrix_linear_exists_lem_1318]
  have matrix_linear_prop_lem_1010 : t ≤ 1 / 4 := by simpa using abs_exists_of_submodule_lem_2 1 (by linarith)
  have hτ : ∀ l, idealFinrankLogDef_2 n F ≤ τ l * J ∧ τ l ≤ 1 / 4 := by
    rintro (l | j | x | ⟨f, ψ, _ | _⟩)
    · have hw := c.size.2.2 l
      have hw1 : (1 : ℝ) ≤ c.w l := by exact_mod_cast hw.1
      have hwk : (c.w l : ℝ) ≤ k := by exact_mod_cast hw.2.1
      show idealFinrankLogDef_2 n F ≤ c.w l * t * J ∧ (c.w l : ℝ) * t ≤ 1 / 4
      refine ⟨by rw [mul_assoc, htJ]; nlinarith, abs_exists_of_submodule_lem_2 _ (by rw [h_eq_hyp_6420]; nlinarith)⟩
    · show idealFinrankLogDef_2 n F ≤ (if j = 1 then t else 1 / 4) * J ∧ (if j = 1 then t else 1 / 4) ≤ 1 / 4
      split_ifs
      · exact ⟨by rw [htJ]; exact matrix_eq_lem_1888, matrix_linear_prop_lem_1010⟩
      · exact ⟨hq4, le_rfl⟩
    · exact ⟨hq4, le_rfl⟩
    · obtain ⟨h1, h2, -⟩ := h_step_hyp_11966 f ψ
      show idealFinrankLogDef_2 n F ≤ (N f ψ : ℝ) * t * J ∧ (N f ψ : ℝ) * t ≤ 1 / 4
      have h_eq_hyp_8490 : (1 : ℝ) ≤ N f ψ := by exact_mod_cast h1
      have h2' : 4 * (N f ψ : ℝ) ≤ k' := by exact_mod_cast h2
      refine ⟨by rw [mul_assoc, htJ]; nlinarith, abs_exists_of_submodule_lem_2 _ h2'⟩
    · exact ⟨hq4, le_rfl⟩
  have h_le_hyp_15232 : logNorm H.U ≤ logHeightFinrankDef_2 H.U := (h_step_hyp_54414 H.U H.U h_le_hyp_6554 h_le_hyp_6554).2.1
  have h_mem_hyp_1966 : ∀ j < 1, (1 : ℕ) ≤ k' ∧ H.U ∣ M' ∧ logNorm H.U ≤ J / 4 ∧ 0 ≤ γ j ∧
      γ j + 1 / (k' : ℝ) ≤ ((1 : ℕ) : ℝ) * (logNorm H.U / J) := by
    intro j _
    refine ⟨Nat.succ_le_of_lt (by exact_mod_cast h_lt_hyp_1530), dvd_mul_left _ _, ?_, by positivity, ?_⟩
    · rw [matrix_eq_zero_lem_168, h_eq_hyp_6420]; nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_14932 h_ne_zero_hyp_2022]
    · have : (10 * (k : ℝ) ^ 3 + 3) * t ≤ logNorm H.U / J := by
        rw [le_div_iff₀ h_lt_hyp_600, mul_assoc, htJ]; exact h_le_hyp_14068
      simp only [γ, Nat.cast_one, one_mul, ← ht']; push_cast; linarith
  have h_ne_zero_hyp_1564 : M' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero prop_fld_1538 h_step_hyp_42362) h_le_hyp_6660) h_le_hyp_6554
  have h_le_hyp_2624 : logNorm M' ≤ (k' : ℝ) * J := by
    rw [hM', (h_step_hyp_54414 _ _ (mul_ne_zero (mul_ne_zero prop_fld_1538 h_step_hyp_42362) h_le_hyp_6660) h_le_hyp_6554).2.2.1,
      (h_step_hyp_54414 _ _ (mul_ne_zero prop_fld_1538 h_step_hyp_42362) h_le_hyp_6660).2.2.1, (h_step_hyp_54414 _ _ prop_fld_1538 h_step_hyp_42362).2.2.1]
    have h_step_hyp_39898 := (h_step_hyp_54414 H.M H.M h_step_hyp_42362 h_step_hyp_42362).2.1
    rw [matrix_eq_zero_lem_168, h_eq_hyp_6420]
    nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_14932 h_ne_zero_hyp_2022, mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_1694 h_ne_zero_hyp_2022,
      mul_le_mul_of_nonneg_right h_le_hyp_916 h_ne_zero_hyp_2022]
  have h_eq_hyp_5490 := h_step_hyp_10860 F (Ext ι Φ Ψ) (κ ⊕ Unit ⊕ Φ × Ψ × Bool) 1 k' J h_step_hyp_39136 h_le_hyp_15204 h1s h5 h_finrank_log_le_hyp
  obtain ⟨q, hq, h_le_hyp_12064, hq'⟩ := h_eq_hyp_5490 (fun _ => .inr (.inl 0)) (fun _ => H.U) (fun _ => 1) τ γ M' h_le_hyp_4748 hτ h_mem_hyp_1966 h_ne_zero_hyp_1564 h_le_hyp_2624
  have hlq := WittSubspaceNs890.log_le_lem_1062 k (B k') c.θ prop_fld_1940 h_eq_hyp_274 q hq.two_le h_le_hyp_12064
  have h_log_lt_hyp_10 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  set i : ℕ := ⌊c.θ / Real.log q⌋₊ with hi
  have hi1 : (i : ℝ) * Real.log q ≤ c.θ := by
    have := Nat.floor_le (div_nonneg h_ne_zero_hyp_2022 h_log_lt_hyp_10.le); rwa [le_div_iff₀ h_log_lt_hyp_10] at this
  have norm_le_lem_352 : c.θ ≤ ((i : ℝ) + 1) * Real.log q := by
    have := Nat.lt_floor_add_one (c.θ / Real.log q); rw [div_lt_iff₀ h_log_lt_hyp_10] at this; exact this.le
  have matrix_linear_eq_zero_lem_1390 : 0 < i := Nat.floor_pos.mpr (by rw [le_div_iff₀ h_log_lt_hyp_10, one_mul]; exact hlq.1)
  obtain ⟨Y, e, h_step_hyp_62232, h_eq_hyp_98, h_step_hyp_10654, h_mem_hyp_2276, h_eq_hyp_5614, h_le_hyp_12136, h_step_hyp_41998⟩ :=
    h_step_hyp_15928 F ι κ Φ Ψ n k c H q i prop_fld_1940 h_step_hyp_674 hq.two_le hi1 norm_le_lem_352 matrix_linear_eq_zero_lem_1390
  have h_step_hyp_44514 : 200 * (k : ℝ) ^ 4 * c.θ ≤ 1 / 4 * J := by rw [matrix_eq_zero_lem_168, h_eq_hyp_6420]; nlinarith
  have hsize : ∀ l, SumStruct134 n (Y l) ∧ e l * Real.log q ≤ τ l * J ∧
      (B k' : ℝ) * (logHeightFinrankDef_2 (Y l) - e l * Real.log q) ≤ J := by
    intro l
    obtain ⟨hfl, h_step_hyp_18878, h_sum_hyp_8⟩ := h_le_hyp_12136 l
    refine ⟨hfl, ?_, (mul_le_mul_of_nonneg_left h_sum_hyp_8 (Nat.cast_nonneg _)).trans hlq.2⟩
    rcases l with l | j | x | ⟨f, ψ, _ | _⟩
    · rw [(h_step_hyp_62232 l).2]
      show ((c.w l * i : ℕ) : ℝ) * Real.log q ≤ c.w l * t * J
      rw [mul_assoc (c.w l : ℝ), htJ, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hi1 (Nat.cast_nonneg _)
    · show _ ≤ (if j = 1 then t else 1 / 4) * J
      split_ifs with hj
      · subst hj; rw [h_mem_hyp_2276, htJ]; exact hi1
      · exact h_step_hyp_18878.trans h_step_hyp_44514
    · exact h_step_hyp_18878.trans h_step_hyp_44514
    · rw [(h_eq_hyp_5614 f ψ).1]
      show ((N f ψ * i : ℕ) : ℝ) * Real.log q ≤ (N f ψ : ℝ) * t * J
      rw [mul_assoc (N f ψ : ℝ), htJ, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hi1 (Nat.cast_nonneg _)
    · exact h_step_hyp_18878.trans h_step_hyp_44514
  have val_fld_4704 : ∀ j, WittSubspaceNs890.WittSubspaceDegreesNs4 (mvpolyPolyAbsDef_66 c.ρ c.Λ c.μ c.use j) ((2 * Fintype.card Φ + 3) * 2 ^ k) :=
    WittSubspaceNs890.card_prop_of_mvpoly_poly_lem_8 k _ _ _ _
      (fun i' m => by obtain ⟨⟨D, hD⟩, -⟩ := c.rel i'; exact_mod_cast hD.2.1 m)
      (fun f m => by exact_mod_cast (c.lead f).1.2.1 m)
      (fun f ψ hψ m => by exact_mod_cast (c.term f ψ hψ).1.2.1 m)
  have h_step_hyp_31798 : ∀ j, (mvpolyPolyAbsDef_66 c.ρ c.Λ c.μ c.use j).totalDegree ≤ k + 3 :=
    WittSubspaceNs890.tot_deg_le_of_mvpoly_poly_lem_62 k _ _ _ _
      (fun i' => by obtain ⟨⟨D, hD⟩, -⟩ := c.rel i'; exact hD.1)
      (fun f => (c.lead f).1.1) (fun f ψ hψ => (c.term f ψ hψ).1.1)
  have h_le_hyp_7428 : k + 3 ≤ k' := by simp only [hk', wittSubspaceDef_548]; nlinarith
  have h_lt_hyp_1896 : (4 : ℝ) * k ≤ 1000 * (k : ℝ) ^ 4 := by nlinarith
  have h_step_hyp_30148 : ∀ j, ArtinGaloisNs60 k' (B k') J (mvpolyPolyAbsDef_66 c.ρ c.Λ c.μ c.use j) := fun j => by
    refine ⟨(h_step_hyp_31798 j).trans h_le_hyp_7428, fun m => ?_⟩
    have hb : |(mvpolyPolyAbsDef_66 c.ρ c.Λ c.μ c.use j).coeff m| ≤ (((2 * k + 3) * 2 ^ k : ℕ) : ℤ) :=
      (val_fld_4704 j m).trans (by exact_mod_cast Nat.mul_le_mul_right _ (by omega))
    have combinatorics_graph_ne_zero_lem_98 := (WittSubspaceNs890.log_le_of_abs_lem_24 (Nat.succ_le_of_lt (by positivity)) hb).trans
      (WittSubspaceNs890.log_le_lem_448 k prop_fld_1940)
    have h_lt_hyp_1120 : 0 ≤ Arithmetic2.artinGaloisDef ((mvpolyPolyAbsDef_66 c.ρ c.Λ c.μ c.use j).coeff m) := by
      unfold Arithmetic2.artinGaloisDef; exact Real.log_nonneg (le_max_left _ _)
    calc (B k' : ℝ) * Arithmetic2.artinGaloisDef ((mvpolyPolyAbsDef_66 c.ρ c.Λ c.μ c.use j).coeff m) ≤ c.θ * (4 * k) :=
          mul_le_mul h_le_hyp_12466 combinatorics_graph_ne_zero_lem_98 h_lt_hyp_1120 h_ne_zero_hyp_2022
      _ ≤ J := by rw [matrix_eq_zero_lem_168, h_eq_hyp_6420]; nlinarith [mul_le_mul_of_nonneg_left h_lt_hyp_1896 h_ne_zero_hyp_2022]
  obtain ⟨p, hp, σ, hpq, h_mem_hyp_2508, hkp, h_step_hyp_14332⟩ := hq' Y e (mvpolyPolyAbsDef_66 c.ρ c.Λ c.μ c.use) hsize
    (fun j => ⟨h_step_hyp_30148 j, h_step_hyp_41998 j⟩) (fun _ _ => h_eq_hyp_98)
  obtain ⟨sumDef_142, h_ideal_mem_hyp_54⟩ := (WittSubspaceNs890.witt_prop_of_prime_lem_16 (K := MatrixLinearNs370.AlgClosureLoc6 p) hq hpq).exists_right_inv
  let z' : Ext ι Φ Ψ → WittSubspaceNs46 p := fun l => sumDef_142 ^ e l * σ (Y l)
  have h_step_hyp_39472 : ∀ l, z' l = sumDef_142 ^ e l * σ (Y l) := fun _ => rfl
  have hz' : ∀ l, (q : WittSubspaceNs46 p) ^ e l * z' l = σ (Y l) := fun l => by
    rw [h_step_hyp_39472, ← mul_assoc, ← mul_pow, h_ideal_mem_hyp_54, one_pow, one_mul]
  have hK := h_step_hyp_14332 z' hz'
  have h_step_hyp_27348 : IsUnit sumDef_142 := ⟨⟨sumDef_142, q, by rw [mul_comm]; exact h_ideal_mem_hyp_54, h_ideal_mem_hyp_54⟩, rfl⟩
  have hσ' : IsUnit (σ M0 * σ H.M * σ Θ * σ H.U) := by simpa only [hM', map_mul] using h_mem_hyp_2508
  have h_step_hyp_37790 : IsUnit (σ M0) :=
    isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hσ'))
  have h_step_hyp_54522 : IsUnit (σ H.M) :=
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hσ'))
  have h_step_hyp_45820 : IsUnit (σ Θ) := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hσ')
  have hkk' : k < k' := by simp only [hk', wittSubspaceDef_548]; nlinarith
  have h_step_hyp_4898 : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by
    have := c.size.2.1; have := (c.lead f).1.2.2.2; linarith
  have h_step_hyp_2904 : ∀ f, 10 * k ^ 3 - c.E - c.lam f + c.lam f = 10 * k ^ 3 - c.E := fun f =>
    Nat.sub_add_cancel (Nat.le_sub_of_add_le (by linarith [h_step_hyp_4898 f]))
  have h_step_hyp_7322 : ∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤
      (((10 * k ^ 3 : ℕ) : ℝ) - c.E - c.lam f + c.mu f ψ) * t := by
    intro f ψ
    show (N f ψ : ℝ) * t ≤ _
    refine mul_le_mul_of_nonneg_right ?_ matrix_linear_exists_lem_1318
    have hm : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) ≤ c.mu f ψ := by exact_mod_cast min_le_left _ _
    show ((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.sub_sub, Nat.cast_sub (h_step_hyp_4898 f), Nat.cast_add]
    linarith
  have h_step_hyp_39300 : τ (.inr (.inl 1)) = t := by
    show (if (1 : Fin 4) = 1 then t else 1 / 4) = t
    rw [if_pos rfl]
  refine ⟨p, hp, σ, sumDef_142 ^ i, h_step_hyp_27348.pow i, h_step_hyp_37790, hkk'.trans hkp, ?_⟩
  intro P hP
  obtain ⟨R, h_step_hyp_41264, h_step_hyp_9392⟩ := h_step_hyp_25156 p n k k' (10 * k ^ 3) c.E ι κ Φ Ψ c.w c.ρ c.Λ c.lam c.μ c.mu c.use τ t P hn
    h_le_hyp_7428 matrix_linear_exists_lem_1318 (fun l => rfl) h_step_hyp_39300 h_step_hyp_7322 hP.1 hP.2
  have h0 := hK _ h_step_hyp_41264
  set submoduleDef_176 : ι → WittSubspaceNs46 p := fun l => (sumDef_142 ^ i) ^ c.w l * σ (c.z l) with h_eq_hyp_7932
  have h_eq_hyp_3846 : (fun l => z' (.inl l)) = submoduleDef_176 := funext fun l => by
    show sumDef_142 ^ e (.inl l) * σ (Y (.inl l)) = (sumDef_142 ^ i) ^ c.w l * σ (c.z l)
    rw [(h_step_hyp_62232 l).1, (h_step_hyp_62232 l).2, ← pow_mul, mul_comm (c.w l) i]
  obtain ⟨hb1, -, h_mem_hyp_4052, h_step_hyp_38566⟩ := h_step_hyp_46920 p n k ι κ c.ρ submoduleDef_176 hn
  obtain ⟨hB1, -, -, -⟩ := h_step_hyp_46920 p n k (Ext ι Φ Ψ) κ (fun j => rename Sum.inl (c.ρ j)) z' hn
  have schemes_curves_eq_lem_3492 : ∀ R' : ConvexMeasureNs280 p n ι, ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ => n) z' (extend_2 p n R') =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) submoduleDef_176 R' := fun R' => by rw [h_step_hyp_38566, h_eq_hyp_3846]
  have hw : ∀ (f : MvPolynomial ι ℤ) (D : ℕ), f.IsWeightedHomogeneous c.w D →
      aeval submoduleDef_176 f = (sumDef_142 ^ i) ^ D * σ (aeval c.z f) := fun f D hf => by
    rw [WittSubspaceNs890.polynomial_rings_eq_of_mvpoly_poly_lem_142]
    exact WittSubspaceNs890.witt_subspace_eq_of_mvpoly_poly_lem_96 c.w (sumDef_142 ^ i) (fun l => σ (c.z l)) f D hf
  have h_lt_hyp_894 : ∀ j, aeval submoduleDef_176 (c.ρ j) = 0 := fun j => by
    obtain ⟨⟨D, hD⟩, hz⟩ := c.rel j
    rw [hw _ D hD.2.2.1, hz, map_zero, mul_zero]
  have h_step_hyp_60220 : ∀ f, ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) submoduleDef_176 (mvpolyPolySubmoduleDef_26 p n (c.Λ f)) =
      ((sumDef_142 ^ i) ^ c.lam f * σ (aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) := fun f => by
    rw [hb1, hw _ _ (c.lead f).1.2.2.1]
  have h_mem_hyp_1844 : ∀ f, ∀ ψ ∈ c.use f, ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) submoduleDef_176 (mvpolyPolySubmoduleDef_26 p n (c.μ f ψ)) =
      ((sumDef_142 ^ i) ^ c.mu f ψ * σ (aeval c.z (c.μ f ψ))).coeff 0 ^ p ^ (n - 1) := fun f ψ hψ => by
    rw [hb1, hw _ _ (c.term f ψ hψ).1.2.2.1]
  have hrel : ∀ f, ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) submoduleDef_176 (mvpolyPolySubmoduleDef_26 p n (c.Λ f)) *
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) submoduleDef_176 P = ∑ ψ ∈ c.use f,
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) submoduleDef_176 (mvpolyPolySubmoduleDef_26 p n (c.μ f ψ)) *
          ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) submoduleDef_176 (R f ψ) := fun f => by
    have := h_mem_hyp_4052 h_lt_hyp_894 _ (h_step_hyp_9392 f)
    rw [map_sub, sub_eq_zero, map_mul, map_sum] at this
    simpa only [map_mul] using this
  rw [map_mul, map_sum] at h0
  simp only [map_sum, map_mul, hB1, aeval_X, schemes_curves_eq_lem_3492] at h0
  have h_det_hyp_64 : IsUnit (z' (.inr (.inl 1))) := by rw [h_step_hyp_39472, h_step_hyp_10654]; exact (h_step_hyp_27348.pow _).mul h_step_hyp_54522
  have hsum : ∑ f, ∑ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) *
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) submoduleDef_176 (R f ψ) = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (pow_ne_zero _ (Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs856.coeff_ne_zero_of_witt_prime_lem h_det_hyp_64))
    · exact h
  have h_abs_hyp_36 : ∀ f, ∑ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) *
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) submoduleDef_176 (R f ψ) = (sumDef_142 ^ ((10 * k ^ 3 - c.E) * i) *
        σ (H.y f * aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) * ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) submoduleDef_176 P := by
    intro f
    have hsplit : ∀ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) =
        (sumDef_142 ^ ((10 * k ^ 3 - c.E - c.lam f) * i) * σ (H.y f)).coeff 0 ^ p ^ (n - 1) *
          ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) submoduleDef_176 (mvpolyPolySubmoduleDef_26 p n (c.μ f ψ)) := by
      intro ψ hψ
      rw [h_mem_hyp_1844 f ψ hψ, ← mul_pow, ← WittVector.mul_coeff_zero, h_step_hyp_39472, (h_eq_hyp_5614 f ψ).1, (h_eq_hyp_5614 f ψ).2 hψ,
        min_eq_left (c.term f ψ hψ).1.2.2.2, add_mul, pow_add, ← pow_mul, map_mul, mul_comm (c.mu f ψ) i]
      congr 2
      ring
    have heq : sumDef_142 ^ ((10 * k ^ 3 - c.E) * i) = sumDef_142 ^ ((10 * k ^ 3 - c.E - c.lam f) * i) * (sumDef_142 ^ i) ^ c.lam f := by
      rw [← pow_mul, ← pow_add, mul_comm i, ← add_mul, h_step_hyp_2904 f]
    rw [Finset.sum_congr rfl fun ψ hψ => by rw [hsplit ψ hψ, mul_assoc], ← Finset.mul_sum, ← hrel f, h_step_hyp_60220 f,
      ← mul_assoc, ← mul_pow, ← WittVector.mul_coeff_zero, heq, map_mul]
    congr 3
    ring
  rw [Finset.sum_congr rfl fun f _ => h_abs_hyp_36 f, ← Finset.sum_mul] at hsum
  have h_coeff_sum_eq_hyp_2 : ∑ f, (sumDef_142 ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) =
      ((sumDef_142 ^ ((10 * k ^ 3 - c.E) * i) * σ Θ).coeff 0) ^ p ^ (n - 1) := by
    rw [hΘ, map_sum, Finset.mul_sum]
    rw [show ((∑ f, sumDef_142 ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0) =
      ∑ f, (sumDef_142 ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0 from
        map_sum (WittVector.constantCoeff (p := p) (R := MatrixLinearNs370.AlgClosureLoc6 p)) _ _]
    rw [sum_pow_char_pow]
  rw [h_coeff_sum_eq_hyp_2] at hsum
  rcases mul_eq_zero.mp hsum with h | h
  · exact absurd h (pow_ne_zero _ (Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs856.coeff_ne_zero_of_witt_prime_lem ((h_step_hyp_27348.pow _).mul h_step_hyp_45820)))
  · exact h

end Arithmetic2.Flat
