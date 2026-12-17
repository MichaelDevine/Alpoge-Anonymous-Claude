import Proofs.Finset.FinsetSum3
import Proofs.Matrix.MatrixSubmoduleRingHom3
import Proofs.Matrix.MatrixDetTraceLe2
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly26

set_option autoImplicit false

noncomputable section
namespace aux_sym_3620.G
open aux_sym_9078 aux_sym_9078.N Matrix

theorem aux_le_lem_5141 (k x : ℕ) : aux_sym_8248 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, aux_eq_lem_13993, pow_add]
    have h1 : 2 ^ aux_sym_8248 k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ aux_sym_8248 k x = z at h1 ⊢
    omega

theorem aux_le_lem_7292 {R x : ℕ} (h : R ≤ ack 5 x) (k : ℕ) : E k R ≤ ack 5 (x + 2 * k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show x + 2 * (k + 1) = x + 2 * k + 1 + 1 by ring, show 5 = 4 + 1 from rfl, ack_succ_succ, ack_succ_succ, aux_eq_lem_13095]
    refine (aux_le_lem_5141 _ _).trans (ack_le_ack le_rfl (le_trans ?_ (ack_le_ack (show 2 ≤ 4 by norm_num) ih)))
    rw [ack_two]; omega

theorem aux_le_lem_10603 (g : ℕ) : 65536 + g ≤ ack 5 (g + 14) := by
  refine le_trans ?_ (ack_le_ack (show 3 ≤ 5 by norm_num) le_rfl)
  have h3 := g.lt_two_pow_self
  rw [ack_three, add_assoc, pow_add]
  generalize 2 ^ g = y at h3 ⊢
  omega

theorem aux_sym_6136 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_9967 : aux_sym_5475.auxDef_10251) (aux_sym_9222 : aux_sym_5475.aux_sym_6445) (conn : aux_sym_5475.auxDef_13077) (aux_sym_6696 : aux_sym_5475.complexAnalyticEventuallyDef_22)
    (p1 : aux_sym_3096.aux_sym_918) : auxDef_1748 := by
  intro g M hM hd
  obtain ⟨h_step_23599, hbase, hconj, aux_sym_2965, hrel⟩ := aux_decl_184
  obtain ⟨R, hR, hg, hA⟩ : ∃ R, aux_sym_6058 R ∧ g ≤ R ∧ E 4 R ≤ ack 5 (g + 99) := ⟨65536 + g, Nat.le_add_right _ _,
    Nat.le_add_left _ _, (aux_le_lem_7292 (aux_le_lem_10603 g) 4).trans (ack_le_ack le_rfl (by omega))⟩
  have aux_sym_3308 : ∀ a, 0 < a → a ≤ E 4 R → a ∣ M := fun a h0 h => (Nat.dvd_factorial h0 (h.trans hA)).trans hd
  have h_step_35330 : E 4 R ≤ M := hA.trans ((Nat.self_le_factorial _).trans (Nat.le_of_dvd hM hd))
  have bM : aux_sym_6058 M := (hR.E 4).mono h_step_35330
  have aux_sym_3479 : g ≤ M := (aux_sym_8093 4 hg).trans h_step_35330
  have aux_sym_6612 := aux_lt_lem_743 g
  have r1 := aux_lem_17724 hR hg
  have h_step_12556 : aux_sym_27 g ≤ M := le_trans (by omega) ((up r1).trans h_step_35330)
  have h_step_10505 : ∀ n, n ≤ E 1 R → aux_sym_649 g n * auxDef_13846 g ∣ M := fun n hn => aux_sym_3308 _ (Nat.mul_pos (aux_lt_lem_1157 g n) (aux_lt_lem_1270 g))
    (up (j := 2) (aux_eq_lem_9873 1 1 R ▸ aux_le_lem_6310 (hR.E 1) (aux_sym_8093 1 hg) (by omega) hn))
  obtain ⟨aux_sym_5663, aux_sym_8407, aux_sym_7769⟩ := hbase g (aux_sym_27 g) M aux_sym_6612 hM ((dvd_mul_right _ _).trans (h_step_10505 _ (by omega)))
  obtain ⟨-, h_step_40029, -⟩ := hbase g (8 * aux_sym_27 g) M (by omega) hM ((dvd_mul_right _ _).trans (h_step_10505 _ r1))
  have c0 : (0 : ℝ) < 1 / aux_sym_27 g := by positivity
  rw [show (1 : ℝ) / ((8 * aux_sym_27 g : ℕ) : ℝ) = 1 / aux_sym_27 g / 8 by push_cast; ring] at h_step_40029
  have hL : AuxNs5727 g M (aux_sym_1465 g M) := ⟨hM, aux_sym_5663, _, _, _, by positivity, by linarith, by positivity,
    fun τ hτ => ((h_step_23599 g).1 τ hτ).imp fun γ h => (h_step_23599 g).2 _ h, aux_lem_22858 g _ c0, h_step_40029⟩
  have s1 := (aux_sym_2965 g).2 M hM (aux_sym_3308 _ (aux_sym_2965 g).1 (aux_le_lem_9424 aux_lem_17254 hR hg (aux_le_lem_107 hR)))
  have s2 := aux_lem_27392 aux_lem_17254 bM aux_sym_3479 le_rfl (aux_le_lem_107 bM)
  have aux_sym_1323 := (hrel g).2 M hM (aux_sym_3308 _ (hrel g).1 (up (aux_le_lem_5724 hR hg)))
  have aux_sym_1492 : rel g M ≤ E 20 M := up (aux_sym_7796 bM aux_sym_3479 le_rfl)
  have e1 : aux_decl_456 g (aux_sym_27 g) ≤ E 20 M := up (aux_le_lem_8520 bM aux_sym_3479 h_step_12556)
  have aux_sym_7098 : finsetSumDef_77 AuxNs4386.size g M ≤ E 20 M := up s2.1
  have aux_sym_9858 : finsetSumDef_97 AuxNs4386.size g ≤ E 20 M := up s2.2
  have h1 : M ≤ E 20 M := aux_le_lem_6896 20 M
  have h2 : M ^ (2 * g) ≤ E 20 M := up (aux_sym_7602 bM aux_sym_3479 le_rfl).2
  generalize E 20 M = b at aux_sym_1492 e1 aux_sym_7098 aux_sym_9858 h1 h2 ⊢
  generalize finsetSumDef_77 AuxNs4386.size g M = A at s1 aux_sym_7098
  generalize finsetSumDef_97 AuxNs4386.size g = B at s1 aux_sym_9858
  have e0 : (0 : ℝ) < aux_decl_456 g (aux_sym_27 g) := Nat.cast_pos.2 (by unfold aux_decl_456; positivity)
  have e2 : (aux_decl_456 g (aux_sym_27 g) : ℝ) ≤ b := Nat.cast_le.2 e1
  have aux_sym_7858 : 1 / (b : ℝ) ≤ 1 / aux_decl_456 g (aux_sym_27 g) := one_div_le_one_div_of_le e0 e2
  refine ⟨(up (aux_sym_7602 hR hg hg).1).trans h_step_35330, ⟨h1, h2⟩, aux_sym_3308 64 (by norm_num) (le_trans (by norm_num) (hR.E 4)), hL,
    AuxNs6879.of_ring_hom_complex_lem_74 l1 aux_sym_1247 (fun L h h' => ?_) (hconj g) hM (h_step_10505 1 (by omega)), aux_sym_5475.of_finset_lem_340 aux_sym_4350 aux_sym_9967 aux_sym_9222 conn aux_sym_6696 hL,
    ⟨(h_step_23599 g).1, (h_step_23599 g).2, h_step_12556.trans h1⟩, aux_sym_8407, fun τ hτ => ?_, fun τ k _ c₀ y aux_sym_5336 aux_sym_5555 aux_sym_3657 => ?_, fun c => ?_,
    fun e c => ?_⟩
  · obtain ⟨aux_sym_5336, aux_sym_5555, -⟩ := hbase g 1 L one_pos h h'
    rw [Nat.cast_one, div_one] at aux_sym_5555
    exact ⟨aux_sym_5336, _, aux_sym_5555⟩
  · obtain ⟨⟨i, aux_sym_5336⟩, aux_sym_5555, aux_sym_3657⟩ := aux_sym_7769 τ hτ
    refine ⟨⟨i, aux_sym_7858.trans aux_sym_5336⟩, fun i => (aux_sym_5555 i).trans e2, fun T hT => (aux_sym_3657 T hT).trans ?_⟩
    exact mul_le_mul e2 (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right aux_sym_7858
      (Finset.sum_nonneg fun i _ => c0.le.trans (hτ.2.1 i))))) (Real.exp_pos _).le (Nat.cast_nonneg _)
  · refine (s1 τ k c₀ y aux_sym_5336 aux_sym_5555 aux_sym_3657).trans (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 aux_sym_7098)
      (pow_le_pow_right₀ (Nat.one_le_cast.2 Module.finrank_pos) aux_sym_9858) (by positivity) (Nat.cast_nonneg _)) ?_)
    exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k)))
  · obtain ⟨P, p0, aux_sym_6886, aux_sym_2167⟩ := aux_sym_1323.1 c
    exact ⟨P, p0, aux_sym_6886.mono aux_sym_1492 (pow_le_pow_right₀ one_le_two aux_sym_1492), fun τ hτ s => aux_sym_2167 s τ hτ⟩
  · obtain ⟨P, p0, aux_sym_6886, aux_sym_2167⟩ := aux_sym_1323.2 e c
    have hi : Function.Injective (algebraMap ℤ ℂ) := RingHom.injective_int _
    refine ⟨MvPolynomial.map (algebraMap ℤ ℂ) P, fun h => p0 (MvPolynomial.map_injective _ hi (h.trans (map_zero _).symm)),
      le_trans ?_ ((p1 _ P _ _ aux_sym_6886).1.trans aux_sym_1492), fun τ hτ s => ?_⟩
    · exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
    · rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, aux_sym_1573, ← det_transpose]
      exact aux_sym_2167 s τ hτ

end aux_sym_3620.G
