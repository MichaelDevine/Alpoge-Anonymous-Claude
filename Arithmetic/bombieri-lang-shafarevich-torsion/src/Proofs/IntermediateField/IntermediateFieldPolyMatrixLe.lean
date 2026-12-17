import Proofs.Matrix.MatrixTraceFinrank10
import Proofs.General.AuxLemmas346

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P
open aux_sym_9078 aux_sym_9078.aux_sym_7320 AuxNs4663 Matrix Complex IntermediateField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem IntermediateFieldPolyNs7.aux_sym_110 (aux_sym_421 : AuxNs6370) {g M R₀ : ℕ} (hR : aux_sym_3620.aux_sym_6058 R₀) (hκ : g ≤ R₀) (aux_sym_6827 : aux_sym_3620.AuxNs6837 g M R₀) (lt : aux_sym_3620.AuxNs1367 g M R₀)
    (ht : aux_sym_3620.AuxNs4246 g M R₀) : ∃ b ≤ aux_sym_3620.E 2 R₀, ∀ (τ : aux_sym_3628 g) k, AuxStruct101 M k τ →
      ∃ N, AuxStruct232 τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
  have key : ∀ r : ℕ, ∃ b : ℕ, b ≤ aux_sym_3620.aux_sym_8248 (99 * r) R₀ ∧ ∀ (τ : aux_sym_3628 g) k, AuxStruct101 M k τ → Module.finrank ℚ (aux_decl_364 τ) < r →
      ∃ N, AuxStruct232 τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, Nat.zero_le _, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, β, ih⟩ := ih
      obtain ⟨a, aux_sym_10896⟩ : ∃ a, a = ((1 + R₀ + 1 + 1 + 1) * R₀ +
        (R₀ + (1 + (R₀ + 1 + 1) * R₀ + 1 + 1) * b + 1 + 1 + 1) * R₀) := ⟨_, rfl⟩
      have hb := le_of_log_lem_31 a
      refine ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, aux_sym_3620.aux_le_lem_5926 hR (by
        rw [aux_sym_10896]; have := aux_sym_3620.aux_le_lem_8309 (99 * r) R₀; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373), fun τ k hk hr => ?_⟩
      clear β
      have e := (aux_sym_421 g τ hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht τ k _ hk hN
      have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨𝔫, X, n0, aux_sym_10535, nm, nn, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := aux_sym_6827 τ k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((aux_le_lem_1669 (by positivity)
          (aux_le_lem_4116 p2 (aux_le_lem_4116 p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨τ₁, k₁, i₁, d₁, r₁, up⟩ := lt τ k 𝔫 X hk ((aux_sym_421 g τ hk.1).2.2.2.2 𝔫 aux_sym_10535 nm nn) nm n0 nd
        obtain ⟨N₁, c1, aux_sym_8407⟩ := ih τ₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (Module.finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (R₀ + 1 + 1) * R₀) := by
          refine (show _ ≤ (Module.finrank ℚ k : ℝ) * (X + 2) ^ R₀ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (aux_le_lem_1669 (by positivity) (aux_le_lem_4116 p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (Module.finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast aux_sym_8407).trans
          (aux_le_lem_1669 (by positivity) (aux_le_lem_4116 p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ R₀ by exact_mod_cast hN').trans ((aux_le_lem_1669 (by positivity)
          (aux_le_lem_4116 p2 (aux_le_lem_4116 p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, β, key⟩ := key (Module.finrank ℚ (AuxNs196 g ℚ) + 1)
  replace β := β.trans (aux_sym_3620.aux_le_lem_3425 (aux_sym_3620.aux_sym_10407 hR (by
    simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373)))
  exact ⟨b, β, fun τ k hk => key τ k hk (Nat.lt_succ_of_le (Submodule.finrank_le (aux_decl_364 τ).toSubmodule))⟩

open aux_sym_3620 in
theorem aux_sym_7266 (num : AuxNs1720) : auxDef_12990 := by
  intro g R k τ s f o
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := s.2 g le_rfl
  have hM : 0 < aux_sym_5807 g := Nat.factorial_pos _
  have aux_sym_1573 := aux_lem_2971 g _ hM dvd_rfl
  have aux_sym_2730 : E 80 (E 20 (aux_sym_5807 g)) ≤ R := by
    rw [aux_eq_lem_9873]
    exact ((aux_le_lem_7764 (lt_ack_right 5 _).le _).trans (ack_le_ack le_rfl (by norm_num))).trans aux_sym_1323
  clear aux_sym_1323
  generalize aux_sym_5807 g = M at hM aux_sym_1573 aux_sym_2730
  generalize E 20 M = b at aux_sym_1573 aux_sym_2730
  have aux_sym_8675 := aux_sym_1573.aux_sym_7269
  obtain ⟨e1, e2⟩ := aux_lem_21747 J.aux_lem_28558 aux_lem_7167 g M b aux_sym_1573
  have lv : aux_sym_6091.AuxNs34 g M := ⟨dvd_trans ⟨4, rfl⟩ aux_sym_1573.dvd, ⟨_, aux_sym_1573.aux_sym_5190, J.aux_sym_6055 g M hM⟩, aux_sym_1573.aux_sym_7594, _, e1⟩
  have h := J.aux_sym_1982 g M _ lv ⟨aux_sym_1573.mono (aux_le_lem_6896 30 b), e1, (aux_sym_5108.eqn (aux_lem_27176 ⟨⟩) aux_sym_5108.cut g M b aux_sym_1573 lv).mono (up le_rfl)⟩
  rw [aux_eq_lem_9873] at h
  obtain ⟨β, hβ, key⟩ := IntermediateFieldPolyNs7.aux_sym_110 (aux_lem_19880 ⟨⟩) (aux_sym_8675.E _) (aux_sym_8093 _ aux_sym_1573.aux_sym_1786) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [aux_eq_lem_9873] at hβ
  replace hβ : β ≤ R := (up hβ).trans aux_sym_2730
  obtain ⟨C, hC, aux_sym_8421⟩ := T.aux_lem_29138 aux_lem_15994 (aux_lem_27532 ⟨⟩) (aux_sym_10276.aux_sym_2568 aux_sym_10276.aux_sym_9197) g M _ _ aux_sym_1573.base hM b aux_sym_8675 aux_sym_1573.le.1 aux_sym_1573.le.2
  have aux_sym_4986 : 8 * M ^ 2 * C ≤ R := le_trans (up (aux_sym_302 (k := 1) aux_sym_8675
    (Le.mul (Le.mul Le.aux_sym_373 (Le.pow (Le.aux_decl_256 (aux_sym_8093 1 aux_sym_1573.le.1)) Le.aux_sym_373)) (Le.aux_decl_256 hC)))) aux_sym_2730
  clear aux_sym_2730 h e1 e2 hC
  have pr := aux_lem_5273 hM
  have aux_sym_2279 : IsIntegral ℚ _ := (pr.isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional aux_sym_2279
  have aux_sym_9322 : Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ ≤ 8 * M ^ 2 := by
    rw [adjoin.finrank aux_sym_2279, ← Polynomial.cyclotomic_eq_minpoly_rat pr (by positivity), Polynomial.natDegree_cyclotomic]
    exact Nat.totient_le _
  obtain ⟨k₁, a, d₁⟩ := aux_sym_8421 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance
    (le_sup_left (b := k) (mem_adjoin_simple_self _ _)) fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := o.2 σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  have d₂ : Module.finrank ℚ k₁ ≤ aux_sym_9569 1 R (Module.finrank ℚ k) := by
    refine le_trans ?_ ((num.2.1 0 R _ s.1).2.2 R le_rfl).1
    rw [Finset.card_singleton, mul_one] at d₁
    refine (d₁.trans (Nat.mul_le_mul_right _ ((finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ aux_sym_9322)))).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (aux_sym_4986.trans ((Nat.le_mul_self R).trans (Nat.lt_pow_self (by norm_num)).le))
  obtain ⟨N, cN, hN⟩ := key τ k₁ a
  replace hN : N ≤ aux_sym_9569 2 R (Module.finrank ℚ k) := (hN.trans (Nat.pow_le_pow_right (by omega) hβ)).trans
    (num.1 0 1 2 R _ _ s.1 (by omega) (by omega) d₂)
  obtain ⟨γ, hγ⟩ := aux_sym_1573.red.1 τ o.1
  have aux_sym_3555 := aux_sym_1573.red.2.1 _ hγ
  obtain ⟨𝔥, a1, a2⟩ := (aux_lem_20024 ⟨⟩ g γ τ).1 N cN
  have aux_sym_5381 : (0 : ℝ) < aux_sym_9078.N.aux_sym_27 g := by exact_mod_cast aux_sym_9078.N.aux_lt_lem_743 g
  obtain ⟨κ, hκ, aux_sym_4651⟩ := aux_lem_1362 aux_lem_3471 aux_lem_31111 g _ (one_div_pos.2 aux_sym_5381) R s.1 (by omega)
    (by rw [one_div, inv_inv]; exact_mod_cast aux_sym_1492)
  have l : (N + 2) ^ κ ≤ aux_sym_9569 16 R (Module.finrank ℚ k) := (Nat.pow_le_pow_right (by omega) hκ).trans
    (num.1 13 2 16 R _ _ s.1 (by omega) (by omega) hN)
  refine ⟨γ, 𝔥, aux_sym_3555, a1, fun x m => Submodule.span_mono ?_
    ((aux_sym_4651 𝔥 _ ((aux_lem_25793 g _).2.1 𝔥 a1.1).1).1 N aux_sym_3555 a2 m)⟩
  rintro y ⟨aux_sym_2778, z, y2, h_step_28263⟩
  exact ⟨aux_sym_2778, z, y2, fun i j => (h_step_28263 i j).trans (by exact_mod_cast l)⟩

end aux_sym_9716.P
