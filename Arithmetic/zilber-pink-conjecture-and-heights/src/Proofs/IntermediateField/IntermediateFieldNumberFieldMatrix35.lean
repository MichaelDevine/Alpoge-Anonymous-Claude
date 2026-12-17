import Proofs.NumberField.NumberFieldMatrixTrace8
import Proofs.Matrix.MatrixFinrankSubmodule8
import Proofs.Matrix.MatrixComplexFinsetNeZero3
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixLe4
set_option autoImplicit false
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option pp.maxSteps 60
section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_9078 aux_sym_9078.aux_sym_7320
open aux_sym_2832.aux_sym_7288 (complexDef_631 aux_sym_9507 aux_sym_638 aux_decl_224 matrixComplexDef_29)
open aux_sym_2859 (aux_sym_165 aux_sym_529 aux_sym_53 aux_sym_1065)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem aux_lem_9922 (aux_sym_9989 : aux_sym_3620.matrixDetTraceDef_7) : aux_sym_2859.intermediateFieldMatrixFinrankDef :=
  have h := aux_sym_10276
  have c2 := h.aux_sym_6985 h.hA1
  aux_sym_2859.aux_lem_16636 h.aux_sym_9176 aux_sym_2859.Z.aux_lem_9389 aux_lem_14256 aux_sym_9989 (h.aux_sym_2947 h.aux_sym_1621 h.hR1) (aux_sym_2859.aux_lem_15840 (aux_sym_2859.aux_lem_15437 h.hA1 (h.aux_sym_2752 h.hA1 (h.aux_sym_5044 h.hA2)
    (h.aux_sym_4132 h.hB1 h.aux_sym_4104 h.aux_sym_8842 h.aux_sym_5852) h.aux_sym_9197 c2 (h.aux_sym_9870 h.aux_sym_9176 c2) h.aux_sym_9118) (h.aux_sym_8179 h.hA1 (h.aux_sym_1810 h.aux_sym_9466)) (h.aux_sym_6041 h.hA1)) h.aux_sym_1621)
    (aux_sym_2859.aux_lem_24671 h.aux_sym_1621 h.hR1)
theorem aux_lem_13181 (f : Frame) (aux_sym_9989 : aux_sym_3620.matrixDetTraceDef_7) : finrankDef_31 := by
  intro g M R₀ G
  have aux_sym_10256 := f.aux_sym_3885
  have aux_sym_5655 := f.aux_sym_6765
  have aux_sym_3693 := aux_lem_29330 f
  have d0 := aux_sym_2859.aux_decl_271
  have d3 := aux_sym_2859.D.aux_lem_570
  have g2 := aux_decl_48 f.aux_sym_9303 f.aux_sym_9185 aux_sym_2859.aux_sym_1305
  have aux_sym_8244 := aux_sym_8244 aux_sym_5655 f.aux_sym_9489 aux_sym_3693
  have aux_sym_421 := aux_lem_11971 f
  obtain ⟨hB₀, β⟩ := aux_sym_3620.aux_le_lem_4219 G
  obtain ⟨c, -, -, aux_sym_4538, c0, h_step_50625, B, -⟩ := aux_sym_3620.norm_exp_le_lem_11 G
  have hM := G.aux_sym_5190.1
  have g1 := exists_of_ring_hom_complex_lem_8 f.aux_sym_5366 aux_sym_3693 (aux_sym_2859.aux_decl_742 aux_sym_2859.aux_lem_1878) hM G.aux_sym_5190.2.1 B G.aux_sym_7594
  have aux_sym_1654 := aux_lem_13606 g M R₀ G
  rw [← aux_sym_4538] at aux_sym_1654 ⊢
  clear B
  obtain ⟨m, rfl⟩ := G.aux_sym_5190.2.1
  obtain ⟨κ, h_step_39726, aux_sym_4651⟩ := aux_lem_1362 aux_sym_10256 (aux_lem_32967 f.aux_sym_9303 aux_sym_10256) g c c0 R₀ hB₀ β h_step_50625
  obtain ⟨a, h_step_6302, aux_sym_6595⟩ := aux_lem_9922 aux_sym_9989 (aux_sym_6975 g) _ (hB₀.E 1) (aux_sym_3620.aux_sym_1244 hB₀ β)
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_6302
  obtain ⟨c', h_step_31205, c1, aux_sym_9858⟩ := aux_lem_20946 g c c0 R₀ hB₀ β h_step_50625
  obtain ⟨C, aux_sym_2158⟩ : ∃ C : ℝ, C = aux_sym_3620.E 4 R₀ := ⟨_, rfl⟩
  obtain ⟨n, h_step_55954, hn⟩ : ∃ n : ℕ, n ≤ aux_sym_3620.E 5 R₀ ∧ |C| + 1 / c' ≤ n := ⟨aux_sym_3620.E 4 R₀ + aux_sym_3620.E 2 R₀,
    aux_sym_3620.aux_sym_302 (k := 4) hB₀ ((aux_sym_3620.Le.aux_decl_256 le_rfl).add (aux_sym_3620.Le.aux_decl_28 le_rfl (by decide))), by
      rw [aux_sym_2158, Nat.abs_cast, one_div, Nat.cast_add]; exact add_le_add le_rfl h_step_31205⟩
  rw [← aux_sym_2158] at aux_sym_1654
  obtain ⟨e, h_step_25527, he⟩ := aux_sym_2723.aux_lem_29 (k := 13) hB₀ (f := fun x => n * x ^ 2 + g * (n + n * x ^ 2) + (x + (g + Fintype.card (aux_sym_6975 g)) + n * x ^ 2 + 2) ^ a +
    ((x + (g + Fintype.card (aux_sym_6975 g)) + n * x ^ 2 + 2) ^ a + 2) ^ κ) (by repeat' first | (with_reducible first | exact aux_sym_2832.aux_sym_2723.aux_decl_6 | apply aux_sym_2832.aux_sym_2723.const | apply aux_sym_2832.aux_sym_2723.add | apply aux_sym_2832.aux_sym_2723.mul | apply aux_sym_2832.aux_sym_2723.pow) | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54 | apply aux_sym_3620.Le.aux_sym_53))
  refine ⟨2 * e, (aux_sym_3620.aux_sym_302 (k := 14) hB₀ (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54 | apply aux_sym_3620.Le.aux_sym_53))), ?_⟩
  clear β h_step_50625 h_step_39726 h_step_6302 h_step_31205 h_step_55954 h_step_25527 hB₀ aux_sym_2158 aux_sym_4538 G
  intro τ k η hr hk hh
  have aux_sym_5952 := aux_sym_1654 τ k η hr hk hh
  obtain ⟨aux_sym_5940, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (aux_sym_421 g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (aux_sym_10256 g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (aux_sym_3693 g).2 τ hk.1
  have := hk.2.1
  have m0 : 0 < m := by omega
  have hI : I ∈ k := aux_lem_4512 m0 ▸ pow_mem hk.2.2.1 _
  have D := d3 _ _ _ _ g k η ((d0 _ _ _ _ s s0).1 T) ((d0 _ _ (-aux_sym_822 τ) _ s s0).2.1 g (aux_decl_328 g τ hk.1)) hI aux_sym_5940 (fun c => by
    have : (s • aux_sym_7320.auxDef_4665 τ) (aux_sym_2859.aux_sym_8482 c) = s * aux_sym_9136 (4 * m) τ fun i => ⟨c i * (2 * m), by
        have := (c i).2
        nlinarith⟩ := by
      rw [aux_sym_9136, ← val, Pi.smul_apply, smul_eq_mul]
      congr 2
      ext i
      have : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
      simp only [aux_sym_2859.aux_sym_8482]
      push_cast
      field_simp
      ring
    rw [this]
    exact hs _)
  have t0 : (2 : ℂ) ^ g ≠ 0 := pow_ne_zero _ two_ne_zero
  have h_step_42966 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η + 1 := by positivity
  obtain ⟨S, N, hN, bN⟩ := aux_sym_6595 _ _ _ k _ (|C| * ((Module.finrank ℚ k + 1) * η + 1)) 𝔩 q
    ((d0 _ _ _ _ _ t0).1 ((d0 _ _ _ _ s s0).1 T)) D (aux_sym_3693 g).1 (by positivity)
    (fun i j => by
      rw [Matrix.neg_apply, abs_neg]
      exact (aux_sym_5952 i j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) x0))
    (fun A hA => ((aux_sym_5655 g 𝔩 τ).2 hl.1).2.1 A hA)
    (fun x hx 𝔪 h => sInf_le (s := {𝔥 : Lie g | aux_sym_822 τ ∈ aux_sym_4713 𝔥}) (neg_mem_iff.1 h) (hl.2.1 hx)) hq
    ((d0 _ _ (-aux_sym_822 τ) _ _ t0).2.2 _ _ ((d0 _ _ (-aux_sym_822 τ) _ s s0).2.2 _ _ fun σ hσ N aux_sym_3759 => by
      obtain ⟨u, mk, h4⟩ := g1 τ k σ hk hσ
      have aux_sym_3308 : (N : ℤ) ∣ ((2 * N ^ 2 : ℕ) : ℤ) := ⟨2 * N, by push_cast; ring⟩
      refine ⟨_, (aux_sym_8244 g σ τ u N mk aux_sym_3759).1, fun ψ h i j => aux_sym_3308.trans (g2 g σ τ u mk h4 _ (by positivity) ψ h i j),
        fun x hx => ?_⟩
      exact ((aux_sym_8244 g σ τ u _ mk (by positivity)).2 𝔩 hl x hx).imp fun y h => ⟨h.1, fun i j => aux_sym_3308.trans (h.2 i j)⟩))
  replace he := (he (Module.finrank ℚ k + η + 1) (by positivity)).trans (aux_le_lem_1669 (by positivity)
    (show _ ≤ (Module.finrank ℚ k + η + 2) ^ 2 by nlinarith) e)
  have aux_sym_3582 := Nat.le_ceil (Module.finrank ℚ k + η + 1)
  push_cast at he
  generalize (⌈Module.finrank ℚ k + η + 1⌉₊ : ℝ) = x at he aux_sym_3582
  have x1 : 0 ≤ x := by linarith
  have i0 : 0 < 1 / c' := by positivity
  have aux_sym_8407 : |C| * ((Module.finrank ℚ k + 1) * η + 1) ≤ n * x ^ 2 :=
    mul_le_mul (by linarith) (by nlinarith) x0 (Nat.cast_nonneg _)
  have aux_sym_6691 := pow_le_pow_left₀ (by positivity) (show Module.finrank ℚ k + (η + g + Fintype.card (aux_sym_6975 g)) +
    |C| * ((Module.finrank ℚ k + 1) * η + 1) + 2 ≤ x + (g + Fintype.card (aux_sym_6975 g)) + n * x ^ 2 + 2 by linarith) a
  have aux_sym_5404 := pow_le_pow_left₀ (by positivity) (add_le_add_left (bN.trans aux_sym_6691) 2) κ
  replace aux_sym_5952 := fun i j => (aux_sym_5952 i j).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) x0).trans aux_sym_8407)
  have aux_sym_9087 : sumDef_219 τ ≤ g * (n + n * x ^ 2) := (Finset.sum_le_card_nsmul _ _ (n + n * x ^ 2) fun i _ => by
    have h : |aux_sym_822 τ (.inl i) (.inr i) + (τ i i).im| ≤ 1 / c' := (le_div_iff₀' c1).2 ((aux_sym_9858 τ hr).2 (.inl i) (.inr i))
    linarith [(abs_le.1 h).2, (abs_le.1 (aux_sym_5952 (.inl i) (.inr i))).1, abs_nonneg C]).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have p1 : 0 ≤ n * x ^ 2 := by positivity
  have p2 : 0 ≤ g * (n + n * x ^ 2) := by positivity
  have aux_sym_838 : 0 ≤ (x + (g + Fintype.card (aux_sym_6975 g)) + n * x ^ 2 + 2) ^ a := by positivity
  have aux_sym_2364 : 0 ≤ ((x + (g + Fintype.card (aux_sym_6975 g)) + n * x ^ 2 + 2) ^ a + 2) ^ κ := by positivity
  exact ⟨fun i j => by linarith [aux_sym_5952 i j], by linarith, aux_lem_30828 S (by linarith), 𝔩, hl,
    aux_lem_30828 ((aux_sym_4651 𝔩 τ hl.1.1).1 N hr hN) (by linarith)⟩
theorem aux_lem_10923 (aux_sym_6438 : ringHomComplexDef_24) (aux_sym_1247 : AuxNs459) (d : auxDef_7556) {g M : ℕ} (aux_sym_1573 : aux_sym_6662.AuxStruct77 g M) : ∀ (τ : aux_sym_3628 g) k σ, AuxStruct101 M k τ →
    aux_sym_4831 k σ → ∃ u, AuxNs1714 σ τ τ u ∧ AuxNs1940 (2 * M) (u (2 * M)) 1 := by
  have c2 := aux_sym_2859.aux_decl_742 aux_sym_2859.aux_lem_1878
  obtain ⟨_, 𝒯, ⟨hM, aux_sym_3185, -⟩, -, B, -, a1⟩ := aux_sym_1573
  intro τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast aux_lem_30912 (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (aux_lem_14276 hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), eq_of_complex_lem_463] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : aux_sym_9078.AuxNs1940 (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, h_step_15108, h⟩ := mk.val
  replace h : ∀ c, σ (aux_sym_9136 M τ c) = κ * aux_sym_9136 M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [aux_eq_lem_9178] at p
    rw [aux_eq_lem_16537 d hk.1, aux_eq_lem_16537 d mk.tgt, ← aux_eq_lem_11814 d hk.1, h M _ (by positivity) dvd_rfl, aux_eq_lem_11814 d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := aux_sym_2859.aux_sym_4059.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, aux_sym_2859.aux_sym_27, aux_sym_2859.aux_sym_27, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, aux_sym_8380⟩ := B.aux_sym_4076 τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 aux_sym_8380 c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * aux_sym_9136 M τ c₀ / σ (aux_sym_9136 M τ c₀), div_ne_zero (mul_ne_zero h_step_15108 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [aux_sym_177, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have h_step_30728 := (B.aux_sym_6874 γ hγ).imp (aux_sym_7137 (aux_sym_3185.mul_left 2)) (aux_sym_7137 (aux_sym_3185.mul_left 2))
  have aux_sym_5663 : 2 * M ∣ 2 * M ^ 2 := ⟨M, by ring⟩
  have u4 := (aux_iff_lem_503.1 (mk.aux_sym_6375 _ _ (by positivity) aux_sym_5663)).trans (aux_iff_lem_503.1 (aux_sym_7137 aux_sym_5663 u1))
  have mk' := (aux_sym_6438 g).1 σ _ _ _ _ _ _ mk ((aux_sym_6438 g).2 γ τ' mk.tgt h_step_30728)
  obtain h | h := B.aux_sym_6874 γ hγ
  · exact ⟨_, mk', by simpa only [aux_iff_lem_503, map_mul, u4, map_one, mul_one] using h⟩
  · have := (aux_sym_6438 g).2 ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ _ hk.1 (.inr fun _ _ => by simp)
    rw [(aux_sym_1247 g).1 (-1), show aux_sym_345 (-1 : AuxNs196 g ℤ) = -1 from (aux_sym_2859.eq_of_matrix_lem_278 1).trans (congrArg _ aux_sym_2859.aux_sym_1308),
      ((aux_sym_1247 g).2.2.1 _).2] at this
    exact ⟨_, (aux_sym_6438 g).1 σ _ _ _ _ _ _ mk' this, by
      simp only [aux_iff_lem_503, map_mul, u4, map_one, mul_one, aux_iff_lem_503.1 h, map_neg, neg_mul_neg]⟩
end aux_sym_2832.aux_sym_2594
end
section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_9078 aux_sym_9078.aux_sym_7320
open aux_sym_2832.aux_sym_7288 (complexDef_631 aux_sym_9507 aux_sym_638 aux_decl_224 matrixComplexDef_29)
open aux_sym_2859 (aux_sym_165 aux_sym_529 aux_sym_53 aux_sym_1065)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem aux_lem_7651 : Ext → auxDef_5569 := by
  intro ⟨f, _, _, aux_sym_2765, _, b, aux_sym_7594⟩ g M aux_sym_1573 aux_sym_8178 R₀ hB₀ β β'
  have d := aux_lem_29330 f
  have g1 := aux_lem_10923 f.aux_sym_5366 f.hL2 d aux_sym_1573
  have g2 := aux_lem_10923 f.aux_sym_5366 f.hL2 d aux_sym_8178
  obtain ⟨_, _, ⟨hM, aux_sym_3185, -⟩, -, -, -, -⟩ := aux_sym_1573
  obtain ⟨_, 𝒯, -, -, B, -, -⟩ := aux_sym_8178
  obtain ⟨C, h_step_39726, aux_sym_8421⟩ := T.aux_lem_29138 f.hL2 d (aux_sym_2859.aux_decl_182 aux_sym_2859.aux_lem_16067) g _ _ 𝒯 B (by positivity) _ (hB₀.E 1) (aux_sym_3620.aux_sym_302 (k := 0) hB₀ (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54 | apply aux_sym_3620.Le.aux_sym_53))) (aux_sym_3620.aux_sym_302 (k := 0) hB₀ (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54 | apply aux_sym_3620.Le.aux_sym_53)))
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_39726
  refine ⟨8 * (M ^ 2) ^ 2 * C, (aux_sym_3620.aux_sym_302 (k := 2) hB₀ (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54 | apply aux_sym_3620.Le.aux_sym_53))), fun τ k hk => ?_⟩
  clear β β' h_step_39726 hB₀
  have := hk.2.1
  obtain ⟨k₀, _, le, hz, d0⟩ := finrank_le_lem_22 k (n := 8 * (M ^ 2) ^ 2) (by positivity)
  obtain ⟨k₁, h1, d1⟩ := aux_sym_8421 τ k₀ {τ} inferInstance (by exact_mod_cast hz) fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk fun a ha => hσ a (le ha)
    exact ⟨τ, u, 1, mk, Finset.mem_singleton.2 (((f.hL2 g).1 _ _).trans ((congrArg (complexDef_601 · τ) aux_sym_2859.aux_sym_1308).trans
      ((f.hL2 g).2.2.1 τ).1))⟩
  have := h1.2.1
  refine ⟨k ⊔ k₁, inferInstance, le_sup_left, (IntermediateField.finrank_sup_le _ _).trans ((Nat.mul_le_mul_left _
    (d1.trans (Nat.mul_le_mul_right _ d0))).trans_eq (by simp; ring)), fun r v k' le aux_sym_6589 σ hσ N aux_sym_3759 n => ?_⟩
  obtain ⟨u₀, mk₀, u1⟩ := g2 τ k₁ σ h1 fun a ha => hσ a (le (le_sup_right (a := k) ha))
  obtain ⟨m1, e1, e2, -⟩ := (aux_sym_2765.2.2.1 g r).2.1 τ hk.1 v 0 isSymm_zero
  obtain ⟨T', u, mk, aux_sym_7858, aux_sym_755, -⟩ := aux_sym_7594.1 g r σ _ τ u₀ m1 (e1.symm ▸ mk₀) 1 one_pos
  have H := fun N aux_sym_3759 n => aux_exists_lem_269 b.2.1 mk (N := N) aux_sym_3759 n
  simp only [e1, e2, aux_sym_7858, aux_sym_755] at H
  obtain ⟨aux_sym_5369, aux_sym_4354, -⟩ := b.1 g M hM (Dvd.dvd.trans ⟨2, rfl⟩ aux_sym_3185) τ hk.1
  have : ∀ j, ∃ l : aux_sym_6975 g → ℤ, (aux_sym_4028 T')ᵀ j = vᵀ j + aux_sym_529 l := fun j => by
    obtain ⟨c, h⟩ := H M hM (Pi.single j 1)
    obtain ⟨s, h⟩ := h M
    have e : ∀ v : aux_sym_2832.aux_sym_8656 g r ℝ, v *ᵥ aux_sym_529 (Pi.single j 1) = vᵀ j := fun v => funext fun i => by
      simp [mulVec, dotProduct, aux_sym_529, Pi.single_apply]
    rw [e, e, Int.cast_natCast, div_self (by positivity), one_smul, one_smul] at h
    replace h : ∀ a, σ (aux_sym_347 M τ (vᵀ j) a) = s * aux_sym_347 M τ ((aux_sym_4028 T')ᵀ j + aux_sym_529 c) a := fun a => by
      obtain ⟨m, hm⟩ := aux_sym_2859.aux_sym_4059.1 u1
      rw [aux_lem_30961, aux_lem_30961, aux_decl_224, aux_decl_224, h, aux_lem_20501 ((d g).2 τ hk.1).1 hM]
      ext i
      rw [hm, add_mulVec, smul_mulVec, one_mulVec, aux_sym_2859.aux_sym_27, aux_sym_2859.aux_sym_27, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
    obtain ⟨a, n0⟩ := Function.ne_iff.1 (aux_sym_5369 (vᵀ j))
    have n1 := (map_ne_zero σ).2 n0
    obtain ⟨l, hl⟩ := aux_sym_4354 ((aux_sym_4028 T')ᵀ j + aux_sym_529 c) (vᵀ j) ⟨s * aux_sym_347 M τ (vᵀ j) a / σ (aux_sym_347 M τ (vᵀ j) a),
      div_ne_zero (mul_ne_zero (left_ne_zero_of_mul (h a ▸ n1)) n0) n1, funext fun i => by
        have := hσ _ (aux_sym_6589 j i a)
        rw [← aux_lem_30961, map_div₀, h i, div_eq_div_iff n1 n0] at this
        rw [Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination -this⟩
    exact ⟨-(c + M • l), funext fun i => by rw [hl]; simp [aux_sym_529]⟩
  choose l hl using this
  obtain ⟨c, h⟩ := H N aux_sym_3759 n
  refine ⟨_, (of l)ᵀ *ᵥ n + c, ?_, fun a b => by
    simpa only [aux_sym_2832.aux_sym_2758, aux_sym_2859.aux_sym_2758, ofReal_div, ofReal_ofNat] using (aux_sym_8244 f.aux_sym_6765 f.aux_sym_9489 d g σ τ u₀ N mk₀ aux_sym_3759).1.2 a b⟩
  convert h using 7
  ext i
  simp [mulVec, dotProduct, aux_sym_529, show ∀ j, aux_sym_4028 T' i j = v i j + l j i from fun j => congrFun (hl j) i, add_mul,
    Finset.sum_add_distrib, add_assoc]
end aux_sym_2832.aux_sym_2594
end
section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_9078 aux_sym_9078.aux_sym_7320
open aux_sym_2832.aux_sym_7288 (complexDef_631 aux_sym_9507 aux_sym_638 aux_decl_224 matrixComplexDef_29 auxDef_6)
open aux_sym_2859 (aux_sym_165 aux_sym_529 aux_sym_53 aux_sym_1065)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem aux_lem_5678 : Ext → auxDef_6 → AuxNs474 → aux_sym_7288.matrixSubmoduleCardDef_3 → aux_sym_6067 → matrixSubmoduleCardDef → AuxNs189 → auxDef_4532 → numberFieldMatrixFinrankDef_15 → finrankDef_31 → auxDef_5569 → auxDef_12000 → auxDef_6336 := by
  intro ⟨f, aux_sym_2616, _, aux_sym_2765, _, b, _⟩ h0 h1 n1 aux_sym_10871 aux_sym_7739 pt dg aux_sym_1168 aux_sym_4847 gp c1 g M b₀ ⟨G, lo, aux_sym_1573, aux_sym_8178⟩ r R₀ h_step_6420 β'
  have hB₀ := (aux_sym_3620.aux_le_lem_4219 G).1.mono h_step_6420
  have h_step_28633 := (aux_sym_3620.aux_le_lem_4219 G).2.trans h_step_6420
  have h_step_41864 := G.le.1.trans h_step_6420
  obtain ⟨M0, aux_sym_3185, -⟩ := G.aux_sym_5190
  obtain ⟨e₁, h_step_39726, aux_sym_4847⟩ := aux_sym_4847 g M b₀ G
  replace h_step_39726 := h_step_39726.trans (aux_sym_3620.aux_le_lem_7464 15 h_step_6420)
  obtain ⟨C, h_step_6302, gp⟩ := gp g M aux_sym_1573 aux_sym_8178 R₀ hB₀ h_step_28633 h_step_41864
  obtain ⟨C₀, C0, h_step_7686, lo⟩ : ∃ C₀ : ℝ, 0 < C₀ ∧ C₀ ≤ R₀ ∧ ∀ τ : aux_sym_3628 g, AuxNs143 (1 / N.aux_sym_27 g) τ → ∀ y,
      Real.exp (-(C₀ * (1 + sumDef_219 τ))) ≤ ‖aux_sym_347 M τ y‖ ∧ ‖aux_sym_347 M τ y‖ ≤ C₀ :=
    ⟨b₀, Nat.cast_pos.2 (M0.trans_le G.le.1), Nat.cast_le.2 h_step_6420, lo⟩
  generalize (1 / N.aux_sym_27 g : ℝ) = c at aux_sym_4847 lo ⊢
  obtain ⟨m, e₂, h_step_31205, h_step_55954, aux_sym_7739⟩ := aux_sym_7739 (aux_sym_6975 g) _ (hB₀.E 1) (aux_sym_3620.aux_sym_302 (k := 0) hB₀ (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54 | apply aux_sym_3620.Le.aux_sym_53)))
  obtain ⟨e₃, h_step_25527, dg⟩ := dg (aux_sym_6975 g) _ (hB₀.E 1) (aux_sym_3620.aux_sym_302 (k := 0) hB₀ (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54 | apply aux_sym_3620.Le.aux_sym_53)))
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_31205 h_step_55954 h_step_25527
  obtain ⟨e₄, h_step_17182, aux_sym_1168⟩ := aux_sym_1168 (aux_sym_6975 g) M (m * r) aux_sym_3185 M0 _ (hB₀.E 4) (aux_sym_3620.aux_sym_302 (k := 3) hB₀ (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54 | apply aux_sym_3620.Le.aux_sym_53))) (aux_sym_3620.aux_sym_8093 _ h_step_41864) (aux_sym_3620.aux_sym_302 (k := 3) hB₀ (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54 | apply aux_sym_3620.Le.aux_sym_53)))
  obtain ⟨e₅, h_step_50722, c1⟩ := c1 g r m _ (hB₀.E 3) (aux_sym_3620.aux_sym_8093 _ h_step_28633) (aux_sym_3620.aux_sym_8093 _ β') h_step_31205
  obtain ⟨c₁, h_step_17264, n1⟩ := n1 (aux_sym_6975 g) M aux_sym_3185 M0 _ (hB₀.E 1) (aux_sym_3620.aux_sym_302 (k := 0) hB₀ (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54 | apply aux_sym_3620.Le.aux_sym_53))) (aux_sym_3620.aux_sym_8093 _ h_step_41864)
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_17182 h_step_50722 h_step_17264
  obtain ⟨A₀, h_step_22364, hA⟩ : ∃ A₀ : ℕ, A₀ ≤ aux_sym_3620.E 2 R₀ ∧ max C₀ c₁ ≤ A₀ := ⟨_, le_rfl, max_le (aux_sym_3620.aux_le_lem_179 2 h_step_7686) h_step_17264⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (x + x * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℕ, δ = fun x => (p x + 2) ^ e₂ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ, β = fun x => 2 * (2 * δ x ^ 2 * M) ^ 2 * (C * x ^ 2) * (2 * δ x ^ 2 * M + 2) ^ e₃ *
    (2 * δ x ^ 2 * M + 2) ^ e₃ := ⟨_, rfl⟩
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : ℕ → ℕ, Z = fun x => C * x ^ 2 * β x ^ Fintype.card (Fin (m * r)) + p x + 2 * (x + A₀ * (x + 1)) +
    (2 * δ x) ^ (2 * Fintype.card (aux_sym_6975 g)) + A₀ * (2 + p x) := ⟨_, rfl⟩
  obtain ⟨e, h_step_31829, he⟩ := aux_sym_2723.aux_sym_249 (k := 15) hB₀ (f := fun x => ((Z x + 2) ^ e₄ + δ x + 2) ^ e₅ + p x) (by
    subst aux_sym_5944 hβ hδ hp; beta_reduce; repeat' first | (with_reducible first | exact aux_sym_2832.aux_sym_2723.aux_decl_6 | apply aux_sym_2832.aux_sym_2723.const | apply aux_sym_2832.aux_sym_2723.add | apply aux_sym_2832.aux_sym_2723.mul | apply aux_sym_2832.aux_sym_2723.pow) | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54 | apply aux_sym_3620.Le.aux_sym_53))
  refine ⟨e, h_step_31829, fun T k X ⟨hT, hr, aux_sym_6589, _⟩ ⟨_, aux_sym_3939, aux_sym_10749, rk, dX, hX⟩ => ?_⟩
  clear β' h_step_28633 h_step_41864 h_step_7686 h_step_31829 h_step_39726 h_step_6302 h_step_31205 h_step_55954 h_step_25527 h_step_17182 h_step_50722 h_step_17264 h_step_22364 hB₀ aux_sym_1573 aux_sym_8178 G h_step_6420
  replace hp := congrFun hp X
  replace hδ := congrFun hδ X
  replace hβ := congrFun hβ X
  replace aux_sym_5944 := congrFun aux_sym_5944 X
  replace he := he X
  beta_reduce at hp hδ hβ aux_sym_5944 he
  generalize p X = p at *
  generalize δ X = δ at *
  generalize β X = β at *
  generalize Z X = Z at *
  have aux_sym_1112 : 2 ∣ M := Dvd.dvd.trans ⟨2, rfl⟩ aux_sym_3185
  have d := aux_lem_29330 f g
  have co := ((b.2.1 g r).1 T hT).2.2.2 M
  have ne := fun N aux_sym_3759 aux_sym_6544 y => aux_lem_30961 N _ y ▸ (b.1 g N aux_sym_3759 aux_sym_6544 _ hr.1).1 y
  simp only [aux_lem_30961] at co
  have z0 : ∀ v : aux_sym_2832.aux_sym_8656 g r ℝ, v *ᵥ aux_sym_529 0 = 0 := fun v => by simp [show aux_sym_529 (0 : Fin r → ℤ) = 0 from funext fun _ => Int.cast_zero]
  have aux_sym_7014 : ∀ (v : aux_sym_2832.aux_sym_8656 g r ℝ) j, v *ᵥ aux_sym_529 (Pi.single j 1) = vᵀ j := fun v j => funext fun i => by
    simp [mulVec, dotProduct, aux_sym_529, Pi.single_apply]
  have nu : aux_sym_9136 M (aux_sym_358 T) = aux_decl_224 (-J (Fin g) ℤ) (aux_sym_7320.auxDef_4665 (aux_sym_358 T)) M 0 := funext fun a => by
    rw [aux_eq_lem_16537 (aux_lem_29330 f) hr.1]
    simp [aux_decl_224, aux_sym_1065, aux_sym_165, aux_eq_lem_14222]
  have s0 := le_of_complex_lem_30 h0 h1 rk (ne M M0 aux_sym_1112 0) (fun a => (none, a)) one_ne_zero fun a => by rw [(co (none, a)).2, nu, mul_one]
  have aux_sym_7160 := fun j a => (co (some ⟨(j, j), le_rfl⟩, a)).1
  simp only [aux_eq_lem_16023] at aux_sym_7160
  have s1 := fun j => le_of_complex_lem_30 h0 h1 rk (ne M M0 aux_sym_1112 ((aux_sym_4028 T)ᵀ j)) (fun a => (some ⟨(j, j), le_rfl⟩, a)) (AuxNs6879.aux_ne_zero_lem_866 _) (aux_sym_7160 j)
  clear co aux_sym_7160 b aux_sym_2765 hT rk
  generalize aux_sym_358 T = τ at *
  generalize aux_sym_4028 T = v at *
  have hk : AuxStruct101 M k τ := ⟨hr.1, aux_sym_3939, aux_sym_10749, fun a b => by rw [aux_sym_177, nu]; exact s0.2.2 _ _⟩
  have T' := (d.2 τ hr.1).1
  have aux_sym_2679 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, 𝔩, hl, aux_sym_9087⟩ := aux_sym_4847 τ k _ hr hk (of_finrank_lem_5 h0 aux_sym_2616 hk (nu ▸ ne M M0 aux_sym_1112 0) dX (nu ▸ s0.2.1.trans hX))
  clear aux_sym_4847
  have aux_sym_5409 : (Module.finrank ℚ k + X * X + 2 : ℝ) ^ e₁ ≤ p := by
    rw [hp]
    push_cast
    gcongr
  obtain ⟨A, D, a1, a2⟩ := aux_sym_7739 _ _ p T'.aux_sym_5331 d.1 (Nat.cast_nonneg _) (aux_lem_30828 aux_sym_5404 aux_sym_5409)
  clear aux_sym_7739
  rw [show ((p : ℝ) + 2) ^ e₂ = δ by exact_mod_cast hδ.symm] at a1
  have h_step_40238 : ∀ l, D l ≤ δ := fun l => by exact_mod_cast (a1 l).2.1
  obtain ⟨k₁, _, l1, d1, gp⟩ := gp τ k hk
  replace d1 := d1.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.cast_le.1 dX) 2))
  have nz : aux_sym_1148 (aux_sym_7320.auxDef_4665 τ) := fun P => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (ne 2 two_pos dvd_rfl P)
    exact ⟨a, by convert right_ne_zero_of_mul ha using 3; ext i; simp [aux_sym_2859.aux_sym_8482, aux_sym_53]⟩
  replace pt := fun l P k => pt _ _ _ _ (A l) (D l) M P k T' nz (aux_sym_10871.2 g τ hr.1) (a1 l).1 M0 aux_sym_1112
  have aux_sym_3759 : ∀ l, 0 < 2 * D l ^ 2 * M := fun l => by have := (a1 l).1.1; positivity
  obtain ⟨k₂, _, aux_sym_1247, d2, r2⟩ := finrank_card_le_lem_2 k₁ (b := β) (P := fun (i : Fin (m * r)) K => aux_sym_9152 K (aux_decl_224 (-J (Fin g) ℤ) (aux_sym_7320.auxDef_4665 τ) M
      ((D i.divNat : ℝ)⁻¹ • toR (aux_sym_345 (aux_sym_4933 (A i.divNat))) *ᵥ vᵀ i.modNat))) fun i => by
    have G := fun K (le : k₁ ≤ K) σ hσ => gp r v K le (fun j a b => le (l1 ((s1 j).2.2 a b))) σ hσ _ (aux_sym_3759 i.divNat)
    obtain ⟨K₁, _, u1, aux_sym_2778, aux_sym_3055⟩ := finrank_le_lem_22 k₁ (n := 2 * (2 * D i.divNat ^ 2 * M) ^ 2) (by have := aux_sym_3759 i.divNat; positivity)
    have : NumberField K₁ := {}
    obtain ⟨K₂, _, aux_sym_8753, aux_sym_2416, y2⟩ := dg _ _ _ K₁ _ _ T' (aux_sym_3759 _) fun σ hσ => G K₁ u1 σ hσ (Pi.single i.modNat 1)
    have : NumberField K₂ := {}
    obtain ⟨K₃, _, aux_sym_10939, aux_sym_9490, h_step_28263⟩ := dg _ _ _ K₂ _ _ T' (aux_sym_3759 _) fun σ hσ => G K₂ (u1.trans aux_sym_8753) σ hσ 0
    rw [aux_sym_7014] at y2
    rw [z0] at h_step_28263
    refine ⟨K₃, inferInstance, aux_sym_9490.trans ((Nat.mul_le_mul_right _ (aux_sym_2416.trans (Nat.mul_le_mul_right _ aux_sym_3055))).trans ?_),
      fun K le a b => le ((pt _ _ K₃).2 (aux_sym_10939 (aux_sym_8753 aux_sym_2778)) (fun a b => aux_sym_10939 (y2 a b)) h_step_28263 a b)⟩
    have := h_step_40238 i.divNat
    rw [hβ]
    gcongr
  clear dg
  have : NumberField k₂ := {}
  obtain ⟨𝒜, aux_sym_6544, -, aux_sym_1186⟩ := n1 _ _ _ g T' (aux_sym_7320.aux_decl_328 g τ hr.1) (by simp) s0.1
  clear n1
  have p0 : 0 ≤ complexDef_631 (aux_decl_224 (-J (Fin g) ℤ) (aux_sym_7320.auxDef_4665 τ) M 0) := s0.1.elim fun t h =>
    ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  have hC : c₁ * (complexDef_631 (aux_decl_224 (-J (Fin g) ℤ) (aux_sym_7320.auxDef_4665 τ) M 0) + 1) ≤ A₀ * (X + 1) :=
    mul_le_mul ((le_max_right _ _).trans hA) (by linarith [s0.2.1]) (by linarith) (Nat.cast_nonneg _)
  have aux_sym_5578 : ∀ y : ℕ, y ≤ Z → ∀ {t : ℝ}, t ≤ y → t ≤ Z := fun y h t ht => ht.trans (Nat.cast_le.2 h)
  have R := aux_sym_1168 _ _ _ g k₂ Z (of fun i : Fin (m * r) => (D i.divNat : ℝ)⁻¹ • toR (aux_sym_345 (aux_sym_4933 (A i.divNat))) *ᵥ vᵀ i.modNat)ᵀ
    T' (aux_sym_7320.aux_decl_328 g τ hr.1) (by simp) d.1 (Nat.cast_le.2 (d2.trans ((Nat.mul_le_mul_right _ d1).trans (by omega))))
    (fun i j => aux_sym_5578 p (by omega) ((abs_neg _).trans_le ((aux_sym_8407 i j).trans aux_sym_5409))) s0.1 (aux_sym_5578 X (by omega) (s0.2.1.trans hX))
    (fun i => by
      have aux_sym_1323 := (aux_sym_1186 _ ((aux_sym_6544 _).2 (s1 i.modNat).1)).1 _ (aux_sym_3759 i.divNat) (dvd_mul_left _ _)
      have aux_sym_1492 := (aux_sym_1186 _ ((aux_sym_6544 _).2 s0.1)).1 _ (aux_sym_3759 i.divNat) (dvd_mul_left _ _)
      refine ((pt _ _ k).1 aux_sym_1323.1 aux_sym_1492.1).imp_right fun h => aux_sym_5578 (2 * (X + A₀ * (X + 1)) +
        (2 * δ) ^ (2 * Fintype.card (aux_sym_6975 g))) (by omega) (h.trans ?_)
      have := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (a1 i.divNat).2.1 zero_le_two)
        (2 * Fintype.card (aux_sym_6975 g))
      push_cast
      linarith [aux_sym_1323.2, aux_sym_1492.2, s0.2.1, (s1 i.modNat).2.1])
    (fun P x => (aux_lem_12508 M0 (lo τ hr) P x).imp fun a h => h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (aux_sym_5578 (A₀ * (2 + p)) (by omega) (by
        push_cast
        nlinarith [(le_max_left _ _).trans hA, mul_le_mul_of_nonneg_left (aux_sym_6691.trans aux_sym_5409) C0.le, Nat.cast_nonneg (α := ℝ) p])))
      (norm_nonneg _))) (gp _ _ k₂ aux_sym_1247 r2)
  obtain ⟨q, v₀, U, q0, aux_sym_2778, y2, h_step_28263, aux_sym_9215⟩ := c1 τ hr.1 v (fun l => aux_sym_4933 (A l)) D ((Z + 2) ^ e₄ + δ) aux_sym_6589 (fun l => ⟨(a1 l).1.1,
    (h_step_40238 l).trans (by omega), (a1 l).2.2.1, fun i j => (show |A l (i, 0) (j, 1)| ≤ δ by exact_mod_cast (a1 l).2.2.2 _ _).trans
      (by omega)⟩) a2 (R.mono (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) δ]))
  have aux_sym_9551 : (p : ℝ) ≤ (X + 2) ^ e := by exact_mod_cast (Nat.le_add_left _ _).trans he
  replace he := (Nat.le_add_right _ _).trans he
  exact ⟨𝔩, q, v₀, U, hl, aux_lem_30828 aux_sym_9087 (aux_sym_5409.trans aux_sym_9551), aux_lem_30828 aux_sym_5404 (aux_sym_5409.trans aux_sym_9551), q0, aux_sym_2778.trans he,
    fun i j => (y2 i j).trans (by exact_mod_cast he), of_matrix_lem_315 h_step_28263 he, aux_sym_9215⟩
end aux_sym_2832.aux_sym_2594
end
section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_9078 aux_sym_9078.aux_sym_7320
open aux_sym_2832.aux_sym_7288 (aux_sym_10014 aux_sym_9860 complexDef_631 aux_sym_638 ht aux_sym_7939 auxDef_6)
open aux_sym_2859 (aux_decl_845 aux_sym_3395)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem number_field_finrank_le_lem_9 (x : Ext) (h0 : auxDef_6) (h1 : AuxNs474) (hq : aux_sym_6662.finrankDef_35) {M R₀ : ℕ} (aux_sym_1573 : aux_sym_6662.AuxStruct77 g M) (hB₀ : aux_sym_3620.aux_sym_6058 R₀) (β : g ≤ R₀)
    (β' : r ≤ R₀) (h_step_41864 : M ≤ R₀) : ∃ a : ℕ, a ≤ aux_sym_3620.E 4 R₀ ∧ ∀ (T : aux_sym_3628 (g + r)) (k : aux_sym_7288.AuxStruct297) [NumberField k]
    y (γ : aux_sym_5458 (g + r)) (X : ℕ), aux_sym_7939 M T k y → AuxNs3229 γ → aux_sym_47 γ.1 T ∈ aux_sym_10858 g r → Module.finrank ℚ k + ht y ≤ X →
      0 ≤ ht y ∧ ∃ k', finrankDef_28 M (aux_sym_47 γ.1 T) k' (a * X : ℕ) := by
  obtain ⟨c, h_step_39726, hq⟩ := hq g M aux_sym_1573 r R₀ hB₀ β β' h_step_41864
  obtain ⟨_, _, aux_sym_1573⟩ := aux_sym_1573
  have off := (x.b.2.2.2.2.1 g r M _ _ aux_sym_1573).off
  refine ⟨(Fintype.card (aux_sym_3063 g r M) + 1) * 3 ^ c, (aux_sym_3620.aux_sym_302 (k := 3) hB₀ (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54 | apply aux_sym_3620.Le.aux_sym_53))), fun T k _ y γ X ⟨hT, aux_sym_10749, hy⟩ hγ hT' hX => ?_⟩
  clear β β' h_step_41864 h_step_39726 hB₀
  have ne : ∀ T ∈ aux_sym_10858 g r, co M T ≠ 0 := fun T h => ((off T h).2 none).elim fun c h => Function.ne_iff.2 ⟨_, h⟩
  have rk : aux_sym_9152 k (co M T) := fun i j => (show _ = co M T i / co M T j from hy (i, j)) ▸ (y (i, j)).2
  obtain ⟨k', -, d, hk, b⟩ := hq T k _ 1 ⟨hT, inferInstance, aux_sym_10749, rk⟩ ((x.aux_sym_2765.2.1 g r).2.2.1 γ hγ).1
    ⟨one_pos, γ.1, by rw [Nat.cast_one, one_smul]; rfl⟩
  rw [← (x.fr.hL2 _).1] at hk b
  rw [show ((1 : ℕ) : ℝ) + 2 = 3 by norm_num] at b
  have aux_sym_3129 := (card_le_of_number_field_complex_lem h0 (ne T hT) hy).1
  have aux_sym_8407 := ((h0.1 _ _).2.2.2 k y (ne T hT) hy).1
  have := hk.2.1
  have al : aux_sym_7288.aux_sym_9507 (co M (aux_sym_47 γ.1 T)) := (h0.1 _ _).2.1.2 ⟨ne _ hT', fun i j => IntermediateField.isAlgebraic_iff.1
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, hk.2.2.2 i j⟩ : k'))⟩
  have p0 : 0 ≤ complexDef_631 (co M (aux_sym_47 γ.1 T)) := al.elim fun t h => ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  have aux_sym_6691 := (I.aux_lem_13630 h1 al p0).2
  have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
  replace d : (Module.finrank ℚ k' : ℝ) ≤ 3 ^ c * Module.finrank ℚ k := by exact_mod_cast d.trans_eq (mul_comm _ _)
  replace d := d.trans (mul_le_mul_of_nonneg_left (show _ ≤ (X : ℝ) by linarith) (by positivity))
  replace b := b.trans (mul_le_mul_of_nonneg_left (show _ ≤ (X : ℝ) by linarith) (by positivity))
  have p2 := Nat.cast_nonneg (α := ℝ) (Fintype.card (aux_sym_3063 g r M))
  refine ⟨aux_sym_3129, k', hT', this, hk.2.2.1, hk.2.2.2, ?_⟩
  push_cast
  rw [mul_assoc, add_one_mul]
  constructor <;> linarith [mul_le_mul_of_nonneg_left b p2, mul_nonneg p2 (p0.trans b)]
theorem aux_lem_15853 : Ext → auxDef_6 → AuxNs474 → aux_sym_6662.finrankDef_35 → numberFieldFinrankComplexDef_2 → traceFinrankDef → auxDef_2493 → auxDef_5177 → aux_sym_5865 → submoduleDef_99 → auxDef_6336 → numberFieldFinrankDef_103 := by
  intro x h0 h1 hq aux_sym_3362 beta c2 aux_sym_642 aux_sym_1047 aux_sym_3486 aux_sym_10153 g M b₀ lx r R₀ β β'
  have f := x.fr
  obtain ⟨m1, aux_sym_1112, aux_sym_9946, -, aux_sym_8362, aux_sym_4723, -⟩ := x.aux_sym_2765
  obtain ⟨e₁, h_step_39726, aux_sym_10153⟩ := aux_sym_10153 g M b₀ lx r R₀ β β'
  obtain ⟨G, -, aux_sym_1573, -⟩ := lx
  have hB₀ := (aux_sym_3620.aux_le_lem_4219 G).1.mono β
  have h_step_28633 := (aux_sym_3620.aux_le_lem_4219 G).2.trans β
  have h_step_41864 := G.le.1.trans β
  obtain ⟨c, -, -, aux_sym_4538, -, -, -, red, -⟩ := aux_sym_3620.norm_exp_le_lem_11 G
  rw [← aux_sym_4538] at aux_sym_10153
  obtain ⟨a, h_step_31829, pr⟩ := number_field_finrank_le_lem_9 x h0 h1 hq aux_sym_1573 hB₀ h_step_28633 β' h_step_41864
  obtain ⟨e₂, h_step_6302, c2⟩ := c2 g r R₀ hB₀ h_step_28633 β'
  obtain ⟨e₃, h_step_31205, beta⟩ := beta g M aux_sym_1573 r R₀ hB₀ h_step_28633 β' h_step_41864
  obtain ⟨e₄, h_step_55954, aux_sym_3362⟩ := aux_sym_3362 (r * r) _ (hB₀.E 1) (aux_sym_3620.aux_sym_302 (k := 0) hB₀ (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54 | apply aux_sym_3620.Le.aux_sym_53)))
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_55954
  obtain ⟨e₅, h_step_25527, aux_sym_3486⟩ := aux_sym_3486 g r R₀ hB₀ h_step_28633 β'
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (a * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, Y = fun x => (p x + 2) ^ e₂ + p x := ⟨_, rfl⟩
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : ℕ → ℕ, Z = fun x => a * x * (a * x * (Y x + 2) ^ e₃) ^ Fintype.card (Fin (r * r)) +
    (Y x + 2) ^ e₃ * (a * x + 1) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ, W = fun x => (Z x + 2) ^ e₄ + (Y x + 2) ^ e₃ + p x + (1 + Fintype.card (aux_sym_6975 g) ^ 2 * p x) :=
    ⟨_, rfl⟩
  obtain ⟨e, h_step_17182, he⟩ := aux_sym_2723.aux_lem_29 (k := 16) hB₀ (f := fun x => ((W x + 2) ^ e₂ + p x + 2) ^ e₅) (by subst hW aux_sym_5944 hY hp; beta_reduce; repeat' first | (with_reducible first | exact aux_sym_2832.aux_sym_2723.aux_decl_6 | apply aux_sym_2832.aux_sym_2723.const | apply aux_sym_2832.aux_sym_2723.add | apply aux_sym_2832.aux_sym_2723.mul | apply aux_sym_2832.aux_sym_2723.pow) | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54 | apply aux_sym_3620.Le.aux_sym_53))
  refine ⟨e, h_step_17182, fun T k _ y hy => ?_⟩
  clear β β' h_step_28633 h_step_41864 h_step_31829 h_step_39726 h_step_6302 h_step_31205 h_step_55954 h_step_25527 h_step_17182 hB₀ aux_sym_4538 G
  obtain ⟨γ, hγ, hr⟩ := (aux_sym_9946 g r).2.2.2.2.2.2 c red T hy.1
  obtain ⟨aux_sym_3129, k', hk⟩ := pr T k y γ _ hy hγ hr.1 (Nat.le_ceil _)
  refine ⟨_, aux_lem_18543 x hγ hy.1 ?_, he _ (by positivity)⟩
  clear he pr aux_sym_3129 aux_sym_1573 red hγ
  generalize ⌈Module.finrank ℚ k + ht y⌉₊ = X at hk ⊢
  generalize aux_sym_47 γ.1 T = T' at hr hk ⊢
  clear hy y T γ
  replace hp := congrFun hp X
  replace hY := congrFun hY X
  replace aux_sym_5944 := congrFun aux_sym_5944 X
  replace hW := congrFun hW X
  beta_reduce at hp hY aux_sym_5944 hW
  generalize p X = p at *
  generalize Y X = Y at *
  generalize Z X = Z at *
  generalize W X = W at *
  generalize a * X = X at *
  obtain ⟨𝔩, q, v₀, U, hl, s1', s2, q0, aux_sym_8407, aux_sym_6691, aux_sym_5404, mU⟩ := aux_sym_10153 T' k' X hr hk
  clear aux_sym_10153
  rw [← hp] at aux_sym_8407 aux_sym_5404
  replace aux_sym_6691 : ∀ i j, |v₀ i j| ≤ p := fun i j => (aux_sym_6691 i j).trans_eq (by exact_mod_cast hp.symm)
  have aux_sym_1632 : ((X : ℝ) + 2) ^ e₁ ≤ ((W + 2) ^ e₂ + p : ℕ) := by exact_mod_cast hp.ge.trans (Nat.le_add_left p _)
  obtain ⟨χ, hχ, c2⟩ := c2 U p aux_sym_5404
  obtain ⟨n, n0, aux_sym_8874, beta⟩ := beta T' k' X Y q v₀ U hk q0 (by omega) (of_matrix_lem_315 aux_sym_5404 (by omega))
    (aux_lem_5212 f.aux_sym_2854 hr.2.1.1 mU.1) mU.2.1
  replace beta := fun l => beta (χ l) (hχ l).1 fun i j => ((hχ l).2 i j).trans (by
    exact_mod_cast (hY ▸ Nat.le_add_right _ p : (p + 2) ^ e₂ ≤ Y))
  have := hk.2.1
  have dX : Module.finrank ℚ k' ≤ X := Nat.cast_le.1 hk.2.2.2.2.1
  obtain ⟨K, _, -, aux_sym_7216, hK⟩ := finrank_card_le_lem_2 k' (b := X * (Y + 2) ^ e₃)
    (P := fun l K => ex (n * ((χ l).map Int.cast * aux_decl_399 T' (aux_sym_8277 q v₀)).trace) ∈ K) fun l => (beta l).imp fun K h =>
      ⟨h.1, h.2.2.1.trans (Nat.mul_le_mul_right _ dX), fun _ le => le h.2.2.2.1⟩
  have : NumberField K := {}
  have R := aux_sym_3362 K Z _ (Nat.cast_le.2 (aux_sym_7216.trans ((Nat.mul_le_mul_right _ dX).trans (by omega)))) fun l => ⟨hK l,
    (beta l).elim fun _ h => h.2.2.2.2.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hk.2.2.2.2.2 1)
      (by positivity)).trans (by exact_mod_cast (by omega : (Y + 2) ^ e₃ * (X + 1) ≤ Z)))⟩
  clear beta aux_sym_3362 hK aux_sym_7216
  obtain ⟨q', s₀, L, aux_sym_1323, d1, d2, d3, aux_sym_3102⟩ := c2 (aux_decl_399 T' (aux_sym_8277 q v₀)) W n n0 (by omega) (((aux_sym_9946 g r).1 T' hr.1).2.1.add
    ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _).map _)) (by omega)
    (fun i j => (card_le_lem_149 hr q0 aux_sym_6691 i j).trans (Nat.cast_le.2 (by omega)))
    (R.mono (by exact_mod_cast (by omega : (Z + 2) ^ e₄ ≤ W)))
  clear c2 R
  have A2 := aux_sym_1047 g r _ 𝔩 U L hl ⟨((f.aux_sym_2854 g).2.2.2.2 _ hr.2.1.1).1.2.1, aux_sym_3102.2.1, mU.1, aux_sym_3102.2.2.1⟩
  obtain ⟨𝔢, h_step_2810⟩ : ∃ 𝔢 : Submodule ℚ (AuxNs196 g ℚ), (𝔢 : Set (AuxNs196 g ℚ)) = aux_decl_845 (-aux_sym_822 (aux_sym_358 T')) :=
    ⟨Subalgebra.toSubmodule (Subalgebra.centralizer ℚ (aux_sym_212 (aux_sym_9078.aux_decl_364 (aux_sym_358 T')))), Set.ext fun a => (aux_iff_lem_1634 f hr.2.1.1 a).symm⟩
  rw [← h_step_2810] at A2 s2
  refine aux_sym_3486 𝔩.toSubmodule 𝔢 U L _ q q' v₀ s₀ _ (of_submodule_lem_14 s1' aux_sym_1632) (of_submodule_lem_14 s2 aux_sym_1632) (of_matrix_lem_315 aux_sym_5404 (by omega))
    (of_matrix_lem_315 d3 (by omega)) q0 (by omega) aux_sym_1323 (by omega) (fun i j => (aux_sym_6691 i j).trans (by exact_mod_cast Nat.le_add_left _ _))
    (fun i j => (d2 i j).trans (by exact_mod_cast Nat.le_add_right _ _)) (Matrix.ext fun i j => ?_) fun A => ?_
  · simpa [aux_sym_8277, aux_sym_1323.ne'] using aux_sym_3102.1.apply i j
  · rw [aux_sym_10014, aux_lem_18736 m1]
    exact (aux_lem_9751 aux_sym_8362 aux_sym_4723 (aux_lem_4942 aux_sym_1112 _ aux_sym_3102.1) (aux_sym_642 g r T' hr.1 _ U _ L mU aux_sym_3102) A).trans (A2 _)
end aux_sym_2832.aux_sym_2594
end
