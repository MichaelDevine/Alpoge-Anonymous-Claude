import Proofs.Matrix.MatrixFinrankSubmodule
import Proofs.Polynomial.PolyMatrixDetLe3
import Proofs.Matrix.MatrixDetTrace10
import Proofs.Matrix.MatrixFinrankComplexEq2
import Proofs.Matrix.MatrixDetTraceEq12
import Proofs.General.AuxLemmas34

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_7320
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem aux_sym_8875 (aux_sym_421 : AuxNs6370) (aux_sym_712 : AuxNs1892) : aux_sym_3620.auxDef_1058 := by
  intro g M R₀ hR hκ hM h_step_7053 aux_sym_6827 lt ht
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
  have β' : (8 * M ^ 2 + 2) ^ b ≤ aux_sym_3620.E 3 R₀ := aux_sym_3620.aux_sym_302 (k := 2) hR (by have := aux_sym_3620.aux_sym_8093 2 h_step_7053; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373)
  intro d τ hτ hd
  obtain ⟨d0, k, hk, aux_sym_6987⟩ := aux_sym_712.1 g M d τ hM hτ hd
  obtain ⟨N, ⟨𝔥, a, D⟩, hN⟩ := key τ k hk (Nat.lt_succ_of_le (Submodule.finrank_le (aux_decl_364 τ).toSubmodule))
  refine ⟨𝔥, N, a.1, (aux_sym_421 g τ hτ).2.1 𝔥 a, D,
    hN.trans (le_trans ?_ (Nat.mul_le_mul β' (Nat.pow_le_pow_right d0 (aux_sym_3620.up β))))⟩
  clear β β'
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b

theorem aux_le_lem_8934 (aux_sym_1247 : AuxNs459) (aux_sym_10256 : aux_sym_3740) (aux_sym_5655 : AuxNs5713) (aux_sym_3693 : auxDef_7556) (d2 : AuxNs261) (d0 : aux_sym_2859.aux_sym_1531) (d3 : aux_sym_2859.aux_sym_753) (aux_sym_6595 : aux_sym_2859.intermediateFieldMatrixFinrankDef)
    (aux_sym_6438 : ringHomComplexDef_24) (c2 : aux_sym_2859.auxDef_11752) (g2 : AuxNs222) (aux_sym_8244 : aux_sym_8878) (aux_sym_10718 : aux_sym_2249) (aux_sym_1654 : aux_sym_3620.finrankDef_29) (aux_sym_421 : AuxNs6370) (aux_sym_9160 : auxDef_1263) {g M R₀ : ℕ}
    (G : aux_sym_3620.aux_sym_8606 g M R₀) : ∃ e, e ≤ aux_sym_3620.E 15 R₀ ∧ aux_sym_3620.AuxNs6837 g M e := by
  obtain ⟨hR, hκ⟩ := aux_sym_3620.aux_le_lem_4219 G
  obtain ⟨c, -, -, aux_sym_4538, c0, hcR, B, red, -⟩ := aux_sym_3620.norm_exp_le_lem_11 G
  have hM := G.aux_sym_5190.1
  have g1 := exists_of_ring_hom_complex_lem_8 aux_sym_6438 aux_sym_3693 c2 hM G.aux_sym_5190.2.1 B G.aux_sym_7594
  generalize aux_sym_1465 g M = 𝒯 at B
  replace aux_sym_1654 := aux_sym_1654 g M R₀ G
  rw [← aux_sym_4538] at aux_sym_1654
  obtain ⟨m, rfl⟩ := G.aux_sym_5190.2.1
  obtain ⟨C, aux_sym_2158⟩ : ∃ C : ℝ, C = aux_sym_3620.E 4 R₀ := ⟨_, rfl⟩
  obtain ⟨n, h_step_39726, hn⟩ : ∃ n : ℕ, n ≤ aux_sym_3620.E 5 R₀ ∧ |C| + (g + Fintype.card (aux_sym_6975 g)) < 2 ^ n := ⟨_, le_rfl,
    aux_sym_3620.aux_lt_lem_881 (aux_sym_3620.aux_decl_526 (k := 4) hR (by rw [aux_sym_2158]; have := le_refl (aux_sym_3620.E 4 R₀); have := aux_sym_3620.up (k := 4) (aux_sym_3620.aux_sym_1244 hR hκ); have := aux_sym_3620.aux_sym_8093 4 hκ; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373))⟩
  rw [← aux_sym_2158] at aux_sym_1654
  obtain ⟨κ, h_step_6302, aux_sym_9160⟩ := aux_sym_9160 g c c0 R₀ hR hκ hcR
  obtain ⟨a, h_step_31205, aux_sym_6595⟩ := aux_sym_6595 (aux_sym_6975 g) _ (hR.E 1) (aux_sym_3620.aux_sym_1244 hR hκ)
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_31205
  suffices h : ∀ (τ : aux_sym_3628 g) k η, AuxNs143 c τ → AuxStruct101 (4 * m) k τ → AuxNs211 (4 * m) k τ η → ∃ N, AuxStruct232 τ N ∧
      (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ (((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ) by
    refine ⟨((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ, aux_sym_3620.aux_sym_302 (k := 14) hR (by have := aux_sym_3620.up (k := 14) h_step_39726; have := aux_sym_3620.up (k := 14) h_step_31205; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373),
      fun τ k η hk hh => ?_⟩
    obtain ⟨γ, hγ⟩ := red τ hk.1
    have t := (aux_sym_10718 g γ τ).2 _ c 𝒯 k B hM hk
    obtain ⟨N, cN, hN⟩ := h _ k η hγ t.1 (t.2 η hh)
    exact ⟨N, aux_sym_3653 aux_sym_1247 γ hk.1 ▸ (aux_sym_10718 g γ⁻¹ _).1 N cN, hN⟩
  clear h_step_39726 h_step_6302 h_step_31205 aux_sym_2158 aux_sym_4538 hcR hκ hR G
  intro τ k η hr hk hh
  have aux_sym_5952 := aux_sym_1654 τ k η hr hk hh
  obtain ⟨aux_sym_5940, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (aux_sym_421 g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (aux_sym_10256 g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (aux_sym_3693 g).2 τ hk.1
  have := hk.2.1
  have m0 : 0 < m := by omega
  have hI : I ∈ k := aux_lem_4512 m0 ▸ pow_mem hk.2.2.1 _
  have D := d3 _ _ _ _ g k η ((d0 _ _ _ _ s s0).1 T) ((d0 _ _ (-aux_sym_822 τ) _ s s0).2.1 g (d2 g τ hk.1)) hI aux_sym_5940 (fun c => by
    have : (s • auxDef_4665 τ) (aux_sym_2859.aux_sym_8482 c) = s * aux_sym_9136 (4 * m) τ fun i => ⟨c i * (2 * m), by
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
  obtain ⟨N', cN, hN'⟩ := aux_sym_9160 𝔩 τ N _ hr hl hN bN S
  refine ⟨N', cN, hN'.trans ?_⟩
  have p2 : 2 ≤ Module.finrank ℚ k + η + 2 := by linarith
  have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have aux_sym_9551 : η ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have aux_sym_3843 : (Module.finrank ℚ k + 1) * η + 1 ≤ (Module.finrank ℚ k + η + 2) ^ 2 := by nlinarith
  generalize Module.finrank ℚ k + η + 2 = p at p2 pd aux_sym_9551 aux_sym_3843 ⊢
  have p1 : 2 ≤ p ^ 1 := by simpa
  have aux_sym_2030 : (2 : ℝ) ^ n ≤ p ^ n := pow_le_pow_left₀ (by norm_num) p2 n
  have aux_sym_6713 : (0 : ℝ) ≤ g + Fintype.card (aux_sym_6975 g) := by positivity
  refine aux_le_lem_1669 (by positivity) (aux_le_lem_4116 p2 (aux_le_lem_1669 (by positivity) (aux_le_lem_4116 p2 (aux_le_lem_4116 p2
    (aux_le_lem_4116 p2 pd ?_) ?_) p1) _) p1) _
  · rw [add_assoc]
    exact aux_le_lem_4116 p2 aux_sym_9551 (by linarith [abs_nonneg C])
  · rw [pow_add]
    exact mul_le_mul (by linarith) aux_sym_3843 x0 (by positivity)

theorem aux_le_lem_1552 (aux_sym_1247 : AuxNs459) (aux_sym_3490 : aux_sym_1764) (aux_sym_5791 : aux_sym_10759) (aux_sym_9088 : AuxNs5361) (aux_sym_6849 : aux_sym_11004) (aux_sym_7881 : aux_sym_3620.auxDef_8300) (aux_sym_3693 : auxDef_7556) (aux_sym_6438 : ringHomComplexDef_24)
    (c2 : aux_sym_2859.auxDef_11752) (aux_sym_619 : aux_sym_2859.matrixSubmoduleCardDef_5) (aux_sym_10718 : aux_sym_2249) (aux_sym_4651 : auxDef_6398) (t1 : AuxNs475) (t2 : aux_sym_1183) (aux_sym_9222 : traceFinsetCardDef) (aux_sym_8421 : finrankFinsetCardDef_2) (aux_sym_9739 : AuxNs81) {g M R₀ : ℕ}
    (G : aux_sym_3620.aux_sym_8606 g M R₀) : ∃ e, e ≤ aux_sym_3620.E 16 R₀ ∧ aux_sym_3620.AuxNs1367 g M e := by
  obtain ⟨hR, hκ⟩ := aux_sym_3620.aux_le_lem_4219 G
  obtain ⟨c, -, -, aux_sym_4538, c0, hcR, B, red, -⟩ := aux_sym_3620.norm_exp_le_lem_11 G
  have hM := G.aux_sym_5190.1
  have g1 := exists_of_ring_hom_complex_lem_8 aux_sym_6438 aux_sym_3693 c2 hM G.aux_sym_5190.2.1 B G.aux_sym_7594
  generalize aux_sym_1465 g M = 𝒯 at B
  obtain ⟨C, A, h_step_39726, hA, aux_sym_7881⟩ : ∃ (C : ℝ) (A : ℕ), A ≤ aux_sym_3620.E 12 R₀ ∧ C ≤ A ∧ aux_sym_3620.AuxNs3778 g c C :=
    ⟨_, _, le_rfl, le_rfl, aux_sym_7881 g c R₀ hR hκ c0 hcR⟩
  obtain ⟨κ, h_step_6302, aux_sym_9222⟩ := aux_sym_9222 g c c0 R₀ hR hκ hcR
  obtain ⟨C₄, h_step_31205, aux_sym_8421⟩ := aux_sym_8421 g M c 𝒯 B hM R₀ hR G.le.1 G.le.2
  obtain ⟨κ', h_step_55954, aux_sym_7625⟩ := T.aux_le_lem_9366 aux_sym_1247 aux_sym_3490 aux_sym_5791 aux_sym_9088 aux_sym_6849 aux_sym_619 aux_sym_10718 aux_sym_4651 c0 red hR hκ hcR
  refine ⟨C₄ + (Fintype.card (aux_sym_6975 g) ^ 6 * A ^ 2 + 4 + 1) * κ + κ', aux_sym_3620.aux_sym_302 (k := 15) hR (by have := aux_sym_3620.up (k := 15) h_step_39726; have := aux_sym_3620.up (k := 15) h_step_31205; have := aux_sym_3620.up (k := 15) h_step_55954; have := aux_sym_3620.up (k := 15) (aux_sym_3620.aux_sym_1244 hR hκ); repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373),
    fun τ₀ k h_step_15120 X hk₀ h_step_35773 h_step_44909 aux_sym_1576 h_step_33260 => ?_⟩
  clear h_step_39726 h_step_6302 h_step_31205 h_step_55954 aux_sym_4538 hcR hκ hR G
  obtain ⟨γ, hr⟩ := red τ₀ hk₀.1
  have hk := ((aux_sym_10718 g γ τ₀).2 M c 𝒯 k B hM hk₀).1
  obtain ⟨e1, e2, aux_sym_7858⟩ := aux_sym_6849 g _ ((aux_sym_1247 g).2.1 γ).1
  obtain ⟨𝔫, aux_sym_4629⟩ := e1 h_step_15120
  have cm := (e2 τ₀ hk₀.1).1
  have aux_sym_1530 := ((aux_sym_7858 _ _ aux_sym_4629).2.2 τ₀ hk₀.1).2.1 h_step_35773
  have de := (aux_sym_7858 _ _ aux_sym_4629).2.1 γ rfl X h_step_33260
  have aux_sym_4243 := (aux_sym_7858 _ _ cm).1
  have fn := (aux_sym_7858 _ _ aux_sym_4629).1
  rw [← (aux_sym_1247 g).1] at cm aux_sym_1530 aux_sym_4243
  have back := fun N h => aux_sym_3653 aux_sym_1247 γ hk₀.1 ▸ (aux_sym_10718 g γ⁻¹ (aux_sym_47 γ.1 τ₀)).1 N h
  have aux_sym_1850 : aux_sym_345 γ.1 * aux_sym_345 γ⁻¹.1 = 1 := mul_eq_one_comm.1 (aux_eq_lem_16242 γ)
  have le : 𝔫 ≤ aux_decl_364 (aux_sym_47 γ.1 τ₀) := fun Y hY => by
    have e : aux_sym_345 γ.1 * (aux_sym_345 γ⁻¹.1 * Y * aux_sym_345 γ.1) * (aux_sym_345 γ.1)⁻¹ = Y := by
      rw [inv_eq_right_inv aux_sym_1850, ← mul_assoc, ← mul_assoc, aux_sym_1850, one_mul, mul_assoc, aux_sym_1850, mul_one]
    exact e ▸ (cm _).1 (h_step_44909 ((aux_sym_4629 _).2 (e.symm ▸ hY)))
  have ne : 𝔫 ≠ ⊥ := by
    rintro rfl
    refine aux_sym_1576 (LieSubalgebra.toSubmodule_injective (Submodule.finrank_eq_zero.1 (fn.symm.trans ?_)))
    exact finrank_bot ℚ (AuxNs196 g ℚ)
  generalize aux_sym_47 γ.1 τ₀ = τ at *
  obtain ⟨v, aux_sym_6589, aux_sym_2167⟩ := aux_sym_7881 𝔫 τ X hr aux_sym_1530.1 de
  obtain ⟨τ₁, w, aux_sym_6069⟩ := t1 g 𝔫 τ X _ aux_sym_1530.1 de.1 (aux_sym_2167 _).1 (aux_sym_2167 _).2
  obtain ⟨S, cS, hS⟩ := aux_sym_9222 τ X (Fintype.card (aux_sym_6975 g) ^ 6 * (A * X ^ 2) ^ 2) hr
  have tr := trace_card_le_lem_2 v (b := A * X ^ 2) fun p q => by
    exact_mod_cast (aux_sym_6589 p q).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  obtain ⟨k₁, i₁, d₁⟩ := aux_sym_8421 τ₁ k S hk.2.1 hk.2.2.1 fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk hσ
    obtain ⟨h_step_31483, t', τ', u', a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := t2 g σ τ τ₁ u 𝔫 _ X mk aux_sym_1530 de w aux_sym_6069
    obtain ⟨δ, hδ⟩ := red τ' aux_sym_6438.tgt
    exact ⟨τ', u', δ, aux_sym_6438, hS h_step_31483 t' τ' δ a1 a2 a3 aux_sym_6135 (by rw [aux_sym_1912]; exact_mod_cast tr) hδ⟩
  refine ⟨τ₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ ((aux_lem_451 cS).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))), aux_sym_4243 ▸ Submodule.finrank_lt_finrank_of_lt
      (s := (aux_decl_364 τ₁).toSubmodule) (t := (aux_decl_364 τ).toSubmodule) (aux_sym_9739 g 𝔫 _ τ τ₁ aux_sym_1530 le ne w aux_sym_6069), fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := aux_sym_7625 𝔫 τ τ₁ X N₁ aux_sym_1530.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

theorem aux_lem_13606 : aux_sym_3620.finrankDef_29 := aux_lem_25609 (aux_sym_10276.aux_sym_4641 aux_sym_10276.aux_sym_9197)

theorem aux_lem_14256 : aux_sym_2859.matrixSubmoduleCardDef_5 := aux_sym_2859.Z.aux_lem_2048 aux_sym_10276.hR1

theorem aux_lem_30713 (f : Frame) : aux_sym_3620.auxDef_1058 := aux_sym_8875 (aux_sym_10276.aux_sym_7004 f.aux_sym_9303 f.aux_sym_7299 f.aux_sym_2854 f.aux_sym_3885 f.aux_sym_9456 f.aux_sym_6765 f.aux_sym_7102) aux_sym_10276.aux_sym_8491

theorem aux_lem_21747 (f : Frame) (aux_sym_9989 : aux_sym_3620.matrixDetTraceDef_7) : aux_sym_3620.auxDef_13752 := fun g M R₀ G => by
  have h := aux_sym_10276
  have c2 := h.aux_sym_6985 h.hA1
  have d := h.fld_1702 f.aux_sym_9303 f.aux_sym_6730 (h.hD1 f.aux_sym_9303)
  have aux_sym_7881 := aux_lem_32967 f.aux_sym_9303 f.aux_sym_3885
  have aux_sym_10718 := h.aux_sym_4670 f.hL2 f.aux_sym_9280
  have aux_sym_4651 := aux_lem_1362 f.aux_sym_3885 aux_sym_7881
  have aux_sym_421 := h.aux_sym_7004 f.aux_sym_9303 f.aux_sym_7299 f.aux_sym_2854 f.aux_sym_3885 f.aux_sym_9456 f.aux_sym_6765 f.aux_sym_7102
  have P := aux_sym_2859.aux_lem_15437 h.hA1 (h.aux_sym_2752 h.hA1 (h.aux_sym_5044 h.hA2) (h.aux_sym_4132 h.hB1 h.aux_sym_4104 h.aux_sym_8842 h.aux_sym_5852) h.aux_sym_9197 c2
    (h.aux_sym_9870 h.aux_sym_9176 c2) h.aux_sym_9118) (h.aux_sym_8179 h.hA1 (h.aux_sym_1810 h.aux_sym_9466)) (h.aux_sym_6041 h.hA1)
  obtain ⟨a, a1, a2⟩ := aux_le_lem_8934 f.hL2 f.aux_sym_3885 f.aux_sym_6765 d h.aux_sym_8433 (h.hD0 h.hA1) h.aux_sym_5308
    (aux_sym_2859.aux_lem_16636 h.aux_sym_9176 aux_sym_2859.Z.aux_lem_9389 aux_lem_14256 aux_sym_9989 (h.aux_sym_2947 h.aux_sym_1621 h.hR1) (aux_sym_2859.aux_lem_15840 P h.aux_sym_1621) (aux_sym_2859.aux_lem_24671 h.aux_sym_1621 h.hR1)) f.aux_sym_5366 c2
    (h.aux_sym_7803 f.aux_sym_9303 f.aux_sym_9185 h.hF0) (h.aux_sym_7114 f.aux_sym_6765 f.aux_sym_9489 d) aux_sym_10718 aux_lem_13606 aux_sym_421 (T.aux_lem_17941 f.aux_sym_2854 f.aux_sym_7102 d aux_lem_14256 aux_sym_4651 aux_sym_421) G
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := aux_le_lem_1552 f.hL2 f.aux_sym_2854 f.aux_sym_9456 f.aux_sym_7102 f.aux_sym_9280 aux_sym_7881 d f.aux_sym_5366 c2 aux_lem_14256 aux_sym_10718 aux_sym_4651
    (h.aux_sym_9572 f.aux_sym_9303 f.aux_sym_7299 f.aux_sym_3885 f.aux_sym_4302 f.aux_sym_6505 f.aux_sym_7802 f.aux_sym_9456)
    (h.aux_sym_10464 f.hL2 f.aux_sym_7299 f.aux_sym_3885 f.aux_sym_6765 f.aux_sym_9280 f.aux_sym_9185 f.aux_sym_9489 (h.hK0 h.hR1) h.hK1)
    (T.aux_lem_7534 f.aux_sym_9303 f.hL2 f.aux_sym_7299 f.aux_sym_2854 f.aux_sym_3885 f.aux_sym_9456 f.aux_sym_6765 f.aux_sym_9280 aux_sym_7881 d aux_lem_14256 aux_sym_4651 (T.aux_lem_9266 f.aux_sym_9303 f.hL2 f.aux_sym_3885 f.aux_sym_6639)
      (h.aux_sym_5705 f.aux_sym_9303 f.aux_sym_7299 f.aux_sym_2854 f.aux_sym_9456 f.aux_sym_7102)) (T.aux_lem_29138 f.hL2 d (h.aux_sym_2568 h.aux_sym_9197)) (h.aux_sym_8951 f.aux_sym_9303 f.aux_sym_2854 f.aux_sym_6765) G
  replace a1 := aux_sym_3620.up (k := 30) a1
  replace aux_sym_8407 := aux_sym_3620.up (k := 30) aux_sym_8407
  generalize aux_sym_3620.E 30 R₀ = e at a1 aux_sym_8407 ⊢
  refine ⟨fun τ k η h1 h2 => (a2 τ k η h1 h2).imp fun N hN => ⟨hN.1, hN.2.trans (pow_le_pow_right₀
    (by linarith [h2.1, (Module.finrank ℚ k).cast_nonneg (α := ℝ)]) a1)⟩,
    fun τ k 𝔫 X h1 h2 h3 h4 h5 => ?_⟩
  · obtain ⟨τ₁, k₁, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145⟩ := aux_sym_6691 τ k 𝔫 X h1 h2 h3 h4 h5
    exact ⟨τ₁, k₁, aux_sym_7635, aux_sym_4725.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) aux_sym_8407)), aux_sym_5959, fun N₁ h =>
      (aux_sym_6145 N₁ h).imp fun N hN => ⟨hN.1, hN.2.trans (Nat.pow_le_pow_right (by omega) aux_sym_8407)⟩⟩

theorem aux_lem_18062 (f : Frame) (aux_sym_3555 : N.aux_sym_7693) : auxDef_5483 := fun g R₀ hR hκ => by
  have := N.aux_lt_lem_743 g
  obtain ⟨κ, β, H⟩ := T.aux_le_lem_9366 f.hL2 f.aux_sym_2854 f.aux_sym_9456 f.aux_sym_7102 f.aux_sym_9280 aux_lem_14256 (aux_sym_10276.aux_sym_4670 f.hL2 f.aux_sym_9280)
    (aux_lem_1362 f.aux_sym_3885 (aux_lem_32967 f.aux_sym_9303 f.aux_sym_3885)) (c := 1 / N.aux_sym_27 g) (by positivity)
    (fun τ h => ((aux_sym_3555 g).1 τ h).imp fun _ => (aux_sym_3555 g).2 _) (hR.E 1) (aux_sym_3620.aux_sym_8093 1 hκ) (by
      rw [one_div, inv_inv, N.aux_sym_27]; exact Nat.cast_le.2 (aux_sym_3620.aux_sym_10407 hR (by repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373)))
  rw [aux_sym_3620.aux_eq_lem_9873] at β
  exact ⟨κ, aux_sym_3620.up β, H⟩

end aux_sym_9078.aux_sym_7320
