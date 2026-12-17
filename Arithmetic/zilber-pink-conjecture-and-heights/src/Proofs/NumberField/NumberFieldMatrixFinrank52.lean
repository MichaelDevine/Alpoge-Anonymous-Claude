import Proofs.NumberField.NumberFieldMatrixTrace7
import Proofs.NumberField.NumberFieldMatrixSubmodule7
import Proofs.General.AuxLemmas34

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_9078 aux_sym_9078.aux_sym_7320
open aux_sym_2832.aux_sym_7288 (complexDef_631 aux_sym_9507 aux_sym_638 aux_decl_224 matrixComplexDef_29)
open aux_sym_2859 (aux_sym_165 aux_sym_529 aux_sym_53 aux_sym_1065)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem aux_lem_29330 (f : Frame) : auxDef_7556 := aux_sym_3693 f.aux_sym_9303 f.aux_sym_6730 (aux_decl_247 f.aux_sym_9303)
theorem aux_lem_19908 (f : Frame) : aux_sym_10825 := aux_decl_137 f.aux_sym_6730 f.fld_397 f.aux_sym_5366 (aux_lem_29330 f) (aux_sym_2859.aux_decl_742 aux_sym_2859.aux_lem_1878)
theorem aux_lem_6151 (f : Frame) : aux_sym_2197 := aux_sym_4651 f.aux_sym_3885 f.aux_sym_6051 aux_sym_2859.Z.aux_sym_7014
theorem aux_lem_11971 (f : Frame) : AuxNs6370 := T.aux_sym_421 f.aux_sym_9303 f.aux_sym_7299 f.aux_sym_2854 f.aux_sym_3885 f.aux_sym_9456 f.aux_sym_6765 f.aux_sym_7102
theorem aux_lem_10338 : aux_sym_2859.aux_sym_8426 := aux_sym_2859.Z.aux_sym_619 aux_sym_2859.aux_decl_167 aux_sym_2859.Z.aux_sym_7014
theorem aux_lem_28860 : aux_sym_2859.aux_sym_3065 := aux_sym_2859.aux_sym_6595 aux_sym_2859.aux_lem_7285 aux_sym_2859.Z.aux_sym_7014 aux_lem_10338 aux_sym_2859.aux_sym_3550 aux_sym_2859.e2 (aux_sym_2859.aux_sym_7858 aux_lem_9327 aux_sym_2859.aux_sym_6133) (aux_sym_2859.aux_sym_755 aux_sym_2859.aux_sym_6133 aux_sym_2859.aux_decl_167 aux_sym_2859.aux_decl_150)

theorem aux_lem_30828 {ι : Type} {U : Set (Matrix ι ι ℚ)} {X Y : ℝ} (h : aux_sym_2859.aux_sym_270 U X) (le : X ≤ Y) : aux_sym_2859.aux_sym_270 U Y :=
  h.trans (Submodule.span_mono fun _ h => ⟨h.1, h.2.imp fun _ h => ⟨h.1, fun i j => (h.2 i j).trans le⟩⟩)

theorem aux_lem_21653 : auxDef_7860 := by
  intro ⟨f, _, _, _, _, _, _⟩ g c c0
  have aux_sym_10256 := f.aux_sym_3885
  have aux_sym_5655 := f.aux_sym_6765
  have aux_sym_3693 := aux_lem_29330 f
  have d0 := aux_sym_2859.aux_decl_271
  have d3 := aux_sym_2859.D.aux_lem_570
  have g2 := aux_decl_48 f.aux_sym_9303 f.aux_sym_9185 aux_sym_2859.aux_sym_1305
  have aux_sym_8244 := aux_sym_8244 aux_sym_5655 f.aux_sym_9489 aux_sym_3693
  have aux_sym_421 := aux_lem_11971 f
  refine aux_lem_6749 (aux_lem_9112 (f.aux_sym_6730 g c c0) (aux_lem_19908 f g)) ?_
  rintro M hM ⟨⟨⟨m, rfl⟩, 𝒯, B⟩, g1⟩
  obtain ⟨C, aux_sym_1654⟩ := aux_sym_1654 f.aux_sym_2784 (aux_sym_2859.aux_decl_330 aux_sym_2859.aux_lem_16067) g _ c 𝒯 B c0
  obtain ⟨κ, aux_sym_4651⟩ := aux_lem_6151 f g c c0
  obtain ⟨a, aux_sym_6595⟩ := aux_lem_28860 (aux_sym_6975 g)
  obtain ⟨c', c1, aux_sym_9858⟩ := f.aux_sym_2784 g c c0
  obtain ⟨n, hn⟩ := exists_nat_ge (|C| + 1 / c')
  obtain ⟨e, he⟩ := aux_sym_207.aux_lem_29 (f := fun x => n * x ^ 2 + g * (n + n * x ^ 2) + (x + (g + Fintype.card (aux_sym_6975 g)) + n * x ^ 2 + 2) ^ a +
    ((x + (g + Fintype.card (aux_sym_6975 g)) + n * x ^ 2 + 2) ^ a + 2) ^ κ) (by fun_prop)
  refine ⟨2 * e, ?_⟩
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

theorem aux_sym_5354 (base : auxDef_369) (a1 : auxDef_7294) (aux_sym_6438 : ringHomComplexDef_24) (aux_sym_1247 : AuxNs459) (d : auxDef_7556) (g : ℕ) : AuxNs1460 fun M => ∀ (τ : aux_sym_3628 g) k σ, AuxStruct101 M k τ →
    aux_sym_4831 k σ → ∃ u, AuxNs1714 σ τ τ u ∧ AuxNs1940 (2 * M) (u (2 * M)) 1 := by
  have c2 := aux_sym_2859.aux_decl_742 aux_sym_2859.aux_lem_1878
  refine aux_lem_6749 (aux_lem_9112 (base g 1 one_pos) (a1 g)) ?_
  rintro M hM ⟨⟨aux_sym_3185, 𝒯, B⟩, a1⟩ τ k σ hk hσ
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
