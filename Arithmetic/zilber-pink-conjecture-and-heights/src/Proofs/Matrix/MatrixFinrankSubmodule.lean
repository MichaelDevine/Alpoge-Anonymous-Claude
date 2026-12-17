import Proofs.Matrix.MatrixTraceFinrank4
import Proofs.Matrix.MatrixDetTraceNeZero
import Proofs.Matrix.MatrixComplexFinsetEq6
import Proofs.Matrix.MatrixTraceSubmodule

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_7320
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem aux_lem_1362 (aux_sym_10256 : aux_sym_3740) (aux_sym_7881 : aux_sym_3620.auxDef_8300) : auxDef_6398 := by
  intro g c c0 R₀ hR hκ hcR
  obtain ⟨C, A, aux_sym_8407, hA, aux_sym_7881⟩ : ∃ (C : ℝ) (A : ℕ), A ≤ aux_sym_3620.E 12 R₀ ∧ C ≤ A ∧ aux_sym_3620.AuxNs3778 g c C :=
    ⟨_, _, le_rfl, le_rfl, aux_sym_7881 g c R₀ hR hκ c0 hcR⟩
  obtain ⟨a, aux_sym_6691, aux_sym_7014⟩ := aux_sym_2859.Z.aux_lem_9389 (aux_sym_6975 g) _ (hR.E 1) (aux_sym_3620.aux_sym_1244 hR hκ)
  rw [aux_sym_3620.aux_eq_lem_9873] at aux_sym_6691
  refine ⟨A + 2 + a, aux_sym_3620.aux_sym_302 (k := 12) hR (by have := aux_sym_3620.up (k := 12) aux_sym_6691; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373), fun 𝔩 τ h => ⟨fun N hr hd => ?_, fun X aux_sym_2679 hs => ?_⟩⟩
  · obtain ⟨v, aux_sym_6589, aux_sym_2167⟩ := aux_sym_7881 𝔩 τ N hr h hd
    have aux_sym_3759 : (N : ℚ) ≠ 0 := by exact_mod_cast hd.1.ne'
    have e : ∀ i j a b, (N : ℚ) * ((N : ℚ)⁻¹ • aux_sym_2859.AuxNs283 (aux_sym_2859.aux_sym_3395 v)) (single i j 1) a b = v (a, b) (i, j) := by
      intro i j a b
      simp [aux_sym_2859.AuxNs283, aux_sym_2859.aux_sym_5049, aux_sym_2859.aux_sym_3395, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and, aux_sym_3759,
        -Fintype.sum_sum_type]
    refine aux_sym_2859.aux_lem_2887 (C := 𝔩.toSubmodule) hd.1 (fun x => Submodule.smul_mem _ _ ?_) (fun x hx => ?_)
      (fun i j a b => ?_) fun i j a b => ⟨_, e i j a b⟩
    · rw [aux_sym_2859.aux_sym_441]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      rw [← aux_sym_2859.aux_eq_lem_4315, ← aux_sym_2859.eq_of_matrix_lem_607]
      exact (aux_sym_2167 _).1
    · obtain ⟨e, z, e0, hz⟩ := aux_sym_2859.aux_lem_18546 x
      have : (N : ℚ) • aux_sym_2859.aux_sym_3395 z = aux_sym_2859.aux_sym_3395 (aux_sym_2859.AuxNs283 v z) := sub_eq_zero.1 (aux_sym_5360 aux_sym_10256 h _
        (sub_mem (𝔩.smul_mem _ (hz ▸ 𝔩.smul_mem _ hx)) (aux_sym_2167 z).1) (aux_sym_2167 z).2)
      rw [aux_sym_2859.eq_of_matrix_lem_607, ← hz, map_smul, smul_comm] at this
      rw [LinearMap.smul_apply, ← smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) this, inv_smul_smul₀ aux_sym_3759]
    · have p2 : (2 : ℝ) ≤ N + 2 := by simp
      rw [← Nat.abs_cast N, ← abs_mul, Nat.abs_cast, ← Rat.cast_natCast N, ← Rat.cast_mul, e, Rat.cast_intCast,
        Rat.cast_natCast]
      refine (aux_sym_6589 _ _).trans (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _)))
      rw [pow_add]
      exact mul_le_mul (hA.trans (aux_sym_2859.aux_le_lem_4037 p2 A)) (by gcongr; linarith) (by positivity) (by positivity)
  · obtain ⟨N, h1, h2⟩ := (aux_sym_7014 𝔩.toSubmodule X aux_sym_2679 hs).2 (aux_sym_5360 aux_sym_10256 h)
    exact ⟨N, h1, h2.trans (pow_le_pow_right₀ (by linarith) (by omega))⟩

theorem finrank_le_lem_37 (f2 : aux_sym_2859.aux_sym_4354) {g M R₀ : ℕ} (G : aux_sym_3620.aux_sym_8606 g M R₀) : ∃ C : ℝ, C ≤ aux_sym_3620.E 3 R₀ ∧ ∀ (τ : aux_sym_3628 g) k η,
    AuxNs143 (1 / N.aux_sym_27 g) τ → AuxStruct101 M k τ → AuxNs211 M k τ η → ∀ i j, |aux_sym_822 τ i j| ≤ C * ((Module.finrank ℚ k + 1) * η + 1) := by
  obtain ⟨hR, hκ⟩ := aux_sym_3620.aux_le_lem_4219 G
  obtain ⟨c, C, δ, aux_sym_4538, c0, hcR, B, -, C0, δ0, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, de⟩ := aux_sym_3620.norm_exp_le_lem_11 G
  rw [← aux_sym_4538]
  obtain ⟨c', aux_sym_7089, c1, aux_sym_9858⟩ := aux_lem_20946 g c c0 R₀ hR hκ hcR
  refine ⟨1 / c' + (|Real.log C - (4 ^ g : ℕ) * Real.log δ| + (4 ^ g : ℕ)) / δ / c, aux_sym_3620.aux_decl_526 (k := 2) hR (by
    have := aux_sym_3620.aux_le_lem_179 2 aux_sym_8407; have := aux_sym_3620.aux_le_lem_179 2 aux_sym_6691; have := aux_sym_3620.aux_le_lem_179 2 aux_sym_5404; have := aux_sym_3620.aux_le_lem_179 2 aux_sym_9087
    have := aux_sym_3620.aux_le_lem_179 2 hcR; have := aux_sym_3620.aux_sym_8093 2 hκ; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373),
    fun τ k η hr hk ⟨aux_sym_5940, s, s0, hs⟩ i j => ?_⟩
  clear aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 aux_sym_7089 hcR hκ hR aux_sym_4538 G
  obtain ⟨⟨l, hl⟩, -, de⟩ := de τ hr
  obtain ⟨T, hT, aux_sym_8380⟩ := B.aux_sym_4076 τ hk.1
  have := hk.2.1
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  have h1 : ∀ i ∈ T, δ * Real.exp (-((Module.finrank ℚ k + 1) * η)) ≤ ‖aux_sym_9136 M τ i‖ := fun i hi => by
    have a := f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 aux_sym_8380 i hi)) aux_sym_5940 (hs i).2.1 (hs i).2.2
    have b : ‖s * aux_sym_9136 M τ l‖ ≤ _ := (hs l).2.2 (RingEquiv.refl ℂ)
    rw [norm_mul] at a b
    rw [add_one_mul, neg_add', Real.exp_sub, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos η)]
    calc _ ≤ ‖aux_sym_9136 M τ l‖ * (‖s‖ * ‖aux_sym_9136 M τ i‖) := mul_le_mul hl a (Real.exp_pos _).le (norm_nonneg _)
      _ = ‖aux_sym_9136 M τ i‖ * (‖s‖ * ‖aux_sym_9136 M τ l‖) := by ring
      _ ≤ _ := by gcongr
  generalize (Module.finrank ℚ k + 1) * η = x at x0 h1 ⊢
  have h2 := (Finset.prod_le_prod₀ (fun _ _ => by positivity) h1).trans ((norm_prod _ _).symm.trans_le (de T hT))
  rw [Finset.prod_const, B.card T hT] at h2
  have C0 : 0 < C := (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 (lt_of_lt_of_le (by positivity) h2)
  replace h2 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul δ0.ne' (Real.exp_ne_zero _), Real.log_mul C0.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_exp] at h2
  have aux_sym_3129 := fun i (_ : i ∈ Finset.univ) => c0.le.trans (hr.2.1 i)
  have h3 : |aux_sym_209 (τ.map im) i j| ≤ (∑ i, (τ i i).im) / c := by
    have := div_nonneg (Finset.sum_nonneg aux_sym_3129) c0.le
    obtain i | i := i <;> obtain j | j := j
    exacts [abs_zero.trans_le this, (le_div_iff₀' c0).2 ((hr.2.2.1 i j).trans
      (Finset.single_le_sum aux_sym_3129 (Finset.mem_univ i))), abs_zero.trans_le this, abs_zero.trans_le this]
  have h4 := (le_div_iff₀' c1).2 ((aux_sym_9858 τ hr).2 i j)
  have h5 := abs_sub (aux_sym_822 τ i j + aux_sym_209 (τ.map im) i j) (aux_sym_209 (τ.map im) i j)
  rw [add_sub_cancel_right] at h5
  rw [add_mul]
  refine h5.trans (add_le_add (h4.trans (le_mul_of_one_le_right (by positivity) (by linarith))) (h3.trans ?_))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  gcongr
  rw [le_div_iff₀' δ0]
  nlinarith [le_abs_self (Real.log C - (4 ^ g : ℕ) * Real.log δ), Nat.cast_nonneg (α := ℝ) (4 ^ g),
    mul_nonneg (abs_nonneg (Real.log C - (4 ^ g : ℕ) * Real.log δ)) x0]

theorem aux_lem_25609 (f2 : aux_sym_2859.aux_sym_4354) : aux_sym_3620.finrankDef_29 := fun _ _ _ G τ k η h1 h2 h3 i j =>
  let ⟨_, b, H⟩ := finrank_le_lem_37 f2 G
  (H τ k η h1 h2 h3 i j).trans (mul_le_mul_of_nonneg_right (aux_sym_3620.aux_le_lem_10282 b) (by have := h3.1; positivity))

theorem le_of_log_lem_31 (a d N : ℕ) (h : (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a) :
    N ≤ (d + 2) ^ ((2 + (2 * (a + 1) + 1) * (a + 1)) * 2) := by
  obtain rfl | aux_sym_3759 := N.eq_zero_or_pos
  · exact Nat.zero_le _
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast aux_sym_3759
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  obtain ⟨y, aux_sym_2778, hy⟩ : ∃ y : ℝ, 1 ≤ y ∧ y ^ (2 * (a + 1)) = 3 * N :=
    ⟨_, Real.one_le_rpow (by linarith) (by positivity), Real.rpow_inv_natCast_pow (by positivity) (by omega)⟩
  have aux_sym_7933 := Real.log_nonneg aux_sym_2778
  have l1 := Real.log_le_self (zero_le_one.trans aux_sym_2778)
  have p2 : (2 : ℝ) ≤ d + 2 := by linarith
  have m1 := aux_sym_2859.aux_le_lem_4037 p2 (2 * (a + 1))
  have aux_sym_1112 : (1 : ℝ) ≤ (2 * (a + 1) : ℕ) := by exact_mod_cast (by omega)
  rw [← hy, Real.log_pow] at h
  have h1 : d * ((2 * (a + 1) : ℕ) * Real.log y) + 2 ≤ (d + 2) ^ (2 * (a + 1) + 1) * y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m1 (by linarith)) (by linarith))
    generalize ((2 * (a + 1) : ℕ) : ℝ) = m at aux_sym_1112
    nlinarith [mul_le_mul_of_nonneg_left l1 (mul_nonneg d0 (zero_le_one.trans aux_sym_1112)), one_le_mul_of_one_le_of_one_le aux_sym_1112 aux_sym_2778]
  replace h := h.trans ((pow_le_pow_right₀ (by nlinarith [mul_nonneg d0 (mul_nonneg (zero_le_one.trans aux_sym_1112) aux_sym_7933)])
    a.le_succ).trans (pow_le_pow_left₀ (by positivity) h1 _))
  rw [mul_pow, ← pow_mul] at h
  rw [pow_mul'] at hy
  have h2 : y ^ (a + 1) ≤ (d + 2) ^ (2 + (2 * (a + 1) + 1) * (a + 1)) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < y ^ (a + 1) by positivity)
    rw [← sq, hy, pow_add, mul_assoc]
    exact mul_le_mul (by nlinarith) h (by linarith) (by positivity)
  exact_mod_cast (show (N : ℝ) ≤ _ by linarith).trans (hy.symm.trans_le (aux_le_lem_1669 (by positivity) h2 2))

open aux_sym_2859 in
theorem exists_of_ring_hom_complex_lem_8 (aux_sym_6438 : ringHomComplexDef_24) (d : auxDef_7556) (c2 : aux_sym_2859.auxDef_11752) {g M : ℕ} {c' : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (hM : 0 < M) (aux_sym_3185 : 4 ∣ M)
    (B : Base g M c' 𝒯) (a1 : ringHomComplexDef_52 g M) (τ : aux_sym_3628 g) (k : AuxStruct297) (σ : ℂ ≃+* ℂ) (hk : AuxStruct101 M k τ) (hσ : aux_sym_34 k σ) :
    ∃ u, AuxNs1714 σ τ τ u ∧ (aux_sym_9078.AuxNs1940 4 (u 4) 1 ∨ aux_sym_9078.AuxNs1940 4 (u 4) (-1)) := by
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
    obtain ⟨m, hm⟩ := aux_sym_4059.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, aux_sym_27, aux_sym_27, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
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
  have aux_sym_5663 : 4 ∣ 2 * M ^ 2 := (aux_sym_3185.pow two_ne_zero).mul_left 2
  have u4 := (aux_iff_lem_503.1 (mk.aux_sym_6375 4 _ (by positivity) aux_sym_5663)).trans (aux_iff_lem_503.1 (aux_sym_7137 aux_sym_5663 u1))
  refine ⟨_, (aux_sym_6438 g).1 σ _ _ _ _ _ _ mk ((aux_sym_6438 g).2 γ τ' mk.tgt h_step_30728), ?_⟩
  simpa only [aux_iff_lem_503, map_mul, u4, map_one, mul_one] using h_step_30728

end aux_sym_9078.aux_sym_7320
