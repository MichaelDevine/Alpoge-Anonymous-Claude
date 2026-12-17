import Proofs.Polynomial.PolyMatrixRingHomEq3
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation3

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.AuxNs2418
open Matrix Complex aux_sym_9078.aux_sym_918
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open aux_sym_9078.aux_sym_6091

theorem aux_lem_19090 (aux_sym_6922 : auxDef_5028) (aux_sym_1814 : auxDef_11512) (aut : F.auxDef_11238) (sys : auxDef_11178) : primeComplexDef_18 := by
  rintro g M lv c₀ τ k 𝔥 N₀ v l a₁ O z π ⟨hτ, fd, h_step_36945, rk⟩ n0 a p lp lt v1 h_step_18391 h_step_47251 h_step_36118 aux_sym_4537 aux_sym_6534 la
  obtain ⟨𝒯, ⟨M0, d, -⟩, -⟩ := lv.2.1
  have : NumberField k := ⟨⟩
  have aux_sym_7933 := lp.pos
  have : NeZero l := ⟨aux_sym_7933.ne'⟩
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 d; omega)
  obtain ⟨S, H⟩ := aux_lem_4344 sys aux_sym_7933 hτ n0
  rw [← Nat.cast_mul] at v1
  have aux_sym_2124 := aux_lem_11383 O (Dvd.intro_left M rfl) v1
  have v2 : O.valuation 2 = 1 := aux_lem_11383 O (a := 2) ((Dvd.dvd.trans (by norm_num) d).mul_right l) v1
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq π aux_sym_7933
  have t0 : t ≠ 0 := by rintro rfl; exact h_step_47251 (zero_pow aux_sym_7933.ne')
  have ta := (aux_sym_6397.of_complex_lem_325 k h_step_18391).of_pow aux_sym_7933
  obtain ⟨q, q0, aux_sym_10744⟩ := aux_sym_6397.aux_ne_zero_lem_712 O (aux_sym_6397.of_complex_lem_325 k h_step_18391) h_step_47251 h_step_36118
  rw [map_pow] at h_step_36118 aux_sym_4537 aux_sym_6534
  have aux_sym_3879 : O.valuation t < 1 := (pow_lt_one_iff_of_nonneg zero_le' aux_sym_7933.ne').1 h_step_36118
  obtain ⟨σ, fx, aux_sym_8025, ne⟩ := aux_sym_6397.aux_sym_4978 k (aux_sym_6397.aux_lem_11536 aut) O q0 aux_sym_10744 ta fun b hb e =>
    (pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 t0)) aux_sym_3879 lp.one_lt).not_ge (e ▸ aux_sym_4537 b hb (e ▸ aux_sym_3879))
  have pr := aux_lem_30912 aux_sym_7933
  obtain ⟨i, -, hi⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ t / t) (by
    rw [div_pow, ← map_pow, fx _ h_step_18391, div_self h_step_47251])
  have hi1 : ex (1 / l) ^ i ≠ 1 := fun e => ne ((div_eq_one_iff_eq t0).1 (hi ▸ e))
  obtain ⟨u, mk, aux_sym_1945, κ, hκ⟩ := aux_sym_6922 g M lv σ c₀ τ hτ τ hτ n0 (fx _ h_step_36945) fun c => fx _ (rk c₀ c)
  have aux_sym_1102 : 0 < 32 * l ^ 2 := by positivity
  have h_step_13375 : AuxNs1940 32 (u 32) 1 := by
    have : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 lv.1
    exact aux_sym_10467 (mk.aux_sym_6375 _ _ (by omega) this) (aux_sym_7137 this aux_sym_1945)
  have cm := aux_lem_8928 (mk.aux_sym_6375 (2 * l * l) _ aux_sym_1102 ⟨16, by ring⟩) (aux_sym_1814 g σ τ u 𝔥 N₀ v mk
    (.inl (aux_sym_10467 (mk.aux_sym_6375 4 32 (by norm_num) (by norm_num)) (aux_sym_7137 (by norm_num) h_step_13375))) a p _ (by positivity))
  replace h_step_13375 := aux_sym_10467 (aux_lem_27892 (mk.aux_sym_6375 _ _ aux_sym_1102 (Dvd.intro _ rfl))) h_step_13375
  have aux_sym_4960 : aux_sym_9860 (32 * l ^ 2) (u (32 * l ^ 2)) := by
    obtain ⟨m, h1, h2⟩ := mk.mul _ aux_sym_1102
    have p1 := aux_lem_30912 aux_sym_1102
    rw [eq_of_ring_hom_complex_lem_53 aux_sym_8025 (by
      rw [show ((32 * l ^ 2 : ℕ) : ℂ) = 2 ^ 5 * l ^ 2 by push_cast; ring, map_mul, map_pow, map_pow, v2, aux_sym_2124]
      simp) p1.pow_eq_one, div_eq_mul_one_div (m : ℂ), aux_sym_6397.aux_lem_5761] at h1
    obtain ⟨c, hc⟩ := (p1.zpow_eq_one_iff_dvd (m - 1)).1 (by
      rw [zpow_sub_one₀ (aux_ne_zero_lem_866 _), ← h1, mul_inv_cancel₀ (aux_ne_zero_lem_866 _)])
    exact aux_sym_10467 h2 (aux_sym_6397.aux_sym_4059.2 ⟨c • J (Fin g) ℤ, by rw [smul_smul, ← hc, sub_smul, one_smul]; abel⟩)
  replace hκ := hκ l _ aux_sym_1102 dvd_rfl
  generalize u (32 * l ^ 2) = h at *
  obtain ⟨h', -, aux_sym_4725⟩ := aux_eq_lem_1393 (K := l) (aux_sym_7137 ⟨32 * l, by ring⟩ aux_sym_4960)
  obtain ⟨m, lm, hm⟩ := eq_of_matrix_zmod_lem_23 lp (by simp; omega) (IsUnit.of_mul_eq_one _ aux_sym_4725)
  obtain ⟨N, hN⟩ := aux_sym_6397.aux_sym_4059.1 (aux_sym_6397.aux_lem_23070 lo (A := h ^ (m * l * (8 * M ^ 2)))
    (by rw [aux_sym_4059] at h_step_13375 ⊢; rw [map_pow, h_step_13375, map_one, one_pow]) (aux_sym_7878 _ _)
    (by rw [aux_sym_4059, map_pow, pow_mul, hm, one_pow, map_one]))
  have aux_sym_2971 : h ^ (m * l * (8 * M ^ 2)) = 1 + (2 * l : ℤ) • (16 : ℤ) • N := by rw [hN]; push_cast; module
  have aux_sym_7761 : aux_sym_9860 (2 * l * l) h := aux_sym_7137 ⟨16, by ring⟩ aux_sym_4960
  have it : ∀ n x, σ^[n] (aux_decl_215 l c₀ τ x) = (ex (1 / (8 * M ^ 2)) ^ κ) ^ n * aux_decl_215 l c₀ τ (h ^ n *ᵥ x) := fun n x => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_mul, map_pow, map_pow, fx _ h_step_36945, hκ, mulVec_mulVec, ← pow_succ',
        ← mul_assoc, ← pow_succ]
  have aux_sym_7014 : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    exact_mod_cast (aux_lem_30912 (show 0 < 8 * M ^ 2 by positivity)).pow_eq_one
  refine ⟨(16 : ℤ) • N, (i * (m * (8 * M ^ 2)) * a₁ : ℕ), fun e => ?_,
    aux_lem_28052 aux_sym_7933 (aux_sym_2971 ▸ aux_lem_19458 aux_sym_7761 _) (aux_sym_2971 ▸ aux_lem_29544 aux_sym_7761 cm _), fun b η D j ⟨aux_sym_1531, aux_sym_6589⟩ => ?_⟩
  · have aux_sym_2908 : ¬ l ∣ M := fun e => by have := Nat.le_of_dvd M0 e; omega
    have h_step_23250 : ¬ l ∣ 8 := fun e => aux_sym_2908 (e.trans (Dvd.dvd.trans (by norm_num) lv.1))
    exact lp.not_dvd_mul (lp.not_dvd_mul   (fun e => hi1 ((pr.pow_eq_one_iff_dvd i).2 e))
      (lp.not_dvd_mul lm (lp.not_dvd_mul   h_step_23250 fun e => aux_sym_2908 (lp.dvd_of_dvd_pow e)))) la (Int.natCast_dvd_natCast.1 e)
  · rw [aux_sym_6534, ← pow_mul, ← pow_mul] at aux_sym_6589
    obtain ⟨c, s, hs, e⟩ := aux_sym_939 (q := aux_sym_251 (((16 : ℤ) • N) *ᵥ b) b) (n := m * l * (8 * M ^ 2)) aux_sym_8025 lp aux_sym_2124 t0 ta
      (aux_lem_2145 M0 d aux_sym_7933 S (fun c => aux_sym_6397.of_complex_lem_325 k (rk c₀ c)) _) pr.pow_eq_one hi1
      (by rw [hi, div_mul_cancel₀ _ t0]) (by
        have e1 : ∀ x, h ^ (m * l * (8 * M ^ 2)) *ᵥ x = x + (4 * (2 * l) : ℤ) • (4 : ℤ) • N *ᵥ x := fun x => by
          rw [aux_sym_2971, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec]; module
        rw [it, pow_right_comm, pow_mul', aux_sym_7014, one_pow, one_pow, one_mul, e1, aux_sym_6397.aux_eq_lem_15237 S, ← aux_sym_6397.aux_eq_lem_7273 aux_sym_7933.ne']
        congr 1
        refine aux_sym_6397.aux_eq_lem_14873 S (8 * aux_sym_251 (N *ᵥ b) η + 8 * aux_sym_251 (N *ᵥ η) b + 4 * l * aux_sym_251 (N *ᵥ η) η) ?_
        simp only [smul_mulVec, mulVec_add, mulVec_smul, aux_sym_6397.aux_eq_lem_9358, aux_sym_6397.aux_eq_lem_2747, aux_sym_6397.aux_eq_lem_6916, aux_sym_6397.aux_eq_lem_12349]
        ring) aux_sym_1531 aux_sym_6589
    exact ⟨c, s, hs, by rw [← e]; push_cast; ring⟩

end aux_sym_9078.AuxNs2418
