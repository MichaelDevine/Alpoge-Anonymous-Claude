import Proofs.WittSubspace.PointBoundsMvpolyPolyInf

noncomputable section
namespace Arithmetic2.PointBounds
open Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open MvPolynomial AbcStatement Height Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Fintype (card)
open Arithmetic2.RelativeForm (ArtinGaloisNs1958 IsMatrixDerivSumEqZeroPred height_2)
variable {F : Type} [Field F]

namespace AbelianHeightsNs290

theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional e t)
    (he : e ≤ e') : Exceptional e' t := by
  obtain ⟨P, hP, ⟨IsPolyCoeffNatDegLePred6, hsum⟩, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h
  exact ⟨P, hP, ⟨IsPolyCoeffNatDegLePred6.trans he, hsum.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, matrix_linear_eq_of_mvpoly_poly_lem_12⟩

theorem mvpoly_poly_le_lem_62 [NumberField F] {γ : Type} [Fintype γ] (c₀ : γ → F) : 1 ≤ height_2 c₀ := by
  have : 0 ≤ ∑ k, ht (c₀ k) :=
    Finset.sum_nonneg fun k _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  simp only [height_2]
  linarith

theorem abelian_heights_le_lem_552 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : a + b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by positivity) _) (hG.2 b)

theorem mono_eq_lem {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g := by
  refine (monotone_nat_of_le_succ (f := fun n => G^[n] g) fun n => ?_) h
  have := abelian_heights_le_lem_552 hG (G^[n] g)
  simp only [Function.iterate_succ_apply']
  omega

end AbelianHeightsNs290

open AbelianHeightsNs290 in
theorem abelian_heights_eq_lem_2952 : AbelianHeightsNs290 := by
  intro IsLogPrimeEqPred init polynomial_rings_eq_lem_4130 a G h_le_hyp_5482 step hiso F _ _ σ _ _ r K k δ l y g ρ x v hr hk hK hρ hy hl ha hx
    core_arithmetic_eq_lem_15176 hH h_eq_hyp_1620
  set H := ∑ i, ht (x i)
  set M := G^[3 * K + 3] g
  set η := mvpolyPolyIdealDef_30 M F
  have h_norm_le_hyp_56 : 1 ≤ η := ((IsLogPrimeEqPred F).2 M).1
  have h_le_hyp_832 : K + 1 ≤ l := by
    have h1 : K + 1 ≤ (K + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    have h2 : 1 ≤ 100 * k := by omega
    have h3 : 1 ≤ y + K + 1 := by omega
    calc K + 1 ≤ (K + 1) ^ 2 := h1
      _ = 1 * (K + 1) ^ 2 * 1 := by ring
      _ ≤ 100 * k * (K + 1) ^ 2 * (y + K + 1) := by gcongr
      _ ≤ l := hl
  have hla : l + 1 < a := lt_of_lt_of_le (Nat.lt_two_pow_self) ha
  have haK : card σ + r ≤ a := by omega
  have hcard : card σ < K := by omega
  have h_le_hyp_11630 : 10 ≤ M := by
    have h1 := abelian_heights_le_lem_552 h_le_hyp_5482 g
    have h2 : G^[1] g ≤ M := mono_eq_lem h_le_hyp_5482 g (by omega)
    simp only [Function.iterate_one] at h2
    have h_dvd_hyp_98 : 2 ^ 3 ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨B, Q, hB0, h_card_le_hyp_130, log_height_finrank_le_lem_62⟩ := polynomial_rings_eq_lem_4130 M K h_le_hyp_11630
  have prop_fld_1538 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have h_lt_hyp_1470 : ∀ j ≤ K, 0 < B j := fun j hj => prop_fld_1538.trans (h_card_le_hyp_130 j hj)
  have h_step_hyp_46636 : B 0 * (1 + η) ≤ H := (mul_le_mul_of_nonneg_right hB0 (by linarith)).trans (by exact_mod_cast hH)
  have h_ne_zero_hyp_280 : 0 ≤ H := (mul_pos (h_lt_hyp_1470 0 (Nat.zero_le _)) (by linarith)).le.trans h_step_hyp_46636
  have hnone : ∀ j ≤ K, ∀ (𝓛 : PolynomialRingsNs116 σ r) (c₀ : 𝓛.γ → F) A, 𝓛.PolynomialRingsNs10 (G^[3 * j] g) →
      ArtinGaloisNs1958 𝓛 c₀ x (Matrix.of v) A → 𝓛.s = 0 →
      height_2 c₀ ≤ H / B j → False := by
    intro j hj 𝓛 c₀ A hS hA hs h_eq_hyp_7622
    have h1 := hiso F σ r _ 𝓛 c₀ x _ A haK hS hA hs
    have h_le_hyp_14222 : (G (G^[3 * j] g) : ℝ) ≤ M := by
      have : G (G^[3 * j] g) ≤ M := by
        rw [← Function.iterate_succ_apply' G]
        exact mono_eq_lem h_le_hyp_5482 g (by omega)
      exact_mod_cast this
    have h_coeff_hyp_82 := h_lt_hyp_1470 j hj
    have h2 : height_2 c₀ * B j ≤ H := (le_div_iff₀ h_coeff_hyp_82).1 h_eq_hyp_7622
    have h3 := mvpoly_poly_le_lem_62 c₀
    have h4 : (M : ℝ) * height_2 c₀ < B j * height_2 c₀ := mul_lt_mul_of_pos_right (h_card_le_hyp_130 j hj) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_14222 (by linarith : (0 : ℝ) ≤ height_2 c₀)]
  have h_eq_hyp_1326 : ∀ j ≤ card σ, Exceptional (2 ^ M) (x ∘ .inl) ∨ ∃ (𝓛 : PolynomialRingsNs116 σ r) (c₀ : 𝓛.γ → F)
      (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.PolynomialRingsNs10 (G^[3 * j] g) ∧ ArtinGaloisNs1958 𝓛 c₀ x (Matrix.of v) A ∧
      𝓛.s + j ≤ card σ ∧ (∀ i, 𝓛.ρ i = rename .inr (ρ i)) ∧ height_2 c₀ + η ≤ H / B j := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨𝓛, c₀, A, hS, hA, hs, hh, h_le_hyp_10960⟩ := init F σ r g ρ x v (fun i => (hρ i).2) hx core_arithmetic_eq_lem_15176
      refine Or.inr ⟨𝓛, c₀, A, by simpa using hS, hA, by omega, h_le_hyp_10960, ?_⟩
      rw [hh, le_div_iff₀ (h_lt_hyp_1470 0 (Nat.zero_le _)), mul_comm]
      exact h_step_hyp_46636
    | succ j ih =>
      intro hj
      rcases ih (by omega) with hE | ⟨𝓛, c₀, A, hS, hA, hs, h_le_hyp_10960, h_eq_hyp_7622⟩
      · exact Or.inl hE
      have h_step_hyp_45132 : j < K := by omega
      rcases Nat.eq_zero_or_pos 𝓛.s with hs0 | hs0
      · exact (hnone j h_step_hyp_45132.le 𝓛 c₀ A hS hA hs0 (by linarith)).elim
      have h_step_hyp_40434 : G (G (G^[3 * j] g)) ≤ M := by
        have e : G^[3 * j + 1 + 1] g = G (G (G^[3 * j] g)) := by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        rw [← e]
        exact mono_eq_lem h_le_hyp_5482 g (by omega)
      have val_fld_2938 : G (G^[3 * j] g) ≤ M := le_trans (by have := abelian_heights_le_lem_552 h_le_hyp_5482 (G (G^[3 * j] g)); omega) h_step_hyp_40434
      have val_fld_4290 : G^[3] (G^[3 * j] g) ≤ M := by
        rw [← Function.iterate_add_apply]
        exact mono_eq_lem h_le_hyp_5482 g (by omega)
      have h_step_hyp_26740 := mvpoly_poly_le_lem_62 c₀
      have h_coeff_hyp_82 := h_lt_hyp_1470 j h_step_hyp_45132.le
      have hQ : (0 : ℝ) < (Q j : ℝ) + 1 := by positivity
      have hbase : ((Q j : ℝ) + 2) ^ G (G (G^[3 * j] g)) * (1 + 2 ^ G (G^[3 * j] g)) * (height_2 c₀ + η) ≤ H := by
        calc ((Q j : ℝ) + 2) ^ G (G (G^[3 * j] g)) * (1 + 2 ^ G (G^[3 * j] g)) * (height_2 c₀ + η)
            ≤ ((Q j : ℝ) + 2) ^ M * (1 + 2 ^ M) * (height_2 c₀ + η) := by
              gcongr
              · linarith [(Nat.cast_nonneg (Q j) : (0 : ℝ) ≤ Q j)]
              · norm_num
          _ ≤ B j * (height_2 c₀ + η) := mul_le_mul_of_nonneg_right (log_height_finrank_le_lem_62 j h_step_hyp_45132).1 (by linarith)
          _ ≤ H := by rw [mul_comm]; exact (le_div_iff₀ h_coeff_hyp_82).1 h_eq_hyp_7622
      rcases step F σ r K k δ l y (G^[3 * j] g) (Q j) 𝓛 c₀ x (Matrix.of v) A H η hr hs0
          hk hK (fun i => ⟨ρ i, h_le_hyp_10960 i, (hρ i).1⟩) hy hl ha hS hA rfl h_eq_hyp_1620 (((IsLogPrimeEqPred F).2 _).2.2 _ h_step_hyp_40434) hbase with
        hE | ⟨h_step_hyp_10992, c', A', hS', hA', hs', h_step_hyp_59820, h_eq_hyp_8634⟩
      · exact Or.inl (abelian_heights_prop_lem_178 hE (Nat.pow_le_pow_right (by norm_num) val_fld_2938))
      refine Or.inr ⟨h_step_hyp_10992, c', A', ?_, hA', by omega, fun i => h_step_hyp_59820 i _ (h_le_hyp_10960 i), ?_⟩
      · rw [show 3 * (j + 1) = 3 + 3 * j by ring, Function.iterate_add_apply]
        exact hS'
      have hN : ((G^[3] (G^[3 * j] g) : ℕ) : ℝ) ≤ M := by exact_mod_cast val_fld_4290
      have h_eq_hyp_6100 : (2 : ℝ) ^ G (G^[3 * j] g) * (height_2 c₀ + η) ≤ 2 ^ M * (H / B j) :=
        mul_le_mul (pow_le_pow_right₀ one_le_two val_fld_2938) h_eq_hyp_7622 (by linarith) (by positivity)
      have hmax : max ((2 : ℝ) ^ G (G^[3 * j] g) * (height_2 c₀ + η)) (H / ((Q j : ℝ) + 1)) ≤
          2 ^ M * (H / B j) + H / ((Q j : ℝ) + 1) :=
        max_le (le_add_of_le_of_nonneg h_eq_hyp_6100 (div_nonneg h_ne_zero_hyp_280 hQ.le))
          (le_add_of_nonneg_left (by positivity))
      have h_le_hyp_11478 : 0 ≤ max ((2 : ℝ) ^ G (G^[3 * j] g) * (height_2 c₀ + η)) (H / ((Q j : ℝ) + 1)) :=
        le_max_of_le_right (div_nonneg h_ne_zero_hyp_280 hQ.le)
      calc height_2 c' + η ≤ height_2 c₀ + η + (G^[3] (G^[3 * j] g) : ℕ) *
            max (2 ^ G (G^[3 * j] g) * (height_2 c₀ + η)) (H / ((Q j : ℝ) + 1)) := by linarith
        _ ≤ H / B j + (M : ℝ) * (2 ^ M * (H / B j) + H / ((Q j : ℝ) + 1)) :=
          add_le_add h_eq_hyp_7622 (mul_le_mul hN hmax h_le_hyp_11478 prop_fld_1538.le)
        _ = H * ((1 + M * 2 ^ M) / B j + M / ((Q j : ℝ) + 1)) := by ring
        _ ≤ H * (1 / B (j + 1)) := mul_le_mul_of_nonneg_left (log_height_finrank_le_lem_62 j h_step_hyp_45132).2 h_ne_zero_hyp_280
        _ = H / B (j + 1) := by ring
  rcases h_eq_hyp_1326 (card σ) le_rfl with hE | ⟨𝓛, c₀, A, hS, hA, hs, -, h_eq_hyp_7622⟩
  · exact hE
  · exact (hnone (card σ) hcard.le 𝓛 c₀ A hS hA (by omega) (by linarith)).elim

end Arithmetic2.PointBounds
