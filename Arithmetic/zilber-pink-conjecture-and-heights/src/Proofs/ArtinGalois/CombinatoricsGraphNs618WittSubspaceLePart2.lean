module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois678
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart8
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618IdealNormIdeal

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {sumDef_204 : κ → ℕ} [∀ α, NeZero (sumDef_204 α)] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364]

private theorem witt_subspace_le_of_inf_place_lem_20 {x : L} {r : ℝ} (h : ∀ φ : L →+* ℂ, ‖φ x‖ ≤ r) :
    NumberField.house x ≤ r :=
  (NumberField.canonicalEmbedding.norm_le_iff x r).2 h

private theorem artin_galois_le_lem_3756 {N a : ℝ} {d : ℕ} (hd : 0 < d) (hN : 0 ≤ N) (ha : 0 ≤ a)
    (h : N ≤ a ^ d) : N ^ ((1 : ℝ) / d) ≤ a := by
  calc N ^ ((1 : ℝ) / d) ≤ (a ^ d) ^ ((1 : ℝ) / d) := Real.rpow_le_rpow hN h (by positivity)
    _ = a := by rw [one_div, Real.pow_rpow_inv_natCast ha hd.ne']

private theorem artin_galois_ne_lem_52 (p : CoreArithmeticNs226 L) : p.1.prime_eventually_lem ≠ ⊥ := by
  intro h
  have hm : ((p.1.P : ℕ) : 𝓞 L) ∈ p.1.prime_eventually_lem := prime_mem_lem_20 p.1.ι
  rw [h, Ideal.mem_bot] at hm
  exact (Nat.cast_ne_zero.2 p.1.P.2.ne_zero) hm

namespace ArtinGaloisNs2172
variable (D : ArtinGaloisNs2172 w c c₁ k κ sumDef_204 matrix_linear_exists_lem_1364)

theorem log_disjoint_sum_mem_lem : Disjoint D.Ps D.P₂ := by
  rw [Finset.disjoint_left]
  intro p hp hp2
  exact (D.prop_fld_2152 p hp).2.2.2.2 ((finrank_log_prime_iff_lem D.Qs p).1 hp2)

theorem log_sum_mem_lem_10 : ∑ p ∈ D.P₂, w.galoisLogCardDef p = Real.log D.N₀ := by
  classical
  have h := sum_mem_of_prime_lem (L := L) D.Qs (fun _ => (1 : ℝ))
  rw [Finset.filter_true_of_mem fun Q hQ => (D.prop_fld_1326 Q hQ).1] at h
  simp only [mul_one] at h
  have hw : ∀ p : CoreArithmeticNs226 L, w.galoisLogCardDef p = Real.log (p.1.P : ℕ) / Module.finrank ℚ L := by
    intro p
    simp only [Ext.galoisLogCardDef]
    rw [w.finrank_card_le_lem_2]
  simp only [hw]
  rw [show D.P₂ = IsPrimeAbsPrimeIffPred D.Qs from rfl, h, ArtinGaloisNs2172.N₀, Nat.cast_prod,
    Real.log_prod (fun Q _ => by exact_mod_cast Q.2.ne_zero)]

open Classical in
theorem coprime_exists_of_sum_lem (hc : 20 * c₁ + 1 ≤ c) :
    ∃ π : CoreArithmeticNs226 L → 𝓞 L, ∀ p ∈ D.Ps ∪ D.P₂, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      NumberField.house ((π p : 𝓞 L) : L) ≤ D.sc'.T ∧ NumberField.house ((π p : L)⁻¹) ≤ D.sc'.T ∧
      D.idealDef_218 p ≠ ⊥ ∧ D.idealDef_218 p ≤ Ideal.span {π p} ∧
      ∀ α, D.sc'.T ^ c₁ * ((Ideal.absNorm (D.idealDef_218 p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ D.Ω α := by
  have val_fld_5822 : (1 : ℝ) ≤ D.sc.T := by linarith [D.sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) ≤ D.sc.T := by linarith
  have hT' : D.sc'.T = D.sc.T ^ 20 := D.inner'.2.2.2.2.1
  have h_le_hyp_12366 : D.sc.T ≤ D.sc.T ^ 20 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h_step_hyp_45072 : D.sc'.T ^ c₁ = D.sc.T ^ (20 * c₁) := by rw [hT', ← pow_mul]
  have hd : 0 < Fintype.card w.D := w.card_lt_lem
  have hdr : Fintype.card w.D = Module.finrank ℤ (𝓞 L) := by
    rw [w.finrank_card_le_lem_2, NumberField.RingOfIntegers.rank]
  have hm0 : 0 < w.m0 := w.val_fld_6436.val_fld_5288
  have prop_fld_2202 : (100 : ℝ) ≤ w.artinGaloisDef_1328 := w.val_fld_6436.hundred
  have h_lt_hyp_1582 : 0 < D.N₀ := Finset.prod_pos fun Q _ => Q.2.pos
  have hN₀ : (1 : ℝ) ≤ D.N₀ := by exact_mod_cast h_lt_hyp_1582
  have hu : ∀ α, D.sc.T ^ c ≤ (D.u α : ℝ) := by
    intro α
    have hq : (1 : ℝ) ≤ (D.q₀ : ℝ) ^ ((((D.scheme_eq_lem_284 α).n : ℝ) + 1) / (Fintype.card w.D : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast D.q₀.2.one_lt.le) (by positivity)
    exact le_trans (le_mul_of_one_le_right (pow_nonneg val_fld_2864 _) hq) (D.card_le_fld_26 α)
  have deriv_coeff_nat_deg_le_lem_6 : D.sc.T ^ (20 * c₁) * D.sc.T ≤ D.sc.T ^ c := by
    rw [← pow_succ]; exact pow_le_pow_right₀ val_fld_5822 hc
  have h_exists_hyp_204 : D.sc.T ^ (20 * c₁) ≤ D.sc.T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_step_hyp_61992 : ∀ α, (D.Ω α : ℝ) = w.m0 * (D.N₀ * D.u α) := by
    intro α; simp only [ArtinGaloisNs2172.Ω, ArtinGaloisNs2172.M]; push_cast; ring
  have h_ideal_hyp_130 : Ideal.span {((w.m0 : ℕ) : 𝓞 L)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.2 hm0.ne'
  have h_step_hyp_61588 := fun p : CoreArithmeticNs226 L => w.val_fld_6436.short p.1.prime_eventually_lem (artin_galois_ne_lem_52 p)
  choose πs h_mem_hyp_518 𝔪 h_step_hyp_16066 h_step_hyp_28742 hφ using h_step_hyp_61588
  refine ⟨fun p => if p ∈ D.Ps then πs p else ((p.1.P : ℕ) : 𝓞 L), ?_⟩
  intro p hp
  by_cases hPs : p ∈ D.Ps
  · have hn : D.idealDef_218 p = p.1.prime_eventually_lem * Ideal.span {((w.m0 : ℕ) : 𝓞 L)} := by
      rw [ArtinGaloisNs2172.idealDef_218, if_pos hPs]; rfl
    obtain ⟨-, h_step_hyp_54798, h_step_hyp_50318, -, -⟩ := D.prop_fld_2152 p hPs
    obtain ⟨h_eq_zero_hyp_4, -, hf⟩ := PolynomialRingsNs2332.ideal_norm_ideal_finrank_le_lem_8 p
    simp only [if_pos hPs]
    have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
    have h_abs_le_hyp_186 : ((p.1.P : ℕ) : ℝ) ≤ D.sc.T := le_trans (le_self_pow₀ hP1 hd.ne') h_step_hyp_50318
    have h_card_hyp_30 : w.artinGaloisDef_1328 ≤ D.sc.T ^ 20 := le_trans (by linarith) h_le_hyp_12366
    have h_step_hyp_62530 : (Ideal.absNorm p.1.prime_eventually_lem : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D := by
      rw [h_eq_zero_hyp_4]; push_cast
      exact pow_le_pow_right₀ hP1 (by rw [w.finrank_card_le_lem_2]; exact hf)
    have h_ideal_norm_ideal_le_hyp_12 : (1 : ℝ) ≤ (Ideal.absNorm p.1.prime_eventually_lem : ℝ) := by
      rw [h_eq_zero_hyp_4]; push_cast; exact one_le_pow₀ hP1
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : (Ideal.absNorm p.1.prime_eventually_lem : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ ((p.1.P : ℕ) : ℝ) :=
      artin_galois_le_lem_3756 hd (by positivity) (by linarith) h_step_hyp_62530
    have h_ideal_norm_ideal_le_hyp_20 : (1 : ℝ) ≤ (Ideal.absNorm p.1.prime_eventually_lem : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) :=
      Real.one_le_rpow h_ideal_norm_ideal_le_hyp_12 (by positivity)
    have h_step_hyp_7016 : w.artinGaloisDef_1328 * ((p.1.P : ℕ) : ℝ) ≤ D.sc.T ^ 20 := by
      calc w.artinGaloisDef_1328 * ((p.1.P : ℕ) : ℝ) ≤ D.sc.T * D.sc.T := mul_le_mul (by linarith) h_abs_le_hyp_186 (by linarith) val_fld_2864
        _ = D.sc.T ^ 2 := by ring
        _ ≤ D.sc.T ^ 20 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
    refine ⟨RingHom.mem_ker.1 (h_mem_hyp_518 p), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0
      have h2 : p.1.prime_eventually_lem * 𝔪 p = ⊥ := by
        rw [← h_step_hyp_16066 p, h0]; exact Ideal.span_singleton_eq_bot.2 rfl
      rcases Ideal.mul_eq_bot.1 h2 with h | h
      · exact artin_galois_ne_lem_52 p h
      · have h3 := h_step_hyp_28742 p
        rw [h] at h3
        exact h_ideal_hyp_130 (le_bot_iff.1 h3)
    · rw [hT']
      refine witt_subspace_le_of_inf_place_lem_20 fun φ => ?_
      calc ‖φ (πs p : L)‖
          ≤ w.artinGaloisDef_1328 * (Ideal.absNorm p.1.prime_eventually_lem : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) := (hφ p φ).1
        _ ≤ w.artinGaloisDef_1328 * ((p.1.P : ℕ) : ℝ) := mul_le_mul_of_nonneg_left witt_subspace_prop_of_mvpoly_poly_lem_138 (by linarith)
        _ ≤ D.sc.T ^ 20 := h_step_hyp_7016
    · rw [hT']
      refine witt_subspace_le_of_inf_place_lem_20 fun φ => ?_
      have h1 : 1 ≤ w.artinGaloisDef_1328 * ‖φ (πs p : L)‖ := le_trans h_ideal_norm_ideal_le_hyp_20 (hφ p φ).2
      have hpos : 0 < ‖φ (πs p : L)‖ := by
        rcases (norm_nonneg (φ (πs p : L))).lt_or_eq with h | h
        · exact h
        · rw [← h, mul_zero] at h1; linarith
      rw [map_inv₀, norm_inv, ← one_div, div_le_iff₀ hpos]
      calc (1 : ℝ) ≤ w.artinGaloisDef_1328 * ‖φ (πs p : L)‖ := h1
        _ ≤ D.sc.T ^ 20 * ‖φ (πs p : L)‖ := mul_le_mul_of_nonneg_right h_card_hyp_30 (norm_nonneg _)
    · rw [hn, Ne, Ideal.mul_eq_bot, not_or]; exact ⟨artin_galois_ne_lem_52 p, h_ideal_hyp_130⟩
    · rw [hn, h_step_hyp_16066 p]; exact Ideal.mul_mono_right (h_step_hyp_28742 p)
    · intro α
      have hN : (Ideal.absNorm (D.idealDef_218 p) : ℝ) ≤ (((p.1.P : ℕ) : ℝ) * w.m0) ^ Fintype.card w.D := by
        rw [hn, map_mul, Ideal.absNorm_span_natCast, ← hdr]; push_cast
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right h_step_hyp_62530 (by positivity)
      have hr := artin_galois_le_lem_3756 hd (by positivity) (by positivity) hN
      rw [h_step_hyp_45072, h_step_hyp_61992 α]
      calc D.sc.T ^ (20 * c₁) * (Ideal.absNorm (D.idealDef_218 p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)
          ≤ D.sc.T ^ (20 * c₁) * (((p.1.P : ℕ) : ℝ) * w.m0) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = (D.sc.T ^ (20 * c₁) * ((p.1.P : ℕ) : ℝ)) * w.m0 := by ring
        _ ≤ (D.sc.T ^ (20 * c₁) * D.sc.T) * w.m0 := by gcongr
        _ ≤ D.u α * w.m0 := by gcongr; exact le_trans deriv_coeff_nat_deg_le_lem_6 (hu α)
        _ ≤ (D.N₀ * D.u α) * w.m0 := by gcongr; exact le_mul_of_one_le_left (by positivity) hN₀
        _ = w.m0 * (D.N₀ * D.u α) := by ring
  · have hP2 : p ∈ D.P₂ := (Finset.mem_union.1 hp).resolve_left hPs
    have hQ : p.1.P ∈ D.Qs := (finrank_log_prime_iff_lem D.Qs p).1 hP2
    obtain ⟨-, -, h_step_hyp_55370, -⟩ := D.prop_fld_1326 _ hQ
    have hn : D.idealDef_218 p = Ideal.span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)} := by
      rw [ArtinGaloisNs2172.idealDef_218, if_neg hPs]
    simp only [if_neg hPs]
    have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
    have hcast : ((((p.1.P : ℕ) : 𝓞 L)) : L) = ((p.1.P : ℕ) : L) := by simp
    have hmN : w.m0 * D.N₀ ≠ 0 := Nat.mul_ne_zero hm0.ne' h_lt_hyp_1582.ne'
    refine ⟨RingHom.mem_ker.1 (prime_mem_lem_20 p.1.ι), Nat.cast_ne_zero.2 p.1.P.2.ne_zero, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hT']
      refine witt_subspace_le_of_inf_place_lem_20 fun φ => ?_
      rw [hcast, map_natCast, Complex.norm_natCast]
      exact le_trans h_step_hyp_55370 h_le_hyp_12366
    · rw [hT']
      refine witt_subspace_le_of_inf_place_lem_20 fun φ => ?_
      rw [hcast, map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
      exact le_trans (inv_le_one_of_one_le₀ hP1) (le_trans val_fld_5822 h_le_hyp_12366)
    · rw [hn, Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.2 hmN
    · rw [hn, Ideal.span_singleton_le_span_singleton]
      exact Nat.cast_dvd_cast (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun Q : Nat.Primes => (Q : ℕ)) hQ) _)
    · intro α
      have hN : (Ideal.absNorm (D.idealDef_218 p) : ℝ) ≤ ((w.m0 * D.N₀ : ℕ) : ℝ) ^ Fintype.card w.D := by
        rw [hn, Ideal.absNorm_span_natCast, ← hdr, Nat.cast_pow]
      have hr := artin_galois_le_lem_3756 hd (by positivity) (by positivity) hN
      rw [h_step_hyp_45072, h_step_hyp_61992 α]
      calc D.sc.T ^ (20 * c₁) * (Ideal.absNorm (D.idealDef_218 p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)
          ≤ D.sc.T ^ (20 * c₁) * ((w.m0 * D.N₀ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = D.sc.T ^ (20 * c₁) * ((w.m0 : ℝ) * D.N₀) := by push_cast; ring
        _ ≤ D.u α * ((w.m0 : ℝ) * D.N₀) := by gcongr; exact le_trans h_exists_hyp_204 (hu α)
        _ = w.m0 * (D.N₀ * D.u α) := by ring

end ArtinGaloisNs2172
end AnalyticZeroFree.Field.Quantitative
