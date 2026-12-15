module
public import Proofs.ArtinGalois.ExplicitConstantsFormArtinGaloisLe
public import Proofs.AbelianHeights.AbelianHeightsNs276PrimeSpectrum4
public import Proofs.WittSubspace.SumProductFinPlaceIdeal

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real NumberField IsDedekindDomain Module Arithmetic2.V.EffectiveForm Corollaries.SumProduct.AbelianHeightsNs276
open scoped Classical

private theorem abelian_heights_prop_of_prime_spectrum_inf_place_lem {K : Type} [Field K] [NumberField K]
    (cls : Finset (Finset K)) (wt : Finset K → ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (m : HeightOneSpectrum (𝓞 K) → Finset K → ℤ) (K₁ : ℝ) (R₀ : ℕ)
    (coeff_ne_zero_of_val_lem : ∀ Γ ∈ cls, Γ.Nonempty ∧ (0 : K) ∉ Γ) (h_le_hyp_2570 : ∀ Γ, 0 ≤ wt Γ) (h_le_hyp_13788 : ∑ Γ ∈ cls, wt Γ = 1)
    (h_mem_hyp_1784 : ∀ Γ ∈ cls, ∀ c ∈ Γ, ∀ c' ∈ Γ, (∀ q ∉ S, nat_deg_exists_lem q c = nat_deg_exists_lem q c') ∧ ∀ w : InfinitePlace K, w c < 2 * w c')
    (hm : ∀ q ∈ S, ∑ Γ ∈ cls, wt Γ * (∑ c ∈ Γ, |(nat_deg_exists_lem q c : ℝ) - m q Γ|) / #Γ ≤ K₁ * Δ q) :
    ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀)) / (#Γ : ℝ) ^ 2 ≤
      Real.log 2 + 2 * K₁ * ((∑ q ∈ S, (Δ q : ℝ) * logNorm q) / finrank ℚ K) := by
  set d : ℝ := (finrank ℚ K : ℝ) with h_abs_hyp_130
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  have diff_on_diff_exists_lem_8 : ∀ q : HeightOneSpectrum (𝓞 K), 0 ≤ logNorm q := fun q => Real.log_natCast_nonneg _
  set g : Finset K → K → ℝ := fun Γ c => ∑ q ∈ S, logNorm q * |(nat_deg_exists_lem q c : ℝ) - m q Γ| with h_step_hyp_44526
  have h_step_hyp_2834 : ∀ Γ : Finset K, (∑ c ∈ Γ, g Γ c) / #Γ =
      ∑ q ∈ S, logNorm q * ((∑ c ∈ Γ, |(nat_deg_exists_lem q c : ℝ) - m q Γ|) / #Γ) := by
    intro Γ
    rw [h_step_hyp_44526]
    simp only
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_sum, mul_div_assoc]
  have h_step_hyp_13042 : ∀ Γ ∈ cls, (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀)) / (#Γ : ℝ) ^ 2 ≤
      Real.log 2 + 2 * (∑ q ∈ S, logNorm q * ((∑ c ∈ Γ, |(nat_deg_exists_lem q c : ℝ) - m q Γ|) / #Γ)) / d := by
    intro Γ hΓ
    obtain ⟨h_step_hyp_56002, h0⟩ := coeff_ne_zero_of_val_lem Γ hΓ
    have hn : (0 : ℝ) < #Γ := by exact_mod_cast h_step_hyp_56002.card_pos
    have h_step_hyp_18170 : ∀ c₀ ∈ Γ, ∀ c ∈ Γ, affineHeight (c / c₀) ≤ Real.log 2 + (g Γ c + g Γ c₀) / d := by
      intro c₀ hc₀ c hc
      have h := witt_subspace_eq_lem_2580 K S c₀ c (fun h => h0 (h ▸ hc₀)) (fun h => h0 (h ▸ hc)) (h_mem_hyp_1784 Γ hΓ c₀ hc₀ c hc).1
        (h_mem_hyp_1784 Γ hΓ c hc c₀ hc₀).2
      rw [← h_abs_hyp_130] at h
      refine h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hd.le))
      rw [h_step_hyp_44526]
      simp only
      rw [← sum_add_distrib]
      refine sum_le_sum fun q _ => ?_
      have := abs_sub_le (nat_deg_exists_lem q c : ℝ) (m q Γ) (nat_deg_exists_lem q c₀)
      rw [abs_sub_comm (m q Γ : ℝ)] at this
      nlinarith [diff_on_diff_exists_lem_8 q]
    have hsum : ∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀) ≤
        ∑ c₀ ∈ Γ, ∑ c ∈ Γ, (Real.log 2 + (g Γ c + g Γ c₀) / d) :=
      sum_le_sum fun c₀ hc₀ => sum_le_sum fun c hc => h_step_hyp_18170 c₀ hc₀ c hc
    have hcomp : ∑ c₀ ∈ Γ, ∑ c ∈ Γ, (Real.log 2 + (g Γ c + g Γ c₀) / d) =
        (#Γ : ℝ) ^ 2 * Real.log 2 + 2 * #Γ * (∑ c ∈ Γ, g Γ c) / d := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, div_eq_mul_inv, ← sum_mul, ← mul_sum]
      ring
    rw [← h_step_hyp_2834, div_le_iff₀ (by positivity)]
    have : (Real.log 2 + 2 * ((∑ c ∈ Γ, g Γ c) / #Γ) / d) * (#Γ : ℝ) ^ 2 =
        (#Γ : ℝ) ^ 2 * Real.log 2 + 2 * #Γ * (∑ c ∈ Γ, g Γ c) / d := by
      field_simp
    linarith
  calc ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀)) / (#Γ : ℝ) ^ 2
      ≤ ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (Real.log 2 +
          2 * (∑ q ∈ S, logNorm q * ((∑ c ∈ Γ, |(nat_deg_exists_lem q c : ℝ) - m q Γ|) / #Γ)) / d) := by
        refine sum_le_sum fun Γ hΓ => ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (h_step_hyp_13042 Γ (mem_filter.1 hΓ).1) (h_le_hyp_2570 Γ)
    _ ≤ ∑ Γ ∈ cls, wt Γ * (Real.log 2 +
          2 * (∑ q ∈ S, logNorm q * ((∑ c ∈ Γ, |(nat_deg_exists_lem q c : ℝ) - m q Γ|) / #Γ)) / d) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Γ _ _ => mul_nonneg (h_le_hyp_2570 Γ) ?_
        have : 0 ≤ ∑ q ∈ S, logNorm q * ((∑ c ∈ Γ, |(nat_deg_exists_lem q c : ℝ) - m q Γ|) / #Γ) :=
          sum_nonneg fun q _ => mul_nonneg (diff_on_diff_exists_lem_8 q) (div_nonneg (sum_nonneg fun c _ => abs_nonneg _)
            (Nat.cast_nonneg _))
        have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        positivity
    _ = Real.log 2 + 2 * (∑ q ∈ S, logNorm q * ∑ Γ ∈ cls, wt Γ * (∑ c ∈ Γ, |(nat_deg_exists_lem q c : ℝ) - m q Γ|) / #Γ) / d := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, h_le_hyp_13788, one_mul]
        congr 1
        have e : ∀ Γ ∈ cls, wt Γ * (2 * (∑ q ∈ S, logNorm q * ((∑ c ∈ Γ, |(nat_deg_exists_lem q c : ℝ) - m q Γ|) / #Γ)) / d) =
            2 * (∑ q ∈ S, logNorm q * (wt Γ * (∑ c ∈ Γ, |(nat_deg_exists_lem q c : ℝ) - m q Γ|) / #Γ)) / d := by
          intro Γ _
          rw [show ∑ q ∈ S, logNorm q * (wt Γ * (∑ c ∈ Γ, |(nat_deg_exists_lem q c : ℝ) - m q Γ|) / #Γ) =
              wt Γ * ∑ q ∈ S, logNorm q * ((∑ c ∈ Γ, |(nat_deg_exists_lem q c : ℝ) - m q Γ|) / #Γ) from by
            rw [mul_sum]; exact sum_congr rfl fun q _ => by ring]
          ring
        rw [sum_congr rfl e, ← sum_div, ← mul_sum, sum_comm]
        simp_rw [← mul_sum]
    _ ≤ Real.log 2 + 2 * (∑ q ∈ S, logNorm q * (K₁ * Δ q)) / d := by
        gcongr with q hq
        · exact diff_on_diff_exists_lem_8 q
        · exact hm q hq
    _ = Real.log 2 + 2 * K₁ * ((∑ q ∈ S, (Δ q : ℝ) * logNorm q) / finrank ℚ K) := by
        simp only [mul_sum, sum_div]
        congr 1
        exact sum_congr rfl fun q _ => by ring

private theorem sum_le_lem_1334 {K : Type} [Field K] [NumberField K] (Γ : Finset K) (H : ℝ) (M : ℕ)
    (hH : 0 ≤ H) (h0 : (0 : K) ∉ Γ) (coeff_ne_zero_of_val_lem : Γ.Nonempty)
    (hM : ∀ U : Finset K, (∀ x ∈ U, affineHeight x ≤ H) → #U ≤ M) (hΓ : 2 * M ≤ #Γ) :
    H / 2 ≤ (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀)) / (#Γ : ℝ) ^ 2 := by
  have hg : ∀ x : K, 0 ≤ affineHeight x := fun x => div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h_lt_hyp_2302 : (0 : ℝ) < #Γ := by exact_mod_cast coeff_ne_zero_of_val_lem.card_pos
  have key : ∀ c₀ ∈ Γ, (#Γ : ℝ) * H / 2 ≤ ∑ c ∈ Γ, affineHeight (c / c₀) := by
    intro c₀ hc₀
    have h_le_hyp_10350 : c₀ ≠ 0 := fun h => h0 (h ▸ hc₀)
    have h_step_hyp_47216 : #(Γ.filter fun c => affineHeight (c / c₀) ≤ H) ≤ M := by
      have hinj : Set.InjOn (fun c => c / c₀) (Γ.filter fun c => affineHeight (c / c₀) ≤ H : Set K) := by
        intro x _ y _ hxy
        simpa [div_left_inj' h_le_hyp_10350] using hxy
      rw [← card_image_of_injOn hinj]
      apply hM
      intro x hx
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
      exact (mem_filter.1 hc).2
    have hsplit := card_filter_add_card_filter_not (s := Γ) (fun c => affineHeight (c / c₀) ≤ H)
    have h_eq_hyp_6426 : ((#Γ : ℝ) - M) * H ≤ ∑ c ∈ Γ with ¬ affineHeight (c / c₀) ≤ H, affineHeight (c / c₀) := by
      have h1 : ∑ c ∈ Γ with ¬ affineHeight (c / c₀) ≤ H, H ≤ ∑ c ∈ Γ with ¬ affineHeight (c / c₀) ≤ H, affineHeight (c / c₀) :=
        sum_le_sum fun c hc => le_of_lt (not_le.1 (mem_filter.1 hc).2)
      rw [sum_const, nsmul_eq_mul] at h1
      have h2 : (#Γ : ℝ) - M ≤ #(Γ.filter fun c => ¬ affineHeight (c / c₀) ≤ H) := by
        have e1 : (#Γ : ℝ) = #(Γ.filter fun c => affineHeight (c / c₀) ≤ H) + #(Γ.filter fun c => ¬ affineHeight (c / c₀) ≤ H) := by
          exact_mod_cast hsplit.symm
        have e2 : (#(Γ.filter fun c => affineHeight (c / c₀) ≤ H) : ℝ) ≤ M := by exact_mod_cast h_step_hyp_47216
        linarith
      nlinarith
    have h_prod_mem_hyp_4 : ∑ c ∈ Γ with ¬ affineHeight (c / c₀) ≤ H, affineHeight (c / c₀) ≤ ∑ c ∈ Γ, affineHeight (c / c₀) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ => hg _
    have hM2 : (2 * M : ℝ) ≤ #Γ := by exact_mod_cast hΓ
    nlinarith
  have core_arithmetic_eq_lem_7230 : (#Γ : ℝ) * (#Γ * H / 2) ≤ ∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀) := by
    have := sum_le_sum key
    rwa [sum_const, nsmul_eq_mul] at this
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private theorem abelian_heights_prop_of_prime_spectrum_finrank_lem_2 (r : ℕ) (κ K₁ A ε h_step_hyp_29656 : ℝ) (k E M D R₀ : ℕ) (hκ : 0 < κ) (hK₁ : 0 < K₁)
    (hA : 0 ≤ A) (h_step_hyp_42006 : ε = κ ^ 2 / (384 * K₁)) (h_step_hyp_58806 : 0 ≤ h_step_hyp_29656)
    (hk : 8 * (r + 16 * A * K₁ / κ + 1) / κ ≤ k)
    (hSU : ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ k' ≤ k,
      ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (s : K) (u : Fin k' → K) (T : ℝ), 0 ≤ T → s ≠ 0 →
      (∀ j, u j ≠ 0 ∧ u j ≠ 1) → (∀ q ∉ S, nat_deg_exists_lem q s = 0 ∧ ∀ j, nat_deg_exists_lem q (u j) = 0) → affineHeight s ≤ T →
      (∀ j, affineHeight (u j) ≤ T) → ¬ Exceptional E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (nat_deg_exists_lem q (u j - 1)) : ℝ) * logNorm q) / finrank ℚ K ≤
          ∑ q ∈ S, logNorm q + A * T + ε * ∑ j, affineHeight (u j) + h_step_hyp_29656)
    (hM : ∀ (K : Type) [Field K] [NumberField K] (U : Finset K), finrank ℚ K ≤ r →
      (∀ x ∈ U, affineHeight x ≤ 8 * (Real.log 2 + 2 * K₁ * (8 * (A + ε * k) * Real.log 2 / κ + h_step_hyp_29656)) + 1) → #U ≤ M)
    (hD : ∀ (K : Type) [Field K] [CharZero K] (U : Fin (k + 1) → Finset K) (R : ℕ), 1 ≤ R → (∀ j, R ≤ #(U j)) →
      (#((Fintype.piFinset U).filter fun u => Exceptional E u) : ℝ) * R ≤ D * #(Fintype.piFinset U))
    (h_le_hyp_7686 : 1 ≤ R₀) (h_le_hyp_4712 : 2 * M ≤ R₀) (h_step_hyp_51862 : 4 * ((D : ℝ) + k) / κ ≤ R₀)
    (K : Type) [Field K] [NumberField K] (IsPolyCoeffNatDegLePred6 : finrank ℚ K ≤ r) : ¬ MatrixLinearNs86 K κ K₁ R₀ := by
  have hε : 0 < ε := by rw [h_step_hyp_42006]; positivity
  have h_log_eq_hyp_6 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ρ₁ : ℝ := 8 * (A + ε * k) * Real.log 2 / κ + h_step_hyp_29656 with h_step_hyp_11268
  have h_le_hyp_12318 : 0 ≤ ρ₁ := by positivity
  set H₀ : ℝ := Real.log 2 + 2 * K₁ * ρ₁ with h_step_hyp_5944
  have h_step_hyp_334 : 0 ≤ H₀ := by positivity
  clear_value ρ₁ H₀
  rintro ⟨cls, wt, S, Δ, m, coeff_ne_zero_of_val_lem, h_le_hyp_2570, h_le_hyp_13788, h_mem_hyp_1784, h_eq_hyp_6070, hS⟩
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
  have hdr : (finrank ℚ K : ℝ) ≤ r := by exact_mod_cast IsPolyCoeffNatDegLePred6
  have h_log_le_hyp_632 : ∀ q : HeightOneSpectrum (𝓞 K), 0 ≤ logNorm q := fun q => Real.log_natCast_nonneg _
  set ρ : ℝ := (∑ q ∈ S, (Δ q : ℝ) * logNorm q) / finrank ℚ K with h_step_hyp_18288
  have h_lt_hyp_894 : 0 ≤ ρ := div_nonneg (sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (h_log_le_hyp_632 q)) hd.le
  set H₁ : ℝ := Real.log 2 + 2 * K₁ * ρ with h_step_hyp_5542
  have hH₁ : 0 < H₁ := by positivity
  set T : ℝ := 8 * H₁ / κ with h_step_hyp_58650
  have hT : 0 < T := by positivity
  clear_value ρ H₁ T
  set B : ℝ := r * ρ + A * T + ε * k * T + h_step_hyp_29656 with h_step_hyp_36818
  have hB : 0 ≤ B := by positivity
  clear_value B
  have h_sum_le_hyp_100 : ∑ q ∈ S, logNorm q ≤ r * ρ := by
    have h1 : ∑ q ∈ S, logNorm q ≤ ∑ q ∈ S, (Δ q : ℝ) * logNorm q :=
      sum_le_sum fun q hq => le_mul_of_one_le_left (h_log_le_hyp_632 q) (by exact_mod_cast (hS q hq).1)
    have h2 : ∑ q ∈ S, (Δ q : ℝ) * logNorm q = finrank ℚ K * ρ := by
      rw [h_step_hyp_18288]; field_simp
    nlinarith
  have h_ideal_le_hyp_8 : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, nat_deg_exists_lem q s = 0 ∧ ∀ j, nat_deg_exists_lem q (u j) = 0) → affineHeight s ≤ T → (∀ j, affineHeight (u j) ≤ T) →
      ¬ Exceptional E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (nat_deg_exists_lem q (u j - 1)) : ℝ) * logNorm q) / finrank ℚ K ≤ B := by
    intro k' hk' s u hs hu h_mvpoly_poly_hyp_42 h_sum_hyp_338 h_step_hyp_4510 h_step_hyp_41356
    have h := hSU K IsPolyCoeffNatDegLePred6 k' hk' S s u T hT.le hs hu h_mvpoly_poly_hyp_42 h_sum_hyp_338 h_step_hyp_4510 h_step_hyp_41356
    have hsum : ∑ j, affineHeight (u j) ≤ k * T := by
      have h3 := sum_le_card_nsmul univ (fun j => affineHeight (u j)) T fun j _ => h_step_hyp_4510 j
      simp only [card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      have h4 : (k' : ℝ) * T ≤ k * T := mul_le_mul_of_nonneg_right (by exact_mod_cast hk') hT.le
      linarith
    have h_lt_hyp_750 : ε * ∑ j, affineHeight (u j) ≤ ε * k * T := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum hε.le
    linarith
  set B' : ℝ := B + k * ρ / 3 * ((D + k) / R₀) with h_step_hyp_29318
  set β : ℝ := 2 * k * ρ / (3 * T) with h_step_hyp_11606
  have hB' : 0 ≤ B' := by positivity
  have hβ : 0 ≤ β := by positivity
  clear_value B' β
  have h_step_hyp_13042 : ∀ Γ ∈ cls.filter fun Γ => R₀ ≤ #Γ,
      (k : ℝ) * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, primeSpectrumDef_4 S Δ (c / c₀)) / (#Γ : ℝ) ^ 2) ≤
        B' + β * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀)) / (#Γ : ℝ) ^ 2) := by
    intro Γ hΓ
    obtain ⟨h_cont_hyp_36, h_eq_hyp_5064⟩ := mem_filter.1 hΓ
    obtain ⟨h_step_hyp_56002, h0⟩ := coeff_ne_zero_of_val_lem Γ h_cont_hyp_36
    have hn : (0 : ℝ) < #Γ := by exact_mod_cast h_step_hyp_56002.card_pos
    have hc : ∀ c₀ ∈ Γ, (k : ℝ) * ((∑ c ∈ Γ, primeSpectrumDef_4 S Δ (c / c₀)) / #Γ) ≤
        B' + β * ((∑ c ∈ Γ, affineHeight (c / c₀)) / #Γ) := fun c₀ hc₀ => by
      rw [h_step_hyp_29318, h_step_hyp_11606]
      exact abelian_heights_prop_of_prime_spectrum_finrank_lem S Δ Γ c₀ k E D R₀ ρ T B h0 hc₀
        (fun c hc q hq => (h_mem_hyp_1784 Γ h_cont_hyp_36 c hc c₀ hc₀).1 q hq) h_eq_hyp_5064 h_le_hyp_7686 h_step_hyp_18288 hT hB
        (fun U R hR hU => hD K U R hR hU) h_ideal_le_hyp_8
    have e1 : (k : ℝ) * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, primeSpectrumDef_4 S Δ (c / c₀)) / (#Γ : ℝ) ^ 2) =
        (∑ c₀ ∈ Γ, (k : ℝ) * ((∑ c ∈ Γ, primeSpectrumDef_4 S Δ (c / c₀)) / #Γ)) / #Γ := by
      rw [← mul_sum, ← sum_div]; field_simp
    have e2 : B' + β * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀)) / (#Γ : ℝ) ^ 2) =
        (∑ c₀ ∈ Γ, (B' + β * ((∑ c ∈ Γ, affineHeight (c / c₀)) / #Γ))) / #Γ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_div]; field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (sum_le_sum hc) hn.le
  have h_eq_hyp_2726 := finrank_sum_mem_of_prime_spectrum_lem_2 cls wt S Δ κ R₀ coeff_ne_zero_of_val_lem fun q hq => (hS q hq).2.2
  have h_eq_hyp_2334 := abelian_heights_prop_of_prime_spectrum_inf_place_lem cls wt S Δ m K₁ R₀ coeff_ne_zero_of_val_lem h_le_hyp_2570 h_le_hyp_13788 h_mem_hyp_1784 fun q hq => (hS q hq).2.1
  rw [← h_step_hyp_18288] at h_eq_hyp_2726 h_eq_hyp_2334
  rw [← h_step_hyp_5542] at h_eq_hyp_2334
  have h_mem_hyp_660 : ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ ≤ 1 :=
    h_le_hyp_13788 ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Γ _ _ => h_le_hyp_2570 Γ
  have h_step_hyp_57016 : (k : ℝ) * (κ * ρ / 3) ≤ B' + β * H₁ := by
    calc (k : ℝ) * (κ * ρ / 3)
        ≤ k * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, primeSpectrumDef_4 S Δ (c / c₀)) / (#Γ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left h_eq_hyp_2726 (Nat.cast_nonneg _)
      _ = ∑ Γ ∈ cls with R₀ ≤ #Γ,
            wt Γ * ((k : ℝ) * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, primeSpectrumDef_4 S Δ (c / c₀)) / (#Γ : ℝ) ^ 2)) := by
          rw [mul_sum]; exact sum_congr rfl fun Γ _ => by ring
      _ ≤ ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (B' + β * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀)) / (#Γ : ℝ) ^ 2)) :=
          sum_le_sum fun Γ hΓ => mul_le_mul_of_nonneg_left (h_step_hyp_13042 Γ hΓ) (h_le_hyp_2570 Γ)
      _ = B' * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ +
            β * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀)) / (#Γ : ℝ) ^ 2 := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun Γ _ => by ring
      _ ≤ B' * 1 + β * H₁ :=
          add_le_add (mul_le_mul_of_nonneg_left h_mem_hyp_660 hB') (mul_le_mul_of_nonneg_left h_eq_hyp_2334 hβ)
      _ = B' + β * H₁ := by ring
  have h_mem_hyp_3904 : β * H₁ = k * κ * ρ / 12 := by
    rw [h_step_hyp_11606, h_step_hyp_58650]; field_simp; ring
  have h_eq_hyp_7178 : k * ρ / 3 * (((D : ℝ) + k) / R₀) ≤ k * κ * ρ / 12 := by
    have hR : (0 : ℝ) < R₀ := by exact_mod_cast h_le_hyp_7686
    have h1 : ((D : ℝ) + k) / R₀ ≤ κ / 4 := by
      rw [div_le_iff₀ hR]
      rw [div_le_iff₀ hκ] at h_step_hyp_51862
      linarith
    calc k * ρ / 3 * (((D : ℝ) + k) / R₀) ≤ k * ρ / 3 * (κ / 4) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k * κ * ρ / 12 := by ring
  have h_step_hyp_39094 : ε * k * T = 8 * ε * k * Real.log 2 / κ + k * κ * ρ / 24 := by
    rw [h_step_hyp_42006, h_step_hyp_58650, h_step_hyp_5542]; field_simp; ring
  have h_le_hyp_1160 : A * T = 8 * A * Real.log 2 / κ + 16 * A * K₁ / κ * ρ := by
    rw [h_step_hyp_58650, h_step_hyp_5542]; field_simp; ring
  have hk' : (r : ℝ) + 16 * A * K₁ / κ + 1 ≤ k * κ / 8 := by
    rw [div_le_iff₀ hκ] at hk
    linarith
  have h_step_hyp_50586 : ρ ≤ ρ₁ := by
    have h1 : (k : ℝ) * κ * ρ / 6 ≤ B := by
      have := h_step_hyp_57016
      rw [h_step_hyp_29318, h_mem_hyp_3904] at this
      linarith [h_eq_hyp_7178]
    rw [h_step_hyp_36818, h_step_hyp_39094, h_le_hyp_1160] at h1
    have h2 := mul_le_mul_of_nonneg_right hk' h_lt_hyp_894
    rw [h_step_hyp_11268]
    have h3 : 8 * ε * k * Real.log 2 / κ + 8 * A * Real.log 2 / κ = 8 * (A + ε * k) * Real.log 2 / κ := by ring
    linarith
  have mvpoly_poly_ideal_exists_lem_42 : ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀)) / (#Γ : ℝ) ^ 2 ≤ H₀ := by
    refine h_eq_hyp_2334.trans ?_
    rw [h_step_hyp_5944]
    have := mul_le_mul_of_nonneg_left h_step_hyp_50586 (by positivity : (0 : ℝ) ≤ 2 * K₁)
    linarith
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (8 * H₀ + 1) / 2 * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ ≤
      ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, affineHeight (c / c₀)) / (#Γ : ℝ) ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun Γ hΓ => ?_
    obtain ⟨h_cont_hyp_36, h_eq_hyp_5064⟩ := mem_filter.1 hΓ
    obtain ⟨h_step_hyp_56002, h0⟩ := coeff_ne_zero_of_val_lem Γ h_cont_hyp_36
    have h := sum_le_lem_1334 Γ (8 * H₀ + 1) M (by positivity) h0 h_step_hyp_56002
      (fun U hU => hM K U IsPolyCoeffNatDegLePred6 hU) (h_le_hyp_4712.trans h_eq_hyp_5064)
    rw [mul_div_assoc]
    calc (8 * H₀ + 1) / 2 * wt Γ = wt Γ * ((8 * H₀ + 1) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (h_le_hyp_2570 Γ)
  have h_dvd_hyp_98 : (8 * H₀ + 1) / 2 * (1 / 4) ≤ (8 * H₀ + 1) / 2 * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ :=
    mul_le_mul_of_nonneg_left h_eq_hyp_6070 (by positivity)
  linarith

theorem abelian_heights_exists_lem_164 : IsArtinGaloisEqPred1608 := by
  intro hN h_eq_hyp_3728 G hU u g hu hg h_le_hyp_13138 K _ _ IsPolyCoeffNatDegLePred6
  obtain ⟨E, hE⟩ : ∃ E, E = G g := ⟨_, rfl⟩
  rw [← hE] at h_le_hyp_13138 ⊢
  obtain ⟨k, hk⟩ : ∃ k, k = 656 * u ^ 5 := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, R₀ = 2 ^ (E + 2) ^ g := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (E + 2) ^ (k + 3) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ P := ⟨_, rfl⟩
  rw [← hR₀]
  have h_le_hyp_2298 : u ≤ u ^ 5 := Nat.le_self_pow (by norm_num) u
  have h_le_hyp_9044 : u ^ 3 ≤ u ^ 5 := Nat.pow_le_pow_right hu (by norm_num)
  have h_le_hyp_12666 : 1 ≤ u ^ 5 := Nat.one_le_pow _ _ hu
  have h_lt_hyp_224 : k + 4 ≤ g := by omega
  have h_le_hyp_2274 : 2000 ≤ E := by omega
  have h_lt_hyp_276 : 2 * 2 ^ (10 * (u + 1) ^ 3 * (E ^ 2 + 1)) ≤ R₀ := by
    rw [hR₀, ← pow_succ']
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have h1 : (u + 1) ^ 3 ≤ E := by
      have : (u + 1) ^ 3 ≤ (2 * u) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h_dvd_hyp_98 : (2 * u) ^ 3 = 8 * u ^ 3 := by ring
      omega
    have h2 : 10 * E * (E ^ 2 + 1) + 1 ≤ (E + 2) ^ 4 := by nlinarith [Nat.mul_le_mul_right (E ^ 3) h_le_hyp_2274]
    have h3 : (E + 2) ^ 4 ≤ (E + 2) ^ g := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 10 * (u + 1) ^ 3 * (E ^ 2 + 1) ≤ 10 * E * (E ^ 2 + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 h1)
    omega
  have h_le_hyp_866 : 4 * (D + k) * u ≤ R₀ := by
    have h_step_hyp_12922 : E + 2 ≤ P := hP ▸ Nat.le_self_pow (by omega) _
    have h_step_hyp_56208 : P < D := hD ▸ Nat.lt_two_pow_self
    have h_ne_zero_hyp_630 : 2 * P ≤ (E + 2) ^ g := by
      calc 2 * P ≤ (E + 2) * P := Nat.mul_le_mul_right _ (by omega)
        _ = (E + 2) ^ (k + 4) := by rw [hP]; ring
        _ ≤ (E + 2) ^ g := Nat.pow_le_pow_right (by omega) h_lt_hyp_224
    have h_eq_hyp_594 : D * D ≤ R₀ := by
      rw [hD, hR₀, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h_le_hyp_5516 : k ≤ D := by omega
    have h_le_hyp_13372 : 8 * u ≤ D := by omega
    nlinarith [Nat.mul_le_mul_right u h_le_hyp_5516, Nat.mul_le_mul_left D h_le_hyp_13372]
  have hx : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hx0 : (0 : ℝ) < u := by linarith
  have hx2 : (u : ℝ) ^ 2 ≤ (u : ℝ) ^ 5 := pow_le_pow_right₀ hx (by norm_num)
  have hx3 : (u : ℝ) ^ 3 ≤ (u : ℝ) ^ 5 := pow_le_pow_right₀ hx (by norm_num)
  have hx1 : (u : ℝ) ≤ (u : ℝ) ^ 5 := by simpa using pow_le_pow_right₀ hx (by norm_num : 1 ≤ 5)
  have h_le_hyp_14672 : (k : ℝ) = 656 * (u : ℝ) ^ 5 := by rw [hk]; push_cast; ring
  have h_eq_hyp_9244 : (g : ℝ) = 2000 * (u : ℝ) ^ 5 := by rw [hg]; push_cast; ring
  have h_le_hyp_1800 : 2000 * (u : ℝ) ^ 5 ≤ E := by rw [← h_eq_hyp_9244]; exact_mod_cast h_le_hyp_13138
  have log_height_le_lem_26 : ∀ a : ℝ, a / (1 / (u : ℝ)) = a * u := fun a => by rw [div_div_eq_mul_div, div_one]
  have val_fld_5668 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have h_le_hyp_4022 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine abelian_heights_prop_of_prime_spectrum_finrank_lem_2 u (1 / u) u (4 * (u : ℝ) ^ 2 + 1) (1 / (384 * (u : ℝ) ^ 3)) (2 * (u : ℝ) ^ 2 + 2 * k + E)
    k E (2 ^ (10 * (u + 1) ^ 3 * (E ^ 2 + 1))) D R₀ (by positivity) hx0 (by positivity)
    (by field_simp) (by positivity) ?_ ?_ ?_ ?_ (hR₀ ▸ Nat.one_le_two_pow) h_lt_hyp_276 ?_ K IsPolyCoeffNatDegLePred6
  · rw [log_height_le_lem_26, log_height_le_lem_26, h_le_hyp_14672]
    nlinarith
  · intro K' _ _ h_finrank_le_hyp_42 k' hk' S s v T hT hs core_arithmetic_eq_lem_15176 h_eq_hyp_9568 h_sum_hyp_338 h_step_hyp_43026 h_step_hyp_41356
    have h3 : 3 ≤ 1 / (384 * (u : ℝ) ^ 3) * g := by
      rw [h_eq_hyp_9244, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      nlinarith
    have h := hU u k' g _ (by omega) (by omega) h3 K' h_finrank_le_hyp_42 S s v T hT hs core_arithmetic_eq_lem_15176 h_eq_hyp_9568 h_sum_hyp_338 h_step_hyp_43026 (hE ▸ h_step_hyp_41356)
    have h_eq_hyp_6420 : (k' : ℝ) ≤ k := by exact_mod_cast hk'
    rw [← hE] at h
    linarith
  · intro K' _ _ U h_finrank_le_hyp_42 h_step_hyp_39754
    refine hN u (E ^ 2) K' U h_finrank_le_hyp_42 fun y hy => (h_step_hyp_39754 y hy).trans ?_
    have h_step_hyp_60538 : 1 / (384 * (u : ℝ) ^ 3) * k = 41 / 24 * (u : ℝ) ^ 2 := by rw [h_le_hyp_14672]; field_simp; ring
    rw [h_step_hyp_60538, log_height_le_lem_26, h_le_hyp_14672]
    have hA : 0 ≤ 8 * (4 * (u : ℝ) ^ 2 + 1 + 41 / 24 * (u : ℝ) ^ 2) * (u : ℝ) := by positivity
    have h_step_hyp_36432 := mul_le_mul_of_nonneg_left val_fld_5668 hA
    have hρ : 8 * (4 * (u : ℝ) ^ 2 + 1 + 41 / 24 * (u : ℝ) ^ 2) * Real.log 2 * u +
        (2 * (u : ℝ) ^ 2 + 2 * (656 * (u : ℝ) ^ 5) + E) ≤ 2 * E := by nlinarith
    have h_step_hyp_4904 : (2000 : ℝ) ≤ E := by nlinarith
    push_cast
    nlinarith
  · intro K' _ _ U R hR h_ideal_hyp_70
    have h := h_eq_hyp_3728 E (k + 1) K' U R hR h_ideal_hyp_70
    rwa [show k + 1 + 2 = k + 3 by ring, ← hP, ← hD] at h
  · rw [log_height_le_lem_26]
    exact_mod_cast h_le_hyp_866

end Corollaries.SumProduct.ExplicitConstantsForm
