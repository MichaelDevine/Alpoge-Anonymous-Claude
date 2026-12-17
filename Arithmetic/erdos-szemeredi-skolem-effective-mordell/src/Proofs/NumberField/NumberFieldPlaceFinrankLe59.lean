module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank19
public import Proofs.NumberField.NumberFieldValuationMvpoly12
public import Proofs.NumberField.NumberFieldPlaceFinrankEq26

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.AuxNs2861
open Finset Real NumberField IsDedekindDomain Module aux_sym_5167.V.aux_sym_7037 AuxNs3019.AuxNs6261.NumberFieldValuationNs5
open scoped Classical

private theorem finrank_log_le_of_number_field_lem_20 {K : Type} [Field K] [NumberField K]
    (cls : Finset (Finset K)) (wt : Finset K → ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (m : HeightOneSpectrum (𝓞 K) → Finset K → ℤ) (K₁ : ℝ) (R₀ : ℕ)
    (aux_sym_8036 : ∀ Γ ∈ cls, Γ.Nonempty ∧ (0 : K) ∉ Γ) (h_step_9448 : ∀ Γ, 0 ≤ wt Γ) (h_step_49973 : ∑ Γ ∈ cls, wt Γ = 1)
    (h_step_22216 : ∀ Γ ∈ cls, ∀ c ∈ Γ, ∀ c' ∈ Γ, (∀ q ∉ S, aux_sym_61 q c = aux_sym_61 q c') ∧ ∀ w : InfinitePlace K, w c < 2 * w c')
    (hm : ∀ q ∈ S, ∑ Γ ∈ cls, wt Γ * (∑ c ∈ Γ, |(aux_sym_61 q c : ℝ) - m q Γ|) / #Γ ≤ K₁ * Δ q) :
    ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, aux_decl_372 (c / c₀)) / (#Γ : ℝ) ^ 2 ≤
      Real.log 2 + 2 * K₁ * ((∑ q ∈ S, (Δ q : ℝ) * aux_sym_4393 q) / finrank ℚ K) := by
  set d : ℝ := (finrank ℚ K : ℝ) with h_step_42880
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  have aux_sym_5417 : ∀ q : HeightOneSpectrum (𝓞 K), 0 ≤ aux_sym_4393 q := fun q => Real.log_natCast_nonneg _
  set g : Finset K → K → ℝ := fun Γ c => ∑ q ∈ S, aux_sym_4393 q * |(aux_sym_61 q c : ℝ) - m q Γ| with h_step_39327
  have h_step_2441 : ∀ Γ : Finset K, (∑ c ∈ Γ, g Γ c) / #Γ =
      ∑ q ∈ S, aux_sym_4393 q * ((∑ c ∈ Γ, |(aux_sym_61 q c : ℝ) - m q Γ|) / #Γ) := by
    intro Γ
    rw [h_step_39327]
    simp only
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_sum, mul_div_assoc]
  have h_step_11500 : ∀ Γ ∈ cls, (∑ c₀ ∈ Γ, ∑ c ∈ Γ, aux_decl_372 (c / c₀)) / (#Γ : ℝ) ^ 2 ≤
      Real.log 2 + 2 * (∑ q ∈ S, aux_sym_4393 q * ((∑ c ∈ Γ, |(aux_sym_61 q c : ℝ) - m q Γ|) / #Γ)) / d := by
    intro Γ hΓ
    obtain ⟨h_step_49591, h0⟩ := aux_sym_8036 Γ hΓ
    have hn : (0 : ℝ) < #Γ := by exact_mod_cast h_step_49591.card_pos
    have h_step_16059 : ∀ c₀ ∈ Γ, ∀ c ∈ Γ, aux_decl_372 (c / c₀) ≤ Real.log 2 + (g Γ c + g Γ c₀) / d := by
      intro c₀ hc₀ c hc
      have h := aux_sym_8002 K S c₀ c (fun h => h0 (h ▸ hc₀)) (fun h => h0 (h ▸ hc)) (h_step_22216 Γ hΓ c₀ hc₀ c hc).1
        (h_step_22216 Γ hΓ c hc c₀ hc₀).2
      rw [← h_step_42880] at h
      refine h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hd.le))
      rw [h_step_39327]
      simp only
      rw [← sum_add_distrib]
      refine sum_le_sum fun q _ => ?_
      have := abs_sub_le (aux_sym_61 q c : ℝ) (m q Γ) (aux_sym_61 q c₀)
      rw [abs_sub_comm (m q Γ : ℝ)] at this
      nlinarith [aux_sym_5417 q]
    have hsum : ∑ c₀ ∈ Γ, ∑ c ∈ Γ, aux_decl_372 (c / c₀) ≤
        ∑ c₀ ∈ Γ, ∑ c ∈ Γ, (Real.log 2 + (g Γ c + g Γ c₀) / d) :=
      sum_le_sum fun c₀ hc₀ => sum_le_sum fun c hc => h_step_16059 c₀ hc₀ c hc
    have hcomp : ∑ c₀ ∈ Γ, ∑ c ∈ Γ, (Real.log 2 + (g Γ c + g Γ c₀) / d) =
        (#Γ : ℝ) ^ 2 * Real.log 2 + 2 * #Γ * (∑ c ∈ Γ, g Γ c) / d := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, div_eq_mul_inv, ← sum_mul, ← mul_sum]
      ring
    rw [← h_step_2441, div_le_iff₀ (by positivity)]
    have : (Real.log 2 + 2 * ((∑ c ∈ Γ, g Γ c) / #Γ) / d) * (#Γ : ℝ) ^ 2 =
        (#Γ : ℝ) ^ 2 * Real.log 2 + 2 * #Γ * (∑ c ∈ Γ, g Γ c) / d := by
      field_simp
    linarith
  calc ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, aux_decl_372 (c / c₀)) / (#Γ : ℝ) ^ 2
      ≤ ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (Real.log 2 +
          2 * (∑ q ∈ S, aux_sym_4393 q * ((∑ c ∈ Γ, |(aux_sym_61 q c : ℝ) - m q Γ|) / #Γ)) / d) := by
        refine sum_le_sum fun Γ hΓ => ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (h_step_11500 Γ (mem_filter.1 hΓ).1) (h_step_9448 Γ)
    _ ≤ ∑ Γ ∈ cls, wt Γ * (Real.log 2 +
          2 * (∑ q ∈ S, aux_sym_4393 q * ((∑ c ∈ Γ, |(aux_sym_61 q c : ℝ) - m q Γ|) / #Γ)) / d) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Γ _ _ => mul_nonneg (h_step_9448 Γ) ?_
        have : 0 ≤ ∑ q ∈ S, aux_sym_4393 q * ((∑ c ∈ Γ, |(aux_sym_61 q c : ℝ) - m q Γ|) / #Γ) :=
          sum_nonneg fun q _ => mul_nonneg (aux_sym_5417 q) (div_nonneg (sum_nonneg fun c _ => abs_nonneg _)
            (Nat.cast_nonneg _))
        have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        positivity
    _ = Real.log 2 + 2 * (∑ q ∈ S, aux_sym_4393 q * ∑ Γ ∈ cls, wt Γ * (∑ c ∈ Γ, |(aux_sym_61 q c : ℝ) - m q Γ|) / #Γ) / d := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, h_step_49973, one_mul]
        congr 1
        have e : ∀ Γ ∈ cls, wt Γ * (2 * (∑ q ∈ S, aux_sym_4393 q * ((∑ c ∈ Γ, |(aux_sym_61 q c : ℝ) - m q Γ|) / #Γ)) / d) =
            2 * (∑ q ∈ S, aux_sym_4393 q * (wt Γ * (∑ c ∈ Γ, |(aux_sym_61 q c : ℝ) - m q Γ|) / #Γ)) / d := by
          intro Γ _
          rw [show ∑ q ∈ S, aux_sym_4393 q * (wt Γ * (∑ c ∈ Γ, |(aux_sym_61 q c : ℝ) - m q Γ|) / #Γ) =
              wt Γ * ∑ q ∈ S, aux_sym_4393 q * ((∑ c ∈ Γ, |(aux_sym_61 q c : ℝ) - m q Γ|) / #Γ) from by
            rw [mul_sum]; exact sum_congr rfl fun q _ => by ring]
          ring
        rw [sum_congr rfl e, ← sum_div, ← mul_sum, sum_comm]
        simp_rw [← mul_sum]
    _ ≤ Real.log 2 + 2 * (∑ q ∈ S, aux_sym_4393 q * (K₁ * Δ q)) / d := by
        gcongr with q hq
        · exact aux_sym_5417 q
        · exact hm q hq
    _ = Real.log 2 + 2 * K₁ * ((∑ q ∈ S, (Δ q : ℝ) * aux_sym_4393 q) / finrank ℚ K) := by
        simp only [mul_sum, sum_div]
        congr 1
        exact sum_congr rfl fun q _ => by ring

private theorem sum_le_of_number_field_finset_lem_3 {K : Type} [Field K] [NumberField K] (Γ : Finset K) (H : ℝ) (M : ℕ)
    (hH : 0 ≤ H) (h0 : (0 : K) ∉ Γ) (aux_sym_8036 : Γ.Nonempty)
    (hM : ∀ U : Finset K, (∀ x ∈ U, aux_decl_372 x ≤ H) → #U ≤ M) (hΓ : 2 * M ≤ #Γ) :
    H / 2 ≤ (∑ c₀ ∈ Γ, ∑ c ∈ Γ, aux_decl_372 (c / c₀)) / (#Γ : ℝ) ^ 2 := by
  have hg : ∀ x : K, 0 ≤ aux_decl_372 x := fun x => div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h_step_56159 : (0 : ℝ) < #Γ := by exact_mod_cast aux_sym_8036.card_pos
  have key : ∀ c₀ ∈ Γ, (#Γ : ℝ) * H / 2 ≤ ∑ c ∈ Γ, aux_decl_372 (c / c₀) := by
    intro c₀ hc₀
    have h_step_36896 : c₀ ≠ 0 := fun h => h0 (h ▸ hc₀)
    have h_step_41736 : #(Γ.filter fun c => aux_decl_372 (c / c₀) ≤ H) ≤ M := by
      have hinj : Set.InjOn (fun c => c / c₀) (Γ.filter fun c => aux_decl_372 (c / c₀) ≤ H : Set K) := by
        intro x _ y _ hxy
        simpa [div_left_inj' h_step_36896] using hxy
      rw [← card_image_of_injOn hinj]
      apply hM
      intro x hx
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
      exact (mem_filter.1 hc).2
    have hsplit := card_filter_add_card_filter_not (s := Γ) (fun c => aux_decl_372 (c / c₀) ≤ H)
    have h_step_37040 : ((#Γ : ℝ) - M) * H ≤ ∑ c ∈ Γ with ¬ aux_decl_372 (c / c₀) ≤ H, aux_decl_372 (c / c₀) := by
      have h1 : ∑ c ∈ Γ with ¬ aux_decl_372 (c / c₀) ≤ H, H ≤ ∑ c ∈ Γ with ¬ aux_decl_372 (c / c₀) ≤ H, aux_decl_372 (c / c₀) :=
        sum_le_sum fun c hc => le_of_lt (not_le.1 (mem_filter.1 hc).2)
      rw [sum_const, nsmul_eq_mul] at h1
      have h2 : (#Γ : ℝ) - M ≤ #(Γ.filter fun c => ¬ aux_decl_372 (c / c₀) ≤ H) := by
        have e1 : (#Γ : ℝ) = #(Γ.filter fun c => aux_decl_372 (c / c₀) ≤ H) + #(Γ.filter fun c => ¬ aux_decl_372 (c / c₀) ≤ H) := by
          exact_mod_cast hsplit.symm
        have e2 : (#(Γ.filter fun c => aux_decl_372 (c / c₀) ≤ H) : ℝ) ≤ M := by exact_mod_cast h_step_41736
        linarith
      nlinarith
    have h_step_12352 : ∑ c ∈ Γ with ¬ aux_decl_372 (c / c₀) ≤ H, aux_decl_372 (c / c₀) ≤ ∑ c ∈ Γ, aux_decl_372 (c / c₀) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ => hg _
    have hM2 : (2 * M : ℝ) ≤ #Γ := by exact_mod_cast hΓ
    nlinarith
  have aux_sym_3246 : (#Γ : ℝ) * (#Γ * H / 2) ≤ ∑ c₀ ∈ Γ, ∑ c ∈ Γ, aux_decl_372 (c / c₀) := by
    have := sum_le_sum key
    rwa [sum_const, nsmul_eq_mul] at this
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private theorem of_number_field_finrank_lem_7 (r : ℕ) (κ K₁ A ε h_step_26203 : ℝ) (k E M D R₀ : ℕ) (hκ : 0 < κ) (hK₁ : 0 < K₁)
    (hA : 0 ≤ A) (h_step_37050 : ε = κ ^ 2 / (384 * K₁)) (h_step_52052 : 0 ≤ h_step_26203)
    (hk : 8 * (r + 16 * A * K₁ / κ + 1) / κ ≤ k)
    (hSU : ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ k' ≤ k,
      ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (s : K) (u : Fin k' → K) (T : ℝ), 0 ≤ T → s ≠ 0 →
      (∀ j, u j ≠ 0 ∧ u j ≠ 1) → (∀ q ∉ S, aux_sym_61 q s = 0 ∧ ∀ j, aux_sym_61 q (u j) = 0) → aux_decl_372 s ≤ T →
      (∀ j, aux_decl_372 (u j) ≤ T) → ¬ aux_sym_6190 E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (aux_sym_61 q (u j - 1)) : ℝ) * aux_sym_4393 q) / finrank ℚ K ≤
          ∑ q ∈ S, aux_sym_4393 q + A * T + ε * ∑ j, aux_decl_372 (u j) + h_step_26203)
    (hM : ∀ (K : Type) [Field K] [NumberField K] (U : Finset K), finrank ℚ K ≤ r →
      (∀ x ∈ U, aux_decl_372 x ≤ 8 * (Real.log 2 + 2 * K₁ * (8 * (A + ε * k) * Real.log 2 / κ + h_step_26203)) + 1) → #U ≤ M)
    (hD : ∀ (K : Type) [Field K] [CharZero K] (U : Fin (k + 1) → Finset K) (R : ℕ), 1 ≤ R → (∀ j, R ≤ #(U j)) →
      (#((Fintype.piFinset U).filter fun u => aux_sym_6190 E u) : ℝ) * R ≤ D * #(Fintype.piFinset U))
    (h_step_27509 : 1 ≤ R₀) (h_step_17085 : 2 * M ≤ R₀) (h_step_45922 : 4 * ((D : ℝ) + k) / κ ≤ R₀)
    (K : Type) [Field K] [NumberField K] (aux_sym_8921 : finrank ℚ K ≤ r) : ¬ AuxNs253 K κ K₁ R₀ := by
  have hε : 0 < ε := by rw [h_step_37050]; positivity
  have h_step_11388 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ρ₁ : ℝ := 8 * (A + ε * k) * Real.log 2 / κ + h_step_26203 with h_step_9903
  have h_step_44265 : 0 ≤ ρ₁ := by positivity
  set H₀ : ℝ := Real.log 2 + 2 * K₁ * ρ₁ with h_step_5199
  have h_step_265 : 0 ≤ H₀ := by positivity
  clear_value ρ₁ H₀
  rintro ⟨cls, wt, S, Δ, m, aux_sym_8036, h_step_9448, h_step_49973, h_step_22216, h_step_34892, hS⟩
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
  have hdr : (finrank ℚ K : ℝ) ≤ r := by exact_mod_cast aux_sym_8921
  have h_step_33088 : ∀ q : HeightOneSpectrum (𝓞 K), 0 ≤ aux_sym_4393 q := fun q => Real.log_natCast_nonneg _
  set ρ : ℝ := (∑ q ∈ S, (Δ q : ℝ) * aux_sym_4393 q) / finrank ℚ K with h_step_16157
  have h_step_22640 : 0 ≤ ρ := div_nonneg (sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (h_step_33088 q)) hd.le
  set H₁ : ℝ := Real.log 2 + 2 * K₁ * ρ with h_step_4867
  have hH₁ : 0 < H₁ := by positivity
  set T : ℝ := 8 * H₁ / κ with h_step_51921
  have hT : 0 < T := by positivity
  clear_value ρ H₁ T
  set B : ℝ := r * ρ + A * T + ε * k * T + h_step_26203 with h_step_32497
  have hB : 0 ≤ B := by positivity
  clear_value B
  have h_step_38748 : ∑ q ∈ S, aux_sym_4393 q ≤ r * ρ := by
    have h1 : ∑ q ∈ S, aux_sym_4393 q ≤ ∑ q ∈ S, (Δ q : ℝ) * aux_sym_4393 q :=
      sum_le_sum fun q hq => le_mul_of_one_le_left (h_step_33088 q) (by exact_mod_cast (hS q hq).1)
    have h2 : ∑ q ∈ S, (Δ q : ℝ) * aux_sym_4393 q = finrank ℚ K * ρ := by
      rw [h_step_16157]; field_simp
    nlinarith
  have h_step_25878 : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, aux_sym_61 q s = 0 ∧ ∀ j, aux_sym_61 q (u j) = 0) → aux_decl_372 s ≤ T → (∀ j, aux_decl_372 (u j) ≤ T) →
      ¬ aux_sym_6190 E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (aux_sym_61 q (u j - 1)) : ℝ) * aux_sym_4393 q) / finrank ℚ K ≤ B := by
    intro k' hk' s u hs hu h_step_13458 h_step_53037 h_step_3958 h_step_36500
    have h := hSU K aux_sym_8921 k' hk' S s u T hT.le hs hu h_step_13458 h_step_53037 h_step_3958 h_step_36500
    have hsum : ∑ j, aux_decl_372 (u j) ≤ k * T := by
      have h3 := sum_le_card_nsmul univ (fun j => aux_decl_372 (u j)) T fun j _ => h_step_3958 j
      simp only [card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      have h4 : (k' : ℝ) * T ≤ k * T := mul_le_mul_of_nonneg_right (by exact_mod_cast hk') hT.le
      linarith
    have h_step_18803 : ε * ∑ j, aux_decl_372 (u j) ≤ ε * k * T := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum hε.le
    linarith
  set B' : ℝ := B + k * ρ / 3 * ((D + k) / R₀) with h_step_25892
  set β : ℝ := 2 * k * ρ / (3 * T) with h_step_10192
  have hB' : 0 ≤ B' := by positivity
  have hβ : 0 ≤ β := by positivity
  clear_value B' β
  have h_step_11500 : ∀ Γ ∈ cls.filter fun Γ => R₀ ≤ #Γ,
      (k : ℝ) * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, numberFieldFinrankFinsetDef_2 S Δ (c / c₀)) / (#Γ : ℝ) ^ 2) ≤
        B' + β * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, aux_decl_372 (c / c₀)) / (#Γ : ℝ) ^ 2) := by
    intro Γ hΓ
    obtain ⟨h_step_5971, h_step_29363⟩ := mem_filter.1 hΓ
    obtain ⟨h_step_49591, h0⟩ := aux_sym_8036 Γ h_step_5971
    have hn : (0 : ℝ) < #Γ := by exact_mod_cast h_step_49591.card_pos
    have hc : ∀ c₀ ∈ Γ, (k : ℝ) * ((∑ c ∈ Γ, numberFieldFinrankFinsetDef_2 S Δ (c / c₀)) / #Γ) ≤
        B' + β * ((∑ c ∈ Γ, aux_decl_372 (c / c₀)) / #Γ) := fun c₀ hc₀ => by
      rw [h_step_25892, h_step_10192]
      exact sum_le_of_number_field_finrank_lem_2 S Δ Γ c₀ k E D R₀ ρ T B h0 hc₀
        (fun c hc q hq => (h_step_22216 Γ h_step_5971 c hc c₀ hc₀).1 q hq) h_step_29363 h_step_27509 h_step_16157 hT hB
        (fun U R hR hU => hD K U R hR hU) h_step_25878
    have e1 : (k : ℝ) * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, numberFieldFinrankFinsetDef_2 S Δ (c / c₀)) / (#Γ : ℝ) ^ 2) =
        (∑ c₀ ∈ Γ, (k : ℝ) * ((∑ c ∈ Γ, numberFieldFinrankFinsetDef_2 S Δ (c / c₀)) / #Γ)) / #Γ := by
      rw [← mul_sum, ← sum_div]; field_simp
    have e2 : B' + β * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, aux_decl_372 (c / c₀)) / (#Γ : ℝ) ^ 2) =
        (∑ c₀ ∈ Γ, (B' + β * ((∑ c ∈ Γ, aux_decl_372 (c / c₀)) / #Γ))) / #Γ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_div]; field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (sum_le_sum hc) hn.le
  have h_step_15664 := finrank_sum_le_of_number_field_lem_8 cls wt S Δ κ R₀ aux_sym_8036 fun q hq => (hS q hq).2.2
  have h_step_13363 := finrank_log_le_of_number_field_lem_20 cls wt S Δ m K₁ R₀ aux_sym_8036 h_step_9448 h_step_49973 h_step_22216 fun q hq => (hS q hq).2.1
  rw [← h_step_16157] at h_step_15664 h_step_13363
  rw [← h_step_4867] at h_step_13363
  have h_step_8035 : ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ ≤ 1 :=
    h_step_49973 ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Γ _ _ => h_step_9448 Γ
  have h_step_50466 : (k : ℝ) * (κ * ρ / 3) ≤ B' + β * H₁ := by
    calc (k : ℝ) * (κ * ρ / 3)
        ≤ k * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, numberFieldFinrankFinsetDef_2 S Δ (c / c₀)) / (#Γ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left h_step_15664 (Nat.cast_nonneg _)
      _ = ∑ Γ ∈ cls with R₀ ≤ #Γ,
            wt Γ * ((k : ℝ) * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, numberFieldFinrankFinsetDef_2 S Δ (c / c₀)) / (#Γ : ℝ) ^ 2)) := by
          rw [mul_sum]; exact sum_congr rfl fun Γ _ => by ring
      _ ≤ ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (B' + β * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, aux_decl_372 (c / c₀)) / (#Γ : ℝ) ^ 2)) :=
          sum_le_sum fun Γ hΓ => mul_le_mul_of_nonneg_left (h_step_11500 Γ hΓ) (h_step_9448 Γ)
      _ = B' * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ +
            β * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, aux_decl_372 (c / c₀)) / (#Γ : ℝ) ^ 2 := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun Γ _ => by ring
      _ ≤ B' * 1 + β * H₁ :=
          add_le_add (mul_le_mul_of_nonneg_left h_step_8035 hB') (mul_le_mul_of_nonneg_left h_step_13363 hβ)
      _ = B' + β * H₁ := by ring
  have h_step_50325 : β * H₁ = k * κ * ρ / 12 := by
    rw [h_step_10192, h_step_51921]; field_simp; ring
  have h_step_41247 : k * ρ / 3 * (((D : ℝ) + k) / R₀) ≤ k * κ * ρ / 12 := by
    have hR : (0 : ℝ) < R₀ := by exact_mod_cast h_step_27509
    have h1 : ((D : ℝ) + k) / R₀ ≤ κ / 4 := by
      rw [div_le_iff₀ hR]
      rw [div_le_iff₀ hκ] at h_step_45922
      linarith
    calc k * ρ / 3 * (((D : ℝ) + k) / R₀) ≤ k * ρ / 3 * (κ / 4) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k * κ * ρ / 12 := by ring
  have h_step_34547 : ε * k * T = 8 * ε * k * Real.log 2 / κ + k * κ * ρ / 24 := by
    rw [h_step_37050, h_step_51921, h_step_4867]; field_simp; ring
  have h_step_4202 : A * T = 8 * A * Real.log 2 / κ + 16 * A * K₁ / κ * ρ := by
    rw [h_step_51921, h_step_4867]; field_simp; ring
  have hk' : (r : ℝ) + 16 * A * K₁ / κ + 1 ≤ k * κ / 8 := by
    rw [div_le_iff₀ hκ] at hk
    linarith
  have h_step_44786 : ρ ≤ ρ₁ := by
    have h1 : (k : ℝ) * κ * ρ / 6 ≤ B := by
      have := h_step_50466
      rw [h_step_25892, h_step_50325] at this
      linarith [h_step_41247]
    rw [h_step_32497, h_step_34547, h_step_4202] at h1
    have h2 := mul_le_mul_of_nonneg_right hk' h_step_22640
    rw [h_step_9903]
    have h3 : 8 * ε * k * Real.log 2 / κ + 8 * A * Real.log 2 / κ = 8 * (A + ε * k) * Real.log 2 / κ := by ring
    linarith
  have aux_sym_10764 : ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, aux_decl_372 (c / c₀)) / (#Γ : ℝ) ^ 2 ≤ H₀ := by
    refine h_step_13363.trans ?_
    rw [h_step_5199]
    have := mul_le_mul_of_nonneg_left h_step_44786 (by positivity : (0 : ℝ) ≤ 2 * K₁)
    linarith
  have aux_sym_8976 : (8 * H₀ + 1) / 2 * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ ≤
      ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, aux_decl_372 (c / c₀)) / (#Γ : ℝ) ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun Γ hΓ => ?_
    obtain ⟨h_step_5971, h_step_29363⟩ := mem_filter.1 hΓ
    obtain ⟨h_step_49591, h0⟩ := aux_sym_8036 Γ h_step_5971
    have h := sum_le_of_number_field_finset_lem_3 Γ (8 * H₀ + 1) M (by positivity) h0 h_step_49591
      (fun U hU => hM K U aux_sym_8921 hU) (h_step_17085.trans h_step_29363)
    rw [mul_div_assoc]
    calc (8 * H₀ + 1) / 2 * wt Γ = wt Γ * ((8 * H₀ + 1) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (h_step_9448 Γ)
  have h_step_21241 : (8 * H₀ + 1) / 2 * (1 / 4) ≤ (8 * H₀ + 1) / 2 * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ :=
    mul_le_mul_of_nonneg_left h_step_34892 (by positivity)
  linarith

theorem aux_lem_28583 : auxDef_10275 := by
  intro hN h_step_21132 G hU u g hu hg h_step_47354 K _ _ aux_sym_8921
  obtain ⟨E, hE⟩ : ∃ E, E = G g := ⟨_, rfl⟩
  rw [← hE] at h_step_47354 ⊢
  obtain ⟨k, hk⟩ : ∃ k, k = 656 * u ^ 5 := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, R₀ = 2 ^ (E + 2) ^ g := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (E + 2) ^ (k + 3) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ P := ⟨_, rfl⟩
  rw [← hR₀]
  have h_step_8421 : u ≤ u ^ 5 := Nat.le_self_pow (by norm_num) u
  have h_step_32300 : u ^ 3 ≤ u ^ 5 := Nat.pow_le_pow_right hu (by norm_num)
  have h_step_45464 : 1 ≤ u ^ 5 := Nat.one_le_pow _ _ hu
  have h_step_5822 : k + 4 ≤ g := by omega
  have h_step_8347 : 2000 ≤ E := by omega
  have h_step_7053 : 2 * 2 ^ (10 * (u + 1) ^ 3 * (E ^ 2 + 1)) ≤ R₀ := by
    rw [hR₀, ← pow_succ']
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have h1 : (u + 1) ^ 3 ≤ E := by
      have : (u + 1) ^ 3 ≤ (2 * u) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h_step_21241 : (2 * u) ^ 3 = 8 * u ^ 3 := by ring
      omega
    have h2 : 10 * E * (E ^ 2 + 1) + 1 ≤ (E + 2) ^ 4 := by nlinarith [Nat.mul_le_mul_right (E ^ 3) h_step_8347]
    have h3 : (E + 2) ^ 4 ≤ (E + 2) ^ g := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 10 * (u + 1) ^ 3 * (E ^ 2 + 1) ≤ 10 * E * (E ^ 2 + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 h1)
    omega
  have h_step_3064 : 4 * (D + k) * u ≤ R₀ := by
    have h_step_11403 : E + 2 ≤ P := hP ▸ Nat.le_self_pow (by omega) _
    have h_step_49761 : P < D := hD ▸ Nat.lt_two_pow_self
    have h_step_18055 : 2 * P ≤ (E + 2) ^ g := by
      calc 2 * P ≤ (E + 2) * P := Nat.mul_le_mul_right _ (by omega)
        _ = (E + 2) ^ (k + 4) := by rw [hP]; ring
        _ ≤ (E + 2) ^ g := Nat.pow_le_pow_right (by omega) h_step_5822
    have h_step_3639 : D * D ≤ R₀ := by
      rw [hD, hR₀, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h_step_19852 : k ≤ D := by omega
    have h_step_48196 : 8 * u ≤ D := by omega
    nlinarith [Nat.mul_le_mul_right u h_step_19852, Nat.mul_le_mul_left D h_step_48196]
  have hx : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hx0 : (0 : ℝ) < u := by linarith
  have hx2 : (u : ℝ) ^ 2 ≤ (u : ℝ) ^ 5 := pow_le_pow_right₀ hx (by norm_num)
  have hx3 : (u : ℝ) ^ 3 ≤ (u : ℝ) ^ 5 := pow_le_pow_right₀ hx (by norm_num)
  have hx1 : (u : ℝ) ≤ (u : ℝ) ^ 5 := by simpa using pow_le_pow_right₀ hx (by norm_num : 1 ≤ 5)
  have h_step_53081 : (k : ℝ) = 656 * (u : ℝ) ^ 5 := by rw [hk]; push_cast; ring
  have h_step_52882 : (g : ℝ) = 2000 * (u : ℝ) ^ 5 := by rw [hg]; push_cast; ring
  have h_step_6700 : 2000 * (u : ℝ) ^ 5 ≤ E := by rw [← h_step_52882]; exact_mod_cast h_step_47354
  have aux_sym_2075 : ∀ a : ℝ, a / (1 / (u : ℝ)) = a * u := fun a => by rw [div_div_eq_mul_div, div_one]
  have aux_sym_9303 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have h_step_14704 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine of_number_field_finrank_lem_7 u (1 / u) u (4 * (u : ℝ) ^ 2 + 1) (1 / (384 * (u : ℝ) ^ 3)) (2 * (u : ℝ) ^ 2 + 2 * k + E)
    k E (2 ^ (10 * (u + 1) ^ 3 * (E ^ 2 + 1))) D R₀ (by positivity) hx0 (by positivity)
    (by field_simp) (by positivity) ?_ ?_ ?_ ?_ (hR₀ ▸ Nat.one_le_two_pow) h_step_7053 ?_ K aux_sym_8921
  · rw [aux_sym_2075, aux_sym_2075, h_step_53081]
    nlinarith
  · intro K' _ _ h_step_13311 k' hk' S s v T hT hs aux_sym_6589 h_step_54617 h_step_53037 h_step_37996 h_step_36500
    have h3 : 3 ≤ 1 / (384 * (u : ℝ) ^ 3) * g := by
      rw [h_step_52882, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      nlinarith
    have h := hU u k' g _ (by omega) (by omega) h3 K' h_step_13311 S s v T hT hs aux_sym_6589 h_step_54617 h_step_53037 h_step_37996 (hE ▸ h_step_36500)
    have h_step_36978 : (k' : ℝ) ≤ k := by exact_mod_cast hk'
    rw [← hE] at h
    linarith
  · intro K' _ _ U h_step_13311 h_step_35108
    refine hN u (E ^ 2) K' U h_step_13311 fun y hy => (h_step_35108 y hy).trans ?_
    have h_step_53579 : 1 / (384 * (u : ℝ) ^ 3) * k = 41 / 24 * (u : ℝ) ^ 2 := by rw [h_step_53081]; field_simp; ring
    rw [h_step_53579, aux_sym_2075, h_step_53081]
    have hA : 0 ≤ 8 * (4 * (u : ℝ) ^ 2 + 1 + 41 / 24 * (u : ℝ) ^ 2) * (u : ℝ) := by positivity
    have h_step_32148 := mul_le_mul_of_nonneg_left aux_sym_9303 hA
    have hρ : 8 * (4 * (u : ℝ) ^ 2 + 1 + 41 / 24 * (u : ℝ) ^ 2) * Real.log 2 * u +
        (2 * (u : ℝ) ^ 2 + 2 * (656 * (u : ℝ) ^ 5) + E) ≤ 2 * E := by nlinarith
    have h_step_4308 : (2000 : ℝ) ≤ E := by nlinarith
    push_cast
    nlinarith
  · intro K' _ _ U R hR h_step_23503
    have h := h_step_21132 E (k + 1) K' U R hR h_step_23503
    rwa [show k + 1 + 2 = k + 3 by ring, ← hP, ← hD] at h
  · rw [aux_sym_2075]
    exact_mod_cast h_step_3064

end AuxNs3019.AuxNs6261.AuxNs2861
