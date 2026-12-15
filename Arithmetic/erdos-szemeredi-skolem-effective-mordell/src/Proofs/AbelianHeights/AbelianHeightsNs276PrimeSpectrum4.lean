module
public import Proofs.AbelianHeights.SumProductLogEqZero

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.AbelianHeightsNs276
open Finset Real NumberField IsDedekindDomain Module Arithmetic2.V.EffectiveForm Corollaries.SumProduct
open scoped Classical

noncomputable def primeSpectrumDef_4 {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (x : K) : ℝ :=
  ∑ q ∈ S with (x = 1 ∨ (Δ q : ℤ) ≤ 3 * nat_deg_exists_lem q (x - 1)), (Δ q : ℝ) / 3 * logNorm q / finrank ℚ K

theorem matrix_linear_prop_of_inj_lem {σ τ F : Type} [CommRing F] {ι : σ → τ} (hι : Function.Injective ι)
    {v : τ → F} {e E : ℕ} (he : e ≤ E) (h : Exceptional e (v ∘ ι)) : Exceptional E v := by
  obtain ⟨H, h_ne_zero_hyp_280, ⟨IsPolyCoeffNatDegLePred6, h_step_hyp_40776⟩, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h
  refine ⟨MvPolynomial.rename ι H, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h0
    apply h_ne_zero_hyp_280
    apply MvPolynomial.rename_injective ι hι
    simpa using h0
  · exact (MvPolynomial.totalDegree_rename_le ι H).trans (IsPolyCoeffNatDegLePred6.trans he)
  · rw [MvPolynomial.support_rename_of_injective hι,
      Finset.sum_image (fun a _ b _ hab => Finsupp.mapDomain_injective hι hab)]
    simp only [MvPolynomial.coeff_rename_mapDomain ι hι]
    exact h_step_hyp_40776.trans (Nat.pow_le_pow_right (by norm_num) he)
  · rw [MvPolynomial.aeval_rename]
    exact matrix_linear_eq_of_mvpoly_poly_lem_12

private theorem log_ne_zero_lem_22 {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) :
    0 ≤ logNorm q :=
  Real.log_natCast_nonneg _

private theorem finrank_sum_le_of_prime_spectrum_lem_2 {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (x : K) :
    primeSpectrumDef_4 S Δ x ≤ (∑ q ∈ S, (Δ q : ℝ) * logNorm q) / finrank ℚ K / 3 := by
  calc primeSpectrumDef_4 S Δ x ≤ ∑ q ∈ S, (Δ q : ℝ) / 3 * logNorm q / finrank ℚ K :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ =>
          div_nonneg (mul_nonneg (by positivity) (log_ne_zero_lem_22 q)) (by positivity)
    _ = _ := by
        rw [Finset.sum_div, Finset.sum_div]
        exact Finset.sum_congr rfl fun q _ => by ring

private theorem witt_subspace_le_lem_930 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ affineHeight x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem sum_prod_ne_zero_lem_10 {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) : nat_deg_exists_lem q (x / y) = nat_deg_exists_lem q x - nat_deg_exists_lem q y := by
  unfold nat_deg_exists_lem
  rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private theorem abelian_heights_prop_of_prime_spectrum_sum_lem_2 {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (k E : ℕ) (T B : ℝ)
    (h_ideal_le_hyp_8 : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, nat_deg_exists_lem q s = 0 ∧ ∀ j, nat_deg_exists_lem q (u j) = 0) → affineHeight s ≤ T → (∀ j, affineHeight (u j) ≤ T) →
      ¬ Exceptional E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (nat_deg_exists_lem q (u j - 1)) : ℝ) * logNorm q) / finrank ℚ K ≤ B)
    (v : Fin (k + 1) → K) (abs_sum_le_lem_246 : ∀ i, v i ≠ 0) (h_mem_hyp_2832 : ∀ i, ∀ q ∉ S, nat_deg_exists_lem q (v i) = 0)
    (h_step_hyp_41356 : ¬ Exceptional E v) (matrix_linear_le_lem_796 : ∀ j : Fin k, v j.succ ≠ 1) (hs : affineHeight (v 0) ≤ T) :
    ∑ j ∈ (univ : Finset (Fin k)).filter (fun j => affineHeight (v j.succ) ≤ T), primeSpectrumDef_4 S Δ (v j.succ) ≤ B := by
  set J := (univ : Finset (Fin k)).filter (fun j => affineHeight (v j.succ) ≤ T) with matrix_eq_zero_lem_168
  set emb := J.orderEmbOfFin rfl
  set u : Fin #J → K := fun i => v (emb i).succ with hu
  have hsum : ∀ f : K → ℝ, ∑ j ∈ J, f (v j.succ) = ∑ i, f (u i) := by
    intro f
    calc ∑ j ∈ J, f (v j.succ) = ∑ j ∈ (univ : Finset (Fin #J)).map emb.toEmbedding, f (v j.succ) := by
          rw [Finset.map_orderEmbOfFin_univ J rfl]
      _ = ∑ i, f (u i) := Finset.sum_map _ _ _
  have h_le_hyp_7954 : #J ≤ k := (Finset.card_filter_le _ _).trans (by simp)
  have hinj : Function.Injective
      (fun o : Option (Fin #J) => o.elim (0 : Fin (k + 1)) fun i => (emb i).succ) := by
    intro a b hab
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact absurd (hab.symm : (emb b).succ = 0) (Fin.succ_ne_zero _)
    · exact absurd (hab : (emb a).succ = 0) (Fin.succ_ne_zero _)
    · exact congrArg some (emb.injective (Fin.succ_injective _ hab))
  have hcomp : (v ∘ fun o : Option (Fin #J) => o.elim (0 : Fin (k + 1)) fun i => (emb i).succ) =
      fun o : Option (Fin #J) => o.elim (v 0) u := by
    funext o
    cases o <;> rfl
  have key := h_ideal_le_hyp_8 #J h_le_hyp_7954 (v 0) u (abs_sum_le_lem_246 0) (fun i => ⟨abs_sum_le_lem_246 _, matrix_linear_le_lem_796 _⟩)
    (fun q hq => ⟨h_mem_hyp_2832 0 q hq, fun i => h_mem_hyp_2832 _ q hq⟩) hs
    (fun i => (Finset.mem_filter.1 (J.orderEmbOfFin_mem rfl i)).2)
    (fun h => h_step_hyp_41356 (matrix_linear_prop_of_inj_lem hinj le_rfl (by rw [hcomp]; exact h)))
  rw [hsum]
  refine le_trans ?_ key
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum fun q hq => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun q _ _ =>
      div_nonneg (mul_nonneg (le_max_left _ _) (log_ne_zero_lem_22 q)) (by positivity))
  have h3 : (Δ q : ℤ) ≤ 3 * nat_deg_exists_lem q (u i - 1) := ((Finset.mem_filter.1 hq).2).resolve_left (matrix_linear_le_lem_796 _)
  have h_eq_hyp_9622 : (Δ q : ℝ) ≤ 3 * (nat_deg_exists_lem q (u i - 1) : ℝ) := by exact_mod_cast h3
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (log_ne_zero_lem_22 q)
  exact le_max_of_le_right (by linarith)

private theorem abelian_heights_prop_of_prime_spectrum_lem_34 {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (k E : ℕ) (ρ T B : ℝ)
    (h_lt_hyp_894 : 0 ≤ ρ) (hρ : ∀ x, primeSpectrumDef_4 S Δ x ≤ ρ / 3) (hT : 0 < T) (hB : 0 ≤ B)
    (h_ideal_le_hyp_8 : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, nat_deg_exists_lem q s = 0 ∧ ∀ j, nat_deg_exists_lem q (u j) = 0) → affineHeight s ≤ T → (∀ j, affineHeight (u j) ≤ T) →
      ¬ Exceptional E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (nat_deg_exists_lem q (u j - 1)) : ℝ) * logNorm q) / finrank ℚ K ≤ B)
    (v : Fin (k + 1) → K) (abs_sum_le_lem_246 : ∀ i, v i ≠ 0) (h_mem_hyp_2832 : ∀ i, ∀ q ∉ S, nat_deg_exists_lem q (v i) = 0) :
    ∑ j : Fin k, primeSpectrumDef_4 S Δ (v j.succ) ≤ B + k * ρ / 3 * ((if Exceptional E v then 1 else 0) +
      ∑ j : Fin k, (if v j.succ = 1 then 1 else 0) + affineHeight (v 0) / T) +
      ρ / 3 * ∑ j : Fin k, affineHeight (v j.succ) / T := by
  have hnn : 0 ≤ ∑ j : Fin k, affineHeight (v j.succ) / T :=
    Finset.sum_nonneg fun j _ => div_nonneg (witt_subspace_le_lem_930 _) hT.le
  have matrix_linear_eq_zero_lem_1390 : 0 ≤ (if Exceptional E v then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hi1 : 0 ≤ ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have infPlaceFinPlaceDiscrDef : 0 ≤ affineHeight (v 0) / T := div_nonneg (witt_subspace_le_lem_930 _) hT.le
  have h_step_hyp_39216 : 0 ≤ (k : ℝ) * ρ / 3 := div_nonneg (mul_nonneg (Nat.cast_nonneg k) h_lt_hyp_894) (by norm_num)
  have h_le_hyp_9498 : 0 ≤ ρ / 3 := by linarith
  by_cases h_step_hyp_23802 : Exceptional E v ∨ (∃ j : Fin k, v j.succ = 1) ∨ T < affineHeight (v 0)
  · have core_arithmetic_eq_lem_7230 : ∑ j : Fin k, primeSpectrumDef_4 S Δ (v j.succ) ≤ k * ρ / 3 := by
      have := Finset.sum_le_card_nsmul (univ : Finset (Fin k)) (fun j => primeSpectrumDef_4 S Δ (v j.succ)) (ρ / 3)
        fun j _ => hρ _
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have h1 : 1 ≤ (if Exceptional E v then (1 : ℝ) else 0) +
        ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + affineHeight (v 0) / T := by
      rcases h_step_hyp_23802 with h | ⟨j, hj⟩ | h
      · simp only [h, ↓reduceIte]
        linarith
      · have : (1 : ℝ) ≤ ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) := by
          calc (1 : ℝ) = if v j.succ = 1 then 1 else 0 := by simp [hj]
            _ ≤ _ := Finset.single_le_sum (f := fun j : Fin k => if v j.succ = 1 then (1 : ℝ) else 0)
                (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
        linarith
      · have : 1 < affineHeight (v 0) / T := (one_lt_div hT).2 h
        linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 h_step_hyp_39216, mul_nonneg h_le_hyp_9498 hnn]
  · push Not at h_step_hyp_23802
    obtain ⟨h_step_hyp_41356, matrix_linear_le_lem_796, hs⟩ := h_step_hyp_23802
    rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin k)) (fun j => affineHeight (v j.succ) ≤ T)]
    have h1 := abelian_heights_prop_of_prime_spectrum_sum_lem_2 S Δ k E T B h_ideal_le_hyp_8 v abs_sum_le_lem_246 h_mem_hyp_2832 h_step_hyp_41356 matrix_linear_le_lem_796 hs
    have h2 : ∑ j ∈ (univ : Finset (Fin k)).filter (fun j => ¬ affineHeight (v j.succ) ≤ T),
        primeSpectrumDef_4 S Δ (v j.succ) ≤ ρ / 3 * ∑ j : Fin k, affineHeight (v j.succ) / T := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun j _ _ => mul_nonneg h_le_hyp_9498 (div_nonneg (witt_subspace_le_lem_930 _) hT.le))
      have : 1 < affineHeight (v j.succ) / T := (one_lt_div hT).2 (not_le.1 (Finset.mem_filter.1 hj).2)
      calc primeSpectrumDef_4 S Δ (v j.succ) ≤ ρ / 3 := hρ _
        _ ≤ ρ / 3 * (affineHeight (v j.succ) / T) := le_mul_of_one_le_right h_le_hyp_9498 this.le
    have hk : 0 ≤ (k : ℝ) * ρ / 3 * ((if Exceptional E v then 1 else 0) +
        ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + affineHeight (v 0) / T) :=
      mul_nonneg h_step_hyp_39216 (by linarith)
    linarith

theorem abelian_heights_prop_of_prime_spectrum_finrank_lem {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (Γ : Finset K) (c₀ : K) (k E D R₀ : ℕ) (ρ T B : ℝ)
    (h0 : (0 : K) ∉ Γ) (hc₀ : c₀ ∈ Γ) (h_mem_hyp_4260 : ∀ c ∈ Γ, ∀ q ∉ S, nat_deg_exists_lem q c = nat_deg_exists_lem q c₀)
    (hR : R₀ ≤ #Γ) (hR₀ : 1 ≤ R₀)
    (hρ : ρ = (∑ q ∈ S, (Δ q : ℝ) * logNorm q) / finrank ℚ K) (hT : 0 < T) (hB : 0 ≤ B)
    (h_step_hyp_31558 : ∀ (U : Fin (k + 1) → Finset K) (R : ℕ), 1 ≤ R → (∀ j, R ≤ #(U j)) →
      (#((Fintype.piFinset U).filter fun u => Exceptional E u) : ℝ) * R ≤ D * #(Fintype.piFinset U))
    (h_ideal_le_hyp_8 : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, nat_deg_exists_lem q s = 0 ∧ ∀ j, nat_deg_exists_lem q (u j) = 0) → affineHeight s ≤ T → (∀ j, affineHeight (u j) ≤ T) →
      ¬ Exceptional E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (nat_deg_exists_lem q (u j - 1)) : ℝ) * logNorm q) / finrank ℚ K ≤ B) :
    (k : ℝ) * ((∑ c ∈ Γ, primeSpectrumDef_4 S Δ (c / c₀)) / #Γ) ≤
      B + k * ρ / 3 * ((D + k) / R₀) + 2 * k * ρ / (3 * T) * ((∑ c ∈ Γ, affineHeight (c / c₀)) / #Γ) := by
  have hc0 : c₀ ≠ 0 := fun h => h0 (h ▸ hc₀)
  have h_step_hyp_11710 : ∀ c ∈ Γ, c ≠ 0 := fun c hc h => h0 (h ▸ hc)
  set Q := Γ.image (· / c₀) with hQ
  have hinj : Set.InjOn (· / c₀) (Γ : Set K) := fun a _ b _ h => (div_left_inj' hc0).1 h
  have h_card_hyp_172 : #Q = #Γ := Finset.card_image_of_injOn hinj
  have h_sum_hyp_250 : ∀ f : K → ℝ, ∑ x ∈ Q, f x = ∑ c ∈ Γ, f (c / c₀) := fun f =>
    Finset.sum_image fun a ha b hb h => hinj ha hb h
  have h_ne_zero_hyp_604 : ∀ x ∈ Q, x ≠ 0 := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    exact div_ne_zero (h_step_hyp_11710 c hc) hc0
  have h_lt_hyp_898 : ∀ x ∈ Q, ∀ q ∉ S, nat_deg_exists_lem q x = 0 := by
    intro x hx q hq
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    rw [sum_prod_ne_zero_lem_10 q (h_step_hyp_11710 c hc) hc0, h_mem_hyp_4260 c hc q hq, sub_self]
  set P := Fintype.piFinset fun _ : Fin (k + 1) => Q with hP
  set N : ℕ := #Γ with h_step_hyp_57466
  have hN : 1 ≤ N := hR₀.trans hR
  have h_le_hyp_1950 : (0 : ℝ) < N := by exact_mod_cast hN
  have h_lt_hyp_2220 : (0 : ℝ) < R₀ := by exact_mod_cast hR₀
  have h_card_le_hyp_228 : (#P : ℝ) = (N : ℝ) ^ (k + 1) := by
    rw [hP, Fintype.card_piFinset]
    simp [h_card_hyp_172]
  have h_lt_hyp_894 : 0 ≤ ρ := by
    rw [hρ]
    exact div_nonneg (Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (log_ne_zero_lem_22 q))
      (Nat.cast_nonneg _)
  have h_le_hyp_9498 : ∀ x, primeSpectrumDef_4 S Δ x ≤ ρ / 3 := fun x => hρ ▸ finrank_sum_le_of_prime_spectrum_lem_2 S Δ x
  have h_step_hyp_4630 : ∀ (f : K → ℝ) (i : Fin (k + 1)), ∑ v ∈ P, f (v i) = (N : ℝ) ^ k * ∑ c ∈ Γ, f (c / c₀) := by
    intro f i
    rw [hP, Fintype.sum_piFinset_apply, h_card_hyp_172, h_sum_hyp_250, nsmul_eq_mul]
    simp
  have h_step_hyp_41356 : (#(P.filter fun u => Exceptional E u) : ℝ) ≤ D * (N : ℝ) ^ k := by
    have := h_step_hyp_31558 (fun _ => Q) N hN (fun _ => h_card_hyp_172.ge)
    rw [← hP, h_card_le_hyp_228, pow_succ, ← mul_assoc] at this
    exact le_of_mul_le_mul_right this h_le_hyp_1950
  have matrix_linear_le_lem_796 : ∑ c ∈ Γ, (if c / c₀ = 1 then (1 : ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_boole]
    exact_mod_cast Finset.card_le_one.2 fun a ha b hb => by
      rw [Finset.mem_filter, div_eq_one_iff_eq hc0] at ha hb
      rw [ha.2, hb.2]
  have matrix_linear_exists_lem_288 := Finset.sum_le_sum fun v (core_arithmetic_eq_lem_15176 : v ∈ P) =>
    abelian_heights_prop_of_prime_spectrum_lem_34 S Δ k E ρ T B h_lt_hyp_894 h_le_hyp_9498 hT hB h_ideal_le_hyp_8 v
      (fun i => h_ne_zero_hyp_604 _ (Fintype.mem_piFinset.1 core_arithmetic_eq_lem_15176 i)) (fun i => h_lt_hyp_898 _ (Fintype.mem_piFinset.1 core_arithmetic_eq_lem_15176 i))
  set G := ∑ c ∈ Γ, primeSpectrumDef_4 S Δ (c / c₀) with hG
  set CoreArithmeticNs1650 := ∑ c ∈ Γ, affineHeight (c / c₀) with hHs
  have hL : ∑ v ∈ P, ∑ j : Fin k, primeSpectrumDef_4 S Δ (v j.succ) = k * ((N : ℝ) ^ k * G) := by
    rw [Finset.sum_comm]
    simp only [h_step_hyp_4630, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hG]
  have e1 : ∑ v ∈ P, (if Exceptional E v then (1 : ℝ) else 0) = #(P.filter fun u => Exceptional E u) := by
    rw [Finset.sum_boole]
  have e2 : ∑ v ∈ P, ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) =
      k * ((N : ℝ) ^ k * ∑ c ∈ Γ, (if c / c₀ = 1 then (1 : ℝ) else 0)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h_step_hyp_4630 (fun x => if x = 1 then (1 : ℝ) else 0) j.succ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have matrix_linear_eq_lem_9940 : ∑ v ∈ P, affineHeight (v 0) = (N : ℝ) ^ k * CoreArithmeticNs1650 := h_step_hyp_4630 affineHeight 0
  have matrix_linear_eq_lem_662 : ∑ v ∈ P, ∑ j : Fin k, affineHeight (v j.succ) / T = k * ((N : ℝ) ^ k * CoreArithmeticNs1650) / T := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h_step_hyp_4630 (fun x => affineHeight x / T) j.succ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_div, ← hHs]
    ring
  have hRs : ∑ v ∈ P, (B + k * ρ / 3 * ((if Exceptional E v then 1 else 0) +
      ∑ j : Fin k, (if v j.succ = 1 then 1 else 0) + affineHeight (v 0) / T) +
      ρ / 3 * ∑ j : Fin k, affineHeight (v j.succ) / T) =
      B * #P + k * ρ / 3 * (∑ v ∈ P, (if Exceptional E v then (1 : ℝ) else 0) +
        ∑ v ∈ P, ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + (∑ v ∈ P, affineHeight (v 0)) / T) +
      ρ / 3 * ∑ v ∈ P, ∑ j : Fin k, affineHeight (v j.succ) / T := by
    simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.sum_div]
    ring
  rw [hL, hRs, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, h_card_le_hyp_228] at matrix_linear_exists_lem_288
  have ha : 0 ≤ (k : ℝ) * ρ / 3 := div_nonneg (mul_nonneg (Nat.cast_nonneg k) h_lt_hyp_894) (by norm_num)
  have h_le_hyp_9864 : 0 < (N : ℝ) ^ k := pow_pos h_le_hyp_1950 k
  have h_le_hyp_7304 : 0 ≤ CoreArithmeticNs1650 := Finset.sum_nonneg fun c _ => witt_subspace_le_lem_930 _
  have hm1 := mul_le_mul_of_nonneg_left h_step_hyp_41356 ha
  have matrix_linear_eq_zero_lem_508 := mul_le_mul_of_nonneg_left matrix_linear_le_lem_796 (mul_nonneg ha (mul_nonneg (Nat.cast_nonneg k) h_le_hyp_9864.le))
  have core_arithmetic_prop_lem_2390 : (k : ℝ) * G * (N : ℝ) ^ k ≤
      (B * N + k * ρ / 3 * (D + k) + 2 * k * ρ / (3 * T) * CoreArithmeticNs1650) * (N : ℝ) ^ k := by
    have hT' : k * ρ / 3 * ((N : ℝ) ^ k * CoreArithmeticNs1650 / T) + ρ / 3 * (k * ((N : ℝ) ^ k * CoreArithmeticNs1650) / T) =
        2 * k * ρ / (3 * T) * CoreArithmeticNs1650 * (N : ℝ) ^ k := by
      field_simp
      ring
    have hB' : B * (N : ℝ) ^ (k + 1) = B * N * (N : ℝ) ^ k := by ring
    nlinarith [hm1, matrix_linear_eq_zero_lem_508, hT', hB']
  have core_arithmetic_prop_lem_2588 := le_of_mul_le_mul_right core_arithmetic_prop_lem_2390 h_le_hyp_9864
  have h_eq_hyp_7178 : (k : ℝ) * ρ / 3 * ((D + k) / N) ≤ k * ρ / 3 * ((D + k) / R₀) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) h_lt_hyp_2220 (by exact_mod_cast hR)) ha
  have log_height_le_lem_26 : (k : ℝ) * (G / N) ≤ B + k * ρ / 3 * ((D + k) / N) + 2 * k * ρ / (3 * T) * (CoreArithmeticNs1650 / N) := by
    rw [← sub_nonneg]
    have : B + k * ρ / 3 * ((D + k) / N) + 2 * k * ρ / (3 * T) * (CoreArithmeticNs1650 / N) - k * (G / N) =
        (B * N + k * ρ / 3 * (D + k) + 2 * k * ρ / (3 * T) * CoreArithmeticNs1650 - k * G) / N := by
      field_simp
    rw [this]
    exact div_nonneg (by linarith) h_le_hyp_1950.le
  linarith

theorem finrank_sum_mem_of_prime_spectrum_lem_2 {K : Type} [Field K] [NumberField K]
    (cls : Finset (Finset K)) (wt : Finset K → ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (κ : ℝ) (R₀ : ℕ)
    (coeff_ne_zero_of_val_lem : ∀ Γ ∈ cls, Γ.Nonempty ∧ (0 : K) ∉ Γ)
    (hκ : ∀ q ∈ S, κ ≤ ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ *
        #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * nat_deg_exists_lem q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2) :
    κ * ((∑ q ∈ S, (Δ q : ℝ) * logNorm q) / finrank ℚ K) / 3 ≤
      ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, primeSpectrumDef_4 S Δ (c / c₀)) / (#Γ : ℝ) ^ 2 := by
  have hw : ∀ q, 0 ≤ (Δ q : ℝ) / 3 * logNorm q / finrank ℚ K := fun q =>
    div_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have h_card_hyp_132 : ∀ Γ ∈ cls, ∑ c₀ ∈ Γ, ∑ c ∈ Γ, primeSpectrumDef_4 S Δ (c / c₀) =
      ∑ q ∈ S, (#((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * nat_deg_exists_lem q (p.2 / p.1 - 1)) : ℝ) *
        ((Δ q : ℝ) / 3 * logNorm q / finrank ℚ K) := by
    intro Γ hΓ
    have h0 := (coeff_ne_zero_of_val_lem Γ hΓ).2
    rw [← sum_product' (f := fun c₀ c => primeSpectrumDef_4 S Δ (c / c₀))]
    simp only [primeSpectrumDef_4, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 3
    refine filter_congr fun p hp => ?_
    have hp1 : p.1 ≠ 0 := fun h => h0 (h ▸ (mem_product.1 hp).1)
    rw [div_eq_one_iff_eq hp1, eq_comm]
  calc κ * ((∑ q ∈ S, (Δ q : ℝ) * logNorm q) / finrank ℚ K) / 3
      = ∑ q ∈ S, κ * ((Δ q : ℝ) / 3 * logNorm q / finrank ℚ K) := by
        rw [sum_div, mul_sum, sum_div]
        exact sum_congr rfl fun q _ => by ring
    _ ≤ ∑ q ∈ S, (∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ *
          #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * nat_deg_exists_lem q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2) *
          ((Δ q : ℝ) / 3 * logNorm q / finrank ℚ K) :=
        sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hκ q hq) (hw q)
    _ = ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, primeSpectrumDef_4 S Δ (c / c₀)) / (#Γ : ℝ) ^ 2 := by
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun Γ hΓ => ?_
        rw [h_card_hyp_132 Γ (mem_filter.1 hΓ).1, mul_sum, sum_div]
        exact sum_congr rfl fun q _ => by ring

end Corollaries.SumProduct.AbelianHeightsNs276
