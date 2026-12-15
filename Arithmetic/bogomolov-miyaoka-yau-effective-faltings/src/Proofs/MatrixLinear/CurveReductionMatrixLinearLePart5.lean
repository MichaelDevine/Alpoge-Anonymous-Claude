module
public import Proofs.MatrixLinear.CurveReductionProdEq228
public import Proofs.ArtinGalois.CurveReductionLe128
public import Proofs.MatrixLinear.CurveReductionMatrixLinearNs2876

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain AbcStatement
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

private def IsMatrixLinearLePred52 (m n D B : ℕ) : ℕ :=
  n.factorial ^ (n + 1) * ((m + 1) * (⌈IsCoeffNormSumLePred B⌉₊ + 1) * (n + 1) * (n ^ 2 * 2 ^ n * (n * D + 1) + 1) ^ (n + 1))

private theorem matrix_linear_dvd_lem_40 {m n D B j : ℕ} (hj : j ≤ n + 1) :
    n.factorial ^ j ∣ IsMatrixLinearLePred52 m n D B :=
  (pow_dvd_pow _ hj).mul_right _

private theorem val_le_lem_128 (l : HeightOneSpectrum (𝓞 F)) (q : ℕ) : l.valuation F (q : F) ≤ 1 := by
  simpa using l.valuation_le_one (q : 𝓞 F)

private theorem matrix_linear_le_lem_2406 (m n D B N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) ≤ ((IsMatrixLinearLePred52 m n D B * N₁ ^ (n + 1) * N₂ : ℕ) : ℝ) ∧
      (m : ℝ) * ((N₂ : ℝ) * (IsCoeffNormSumLePred B * n * max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) ^ (n - 1))) ≤
        ((IsMatrixLinearLePred52 m n D B * N₁ ^ (n + 1) * N₂ : ℕ) : ℝ) := by
  set A : ℝ := max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁))
  set Q : ℕ := n ^ 2 * 2 ^ n * (n * D + 1) + 1
  set R : ℕ := (m + 1) * (⌈IsCoeffNormSumLePred B⌉₊ + 1) * (n + 1) * Q ^ (n + 1)
  have hQ : 1 ≤ Q := Nat.le_add_left _ _
  have hR : Q ^ (n + 1) ≤ R := Nat.le_mul_of_pos_left _ (by positivity)
  have hRs : R ≤ IsMatrixLinearLePred52 m n D B := Nat.le_mul_of_pos_left _ (by positivity)
  have hN₁' : (1 : ℝ) ≤ N₁ := by exact_mod_cast hN₁
  have hA : A ≤ (Q * N₁ : ℕ) := by
    refine max_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)) ?_
    simp only [Q]; push_cast; nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 2 * 2 ^ n * (n * D + 1) by positivity]
  have h_le_hyp_4876 : Q * N₁ ≤ Q ^ (n + 1) * N₁ ^ (n + 1) :=
    Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.le_self_pow (by omega) _)
  have h_le_hyp_2852 : Q * N₁ ≤ IsMatrixLinearLePred52 m n D B * N₁ ^ (n + 1) * N₂ :=
    (h_le_hyp_4876.trans (Nat.mul_le_mul_right _ (hR.trans hRs))).trans (Nat.le_mul_of_pos_right _ hN₂)
  refine ⟨hA.trans (by exact_mod_cast h_le_hyp_2852), ?_⟩
  have h_step_hyp_53676 : A ^ (n - 1) ≤ (Q : ℝ) ^ (n + 1) * (N₁ : ℝ) ^ (n + 1) := by
    refine (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hA _).trans ?_
    rw [← mul_pow]
    exact_mod_cast Nat.pow_le_pow_right (Nat.mul_pos (by omega) hN₁) (by omega)
  have hν : IsCoeffNormSumLePred B ≤ ⌈IsCoeffNormSumLePred B⌉₊ + 1 := by linarith [Nat.le_ceil (IsCoeffNormSumLePred B)]
  have h0 : 0 ≤ IsCoeffNormSumLePred B := zero_le_one.trans (coeff_nat_deg_norm_le_lem_2 B)
  calc (m : ℝ) * (N₂ * (IsCoeffNormSumLePred B * n * A ^ (n - 1)))
      ≤ ((m : ℝ) + 1) * (N₂ * (((⌈IsCoeffNormSumLePred B⌉₊ : ℝ) + 1) * ((n : ℝ) + 1) * ((Q : ℝ) ^ (n + 1) * (N₁ : ℝ) ^ (n + 1)))) := by
        gcongr <;> first | assumption | linarith
    _ = (R * N₁ ^ (n + 1) * N₂ : ℕ) := by simp only [R]; push_cast; ring
    _ ≤ (IsMatrixLinearLePred52 m n D B * N₁ ^ (n + 1) * N₂ : ℕ) := by gcongr

private theorem matrix_linear_prop_of_lin_indep_submodule_lem_2 [Finite Φ] {S : MatrixLinearNs2866 F K Φ} {E : Submodule F K}
    {m n D B k : ℕ} {b : Fin m → K} (hB : n * D ≤ B) (hE : S.PrimeSpectrumInfPlaceStruct E k n D) (hli : LinearIndependent F b)
    (h_mem_hyp_2074 : Submodule.span F (Set.range b) = E) {γ : Φ → Fin m → Fin m → ℕ} {I : Φ → Fin m → ℕ}
    {P : Φ → Matrix (Fin m) (Fin m) F} (hγ : ∀ c r, ∑ a, γ c r a < n)
    (hx : ∀ c (x : Fin m → F) a,
      x a = ∑ r, P c a r * (S.frame c).primeSpectrumSubmoduleCoeffDef k b (γ c r) (I c r) (∑ e, x e • b e))
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (h₁ : ∀ (l : HeightOneSpectrum (𝓞 F)) c a (j i : ℕ), j < n →
      l.valuation F (N₁ * ((S.frame c).artinGaloisDef_116 ((S.frame c).triv k (b a) ^ (j + 1))).coeff i) ≤ 1)
    (h₁' : ∀ (v : InfinitePlace F) c a (j i : ℕ), j < n →
      v (((S.frame c).artinGaloisDef_116 ((S.frame c).triv k (b a) ^ (j + 1))).coeff i) ≤ N₁)
    (h₂ : ∀ (l : HeightOneSpectrum (𝓞 F)) c a r, l.valuation F (N₂ * P c a r) ≤ 1)
    (h₂' : ∀ (v : InfinitePlace F) c a r, v (P c a r) ≤ N₂) :
    MatrixLinearNs2876 E (S.submodule_eq_lem_8 E k) (S.norm B k) (IsMatrixLinearLePred52 m n D B * N₁ ^ (n + 1) * N₂) b := by
  have h_eq_hyp_6258 : ∀ a, b a ∈ E := fun a => h_mem_hyp_2074 ▸ Submodule.subset_span (Set.mem_range_self a)
  obtain ⟨h_le_hyp_13582, h_step_hyp_53540⟩ := matrix_linear_le_lem_2406 m n D B N₁ N₂ hN₁ hN₂
  set M := IsMatrixLinearLePred52 m n D B * N₁ ^ (n + 1) * N₂ with hM
  have hball : ∀ l a, ((n.factorial * N₁ : ℕ) : F) • b a ∈ S.core_arithmetic_mem_lem_4 E k l := fun l a =>
    MatrixLinearNs2866.artin_galois_mem_of_coeff_val_lem hE (h_eq_hyp_6258 a) fun c j i hj => h₁ l c a j i hj
  obtain ⟨q₁, hq₁⟩ : n.factorial * N₁ ∣ M :=
    (mul_dvd_mul (by simpa using matrix_linear_dvd_lem_40 (m := m) (D := D) (B := B) (j := 1) (by omega))
      (dvd_pow_self N₁ (Nat.succ_ne_zero n))).mul_right _
  obtain ⟨q₂, hq₂⟩ : N₂ * (n.factorial * N₁) ^ (n - 1) ∣ M := by
    rw [mul_pow, mul_comm N₂, hM]
    exact mul_dvd_mul (mul_dvd_mul (matrix_linear_dvd_lem_40 (by omega)) (pow_dvd_pow _ (by omega))) dvd_rfl
  have hnorm : ∀ v a, S.norm B k v (b a) ≤ max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) := fun v a =>
    MatrixLinearNs2866.artin_galois_le_of_coeff_lem_4 hE (h_eq_hyp_6258 a) fun c j i hj => h₁' v c a j i hj
  have polynomial_rings_eq_of_mvpoly_poly_lem_1140 : 0 < IsMatrixLinearLePred52 m n D B := by unfold IsMatrixLinearLePred52; positivity
  refine ⟨Nat.mul_pos (Nat.mul_pos polynomial_rings_eq_of_mvpoly_poly_lem_1140 (pow_pos hN₁ _)) hN₂, hli, h_mem_hyp_2074, fun s hs => MatrixLinearNs2866.artin_galois_mem_lem_704 hs, fun a => ?_, fun x hxs a => ?_,
    fun v a => (hnorm v a).trans h_le_hyp_13582, fun v x a => ?_⟩
  · refine MatrixLinearNs2866.prime_spectrum_submodule_iff_lem.2 fun l => ?_
    have : (M : F) • b a = (q₁ : F) • ((n.factorial * N₁ : ℕ) : F) • b a := by
      rw [smul_smul, hq₁]; push_cast; ring_nf
    rw [this]
    exact MatrixLinearNs2866.artin_galois_mem_of_val_lem_28 (val_le_lem_128 l q₁) (hball l a)
  · have hs := MatrixLinearNs2866.prime_spectrum_submodule_iff_lem.1 hxs
    suffices zmodDef_48 : ∀ l : HeightOneSpectrum (𝓞 F), l.valuation F ((M : F) * x a) ≤ 1 by
      obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F _ zmodDef_48
      exact ⟨z, hz⟩
    intro l
    obtain ⟨c, hc⟩ := S.prop_fld_1794 l
    have hsum : l.valuation F ((N₂ : F) * ((n.factorial * N₁ : ℕ) : F) ^ (n - 1) * x a) ≤ 1 := by
      rw [hx c x a, Finset.mul_sum]
      refine Valuation.map_sum_le _ fun r _ => ?_
      have := MatrixLinearNs2866.val_le_of_sum_lem_4 (hball l) hc (hs l) (by positivity) (hγ c r) (I c r)
      calc _ = l.valuation F (N₂ * P c a r) * l.valuation F (((n.factorial * N₁ : ℕ) : F) ^ (n - 1) *
            (S.frame c).primeSpectrumSubmoduleCoeffDef k b (γ c r) (I c r) (∑ e, x e • b e)) := by rw [← map_mul]; ring_nf
        _ ≤ 1 := mul_le_one' (h₂ l c a r) this
    have : (M : F) * x a = q₂ * ((N₂ : F) * ((n.factorial * N₁ : ℕ) : F) ^ (n - 1) * x a) := by
      rw [hq₂]; push_cast; ring
    rw [this, map_mul]
    exact mul_le_one' (val_le_lem_128 l q₂) hsum
  · obtain ⟨c, hc⟩ := S.prop_fld_2010 v
    have h_le_hyp_566 : ∑ i, x i • b i ∈ E := Submodule.sum_mem _ fun i _ => E.smul_mem _ (h_eq_hyp_6258 i)
    have hns := MatrixLinearNs2866.abs_iff_lem (S := S) (B := B) (k := k) (v := v) (∑ i, x i • b i)
    rw [hx c x a]
    calc v (∑ r, P c a r * _) ≤ ∑ r, v (P c a r * (S.frame c).primeSpectrumSubmoduleCoeffDef k b (γ c r) (I c r) (∑ e, x e • b e)) :=
          v.1.sum_le _ _
      _ ≤ ∑ _r : Fin m, (N₂ : ℝ) * (IsCoeffNormSumLePred B * n * max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) ^ (n - 1) *
            S.norm B k v (∑ i, x i • b i)) := Finset.sum_le_sum fun r _ => by
          rw [map_mul]
          exact mul_le_mul (h₂' v c a r) (MatrixLinearNs2866.artin_galois_le_of_sum_lem_24 hE hB h_eq_hyp_6258 (le_max_left _ _) (hnorm v) hc h_le_hyp_566
            (hγ c r) (I c r)) (apply_nonneg _ _) (by positivity)
      _ = m * (N₂ * (IsCoeffNormSumLePred B * n * max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) ^ (n - 1))) *
            S.norm B k v (∑ i, x i • b i) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ M * S.norm B k v (∑ i, x i • b i) := mul_le_mul_of_nonneg_right h_step_hyp_53540 hns

theorem MatrixLinearNs2866.matrix_linear_prop_of_finrank_lin_indep_lem_2 (Φ : Type) [Finite Φ] (m n D B d : ℕ) (hB : n * D ≤ B) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (S : MatrixLinearNs2866 F K Φ) (E : Submodule F K)
      (k : ℕ) (b : Fin m → K) (H : ℝ), finrank ℚ F = d → 0 ≤ H → S.PrimeSpectrumInfPlaceStruct E k n D → LinearIndependent F b →
      Submodule.span F (Set.range b) = E →
      (∀ c (γ : Fin m → ℕ), ∑ a, γ a ≤ n → ∀ i,
        ht (((S.frame c).artinGaloisDef_116 (∏ a, (S.frame c).triv k (b a) ^ γ a)).coeff i) ≤ H) →
      ∃ M : ℕ, Real.log M ≤ C * (H + 1) ∧ MatrixLinearNs2876 E (S.submodule_eq_lem_8 E k) (S.norm B k) M b := by
  classical
  have := Fintype.ofFinite Φ
  obtain ⟨C₁, hC₁, h_step_hyp_46074⟩ := lin_indep_matrix_coeff_exists_lem m
  have hL := Real.log_natCast_nonneg (IsMatrixLinearLePred52 m n D B)
  refine ⟨Real.log (IsMatrixLinearLePred52 m n D B) +
    (n + 1) * (d * (Fintype.card (Φ × Fin m × Fin n × Fin (n * D + 1)) + 1) + 1) +
    (d * (Fintype.card (Φ × Fin m × Fin m) + 1) * C₁ + 1), by positivity, ?_⟩
  intro F K _ _ _ _ S E k b H hd hH hE hli h_mem_hyp_2074 h_eq_hyp_7622
  have h_eq_hyp_6258 : ∀ a, b a ∈ E := fun a => h_mem_hyp_2074 ▸ Submodule.subset_span (Set.mem_range_self a)
  have hex : ∀ c, ∃ (γ : Fin m → Fin m → ℕ) (i : Fin m → ℕ) (P : Matrix (Fin m) (Fin m) F),
      (∀ r, ∑ a, γ r a < n) ∧ (∀ a r, ht (P a r) ≤ C₁ * (H + 1)) ∧
        ∀ (x : Fin m → F) a, x a = ∑ r, P a r * (S.frame c).primeSpectrumSubmoduleCoeffDef k b (γ r) (i r) (∑ e, x e • b e) :=
    fun c => h_step_hyp_46074 F K (S.frame c) k n D b H hH (hE.degree_le c) hli (fun a => hE.isBounded c _ (h_eq_hyp_6258 a)) (h_eq_hyp_7622 c)
  choose γ I P hγ hP hx using hex
  have deriv_coeff_nat_deg_le_lem_6 : ∀ c a (j : ℕ), (∏ a', (S.frame c).triv k (b a') ^ (Pi.single a j : Fin m → ℕ) a') =
      (S.frame c).triv k (b a) ^ j := fun c a j => by
    rw [Fintype.prod_eq_single a fun a' h => by simp [h]]; simp
  have witt_subspace_eq_zero_lem_174 : ∀ c a j i, j < n → n * D < i →
      ((S.frame c).artinGaloisDef_116 ((S.frame c).triv k (b a) ^ (j + 1))).coeff i = 0 := fun c a j i hj hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt ((((hE.isBounded c _ (h_eq_hyp_6258 a)).pow (j + 1)).nat_deg_le_lem_94).trans_lt
      ((Nat.mul_le_mul_right D hj).trans_lt hi))
  obtain ⟨N₁, hN₁, h_log_hyp_500, hval₁, h_step_hyp_53778⟩ := prime_spectrum_inf_place_finrank_le_lem
    (fun q : Φ × Fin m × Fin n × Fin (n * D + 1) =>
      ((S.frame q.1).artinGaloisDef_116 ((S.frame q.1).triv k (b q.2.1) ^ ((q.2.2.1 : ℕ) + 1))).coeff q.2.2.2) hH fun q => by
    have := h_eq_hyp_7622 q.1 (Pi.single q.2.1 ((q.2.2.1 : ℕ) + 1))
      (by rw [Fintype.sum_eq_single q.2.1 fun a h => by simp [h]]; simp) q.2.2.2
    rwa [deriv_coeff_nat_deg_le_lem_6] at this
  obtain ⟨N₂, hN₂, h_log_hyp_336, hval₂, h_step_hyp_45676⟩ := prime_spectrum_inf_place_finrank_le_lem
    (fun q : Φ × Fin m × Fin m => P q.1 q.2.1 q.2.2) (by positivity) fun q => hP q.1 q.2.1 q.2.2
  refine ⟨IsMatrixLinearLePred52 m n D B * N₁ ^ (n + 1) * N₂, ?_, matrix_linear_prop_of_lin_indep_submodule_lem_2 hB hE hli h_mem_hyp_2074 hγ hx hN₁ hN₂
    (fun l c a j i hj => ?_) (fun v c a j i hj => ?_) (fun l c a r => hval₂ l (c, a, r)) fun v c a r => h_step_hyp_45676 v (c, a, r)⟩
  · rw [hd] at h_log_hyp_500 h_log_hyp_336
    have hn₁ : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
    have hn₂ : (0 : ℝ) < N₂ := by exact_mod_cast hN₂
    have hs : (0 : ℝ) < IsMatrixLinearLePred52 m n D B := by
      exact_mod_cast Nat.mul_pos (by positivity) (by positivity)
    push_cast
    rw [Real.log_mul (by positivity) hn₂.ne', Real.log_mul hs.ne' (by positivity), Real.log_pow]
    push_cast
    have h1 := mul_le_mul_of_nonneg_left h_log_hyp_500 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    nlinarith [mul_nonneg hL hH, (by positivity : (0 : ℝ) ≤ (n + 1) * (d * (Fintype.card (Φ × Fin m × Fin n × Fin (n * D + 1)) + 1))), mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1) hH,
      mul_nonneg (by positivity : (0 : ℝ) ≤ (n + 1) * (d * (Fintype.card (Φ × Fin m × Fin n × Fin (n * D + 1)) + 1))) hH]
  · by_cases hi : i ≤ n * D
    · exact hval₁ l (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [witt_subspace_eq_zero_lem_174 c a j i hj (by omega), mul_zero, map_zero]; exact zero_le
  · by_cases hi : i ≤ n * D
    · exact h_step_hyp_53778 v (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [witt_subspace_eq_zero_lem_174 c a j i hj (by omega), map_zero]; positivity

end Arithmetic2.CurveReduction
