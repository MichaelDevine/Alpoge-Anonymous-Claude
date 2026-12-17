module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField28
public import Proofs.NumberField.NumberFieldMatrixFinrankEqZero3
public import Proofs.NumberField.NumberFieldMatrixLogLe5
public import Proofs.Galois.GaloisNumberFieldPlace6
public import Proofs.Galois.GaloisNumberFieldPlace4
public import Proofs.Weierstrass.WeierstrassGaloisNumberField6
public import Proofs.General.AuxModule85
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix7
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEq13
public import Proofs.NumberField.NumberFieldMatrixSubmoduleEq8
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEq8
public import Proofs.NumberField.NumberFieldPlacePolyEq2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma alg_hom_comap_eq_lem_7 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) :
    ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal := by
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) :=
    FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)
  have := q.isMaximal
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) q.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  refine ⟨⟨Q, hQ.isPrime, fun h => q.ne_bot ?_⟩, hQq⟩
  rw [← hQq, h, Ideal.under, Ideal.comap_bot_of_injective _ hinj]

private lemma ne_zero_of_weierstrass_ring_hom_lem_2 (hT : AuxStruct167) {F : Type} [Field F]
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) (Λ : PeriodPair)
    (hΛ : weierstrassComplexDef_10 (W.map σ) Λ) (τ : ℍ) (h_step_25667 : (τ : ℂ) = Λ.ω₁ / Λ.ω₂)
    (h_step_12669 : ∀ α : ℂ, (∀ ω ∈ (aux_sym_2315 τ).lattice, α * ω ∈ (aux_sym_2315 τ).lattice) → ∃ n : ℤ, α = n) :
    aux_sym_4971 W ≠ 0 ∧ aux_sym_4971 W ≠ 1728 := by
  have h_step_49070 : (W.map σ).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero σ).2 hΔ
  have aux_sym_5952 := eq_of_weierstrass_complex_lem_7 hT.aux_sym_4549 _ h_step_49070 Λ hΛ τ h_step_25667
  have aux_sym_5060 : aux_sym_4971 (W.map σ) = σ (aux_sym_4971 W) := by
    simp only [aux_sym_4971, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]
  by_contra hcon
  have aux_sym_3145 : aux_sym_10519 τ = 0 ∨ aux_sym_10519 τ = 1728 := by
    rw [aux_sym_5952, aux_sym_5060]
    rcases not_and_or.1 hcon with h | h
    · exact Or.inl (by rw [not_not.1 h, map_zero])
    · exact Or.inr (by rw [not_not.1 h]; exact map_ofNat σ 1728)
  obtain ⟨α, hα, h_step_26521⟩ := complex_ne_lem_9 hT.aux_sym_1287 hT.aux_sym_4549 τ aux_sym_3145
  obtain ⟨n, hn⟩ := h_step_12669 α hα
  exact h_step_26521 n hn

theorem aux_lem_10544 (hT : AuxStruct167) (h_step_26073 : aux_sym_3910) (h_step_50015 : numberFieldFinrankIdealDef_25)
    (h_step_15831 : numberFieldFinrankIdealDef_8) (hD : matrixTraceSubgroupDef) (h_step_39657 : weierstrassNumberFieldZmodDef)
    (hL : AuxNs6016) : weierstrassNumberFieldFinrankDef_41 := by
  intro F _ _ W σ p hΔ h_step_35176 hp h_step_34892
  have : Fact p.Prime := ⟨hp⟩
  have hh : 0 ≤ ht (aux_sym_4971 W) := aux_sym_6339 _
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hD1 : 1 ≤ (discr F).natAbs := Int.natAbs_pos.2 (discr_ne_zero F)
  have h_step_16006 : |(discr F : ℝ)| = (((discr F).natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [h_step_16006]
  rcases lt_or_ge p 1000 with hp1 | hp1
  · exact log_le_lem_7 _ _ _ _ hd hD1 hh hp.two_le hp1
  obtain ⟨L, _, _, _, _, _, ι, -, W', e, τ, h_step_30850, aux_sym_6200, -, h_step_3032, h_step_44515, he, hτ, -, hlift⟩ :=
    h_step_26073 F W W σ p hΔ hΔ hp1
  obtain ⟨h_step_27399, h_step_40697⟩ := h_step_44515 rfl
  subst h_step_3032
  have hW' : ∀ i, W' i = W := by
    intro i
    fin_cases i
    exacts [h_step_30850, aux_sym_6200]
  have h_step_12383 : ∀ i, (W' i).Δ ≠ 0 := fun i => by rw [hW' i]; exact hΔ
  obtain ⟨Λ, hΛ, h_step_25667, -⟩ := hτ 0
  rw [h_step_30850] at hΛ
  have h_step_12669 : ∀ α : ℂ, (∀ ω ∈ (aux_sym_2315 (τ 0)).lattice, α * ω ∈ (aux_sym_2315 (τ 0)).lattice) →
      ∃ n : ℤ, α = n :=
    fun α hα => eq_of_weierstrass_complex_lem_6 h_step_35176 Λ hΛ (τ 0) h_step_25667 α hα
  have hj := ne_zero_of_weierstrass_ring_hom_lem_2 hT hΔ _ Λ hΛ (τ 0) h_step_25667 h_step_12669
  have hx : ∀ k, (![aux_sym_4971 W, aux_sym_4971 W - 1728, aux_sym_4971 W, aux_sym_4971 W - 1728] : Fin 4 → F) k ≠ 0 := by
    intro k
    fin_cases k <;> simp [hj.1, sub_ne_zero.2 hj.2]
  have hsum : ∑ k, ht ((![aux_sym_4971 W, aux_sym_4971 W - 1728, aux_sym_4971 W, aux_sym_4971 W - 1728] : Fin 4 → F) k) ≤
      4 * ht (aux_sym_4971 W) + 4 * Real.log 3456 := by
    have h1 := log_le_of_number_field_lem_38 (aux_sym_4971 W)
    have h2 : 0 ≤ Real.log 3456 := Real.log_nonneg (by norm_num)
    simp only [Fin.sum_univ_four]
    simp
    linarith
  rcases aux_sym_3357 h_step_15831 _ hx (ht (aux_sym_4971 W)) hh hsum p hp with
    hfin | ⟨-, l, q, hl, h_step_20083, aux_sym_2101, h_step_50404, h_step_27671, hq, aux_sym_2439⟩
  · rwa [h_step_16006] at hfin
  rw [h_step_16006] at h_step_50404
  have h_step_12684 : aux_sym_7900 q (aux_sym_4971 W) = 0 := by simpa using aux_sym_2439 0
  have h_step_8550 : aux_sym_7900 q (aux_sym_4971 W - 1728) = 0 := by simpa using aux_sym_2439 1
  have h_step_24634 : ∀ i, (aux_sym_4971 (W' i) = 0 ∧ l % 3 = 1) ∨ (aux_sym_4971 (W' i) = 1728 ∧ l % 4 = 1) ∨
      (aux_sym_4971 (W' i) ≠ 0 ∧ aux_sym_4971 (W' i) ≠ 1728 ∧ aux_sym_7900 q (aux_sym_4971 (W' i)) = 0 ∧
        aux_sym_7900 q (aux_sym_4971 (W' i) - 1728) = 0) := fun i => by
    rw [hW' i]
    exact Or.inr (Or.inr ⟨hj.1, hj.2, h_step_12684, h_step_8550⟩)
  choose aux_sym_6104 h_step_38953 using fun i => weierstrass_matrix_exists_of_prime_lem (W' i) p (e i) (he i)
  obtain ⟨w₀, hw₀⟩ := alg_hom_comap_eq_lem_7 (L := L) q
  obtain ⟨σ₀, h_step_36334⟩ := alg_hom_exists_of_galois_number_field_lem q l hl hq w₀ hw₀
  have hr₀ := zmod_ne_of_weierstrass_galois_lem hT ι p hp1 (W' 0) (h_step_12383 0) (e 0) (he 0) (τ 0) (hτ 0) l hl
    h_step_20083 aux_sym_2101 h_step_27671 q hq (by rw [hW' 0]; exact ⟨hj.1, hj.2, h_step_12684, h_step_8550⟩) w₀ hw₀ σ₀ h_step_36334 _ (h_step_38953 0 σ₀)
  have hG := zmod_mem_of_weierstrass_galois_lem h_step_39657 (W' 0) (h_step_12383 0) p (by omega) (e 0) (he 0)
    (aux_sym_6104 0) (h_step_38953 0) (by rw [hW' 0]; exact h_step_34892)
  obtain ⟨a, J, H, h_step_35628, h_step_55578, ha, aux_sym_6395, -, h_step_9235, hH⟩ :=
    matrix_det_ne_zero_lem_25 hD (by omega) (aux_sym_6104 0).range hG (aux_sym_6104 0 σ₀) ⟨σ₀, rfl⟩ hr₀
  obtain ⟨N, A, r, b, β, n, m, R, hR⟩ := hL p _ hp1 aux_sym_6395
  obtain ⟨ρ, h_step_15557, hbase, hconj⟩ := hlift _ N A r b β n m R hR (a • 1 + J) rfl
  have ha0 : a ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have h2p : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
      have := Nat.le_of_dvd two_pos h2p
      omega
    rcases ha with rfl | rfl
    · exact one_ne_zero
    · exact h2
  have h_step_22640 : ρ ≠ 0 := by
    intro h0
    apply AuxNs1031.ne_zero_of_matrix_det_lem_8 hR (by omega) ha0 h_step_55578 h_step_35628 rfl h_step_12669
    have h := h_step_15557
    rw [← h_step_27399, h0, map_zero] at h
    exact h.symm
  have hidx : (H.comap (aux_sym_6104 0)).index ≤ 60 := by
    rw [Subgroup.index_comap]
    exact h_step_9235
  let P : (L ≃ₐ[F] L) → Prop := fun σ' => ∃ c : ZMod p,
    ((aux_sym_6104 0 σ' : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * J =
      c • (J * ((aux_sym_6104 0 σ' : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)))
  have hP : ∀ τ' ∈ H.comap (aux_sym_6104 0), P (τ' * σ₀ * τ'⁻¹) := by
    intro τ' hτ'
    obtain ⟨c, hc⟩ := hH _ hτ'
    refine ⟨c, ?_⟩
    rw [map_mul, map_mul, map_inv]
    exact hc
  have h_step_39268 := place_finrank_le_of_galois_lem q l hl hq w₀ hw₀ σ₀ h_step_36334 (H.comap (aux_sym_6104 0)) 60 hidx P hP
  have h_step_9445 : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) |
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = q.asIdeal ∧ ∃ σ', algHomDef_140 l w σ' ∧ P σ'},
      auxDef_1645 p A N ρ (algebraMap F L (aux_sym_4971 W)) (algebraMap F L (aux_sym_4971 W)) w
        ((⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ / 6 : ℝ) * w.asIdeal.ramificationIdx (𝓞 F)) := by
    rintro w ⟨hw, σ', hσ', c, hc⟩
    have key := alg_hom_of_weierstrass_galois_lem hT ι p hp1 W' h_step_12383 e he τ hτ hR (a • 1 + J) rfl aux_sym_6395 ρ h_step_15557
      h_step_22640 l hl h_step_20083 aux_sym_2101 h_step_27671 q hq h_step_24634 w hw σ' hσ'
      (fun i => ((aux_sym_6104 i σ' : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)))
      (fun i v => h_step_38953 i σ' v)
      (Or.inr ⟨h_step_30850.trans aux_sym_6200.symm, h_step_27399, h_step_40697, a, c, J, rfl, h_step_55578, h_step_35628, hc⟩)
    rw [h_step_30850, aux_sym_6200] at key
    convert key using 1
    ring
  have hsize : ∀ σ' : L →+* ℂ, log ‖σ' ρ‖ ≤ 10 ^ 30 * N * (log⁺ ‖σ' (algebraMap F L (aux_sym_4971 W))‖ +
      log⁺ ‖σ' (algebraMap F L (aux_sym_4971 W))‖ + log p ^ 3) := by
    intro σ'
    obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, h_step_18050⟩ := hconj σ'
    have key := hR.size ψ' τ₁ τ₂ hψ'
    rwa [hj₁, hj₂, ← h_step_18050] at key
  have h_step_7688 := finrank_ideal_le_of_galois_lem_5 h_step_50015 ρ _ _ p N A hp hR.pos.1 hR.pole h_step_22640 hbase hsize q _
    (fun w hw => hw.1) _ (by positivity) h_step_9445 60 h_step_39268
  rw [alg_hom_eq_of_number_field_lem_2, hq] at h_step_7688
  refine log_le_lem_751 _ _ _ p l hd hD1 hh hp.two_le h_step_20083 h_step_50404 ?_
  have aux_sym_7299 : 0 ≤ log (p : ℝ) ^ 3 := pow_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) 3
  have h_step_53698 : 0 ≤ (finrank ℚ F : ℝ) * ht (aux_sym_4971 W) := mul_nonneg (Nat.cast_nonneg _) hh
  have h_step_40507 : 0 ≤ (finrank ℚ F : ℝ) * log (p : ℝ) ^ 3 := mul_nonneg (Nat.cast_nonneg _) aux_sym_7299
  generalize (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ : ℝ) = X at h_step_7688 ⊢
  push_cast at h_step_7688
  nlinarith

end AuxNs3019
