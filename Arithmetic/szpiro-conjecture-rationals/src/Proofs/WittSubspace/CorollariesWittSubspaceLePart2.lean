module
public import Proofs.MatrixLinear.CorollariesNormExistsPred26

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma witt_subspace_le_lem_172 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    1 ≤ log (normDef (W.map (Int.castRingHom ℂ))) := by
  have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
    exact_mod_cast W.c_relation
  have h_abs_le_hyp_96 : (1 : ℝ) ≤ |(W.Δ : ℝ)| := by
    have h : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
    exact_mod_cast h
  have hsize : normDef (W.map (Int.castRingHom ℂ)) =
      max (|(W.c₄ : ℝ)| ^ 3) (|(W.c₆ : ℝ)| ^ 2) := by
    simp [normDef, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Complex.norm_intCast]
  have h_eq_hyp_6070 : (864 : ℝ) ≤ normDef (W.map (Int.castRingHom ℂ)) := by
    rw [hsize]
    have h1 : (1728 : ℝ) ≤ |(W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2| := by
      rw [← hrel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1728)]
      linarith
    have h2 := abs_sub ((W.c₄ : ℝ) ^ 3) ((W.c₆ : ℝ) ^ 2)
    rw [abs_pow, abs_pow] at h2
    by_contra h
    rw [not_le, max_lt_iff] at h
    linarith [h.1, h.2]
  rw [le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

open scoped Classical in
private lemma witt_subspace_le_of_card_lem (W : WeierstrassCurve ℚ) {A B : ℤ}
    (e : W.toAffine.Point ≃+ WittSubspaceStruct44 A B) (N : ℕ)
    (hN : ∀ s : Finset (WittSubspaceStruct44 A B), (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N) :
    cardDef_30 W ≤ N := by
  unfold cardDef_30
  by_cases hfin : Finite (AddCommGroup.torsion W.toAffine.Point)
  · obtain ⟨_⟩ := nonempty_fintype (AddCommGroup.torsion W.toAffine.Point)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hinj : Function.Injective
        (fun x : AddCommGroup.torsion W.toAffine.Point => e (x : W.toAffine.Point)) :=
      e.injective.comp Subtype.val_injective
    rw [← Finset.card_image_of_injective _ hinj]
    apply hN
    intro P hP
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨n, hn, hx⟩ := (x.2 : IsOfFinAddOrder (x : W.toAffine.Point)).exists_nsmul_eq_zero
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, by rw [← map_nsmul, hx, map_zero]⟩
  · have : Infinite (AddCommGroup.torsion W.toAffine.Point) := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

private lemma witt_subspace_dvd_of_padic_val_prime_lem_2 {n m : ℕ} {q : ℚ} {k : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hq : q ≠ 0) (hk : (m : ℚ) * q = k)
    (core_arithmetic_eq_lem_15176 : ∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p q) :
    n ∣ k.natAbs := by
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * q ≠ 0 := mul_ne_zero (by exact_mod_cast hm) hq
    exact this (by exact_mod_cast hk)
  rw [← Nat.factorization_le_iff_dvd hn (Int.natAbs_ne_zero.mpr core_arithmetic_exists_lem_758), Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    by_cases hpn : p ∣ n
    · have := Fact.mk hp
      have h1 := core_arithmetic_eq_lem_15176 p hp hpn
      have h2 : padicValRat p k = padicValRat p m + padicValRat p q := by
        rw [← hk, padicValRat.mul (by exact_mod_cast hm) hq]
      rw [padicValRat.of_int, padicValRat.of_nat] at h2
      have h3 : padicValInt p k = padicValNat p k.natAbs := rfl
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hpn]
      exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma witt_subspace_le_lem_614 {M : ℝ} (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    log (2 * M) ^ 2 ≤ 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by
  have hX : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have h := log_le_rpow_div (x := 2 * M) (ε := δ / 4) (by linarith) (by positivity)
  have he : δ / 4 * ((2 : ℕ) : ℝ) = δ / 2 := by push_cast; ring
  have hsq : ((2 * M) ^ (δ / 4)) ^ 2 = 2 ^ (δ / 2) * M ^ (δ / 2) := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), he, mul_rpow (by norm_num) (by linarith)]
  calc log (2 * M) ^ 2 ≤ ((2 * M) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hX h 2
    _ = 16 / δ ^ 2 * ((2 * M) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by rw [hsq]; ring

private lemma witt_subspace_le_lem_720 {l : ℕ} (hl : 2 ≤ l) {a : ℤ} (h : a ^ 2 ≤ 4 * l) :
    0 < (l : ℤ) + 1 - a ∧ (l : ℤ) + 1 - a ≤ 3 * l := by
  have hl' : (2 : ℤ) ≤ l := by exact_mod_cast hl
  constructor
  · by_contra hc
    nlinarith
  · by_contra hc
    nlinarith

private lemma witt_subspace_dvd_of_prime_lem_18 {W : WeierstrassCurve ℤ} {l : ℕ} (hl : l.Prime)
    (hΔ : W.Δ ≠ 0) (h : (l : ℤ) ∣ W.Δ) : l ∣ abelianHeightsDef_422 W := by
  have hmem : l ∈ W.Δ.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hl, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hΔ⟩
  unfold abelianHeightsDef_422 prodDef_90
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
  split_ifs
  · exact dvd_pow_self l two_ne_zero
  · exact dvd_rfl

private lemma witt_subspace_eq_lem_1160 (L : PeriodPair) :
    ∃ Ω : ℝ, ∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω := by
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ z ∈ L.lattice, ‖z‖ < ε → z = 0 := by
    have hopen : IsOpen ({0} : Set L.lattice) := isOpen_discrete _
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hsub⟩ := hopen 0 rfl
    refine ⟨ε, hε, fun z hz h_lt_hyp_1324 => ?_⟩
    have hmem : (⟨z, hz⟩ : L.lattice) ∈ Metric.ball (0 : L.lattice) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq]
      simpa using h_lt_hyp_1324
    have h0 := hsub hmem
    simpa using congrArg Subtype.val h0
  let H : AddSubgroup ℝ := L.lattice.toAddSubgroup.comap Complex.ofRealHom.toAddMonoidHom
  have hH : ∀ x : ℝ, x ∈ H ↔ (x : ℂ) ∈ L.lattice := fun x => Iff.rfl
  have hd : Disjoint (H : Set ℝ) (Set.Ioo 0 ε) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨hx0, h_le_hyp_2172⟩
    have hx' : (x : ℂ) ∈ L.lattice := (hH x).1 hx
    have h0 := hball _ hx' (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; exact h_le_hyp_2172)
    exact hx0.ne' (by exact_mod_cast h0)
  obtain ⟨b, hb⟩ := AddSubgroup.cyclic_of_isolated_zero hε hd
  refine ⟨b, fun x => ?_⟩
  rw [← hH, hb, AddSubgroup.mem_closure_singleton]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, zsmul_eq_mul _ _⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, zsmul_eq_mul _ _⟩

open scoped Classical in
private lemma witt_subspace_prop_lem_612 (h_mem_hyp_4378 : AbelianHeightsNs170) (hCoeff : LinearRecurrenceNs114)
    (h_step_hyp_43640 : IsAbelianHeightsNeZeroPred66) (h_step_hyp_19830 : IsNormExistsPred30) (h_step_hyp_5076 : IsNormExistsPred98)
    (h_step_hyp_47336 : IsMatrixLinearExistsPred160) (h_step_hyp_54988 : IsCardExistsPred76) (h_step_hyp_4060 : IsLinIndepExistsPred4) (r k : ℕ) (δ : ℝ)
    (hδ : 0 < δ) : ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
      (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), IsAbelianHeightsPropPred32 W L f →
      IsLseriesDiffLtPred (W.baseChange ℚ).LFunction G → MatrixLinearNs106 f G θ →
      ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2 ≤
          K * (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) *
            IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P := by
  obtain ⟨C₁, hC₁⟩ := h_step_hyp_19830 r (δ / 2) (by linarith)
  obtain ⟨c₂, hc₂, hC₂⟩ := h_step_hyp_5076 (δ / 2) (by linarith)
  obtain ⟨c₃, hc₃, h_lt_hyp_1176⟩ := h_step_hyp_4060 k
  obtain ⟨N₀, hN₀⟩ := h_step_hyp_54988
  obtain ⟨_, _, hSM⟩ := h_step_hyp_47336
  have h_step_hyp_22746 : 0 ≤ max C₁ 0 := le_max_right _ _
  have h_le_hyp_9020 : 0 < c₂ * c₃ := mul_pos hc₂ hc₃
  refine ⟨max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃), ?_⟩
  intro K hK W L M f G θ h_mem_hyp_568 hG hθ P hP
  obtain ⟨hΔ, artin_galois_exists_of_submodule_matrix_lem, -, hM, hf⟩ := h_mem_hyp_568
  have hE := h_mem_hyp_4378 W hΔ artin_galois_exists_of_submodule_matrix_lem
  have h_step_hyp_60468 := hC₁ M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  have hdvd := h_step_hyp_43640 W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := hSM W hΔ artin_galois_exists_of_submodule_matrix_lem
  have hT : cardDef_30 (W.baseChange ℚ) ≤ N₀ := witt_subspace_le_of_card_lem _ e N₀ (hN₀ A B hdisc)
  have h_step_hyp_61992 := (hC₂ W hΔ artin_galois_exists_of_submodule_matrix_lem).1
  have hR := h_lt_hyp_1176 W hΔ artin_galois_exists_of_submodule_matrix_lem P hP
  have diff_on_diff_exists_lem_8 := witt_subspace_le_lem_172 W hΔ
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN1 : (1 : ℝ) ≤ abelianHeightsDef_422 W := by exact_mod_cast Nat.pos_of_dvd_of_pos hdvd hM
  have h_le_hyp_1950 : (0 : ℝ) < abelianHeightsDef_422 W := by linarith
  have hR' : c₃ ≤ core_arithmetic_eq_lem_88 (W.baseChange ℚ) P := by
    have h1 : (1 : ℝ) ≤ log (normDef (W.map (Int.castRingHom ℂ))) ^ k := one_le_pow₀ diff_on_diff_exists_lem_8
    nlinarith
  have h_val_hyp_274 : c₂ ≤ (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ) * IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) := by
    have hsplit : (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ) * (abelianHeightsDef_422 W : ℝ) ^ (-(1 / 2 + δ / 2)) =
        (abelianHeightsDef_422 W : ℝ) ^ (δ / 2) := by
      rw [← rpow_add h_le_hyp_1950]
      congr 1
      ring
    have h1 : (1 : ℝ) ≤ (abelianHeightsDef_422 W : ℝ) ^ (δ / 2) := one_le_rpow hN1 (by linarith)
    calc c₂ ≤ c₂ * (abelianHeightsDef_422 W : ℝ) ^ (δ / 2) := le_mul_of_one_le_right hc₂.le h1
      _ = (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ) *
            (c₂ * (abelianHeightsDef_422 W : ℝ) ^ (-(1 / 2 + δ / 2))) := by
          rw [← hsplit]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_step_hyp_61992 (rpow_nonneg h_le_hyp_1950.le _)
  have hPR : c₂ * c₃ ≤ (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ) *
      IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P :=
    mul_le_mul h_val_hyp_274 hR' hc₃.le (hc₂.le.trans h_val_hyp_274)
  have hMp : 0 ≤ (M : ℝ) ^ (θ + δ) := rpow_nonneg (by linarith) _
  have h_lt_hyp_1442 : (M : ℝ) ^ (θ + δ / 2) ≤ (M : ℝ) ^ (θ + δ) :=
    rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have h1 : ‖iteratedDeriv r G 1‖ ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ) :=
    h_step_hyp_60468.trans (mul_le_mul (le_max_left _ _) h_lt_hyp_1442 (rpow_nonneg (by linarith) _) h_step_hyp_22746)
  have h2 : (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hK0 : 0 ≤ max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) :=
    div_nonneg (mul_nonneg h_step_hyp_22746 (sq_nonneg _)) h_le_hyp_9020.le
  calc ‖iteratedDeriv r G 1‖ * (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2
      ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ) * (N₀ : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg h_step_hyp_22746 hMp)
    _ = max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) * (c₂ * c₃) * (M : ℝ) ^ (θ + δ) := by
        rw [div_mul_cancel₀ _ h_le_hyp_9020.ne']
        ring
    _ ≤ K * ((abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ) * IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) *
          core_arithmetic_eq_lem_88 (W.baseChange ℚ) P) * (M : ℝ) ^ (θ + δ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hK hPR h_le_hyp_9020.le (hK0.trans hK)) hMp
    _ = _ := by ring

private lemma witt_subspace_prop_lem_978 (h_mem_hyp_4378 : AbelianHeightsNs170) (hCoeff : LinearRecurrenceNs114)
    (h_step_hyp_25126 : IsPrimeLePred22) (h_step_hyp_43640 : IsAbelianHeightsNeZeroPred66) (h_step_hyp_42308 : IsAbelianHeightsExistsPred110)
    (h_step_hyp_40454 : IsPrimeExistsPred28) (h_step_hyp_12804 : IsPrimeExistsPred100) (h_step_hyp_19830 : IsNormExistsPred30)
    (h_step_hyp_9386 : IsNormExistsPred98) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
      (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), IsAbelianHeightsPropPred32 W L f →
      IsLseriesDiffLtPred (W.baseChange ℚ).LFunction G → MatrixLinearNs106 f G θ → ∀ Ω : ℝ,
      (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) → ∀ r : ℚ, G 1 = r * Ω → G 1 ≠ 0 →
      ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p r) →
        (n : ℝ) ≤ K * (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) := by
  obtain ⟨C₁, hC₁⟩ := h_step_hyp_42308
  obtain ⟨C₂, hC₂⟩ := h_step_hyp_12804
  obtain ⟨C₃, h_lt_hyp_1176⟩ := h_step_hyp_19830 0 (δ / 4) (by positivity)
  obtain ⟨c₄, hc₄, h_le_hyp_8496⟩ := h_step_hyp_9386 (δ / 4) (by positivity)
  refine ⟨3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2) * max C₃ 0 / c₄, ?_⟩
  intro K hK W L M f G θ hW hG hθ Ω h_step_hyp_61992 r hr val_fld_2938 n core_arithmetic_le_lem_1142 hn
  obtain ⟨hΔ, artin_galois_exists_of_submodule_matrix_lem, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction with ha
  have hE : IsPrimeEqZeroPred6 W a := h_mem_hyp_4378 W hΔ artin_galois_exists_of_submodule_matrix_lem
  have hR : IsCardAbsLePred a := hCoeff W a hE
  obtain ⟨c, hc1, h_eq_zero_hyp_128, h_step_hyp_54798⟩ := hC₁ W L M f a hΔ hL hM hE hf
  obtain ⟨l, combinatorics_graph_ne_zero_lem_98, h_log_le_hyp_124, h_ne_zero_hyp_908⟩ := hC₂ M hM
  have hNM : abelianHeightsDef_422 W ∣ M := h_step_hyp_43640 W M f a hΔ hE hf
  have h_not_hyp_204 : ¬ (l : ℤ) ∣ W.Δ := fun h => h_log_le_hyp_124 (dvd_trans (witt_subspace_dvd_of_prime_lem_18 combinatorics_graph_ne_zero_lem_98 hΔ h) hNM)
  obtain ⟨γ, hγ, h_step_hyp_29266⟩ := h_step_hyp_40454 W M l f a G hM hE hf hG combinatorics_graph_ne_zero_lem_98 h_log_le_hyp_124 h_not_hyp_204
  obtain ⟨h_lt_hyp_462, h_norm_le_hyp_118⟩ := witt_subspace_le_lem_720 combinatorics_graph_ne_zero_lem_98.two_le ((h_step_hyp_25126 W l combinatorics_graph_ne_zero_lem_98).1 h_not_hyp_204)
  set t : ℤ := (l : ℤ) + 1 - cardZmodDef W l with ht
  have hmem := h_step_hyp_54798 γ hγ I
  rw [← h_step_hyp_29266] at hmem
  have h_eq_hyp_6764 : (((c : ℝ) * t * r * Ω : ℝ) : ℂ) ∈ L.lattice := by
    convert hmem using 1
    rw [hr]
    push_cast
    ring
  obtain ⟨k, hk⟩ := (h_step_hyp_61992 _).mp h_eq_hyp_6764
  have h_ne_zero_hyp_572 : Ω ≠ 0 := by
    rintro rfl
    apply val_fld_2938
    rw [hr]
    simp
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply val_fld_2938
    rw [hr]
    simp
  have h_le_hyp_14672 : (c : ℝ) * t * r = k := mul_right_cancel₀ h_ne_zero_hyp_572 (by rw [hk])
  set m : ℕ := c * t.toNat with hm
  have hmt : (m : ℤ) = c * t := by
    rw [hm]
    push_cast
    rw [Int.toNat_of_nonneg h_lt_hyp_462.le]
  have h_abs_hyp_162 : (m : ℝ) = c * t := by exact_mod_cast hmt
  have hm0 : m ≠ 0 := by
    rw [hm]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have h_log_le_hyp_818 : (m : ℚ) * r = k := by
    have : ((m : ℚ) : ℝ) * (r : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [h_abs_hyp_162]
      exact h_le_hyp_14672
    exact_mod_cast this
  have hdvd := witt_subspace_dvd_of_padic_val_prime_lem_2 core_arithmetic_le_lem_1142 hm0 hr0 h_log_le_hyp_818 hn
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hm0) hr0
    exact this (by rw [h_log_le_hyp_818]; simp)
  have hnk : (n : ℝ) ≤ |(k : ℝ)| := by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr core_arithmetic_exists_lem_758) hdvd
    have h2 : (n : ℤ) ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    exact_mod_cast h2
  have h_step_hyp_55716 : ‖G 1‖ = |(r : ℝ)| * |Ω| := by
    rw [hr, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have h_card_lt_hyp_16 : 0 < |Ω| := abs_pos.mpr h_ne_zero_hyp_572
  have tensor_liouville_le_lem_258 : (n : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := by
    have artin_galois_eq_lem_8704 : |(k : ℝ)| = m * |(r : ℝ)| := by
      rw [← h_le_hyp_14672, ← h_abs_hyp_162, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h_eq_hyp_7728 : |Ω| ≠ 0 := h_card_lt_hyp_16.ne'
    have heq : (m : ℝ) * ‖G 1‖ * |Ω|⁻¹ = |(k : ℝ)| := by
      rw [h_step_hyp_55716, artin_galois_eq_lem_8704]
      field_simp
    rw [heq]
    exact hnk
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have prop_fld_1538 : (0 : ℝ) < M := by linarith
  have hX : 0 < log (2 * (M : ℝ)) := log_pos (by linarith)
  have h_le_hyp_98 : 0 ≤ max C₁ 0 := le_max_right _ _
  have h_le_hyp_14460 : 0 ≤ max C₂ 0 := le_max_right _ _
  have h_le_hyp_5976 : 0 ≤ max C₃ 0 := le_max_right _ _
  have hmb : (m : ℝ) ≤
      3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    have polynomial_rings_le_lem_24 : (t : ℝ) ≤ 3 * l := by exact_mod_cast h_norm_le_hyp_118
    have h_le_hyp_8354 : (c : ℝ) ≤ max C₁ 0 * log (2 * M) :=
      h_eq_zero_hyp_128.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX.le)
    have h_le_hyp_12586 : (l : ℝ) ≤ max C₂ 0 * log (2 * M) :=
      h_ne_zero_hyp_908.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX.le)
    have polynomial_rings_eq_lem_148 : (c : ℝ) * l ≤ (max C₁ 0 * log (2 * M)) * (max C₂ 0 * log (2 * M)) :=
      mul_le_mul h_le_hyp_8354 h_le_hyp_12586 (Nat.cast_nonneg _) (mul_nonneg h_le_hyp_98 hX.le)
    have diff_on_diff_exists_lem_8 := witt_subspace_le_lem_614 hM1 hδ
    rw [h_abs_hyp_162]
    calc (c : ℝ) * t ≤ c * (3 * l) := mul_le_mul_of_nonneg_left polynomial_rings_le_lem_24 (Nat.cast_nonneg _)
      _ = 3 * (c * l) := by ring
      _ ≤ 3 * ((max C₁ 0 * log (2 * M)) * (max C₂ 0 * log (2 * M))) := by linarith
      _ = 3 * max C₁ 0 * max C₂ 0 * log (2 * M) ^ 2 := by ring
      _ ≤ 3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)
  have h_eq_hyp_696 : ‖G 1‖ ≤ max C₃ 0 * (M : ℝ) ^ (θ + δ / 4) := by
    have := h_lt_hyp_1176 M f a G θ hM hf hE.2.1 hR hG hθ
    rw [iteratedDeriv_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg prop_fld_1538.le _))
  have hN1 : (1 : ℝ) ≤ abelianHeightsDef_422 W := by
    have := Nat.pos_of_dvd_of_pos hNM hM
    exact_mod_cast this
  have val_fld_4070 : (0 : ℝ) < abelianHeightsDef_422 W := by linarith
  have h_abs_le_hyp_246 : |Ω|⁻¹ ≤ (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ / 4) / c₄ := by
    have h_step_hyp_7594 : (Ω : ℂ) ∈ L.lattice := (h_step_hyp_61992 Ω).mpr ⟨1, by simp⟩
    have h1 := (h_le_hyp_8496 W hΔ artin_galois_exists_of_submodule_matrix_lem).2 L hL (Ω : ℂ) h_step_hyp_7594 (Complex.ofReal_ne_zero.mpr h_ne_zero_hyp_572)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have h4 : 0 < c₄ * (abelianHeightsDef_422 W : ℝ) ^ (-(1 / 2 + δ / 4)) := by positivity
    calc |Ω|⁻¹ ≤ (c₄ * (abelianHeightsDef_422 W : ℝ) ^ (-(1 / 2 + δ / 4)))⁻¹ := inv_anti₀ h4 h1
      _ = (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ / 4) / c₄ := by
        rw [rpow_neg val_fld_4070.le]
        field_simp
  have deriv_coeff_nat_deg_le_lem_6 : (M : ℝ) ^ (θ + 3 * δ / 4) = (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (θ + δ / 4) := by
    rw [← rpow_add prop_fld_1538]
    congr 1
    ring
  have hK0 : 0 ≤ 3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2) * max C₃ 0 / c₄ := by
    positivity
  have h_lt_hyp_628 : (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ / 4) ≤ (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ) :=
    rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hMp : (M : ℝ) ^ (θ + 3 * δ / 4) ≤ (M : ℝ) ^ (θ + δ) :=
    rpow_le_rpow_of_exponent_le hM1 (by linarith)
  calc (n : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := tensor_liouville_le_lem_258
    _ ≤ (3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2))) *
          (max C₃ 0 * (M : ℝ) ^ (θ + δ / 4)) *
            ((abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ / 4) / c₄) := by
        apply mul_le_mul (mul_le_mul hmb h_eq_hyp_696 (norm_nonneg _) (le_trans (Nat.cast_nonneg _) hmb))
          h_abs_le_hyp_246 (inv_nonneg.mpr h_card_lt_hyp_16.le)
        exact mul_nonneg (le_trans (Nat.cast_nonneg _) hmb) (le_trans (norm_nonneg _) h_eq_hyp_696)
    _ = 3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2) * max C₃ 0 / c₄ *
          (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ / 4) * (M : ℝ) ^ (θ + 3 * δ / 4) := by
        rw [deriv_coeff_nat_deg_le_lem_6]
        ring
    _ ≤ K * (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) :=
        mul_le_mul (mul_le_mul hK h_lt_hyp_628 (rpow_nonneg val_fld_4070.le _) (hK0.trans hK)) hMp
          (rpow_nonneg prop_fld_1538.le _) (mul_nonneg (hK0.trans hK) (rpow_nonneg val_fld_4070.le _))

theorem witt_subspace_eq_lem_1366 : IsMatrixLinearEqPred1256 := by
  intro h_mem_hyp_4378 hCoeff h_step_hyp_25126 h_step_hyp_43640 h_step_hyp_42308 h_step_hyp_40454 h_step_hyp_12804 h_step_hyp_19830 h_step_hyp_9386 h_step_hyp_47336 h_step_hyp_54988 h_step_hyp_4060 r k δ hδ
  obtain ⟨K₁, hK₁⟩ :=
    witt_subspace_prop_lem_612 h_mem_hyp_4378 hCoeff h_step_hyp_43640 h_step_hyp_19830 h_step_hyp_9386 h_step_hyp_47336 h_step_hyp_54988 h_step_hyp_4060 r k δ hδ
  obtain ⟨K₂, hK₂⟩ :=
    witt_subspace_prop_lem_978 h_mem_hyp_4378 hCoeff h_step_hyp_25126 h_step_hyp_43640 h_step_hyp_42308 h_step_hyp_40454 h_step_hyp_12804 h_step_hyp_19830 h_step_hyp_9386 δ hδ
  refine ⟨max 1 (max K₁ K₂), le_max_left _ _, ?_⟩
  intro W L M f G θ B h_mem_hyp_568 hG hθ hB
  have hle₁ : K₁ ≤ max 1 (max K₁ K₂) := (le_max_left _ _).trans (le_max_right _ _)
  have hle₂ : K₂ ≤ max 1 (max K₁ K₂) := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨fun P hP => ?_, fun val_fld_2938 => ?_⟩
  · rw [hB]
    exact hK₁ _ hle₁ W L M f G θ h_mem_hyp_568 hG hθ P hP
  · obtain ⟨Ω, h_step_hyp_61992⟩ := witt_subspace_eq_lem_1160 L
    refine ⟨Ω, h_step_hyp_61992, fun s hs n hn core_arithmetic_eq_lem_15176 => ?_⟩
    rw [hB]
    exact hK₂ _ hle₂ W L M f G θ h_mem_hyp_568 hG hθ Ω h_step_hyp_61992 s hs val_fld_2938 n hn core_arithmetic_eq_lem_15176

end Corollaries
