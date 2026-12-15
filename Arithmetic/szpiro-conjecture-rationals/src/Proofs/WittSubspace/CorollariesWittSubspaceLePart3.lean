module
public import Proofs.MatrixLinear.CorollariesMatrixLinear880

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem witt_subspace_le_lem_172 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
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

private theorem witt_subspace_le_of_card_lem (W : WeierstrassCurve ℚ) {A B : ℤ}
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

private lemma witt_subspace_le_lem_614 {M : ℝ} (hM : 1 ≤ M) (n : ℕ) {δ : ℝ}
    (hδ : δ = 1 / ((n : ℝ) + 1)) :
    log (2 * M) ^ 2 ≤ 32 * ((n : ℝ) + 1) ^ 2 * M ^ (δ / 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have prop_fld_1244 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by linarith)]; exact hn1
  have hX : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have h := log_le_rpow_div (x := 2 * M) (ε := δ / 4) (by linarith) (by positivity)
  have he : δ / 4 * ((2 : ℕ) : ℝ) = δ / 2 := by push_cast; ring
  have hsq : ((2 * M) ^ (δ / 4)) ^ 2 = 2 ^ (δ / 2) * M ^ (δ / 2) := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), he, mul_rpow (by norm_num) (by linarith)]
  have h2 : (2 : ℝ) ^ (δ / 2) ≤ 2 := by
    calc (2 : ℝ) ^ (δ / 2) ≤ 2 ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := rpow_one 2
  have hinv : 16 / δ ^ 2 = 16 * ((n : ℝ) + 1) ^ 2 := by
    rw [hδ]
    field_simp
  calc log (2 * M) ^ 2 ≤ ((2 * M) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hX h 2
    _ = 16 / δ ^ 2 * ((2 * M) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 * ((n : ℝ) + 1) ^ 2 * (2 ^ (δ / 2) * M ^ (δ / 2)) := by rw [hsq, hinv]
    _ ≤ 16 * ((n : ℝ) + 1) ^ 2 * (2 * M ^ (δ / 2)) := by gcongr
    _ = 32 * ((n : ℝ) + 1) ^ 2 * M ^ (δ / 2) := by ring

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
private lemma witt_subspace_prop_lem_612 {C : ℕ → ℕ → ℕ} {P R : ℕ → ℕ} {s t : ℕ} (h_mem_hyp_4378 : AbelianHeightsNs170)
    (hCoeff : LinearRecurrenceNs114) (h_step_hyp_43640 : IsAbelianHeightsNeZeroPred66) (h_step_hyp_19830 : IsNormLePred30 C)
    (h_step_hyp_9386 : IsNormNeZeroPred20 P) (h_step_hyp_47336 : IsMatrixLinearExistsPred642 s) (h_step_hyp_54988 : IsCardNeZeroPred2 t)
    (h_step_hyp_4060 : IsLinIndepNeZeroPred2 R) (r k n : ℕ) {δ : ℝ} (hδ : δ = 1 / ((n : ℝ) + 1)) (K : ℝ)
    (hK : (matrixLinearDef_1322 C P R t r k n : ℝ) ≤ K) (W : WeierstrassCurve ℤ) (L : PeriodPair)
    (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ) (h_mem_hyp_568 : IsAbelianHeightsPropPred32 W L f)
    (hG : IsLseriesDiffLtPred (W.baseChange ℚ).LFunction G) (hθ : MatrixLinearNs106 f G θ)
    (Q : Fin k → (W.baseChange ℚ).toAffine.Point) (hQ : LinearIndependent ℤ Q) :
    ‖iteratedDeriv r G 1‖ * (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2 ≤
      K * (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) *
        IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) Q := by
  obtain ⟨hΔ, artin_galois_exists_of_submodule_matrix_lem, -, hM, hf⟩ := h_mem_hyp_568
  have hE := h_mem_hyp_4378 W hΔ artin_galois_exists_of_submodule_matrix_lem
  have hidx : 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) = δ / 2 := by
    rw [hδ]
    push_cast
    field_simp
    ring
  have h_step_hyp_60468 := h_step_hyp_19830 r (2 * n + 1) M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  rw [hidx] at h_step_hyp_60468
  have hdvd := h_step_hyp_43640 W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := h_step_hyp_47336 W hΔ artin_galois_exists_of_submodule_matrix_lem
  have hT : cardDef_30 (W.baseChange ℚ) ≤ t := witt_subspace_le_of_card_lem _ e t (h_step_hyp_54988 A B hdisc)
  have h_step_hyp_61992 := (h_step_hyp_9386 (2 * n + 1) W hΔ artin_galois_exists_of_submodule_matrix_lem).1
  rw [hidx] at h_step_hyp_61992
  have hR := h_step_hyp_4060 k W hΔ artin_galois_exists_of_submodule_matrix_lem Q hQ
  have diff_on_diff_exists_lem_8 := witt_subspace_le_lem_172 W hΔ
  have prop_fld_1244 : 0 < δ := by
    rw [hδ]
    positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN1 : (1 : ℝ) ≤ abelianHeightsDef_422 W := by exact_mod_cast Nat.pos_of_dvd_of_pos hdvd hM
  have h_le_hyp_1950 : (0 : ℝ) < abelianHeightsDef_422 W := by linarith
  set Ω := IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ))
  set ρ := core_arithmetic_eq_lem_88 (W.baseChange ℚ) Q
  set N := (abelianHeightsDef_422 W : ℝ)
  have h_step_hyp_21070 : 1 ≤ (R k : ℝ) * ρ := le_trans (one_le_pow₀ diff_on_diff_exists_lem_8) hR
  have h_mem_hyp_3864 : 1 ≤ (P (2 * n + 1) : ℝ) * (N ^ (1 / 2 + δ) * Ω) := by
    have hsplit : N ^ (1 / 2 + δ) * N ^ (-(1 / 2 + δ / 2)) = N ^ (δ / 2) := by
      rw [← rpow_add h_le_hyp_1950]
      congr 1
      ring
    have h1 : (1 : ℝ) ≤ N ^ (δ / 2) := one_le_rpow hN1 (by linarith)
    calc (1 : ℝ) ≤ N ^ (1 / 2 + δ) * N ^ (-(1 / 2 + δ / 2)) := by rw [hsplit]; exact h1
      _ ≤ N ^ (1 / 2 + δ) * ((P (2 * n + 1) : ℝ) * Ω) :=
          mul_le_mul_of_nonneg_left h_step_hyp_61992 (rpow_nonneg h_le_hyp_1950.le _)
      _ = _ := by ring
  have hX : 0 < N ^ (1 / 2 + δ) * Ω := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (P (2 * n + 1))) hc
    linarith
  have hρ : 0 < ρ := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (R k)) hc
    linarith
  have hMp : 0 ≤ (M : ℝ) ^ (θ + δ) := rpow_nonneg (by linarith) _
  have h1 : ‖iteratedDeriv r G 1‖ ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ) :=
    h_step_hyp_60468.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hM1 (by linarith))
      (Nat.cast_nonneg _))
  have h2 : (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hY : 0 ≤ N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ := by
    have h : N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ =
        N ^ (1 / 2 + δ) * Ω * ρ * (M : ℝ) ^ (θ + δ) := by ring
    rw [h]
    exact mul_nonneg (mul_nonneg hX.le hρ.le) hMp
  calc ‖iteratedDeriv r G 1‖ * (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2
      ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ) * (t : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hMp)
    _ ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ) * (t : ℝ) ^ 2 *
          (((P (2 * n + 1) : ℝ) * (N ^ (1 / 2 + δ) * Ω)) * ((R k : ℝ) * ρ)) :=
        le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h_mem_hyp_3864 h_step_hyp_21070)
    _ = (matrixLinearDef_1322 C P R t r k n : ℝ) *
          (N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ) := by
        unfold matrixLinearDef_1322
        push_cast
        ring
    _ ≤ K * (N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ) := mul_le_mul_of_nonneg_right hK hY
    _ = _ := by ring

private lemma witt_subspace_prop_lem_978 {m l : ℕ} {C : ℕ → ℕ → ℕ} {P : ℕ → ℕ} (h_mem_hyp_4378 : AbelianHeightsNs170)
    (hCoeff : LinearRecurrenceNs114) (h_step_hyp_25126 : IsPrimeLePred22) (h_step_hyp_43640 : IsAbelianHeightsNeZeroPred66)
    (h_step_hyp_42308 : IsAbelianHeightsExistsPred198 m) (h_step_hyp_40454 : IsPrimeExistsPred28) (h_step_hyp_12804 : IsPrimeExistsPred226 l)
    (h_step_hyp_19830 : IsNormLePred30 C) (h_step_hyp_9386 : IsNormNeZeroPred20 P) (n : ℕ) {δ : ℝ}
    (hδ : δ = 1 / ((n : ℝ) + 1)) (K : ℝ) (hK : (matrixLinearDef_130 m l C P n : ℝ) ≤ K)
    (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ)
    (θ : ℝ) (hW : IsAbelianHeightsPropPred32 W L f) (hG : IsLseriesDiffLtPred (W.baseChange ℚ).LFunction G)
    (hθ : MatrixLinearNs106 f G θ) (Ω : ℝ) (h_step_hyp_61992 : ∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ j : ℤ, x = j * Ω)
    (r : ℚ) (hr : G 1 = r * Ω) (val_fld_2938 : G 1 ≠ 0) (q : ℕ) (polynomial_rings_eq_lem_1442 : q ≠ 0)
    (hq : ∀ p : ℕ, p.Prime → p ∣ q → (padicValNat p q : ℤ) ≤ padicValRat p r) :
    (q : ℝ) ≤ K * (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) := by
  obtain ⟨hΔ, artin_galois_exists_of_submodule_matrix_lem, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction
  have hE : IsPrimeEqZeroPred6 W a := h_mem_hyp_4378 W hΔ artin_galois_exists_of_submodule_matrix_lem
  have hR : IsCardAbsLePred a := hCoeff W a hE
  obtain ⟨c, hc1, h_eq_zero_hyp_128, h_step_hyp_54798⟩ := h_step_hyp_42308 W L M f a hΔ hL hM hE hf
  obtain ⟨p₀, combinatorics_graph_ne_zero_lem_98, h_log_le_hyp_124, h_ne_zero_hyp_908⟩ := h_step_hyp_12804 M hM
  have hNM : abelianHeightsDef_422 W ∣ M := h_step_hyp_43640 W M f a hΔ hE hf
  have h_not_hyp_204 : ¬ (p₀ : ℤ) ∣ W.Δ := fun h =>
    h_log_le_hyp_124 (dvd_trans (witt_subspace_dvd_of_prime_lem_18 combinatorics_graph_ne_zero_lem_98 hΔ h) hNM)
  obtain ⟨γ, hγ, h_step_hyp_29266⟩ := h_step_hyp_40454 W M p₀ f a G hM hE hf hG combinatorics_graph_ne_zero_lem_98 h_log_le_hyp_124 h_not_hyp_204
  obtain ⟨h_lt_hyp_462, h_norm_le_hyp_118⟩ := witt_subspace_le_lem_720 combinatorics_graph_ne_zero_lem_98.two_le ((h_step_hyp_25126 W p₀ combinatorics_graph_ne_zero_lem_98).1 h_not_hyp_204)
  set t : ℤ := (p₀ : ℤ) + 1 - cardZmodDef W p₀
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
  set u : ℕ := c * t.toNat with hu
  have hut : (u : ℤ) = c * t := by
    rw [hu]
    push_cast
    rw [Int.toNat_of_nonneg h_lt_hyp_462.le]
  have h_mem_hyp_98 : (u : ℝ) = c * t := by exact_mod_cast hut
  have hu0 : u ≠ 0 := by
    rw [hu]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have h_log_le_hyp_818 : (u : ℚ) * r = k := by
    have : ((u : ℚ) : ℝ) * (r : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [h_mem_hyp_98]
      exact h_le_hyp_14672
    exact_mod_cast this
  have hdvd := witt_subspace_dvd_of_padic_val_prime_lem_2 polynomial_rings_eq_lem_1442 hu0 hr0 h_log_le_hyp_818 hq
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by
    rintro rfl
    have : (u : ℚ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hu0) hr0
    exact this (by rw [h_log_le_hyp_818]; simp)
  have h_step_hyp_58130 : (q : ℝ) ≤ |(k : ℝ)| := by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr core_arithmetic_exists_lem_758) hdvd
    have h2 : (q : ℤ) ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    exact_mod_cast h2
  have h_step_hyp_55716 : ‖G 1‖ = |(r : ℝ)| * |Ω| := by
    rw [hr, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have h_card_lt_hyp_16 : 0 < |Ω| := abs_pos.mpr h_ne_zero_hyp_572
  have h_step_hyp_20748 : (q : ℝ) ≤ u * ‖G 1‖ * |Ω|⁻¹ := by
    have hku : |(k : ℝ)| = u * |(r : ℝ)| := by
      rw [← h_le_hyp_14672, ← h_mem_hyp_98, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h_eq_hyp_7728 : |Ω| ≠ 0 := h_card_lt_hyp_16.ne'
    have heq : (u : ℝ) * ‖G 1‖ * |Ω|⁻¹ = |(k : ℝ)| := by
      rw [h_step_hyp_55716, hku]
      field_simp
    rw [heq]
    exact h_step_hyp_58130
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have prop_fld_1538 : (0 : ℝ) < M := by linarith
  have hX : 0 < log (2 * (M : ℝ)) := log_pos (by linarith)
  have prop_fld_1244 : 0 < δ := by
    rw [hδ]
    positivity
  have hidx : 1 / (((4 * n + 3 : ℕ) : ℝ) + 1) = δ / 4 := by
    rw [hδ]
    push_cast
    field_simp
    ring
  have combinatoricsGraphDef_132 : (u : ℝ) ≤ 3 * m * l * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    have polynomial_rings_le_lem_24 : (t : ℝ) ≤ 3 * p₀ := by exact_mod_cast h_norm_le_hyp_118
    have polynomial_rings_eq_lem_148 : (c : ℝ) * p₀ ≤ (m * log (2 * M)) * (l * log (2 * M)) :=
      mul_le_mul h_eq_zero_hyp_128 h_ne_zero_hyp_908 (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hX.le)
    have diff_on_diff_exists_lem_8 := witt_subspace_le_lem_614 hM1 n hδ
    rw [h_mem_hyp_98]
    calc (c : ℝ) * t ≤ c * (3 * p₀) := mul_le_mul_of_nonneg_left polynomial_rings_le_lem_24 (Nat.cast_nonneg _)
      _ = 3 * (c * p₀) := by ring
      _ ≤ 3 * ((m * log (2 * M)) * (l * log (2 * M))) := by linarith
      _ = 3 * m * l * log (2 * M) ^ 2 := by ring
      _ ≤ 3 * m * l * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)
  have h_eq_hyp_696 : ‖G 1‖ ≤ (C 0 (4 * n + 3) : ℝ) * (M : ℝ) ^ (θ + δ / 4) := by
    have := h_step_hyp_19830 0 (4 * n + 3) M f a G θ hM hf hE.2.1 hR hG hθ
    rw [iteratedDeriv_zero, hidx] at this
    exact this
  have hN1 : (1 : ℝ) ≤ abelianHeightsDef_422 W := by
    have := Nat.pos_of_dvd_of_pos hNM hM
    exact_mod_cast this
  have val_fld_4070 : (0 : ℝ) < abelianHeightsDef_422 W := by linarith
  have h_abs_le_hyp_246 : |Ω|⁻¹ ≤ (P (4 * n + 3) : ℝ) * (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ / 4) := by
    have h_step_hyp_7594 : (Ω : ℂ) ∈ L.lattice := (h_step_hyp_61992 Ω).mpr ⟨1, by simp⟩
    have h1 := (h_step_hyp_9386 (4 * n + 3) W hΔ artin_galois_exists_of_submodule_matrix_lem).2 L hL (Ω : ℂ) h_step_hyp_7594 (Complex.ofReal_ne_zero.mpr h_ne_zero_hyp_572)
    rw [hidx, Complex.norm_real, Real.norm_eq_abs] at h1
    have matrix_linear_le_lem_796 : 1 ≤ (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ / 4) * ((P (4 * n + 3) : ℝ) * |Ω|) := by
      have h2 : (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ / 4) *
          (abelianHeightsDef_422 W : ℝ) ^ (-(1 / 2 + δ / 4)) = 1 := by
        rw [← rpow_add val_fld_4070]
        simp
      calc (1 : ℝ) = (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ / 4) *
            (abelianHeightsDef_422 W : ℝ) ^ (-(1 / 2 + δ / 4)) := h2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (rpow_nonneg val_fld_4070.le _)
    calc |Ω|⁻¹ = |Ω|⁻¹ * 1 := (mul_one _).symm
      _ ≤ |Ω|⁻¹ * ((abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ / 4) * ((P (4 * n + 3) : ℝ) * |Ω|)) :=
          mul_le_mul_of_nonneg_left matrix_linear_le_lem_796 (inv_nonneg.mpr h_card_lt_hyp_16.le)
      _ = (P (4 * n + 3) : ℝ) * (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ / 4) := by
          field_simp
  have deriv_coeff_nat_deg_le_lem_6 : (M : ℝ) ^ (θ + 3 * δ / 4) = (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (θ + δ / 4) := by
    rw [← rpow_add prop_fld_1538]
    congr 1
    ring
  have hK0 : 0 ≤ (matrixLinearDef_130 m l C P n : ℝ) := Nat.cast_nonneg _
  have h_lt_hyp_628 : (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ / 4) ≤ (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ) :=
    rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hMp : (M : ℝ) ^ (θ + 3 * δ / 4) ≤ (M : ℝ) ^ (θ + δ) :=
    rpow_le_rpow_of_exponent_le hM1 (by linarith)
  calc (q : ℝ) ≤ u * ‖G 1‖ * |Ω|⁻¹ := h_step_hyp_20748
    _ ≤ (3 * m * l * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2))) *
          ((C 0 (4 * n + 3) : ℝ) * (M : ℝ) ^ (θ + δ / 4)) *
            ((P (4 * n + 3) : ℝ) * (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ / 4)) := by
        apply mul_le_mul (mul_le_mul combinatoricsGraphDef_132 h_eq_hyp_696 (norm_nonneg _) (le_trans (Nat.cast_nonneg _) combinatoricsGraphDef_132))
          h_abs_le_hyp_246 (inv_nonneg.mpr h_card_lt_hyp_16.le)
        exact mul_nonneg (le_trans (Nat.cast_nonneg _) combinatoricsGraphDef_132) (le_trans (norm_nonneg _) h_eq_hyp_696)
    _ = (matrixLinearDef_130 m l C P n : ℝ) * (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ / 4) *
          (M : ℝ) ^ (θ + 3 * δ / 4) := by
        rw [deriv_coeff_nat_deg_le_lem_6]
        unfold matrixLinearDef_130
        push_cast
        ring
    _ ≤ K * (abelianHeightsDef_422 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) :=
        mul_le_mul (mul_le_mul hK h_lt_hyp_628 (rpow_nonneg val_fld_4070.le _) (hK0.trans hK)) hMp
          (rpow_nonneg prop_fld_1538.le _) (mul_nonneg (hK0.trans hK) (rpow_nonneg val_fld_4070.le _))

theorem witt_subspace_le_lem_1032 : IsMatrixLinearEqPred1854 := by
  intro m l C P R s t h_mem_hyp_4378 hCoeff h_step_hyp_25126 h_step_hyp_43640 h_step_hyp_42308 h_step_hyp_40454 h_step_hyp_12804 h_step_hyp_19830 h_step_hyp_9386 h_step_hyp_47336 h_step_hyp_54988 h_step_hyp_4060
    r k n W L M f G θ B h_mem_hyp_568 hG hθ hB
  have hA : (matrixLinearDef_1322 C P R t r k n : ℝ) ≤ (matrixLinearDef_1436 m l C P R t r k n : ℝ) := by
    have h : matrixLinearDef_1322 C P R t r k n ≤ matrixLinearDef_1436 m l C P R t r k n := by
      unfold matrixLinearDef_1436
      omega
    exact_mod_cast h
  have h_step_hyp_52294 : (matrixLinearDef_130 m l C P n : ℝ) ≤ (matrixLinearDef_1436 m l C P R t r k n : ℝ) := by
    have h : matrixLinearDef_130 m l C P n ≤ matrixLinearDef_1436 m l C P R t r k n := by
      unfold matrixLinearDef_1436
      omega
    exact_mod_cast h
  refine ⟨fun Q hQ => ?_, fun val_fld_2938 => ?_⟩
  · rw [hB]
    exact witt_subspace_prop_lem_612 h_mem_hyp_4378 hCoeff h_step_hyp_43640 h_step_hyp_19830 h_step_hyp_9386 h_step_hyp_47336 h_step_hyp_54988 h_step_hyp_4060 r k n rfl _ hA
      W L M f G θ h_mem_hyp_568 hG hθ Q hQ
  · obtain ⟨Ω, h_step_hyp_61992⟩ := witt_subspace_eq_lem_1160 L
    refine ⟨Ω, h_step_hyp_61992, fun q hq j hj core_arithmetic_eq_lem_15176 => ?_⟩
    rw [hB]
    exact witt_subspace_prop_lem_978 h_mem_hyp_4378 hCoeff h_step_hyp_25126 h_step_hyp_43640 h_step_hyp_42308 h_step_hyp_40454 h_step_hyp_12804 h_step_hyp_19830 h_step_hyp_9386 n rfl _ h_step_hyp_52294
      W L M f G θ h_mem_hyp_568 hG hθ Ω h_step_hyp_61992 q hq val_fld_2938 j hj core_arithmetic_eq_lem_15176

end Corollaries
