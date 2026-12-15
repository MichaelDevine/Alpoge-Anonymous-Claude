module
public import Proofs.AbelianHeights.CorollariesPrimeCoeffLe
public import Proofs.MatrixLinear.CorollariesMatrixLinearEqPart10
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLtPart8
public import Proofs.AbelianHeights.CorollariesZmodIff18Part2
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart70

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve Filter Topology Complex

private lemma zmod_ne_zero_of_prime_lem_6 (hA : IsSurjIffPred2) (W : WeierstrassCurve ℂ)
    (L : PeriodPair) (hW : IsAbelianHeightsEqPred336 W L) (p : ℕ) [Fact p.Prime] (P : W.toAffine.Point)
    (hP : addOrderOf P = p) : ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ ∀ k : ℕ, (k : ZMod p) ≠ 0 →
      (k • P).xRep 0 = L.weierstrassP (matrixZmodZmodDef_12 L p (k • a)) - W.b₂ / 12 := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨φ, hsurj, det_exists_lem_30, hx⟩ := hA W L hW
  obtain ⟨z, rfl⟩ := hsurj P
  have hpz : (p : ℂ) * z ∈ L.lattice := by
    refine (det_exists_lem_30 _).1 ?_
    rw [← nsmul_eq_mul, map_nsmul, ← hP]
    exact addOrderOf_nsmul_eq_zero _
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 hpz
  have hz : z = ((m : ℂ) * L.ω₁ + n * L.ω₂) / p := by
    rw [hmn]; field_simp
  set a : Fin 2 → ZMod p := ![(m : ZMod p), (n : ZMod p)] with h_step_hyp_7092
  have hdiff : ∀ k : ℕ, (k : ℂ) * z - matrixZmodZmodDef_12 L p (k • a) ∈ L.lattice := by
    intro k
    refine PeriodPair.mem_lattice.2 ⟨(k * m) / p, (k * n) / p, ?_⟩
    have h0 : (((k • a) 0).val : ℤ) = (k * m) % p := by
      have : (k • a) 0 = (((k * m : ℤ)) : ZMod p) := by
        simp [h_step_hyp_7092, nsmul_eq_mul]
      rw [this, ZMod.val_intCast]
    have h1 : (((k • a) 1).val : ℤ) = (k * n) % p := by
      have : (k • a) 1 = (((k * n : ℤ)) : ZMod p) := by
        simp [h_step_hyp_7092, nsmul_eq_mul]
      rw [this, ZMod.val_intCast]
    have e0 : ((k : ℤ) * m) % (p : ℤ) + p * ((k * m) / p) = k * m := by rw [Int.emod_def]; ring
    have e1 : ((k : ℤ) * n) % (p : ℤ) + p * ((k * n) / p) = k * n := by rw [Int.emod_def]; ring
    have h_deriv_hyp_28 : (((k • a) 0).val : ℂ) = (((k * m) % p : ℤ) : ℂ) := by exact_mod_cast h0
    have h_eq_hyp_8490 : (((k • a) 1).val : ℂ) = (((k * n) % p : ℤ) : ℂ) := by exact_mod_cast h1
    have h_step_hyp_14926 : (((k * m) % p : ℤ) : ℂ) = k * m - p * (((k * m) / p : ℤ) : ℂ) := by
      have := congrArg (fun x : ℤ ↦ (x : ℂ)) e0
      push_cast at this ⊢
      linear_combination this
    have h_step_hyp_50370 : (((k * n) % p : ℤ) : ℂ) = k * n - p * (((k * n) / p : ℤ) : ℂ) := by
      have := congrArg (fun x : ℤ ↦ (x : ℂ)) e1
      push_cast at this ⊢
      linear_combination this
    rw [matrixZmodZmodDef_12, h_deriv_hyp_28, h_eq_hyp_8490, h_step_hyp_14926, h_step_hyp_50370, hz]
    field_simp
    ring
  have hpa : a ≠ 0 := by
    intro h0
    have hm : (p : ℤ) ∣ m := by
      have : (m : ZMod p) = 0 := by simpa [h_step_hyp_7092] using congrFun h0 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd m p).1 this
    have hn : (p : ℤ) ∣ n := by
      have : (n : ZMod p) = 0 := by simpa [h_step_hyp_7092] using congrFun h0 1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd n p).1 this
    have h_mem_hyp_3538 : z ∈ L.lattice := by
      rw [hz]; exact (zmod_iff_lem_18 L hp.pos m n).2 ⟨hm, hn⟩
    have h_deriv_hyp_28 : φ z = 0 := (det_exists_lem_30 z).2 h_mem_hyp_3538
    rw [h_deriv_hyp_28, addOrderOf_zero] at hP
    exact hp.one_lt.ne hP
  refine ⟨a, hpa, fun k hk ↦ ?_⟩
  have hka : k • a ≠ 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
    exact smul_ne_zero hk hpa
  have hdn := abelian_heights_prop_of_prime_zmod_lem_18 L hka
  have h_step_hyp_56120 : (k : ℂ) * z ∉ L.lattice := by
    intro h
    apply hdn
    have := L.lattice.sub_mem h (hdiff k)
    simpa using this
  rw [← map_nsmul, nsmul_eq_mul, hx _ h_step_hyp_56120]
  congr 1
  have hper := L.weierstrassP_add_coe (matrixZmodZmodDef_12 L p (k • a)) ⟨_, hdiff k⟩
  simp only at hper
  rw [← hper]
  congr 1
  ring

private lemma abelian_heights_eq_of_prime_zmod_lem_10 {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) :
    primeZmodDef_30 (-a) = primeZmodDef_30 a := by
  unfold primeZmodDef_30
  simp only [Pi.neg_apply, neg_eq_zero, neg_div_neg_eq]

private lemma abelian_heights_ne_zero_lem_78 (z : ℂ) :
    ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 -
      ModularForm.E₆ (UpperHalfPlane.ofComplex z) ^ 2 ≠ 0 := by
  intro h
  have := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (UpperHalfPlane.ofComplex z)
  rw [h, zero_div] at this
  exact ModularForm.discriminant_ne_zero _ this

private lemma abelian_heights_eq_lem_1654 {W : WeierstrassCurve ℂ} {τ μ : ℂ}
    (h : IsAbelianHeightsNeZeroPred52 W.c₄ W.c₆ (UpperHalfPlane.ofComplex τ) μ) : polynomialRingsDef_838 τ = jInv W := by
  obtain ⟨hμ, h4, core_arithmetic_eq_lem_23628⟩ := h
  have hD := abelian_heights_ne_zero_lem_78 τ
  have hc := W.c_relation
  rw [h4, core_arithmetic_eq_lem_23628] at hc
  have hΔ : W.Δ = μ ^ 12 * (ModularForm.E₄ (UpperHalfPlane.ofComplex τ) ^ 3 -
      ModularForm.E₆ (UpperHalfPlane.ofComplex τ) ^ 2) / 1728 := by
    linear_combination hc / 1728
  unfold polynomialRingsDef_838 jInv
  rw [hΔ, h4]
  field_simp

private lemma prime_lt_lem_20 (p i : ℕ) : IsAbelianHeightsLtPred22 p i * IsPrimeZmodLtPred p i = p := by
  unfold IsAbelianHeightsLtPred22 IsPrimeZmodLtPred
  split_ifs <;> ring

private lemma abelian_heights_lt_of_prime_lem_4 {p : ℕ} (hp : p.Prime) (i : ℕ) :
    0 < IsAbelianHeightsLtPred22 p i ∧ 0 < IsPrimeZmodLtPred p i := by
  have := hp.pos
  unfold IsAbelianHeightsLtPred22 IsPrimeZmodLtPred
  split_ifs <;> constructor <;> omega

private lemma abelian_heights_lt_of_prime_lem_6 {p : ℕ} (hp : p.Prime) (i : ℕ) {z : ℂ} (hz : 0 < z.im) :
    0 < (polynomialRingsDef_410 (IsAbelianHeightsLtPred22 p i) (IsAbelianHeightsLtPred26 p i) 0 (IsPrimeZmodLtPred p i) z).im := by
  obtain ⟨hA, hD⟩ := abelian_heights_lt_of_prime_lem_4 hp i
  have hA' : (0 : ℝ) < IsAbelianHeightsLtPred22 p i := by exact_mod_cast hA
  have hD' : (0 : ℝ) < IsPrimeZmodLtPred p i := by exact_mod_cast hD
  have e : polynomialRingsDef_410 (IsAbelianHeightsLtPred22 p i) (IsAbelianHeightsLtPred26 p i) 0 (IsPrimeZmodLtPred p i) z =
      ((IsAbelianHeightsLtPred22 p i : ℝ) / IsPrimeZmodLtPred p i : ℝ) * z +
        ((IsAbelianHeightsLtPred26 p i : ℝ) / IsPrimeZmodLtPred p i : ℝ) := by
    unfold polynomialRingsDef_410
    push_cast
    field_simp
    ring
  rw [e]
  simp only [Complex.add_im, Complex.ofReal_im, add_zero]
  rw [Complex.im_ofReal_mul]
  positivity

private lemma abelian_heights_ne_zero_lem_260 {c d : ℤ} (h : c ≠ 0 ∨ d ≠ 0) {w : ℂ} (hw : 0 < w.im) :
    (c : ℂ) * w + d ≠ 0 := by
  intro h0
  have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at core_arithmetic_eq_of_has_deriv_lem
  rcases mul_eq_zero.1 core_arithmetic_eq_of_has_deriv_lem with hc | hw'
  · have hc' : c = 0 := by exact_mod_cast hc
    subst hc'
    simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h0
    rcases h with h | h
    · exact h rfl
    · exact h h0
  · linarith

private lemma abelian_heights_eq_lem_2884 (a b c d a' b' d' : ℤ) {z : ℂ} (hd : (d' : ℂ) ≠ 0)
    (hz : (c : ℂ) * ((a' * z + b') / d') + d ≠ 0) :
    polynomialRingsDef_410 a b c d (polynomialRingsDef_410 a' b' 0 d' z) =
      polynomialRingsDef_410 (a * a') (a * b' + b * d') (c * a') (c * b' + d * d') z := by
  have hz' : (c : ℂ) * a' * z + (c * b' + d * d') ≠ 0 := by
    intro h0; apply hz; field_simp; linear_combination h0
  unfold polynomialRingsDef_410
  push_cast
  simp only [zero_mul, zero_add]
  field_simp
  ring

private lemma abelian_heights_eq_lem_3064 (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) :
    jInv (abelianHeightsDef_358 j₀ (0 : ℂ)) = j₀ := by
  rcases hj with rfl | rfl <;>
    simp [jInv, abelianHeightsDef_358, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> norm_num

private lemma zmod_ne_zero_lem_126 (j₀ : ℤ) (t : ℂ) : (abelianHeightsDef_358 j₀ t).b₂ = 0 := by
  unfold abelianHeightsDef_358; split_ifs <;> simp [WeierstrassCurve.b₂]

private lemma polynomial_rings_ne_zero_lem_274 {p k : ℕ} (core_arithmetic_exists_lem_758 : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h ↦ absurd (Nat.le_of_dvd core_arithmetic_exists_lem_758 h) (by omega)

private lemma zmod_ne_zero_of_prime_lem_14 {p : ℕ} (hp : p.Prime) {j₀ a b : ℤ} {l : ℕ} {θ : ℂ}
    (hab : IsAbelianHeightsEqZeroPred p j₀ a b l θ) : (l : ZMod p) ≠ 0 := by
  intro h
  have matrix_linear_eq_lem_8968 : (p : ℤ) ∣ (l : ℤ) := by exact_mod_cast (ZMod.natCast_eq_zero_iff l p).1 h
  have h1 : (p : ℤ) ∣ 1 := by
    rcases hab.1 with ⟨-, -, -, h1⟩ | ⟨-, -, -, h1⟩
    · exact (Int.dvd_add_right (dvd_pow matrix_linear_eq_lem_8968 two_ne_zero)).1 h1
    · exact (Int.dvd_add_right (dvd_add (dvd_pow matrix_linear_eq_lem_8968 two_ne_zero) matrix_linear_eq_lem_8968)).1 h1
  exact hp.not_dvd_one (by exact_mod_cast h1)

theorem prime_eq_lem_172 : IsAbelianHeightsEqPred952 := by
  intro hA hML h_le_hyp_10214 h_step_hyp_9514 j₀ p S f a b l θ hj hp h5 hab hf hS h_le_hyp_352
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨τ, μ, h_step_hyp_2296, h_step_hyp_23764, h_le_hyp_8702, absDef_164⟩ := abelian_heights_eventually_lem_12 j₀ hj
  have h_eq_hyp_5416 : 0 < (τ 0).im := absDef_164.self_of_nhds.1
  have hμ0 : μ 0 ≠ 0 := absDef_164.self_of_nhds.2.1
  have h_exists_hyp_44 : ∀ t, ∃ L : PeriodPair, (0 < (τ t).im → μ t ≠ 0 →
      L.ω₁ = 2 * Real.pi / μ t * τ t ∧ L.ω₂ = 2 * Real.pi / μ t) := by
    intro t
    by_cases h : 0 < (τ t).im ∧ μ t ≠ 0
    · obtain ⟨L, h1, h2⟩ := abelian_heights_eq_lem_2078 h.1 h.2
      exact ⟨L, fun _ _ ↦ ⟨h1, h2⟩⟩
    · obtain ⟨L, -, -⟩ := abelian_heights_eq_lem_2078 (τ := Complex.I) (μ := 1) (by simp) one_ne_zero
      exact ⟨L, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose SchemesCurvesNs922 h_step_hyp_39566 using h_exists_hyp_44
  have hL : ∀ᶠ t in 𝓝 (0 : ℂ), (SchemesCurvesNs922 t).ω₁ = 2 * Real.pi / μ t * τ t ∧
      (SchemesCurvesNs922 t).ω₂ = 2 * Real.pi / μ t := by
    filter_upwards [absDef_164] with t ht using h_step_hyp_39566 t ht.1 ht.2.1
  have hPL : ∀ᶠ t in 𝓝 (0 : ℂ), IsAbelianHeightsEqPred336 (abelianHeightsDef_358 j₀ t) (SchemesCurvesNs922 t) := by
    filter_upwards [absDef_164, hL] with t ht hl
    obtain ⟨hμt, h4, core_arithmetic_eq_lem_23628⟩ := ht.2
    have h_step_hyp_61398 : ((UpperHalfPlane.ofComplex (τ t) : UpperHalfPlane) : ℂ) = τ t := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos ht.1]
    have := hML (UpperHalfPlane.ofComplex (τ t)) (μ t) (SchemesCurvesNs922 t) hμt (by rw [hl.1, h_step_hyp_61398]) hl.2
    exact ⟨by rw [this.1, h4], by rw [this.2, core_arithmetic_eq_lem_23628]⟩
  have log_height_le_lem_26 : ∀ᶠ t in 𝓝 (0 : ℂ), ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ ∀ k : ℕ, (k : ZMod p) ≠ 0 →
      (k • S t).xRep 0 = (SchemesCurvesNs922 t).weierstrassP (matrixZmodZmodDef_12 (SchemesCurvesNs922 t) p (k • a)) := by
    filter_upwards [hPL, hS] with t matrix_linear_eq_lem_8968 hs
    obtain ⟨a, ha, hx⟩ := zmod_ne_zero_of_prime_lem_6 hA _ _ matrix_linear_eq_lem_8968 p (S t) hs.1
    exact ⟨a, ha, fun k hk ↦ by rw [hx k hk, zmod_ne_zero_lem_126]; ring⟩
  obtain ⟨a₀, ha₀, hx₀⟩ := log_height_le_lem_26.self_of_nhds
  have h_ne_hyp_374 : (1 : ℕ) < p := hp.one_lt
  have hf1 : ContinuousAt (f 1) 0 := (hf 1 one_pos h_ne_hyp_374).continuousAt
  have hg0 : f 1 0 = (SchemesCurvesNs922 0).weierstrassP (matrixZmodZmodDef_12 (SchemesCurvesNs922 0) p a₀) := by
    rw [← (hS.self_of_nhds).2 1 one_pos h_ne_hyp_374]
    simpa using hx₀ 1 (by simp)
  have hconst := abelian_heights_prop_of_cont_prime_lem h_step_hyp_9514 SchemesCurvesNs922 h_step_hyp_2296.continuousAt h_step_hyp_23764.continuousAt h_eq_hyp_5416 hμ0 hL hf1
    ha₀ hg0
  have h_eq_hyp_1532 : (SchemesCurvesNs922 0).weierstrassP (matrixZmodZmodDef_12 (SchemesCurvesNs922 0) p (l • a₀)) =
      abelianHeightsDef_506 j₀ θ ((SchemesCurvesNs922 0).weierstrassP (matrixZmodZmodDef_12 (SchemesCurvesNs922 0) p a₀)) := by
    have e1 := hx₀ l (zmod_ne_zero_of_prime_lem_14 hp hab)
    have e2 := hx₀ 1 (by simp)
    rw [one_smul, one_smul] at e2
    rw [← e1, ← e2, h_le_hyp_352]
  obtain ⟨a', b', c', d', diff_det_eq_of_matrix_lem_6, hfix⟩ := abelian_heights_eq_of_prime_zmod_lem_28 j₀ hj p a b l θ hab (SchemesCurvesNs922 0)
    (by rw [hL.self_of_nhds.1, h_le_hyp_8702]) hL.self_of_nhds.2 ha₀ h_eq_hyp_1532
  set i := primeZmodDef_30 a₀ with hi
  set A := IsAbelianHeightsLtPred22 p i
  set B := IsAbelianHeightsLtPred26 p i
  set D := IsPrimeZmodLtPred p i
  have h_finrank_ne_zero_hyp_2 : ((D : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (abelian_heights_lt_of_prime_lem_4 hp i).2.ne'
  have hcd : c' ≠ 0 ∨ d' ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at diff_det_eq_of_matrix_lem_6
    simp at diff_det_eq_of_matrix_lem_6
  have hden : ∀ z : ℂ, 0 < (polynomialRingsDef_410 A B 0 D z).im →
      (c' : ℂ) * ((A * z + B) / D) + d' ≠ 0 := by
    intro z hz
    have := abelian_heights_ne_zero_lem_260 hcd hz
    simpa [polynomialRingsDef_410] using this
  have hAD := prime_lt_lem_20 p i
  have h_lt_hyp_670 : 0 < (polynomialRingsDef_410 A B 0 D (τ 0)).im := abelian_heights_lt_of_prime_lem_6 hp i h_eq_hyp_5416
  refine ⟨τ, τ 0, a' * A, a' * B + b' * D, c' * A, c' * B + d' * D, h_eq_hyp_5416, ?_,
    h_step_hyp_2296.continuousAt, rfl, ?_, ?_, ?_, ?_⟩
  · rw [h_le_hyp_8702, IsAbelianHeightsLtPred20]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · linear_combination (A * D) * diff_det_eq_of_matrix_lem_6 + hAD
  · rw [abelian_heights_eq_lem_1654 absDef_164.self_of_nhds.2, abelian_heights_eq_lem_3064 j₀ hj]
  · rw [← abelian_heights_eq_lem_2884 _ _ _ _ _ _ _ h_finrank_ne_zero_hyp_2 (hden _ h_lt_hyp_670), h_le_hyp_8702, hfix]
  · filter_upwards [absDef_164, hL, log_height_le_lem_26, hS, hconst] with t hm hl hd hs hc
    obtain ⟨sum_mem_lem_1264, hat, hxt⟩ := hd
    have hg : f 1 t = (SchemesCurvesNs922 t).weierstrassP (matrixZmodZmodDef_12 (SchemesCurvesNs922 t) p sum_mem_lem_1264) := by
      rw [← hs.2 1 one_pos h_ne_hyp_374]
      simpa using hxt 1 (by simp)
    have h_step_hyp_45128 : primeZmodDef_30 sum_mem_lem_1264 = i := by
      rcases hc sum_mem_lem_1264 hat hg with h | h
      · rw [h]
      · rw [h, abelian_heights_eq_of_prime_zmod_lem_10]
    have hq := abelian_heights_prop_of_prime_zmod_lem_10 hML h_le_hyp_10214 (abelianHeightsDef_358 j₀ t) p h5 (zmod_ne_zero_lem_126 j₀ t) hm.1 hm.2
      (SchemesCurvesNs922 t) hl.1 hl.2 sum_mem_lem_1264 hat (S t) fun k hk ↦ by
        rw [hxt k (polynomial_rings_ne_zero_lem_274 (by have := (Finset.mem_Ico.1 hk).1; omega)
          (Finset.mem_Ico.1 hk).2), zmod_ne_zero_lem_126]
        ring
    rw [h_step_hyp_45128] at hq
    refine ⟨abelian_heights_eq_lem_1654 hm.2, ?_⟩
    have h_subset_hyp_252 := abelian_heights_lt_of_prime_lem_6 hp i hm.1
    rw [← abelian_heights_eq_lem_2884 _ _ _ _ _ _ _ h_finrank_ne_zero_hyp_2 (hden _ h_subset_hyp_252), matrix_linear_eq_lem_4094 diff_det_eq_of_matrix_lem_6 h_subset_hyp_252,
      hq]

end Corollaries
