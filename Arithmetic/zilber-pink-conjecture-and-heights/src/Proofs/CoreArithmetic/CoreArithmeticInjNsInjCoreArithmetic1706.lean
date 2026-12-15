import Proofs.CoreArithmetic.CoreArithmeticInjNsRingConvexMeasure42

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.CoreArithmeticInjNs
open Matrix MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticInjNs OptimalSubvarieties.MatrixLinearNs1842
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 sumDef_8 coreArithmeticDef_20 WittSubspaceNs1120 coreArithmeticDef_2886 MatrixLinearNs120)
variable {g r : ℕ}

section core_arithmetic_le_lem_5394
variable {M : ℕ} {c₀ : MatrixLinearNs1568 g M} {T : ArtinGaloisNs1088 (g + r)}
abbrev coreArithmeticDef_1706 (c₀ : MatrixLinearNs1568 g M) (T : ArtinGaloisNs1088 (g + r)) (c : tensorLiouvilleDef_74 g r M) : ℂ := F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T c
lemma core_arithmetic_prop_lem_3806 (H : IsArtinGaloisLtPred8) {L : ℕ} (h_eq_hyp_7516 : L ≠ 0) (hT : T ∈ absDef_574 g r) (h0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) :
    CoreArithmeticNs3798 (2 * L) (coreArithmeticDef_2886 (2 * L)) (matrix_linear_le_lem_562 L c₀ T) ∧ ArtinGaloisMemNs (2 * L) (matrix_linear_le_lem_562 L c₀ T) := by
  have S := H g r (2 * L) (by omega) T hT
  rw [show ((2 * L : ℕ) : ℤ) = 2 * L by push_cast; rfl] at S
  have e : matrix_linear_le_lem_562 L c₀ T = fun a => (OptimalSubvarieties.co M T (none, c₀))⁻¹ * matrix_linear_ne_zero_lem_22 T fun i => (a i : ℚ) / (2 * (2 * L : ℕ)) := by
    ext a; rw [matrix_linear_le_lem_562, div_eq_inv_mul]; congr 2; ext i; push_cast; ring
  rw [e]
  exact ⟨(abs_sum_mem_lem_6 S).smul _, fun a => (S.nz a).imp fun m hm => mul_ne_zero (inv_ne_zero h0) hm⟩
lemma core_arithmetic_ne_zero_lem_324 {k : ℕ} (linear_recurrence_eq_lem_476 : k ≠ 0) (L : ℕ) (y : ArtinGaloisFramesNs (g + r)) : matrix_linear_le_lem_562 (k * L) c₀ T ((k : ℤ) • y) = matrix_linear_le_lem_562 L c₀ T y := by
  rw [matrix_linear_le_lem_562, matrix_linear_le_lem_562]; congr 2; ext i
  have : (k : ℚ) ≠ 0 := by exact_mod_cast linear_recurrence_eq_lem_476
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [mul_left_comm, mul_div_mul_left _ _ this]
lemma core_arithmetic_eq_lem_7450 {k L : ℕ} (hM : M = 4 * k) (h_eq_hyp_7516 : L ≠ 0) (o : complexAnalyticDef_96 r) (c : MatrixLinearNs1568 g M) (linear_recurrence_eq_lem_476 : k ≠ 0) :
    matrix_linear_le_lem_562 (k * L) c₀ T ((L : ℤ) • matrix_det_eq_lem (fun i => ((c i : ℕ) : ℤ)) + (4 * (k * L) : ℤ) • -primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o)) = coreArithmeticDef_1706 c₀ T (o, c) := by
  rw [matrix_linear_le_lem_562, coreArithmeticDef_1706, F.linear_recurrence_le_lem]; congr 1
  rw [OptimalSubvarieties.co]; congr 1; ext i
  have h1 : (L : ℚ) ≠ 0 := by exact_mod_cast h_eq_hyp_7516
  have h2 : (k : ℚ) ≠ 0 := by exact_mod_cast linear_recurrence_eq_lem_476
  have h3 : (M : ℚ) = 4 * k := by exact_mod_cast hM
  obtain ⟨i, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, matrix_det_eq_lem, primeSpectrumIdealPrimeSpectrumDef_10, Function.comp_apply, Equiv.symm_apply_apply]
  rcases i with (i | i) | j | j
  · simp [matrix_linear_eq_lem_9940, h3]; field_simp
  · simp [matrix_linear_eq_lem_9940, h3]; field_simp
  · simp [matrix_linear_eq_lem_9940]
  · rcases o with _ | p
    · simp [matrix_linear_eq_lem_9940, coeffDef_70]
    · by_cases c : j = p.1.1 ∨ j = p.1.2
      · simp [matrix_linear_eq_lem_9940, coeffDef_70, c]; field_simp
      · simp [matrix_linear_eq_lem_9940, coeffDef_70, c]
lemma core_arithmetic_exists_lem_192 (H : IsArtinGaloisLtPred8) (hT : T ∈ absDef_574 g r) (h0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) {k L : ℕ} (hM : M = 4 * k) (h_eq_hyp_7516 : L ≠ 0)
    (linear_recurrence_eq_lem_476 : k ≠ 0) (o : complexAnalyticDef_96 r) (c : ArtinGaloisFramesNs g) : ∃ (c' : MatrixLinearNs1568 g M) (n : ℕ), n ≠ 0 ∧
      matrix_linear_le_lem_562 (k * L) c₀ T ((L : ℤ) • matrix_det_eq_lem c + (4 * (k * L) : ℤ) • -primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o)) ^ n = coreArithmeticDef_1706 c₀ T (o, c') ^ n := by
  have S := (core_arithmetic_prop_lem_3806 H (mul_ne_zero linear_recurrence_eq_lem_476 h_eq_hyp_7516) hT h0).1
  have M0 : (0 : ℤ) < M := by omega
  let c' : MatrixLinearNs1568 g M := fun i => ⟨(c i % M).toNat, by
    have := Int.emod_lt_of_pos (c i) M0
    have := Int.emod_nonneg (c i) M0.ne'
    omega⟩
  have e : c = (fun i => ((c' i : ℕ) : ℤ)) + (4 * k : ℤ) • fun i => c i / M := by
    ext i
    simp only [c', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.toNat_of_nonneg (Int.emod_nonneg (c i) M0.ne')]
    rw [show (4 * k : ℤ) = M by omega, Int.emod_add_mul_ediv]
  refine ⟨c', 8 * (2 * ((k * L : ℕ) : ℤ)).natAbs ^ 2, ?_, ?_⟩
  · have : 0 < (2 * ((k * L : ℕ) : ℤ)).natAbs := by have := mul_ne_zero linear_recurrence_eq_lem_476 h_eq_hyp_7516; omega
    positivity
  · have : (L : ℤ) • matrix_det_eq_lem c + (4 * (k * L) : ℤ) • -primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o) = (L : ℤ) • matrix_det_eq_lem (fun i => ((c' i : ℕ) : ℤ)) +
        (4 * (k * L) : ℤ) • -primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o) + (2 * (2 * ((k * L : ℕ) : ℤ))) • matrix_det_eq_lem fun i => c i / M := by
      conv_lhs => rw [e]
      push_cast; (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module
    rw [this, S.convex_measure_exists_lem_240, mul_pow, core_arithmetic_ne_zero_lem_2 S.pure, one_mul, core_arithmetic_eq_lem_7450 hM h_eq_hyp_7516 o c' linear_recurrence_eq_lem_476]
lemma core_arithmetic_exists_lem_1336 (H : IsArtinGaloisLtPred8) (hT : T ∈ absDef_574 g r) (h0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) {k L : ℕ} (hM : M = 4 * k) (h_eq_hyp_7516 : L ≠ 0)
    (linear_recurrence_eq_lem_476 : k ≠ 0) (o : complexAnalyticDef_96 r) (c : ArtinGaloisFramesNs g) : ∃ (c' : MatrixLinearNs1568 g M) (n : ℕ), n ≠ 0 ∧
      matrix_linear_le_lem_562 L c₀ T ((L : ℤ) • matrix_det_eq_lem c + (L : ℤ) • (4 : ℤ) • -primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o)) ^ n = coreArithmeticDef_1706 c₀ T (o, c') ^ n := by
  have := core_arithmetic_exists_lem_192 H hT h0 hM h_eq_hyp_7516 linear_recurrence_eq_lem_476 o ((k : ℤ) • c)
  rwa [show (L : ℤ) • matrix_det_eq_lem ((k : ℤ) • c) + (4 * (k * L) : ℤ) • -primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o) =
    (k : ℤ) • ((L : ℤ) • matrix_det_eq_lem c + (L : ℤ) • (4 : ℤ) • -primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o)) by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module, core_arithmetic_ne_zero_lem_324 linear_recurrence_eq_lem_476] at this
lemma core_arithmetic_ne_zero_lem_44 : primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 (none : complexAnalyticDef_96 r)) = 0 := matrix_linear_eq_lem_4300 (by simp) (by simp) (by rw [core_arithmetic_eq_lem_21690, map_zero]; rfl)
lemma core_arithmetic_eq_lem_7088 {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {a b : F} {n : ℕ}
    (n0 : n ≠ 0) (e : a ^ n = b ^ n) : v a = v b :=
  (pow_left_inj₀ zero_le' zero_le' n0).1 (by rw [← map_pow, ← map_pow, e])

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
def MatrixLinearNs60 (c₀ : MatrixLinearNs1568 g M) (T : ArtinGaloisNs1088 (g + r)) : Prop := ∀ L : ℕ, L ≠ 0 → MatrixLinearNs2372.ComplexAnalyticNs108.CoreArithmeticNs3170 v L fun a => matrix_linear_le_lem_562 L c₀ T (matrix_det_eq_lem a)
lemma core_arithmetic_exists_lem_1078 (H : IsArtinGaloisLtPred8) (hT : T ∈ absDef_574 g r) (h0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) {k L : ℕ} (hM : M = 4 * k) (h_eq_hyp_7516 : L ≠ 0)
    (linear_recurrence_eq_lem_476 : k ≠ 0) (c : ArtinGaloisFramesNs g) : ∃ c', v (matrix_linear_le_lem_562 L c₀ T (matrix_det_eq_lem ((L : ℤ) • c))) = v (coreArithmeticDef_1706 c₀ T (none, c')) := by
  obtain ⟨c', n, n0, e⟩ := core_arithmetic_exists_lem_1336 H hT h0 hM h_eq_hyp_7516 linear_recurrence_eq_lem_476 none c
  rw [core_arithmetic_ne_zero_lem_44, neg_zero, smul_zero, smul_zero, add_zero, ← core_arithmetic_eq_lem_2944] at e
  exact ⟨c', core_arithmetic_eq_lem_7088 v n0 e⟩
lemma core_arithmetic_prop_lem_292 (H : IsArtinGaloisLtPred8) (hT : T ∈ absDef_574 g r) (h0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (linear_recurrence_eq_lem_476 : k ≠ 0)
    (h1 : ∀ c, v (coreArithmeticDef_1706 c₀ T (none, c)) ≤ 1) (h2 : ∀ a, ∃ c, MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs950 a c ∧ v (coreArithmeticDef_1706 c₀ T (none, c)) = 1) :
    MatrixLinearNs60 v c₀ T := fun L h_eq_hyp_7516 a => by
  refine ⟨by obtain ⟨c', e⟩ := core_arithmetic_exists_lem_1078 v H hT h0 hM h_eq_hyp_7516 linear_recurrence_eq_lem_476 a; exact e.trans_le (h1 c'), ?_⟩
  obtain ⟨c, hc, e⟩ := h2 a
  choose m hm using hc
  refine ⟨m, ?_⟩
  have : (fun i => ((c i : ℕ) : ℤ)) = (k : ℤ) • (a + (2 : ℤ) • m) := by
    ext i
    have := hm i
    rw [show (M : ℤ) = 4 * k by omega] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  refine Eq.trans ?_ e
  beta_reduce
  rw [← core_arithmetic_eq_lem_7450 hM h_eq_hyp_7516 none c linear_recurrence_eq_lem_476, this, core_arithmetic_ne_zero_lem_44, ← core_arithmetic_ne_zero_lem_324 linear_recurrence_eq_lem_476 L]
  congr 2; (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module
lemma core_arithmetic_eq_lem_728 (H : IsArtinGaloisLtPred8) (hT : T ∈ absDef_574 g r) (h0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) (h2 : v 2 = 1) (G : MatrixLinearNs60 v c₀ T) {L : ℕ}
    (h_eq_hyp_7516 : L ≠ 0) {ψ : ArtinGaloisFramesNs (g + r) → Γ} (t : WittSubspaceNs282 (2 * L) (fun a => v (matrix_linear_le_lem_562 L c₀ T a)) ψ) (a : ArtinGaloisFramesNs g) : ψ (matrix_det_eq_lem a) = 1 := by
  obtain ⟨S, N⟩ := core_arithmetic_prop_lem_3806 H h_eq_hyp_7516 hT h0
  have k := abelian_heights_prop_of_norm_lem v S.pure N.convex_measure_le_lem_18 (by omega) h2 (G L h_eq_hyp_7516)
  obtain ⟨m, hm⟩ := t.ex (matrix_det_eq_lem a)
  obtain ⟨m', hm'⟩ := (k a).2
  refine le_antisymm ?_ (hm'.symm.le.trans (t.witt_subspace_le_of_fin_place_ideal_lem_2 (matrix_det_eq_lem a) (matrix_det_eq_lem (a + (2 * L : ℤ) • m')) m' (by rw [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_2944])))
  rw [← hm, ← core_arithmetic_eq_lem_2944, ← matrix_linear_eq_of_submodule_lem_124]; exact (k _).1
lemma core_arithmetic_eq_lem_17370 (H : IsArtinGaloisLtPred8) (hT : T ∈ absDef_574 g r) (h0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (linear_recurrence_eq_lem_476 : k ≠ 0)
    (h2 : v 2 = 1) (G : MatrixLinearNs60 v c₀ T) {L : ℕ} (h_eq_hyp_7516 : L ≠ 0) {ψ : ArtinGaloisFramesNs (g + r) → Γ}
    (t : WittSubspaceNs282 (2 * L) (fun a => v (matrix_linear_le_lem_562 L c₀ T a)) ψ) (o : complexAnalyticDef_96 r) (c : MatrixLinearNs1568 g M)
    (hc : ∀ c', v (coreArithmeticDef_1706 c₀ T (o, c')) ≤ v (coreArithmeticDef_1706 c₀ T (o, c))) :
    ψ ((4 : ℤ) • primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o)) ^ L ^ 2 = v (coreArithmeticDef_1706 c₀ T (o, c)) := by
  have h_eq_hyp_4270 := mul_ne_zero linear_recurrence_eq_lem_476 h_eq_hyp_7516
  obtain ⟨S, N⟩ := core_arithmetic_prop_lem_3806 H h_eq_hyp_4270 hT h0
  obtain ⟨ψ', t'⟩ := S.polynomial_rings_eq_lem_48 v N (by omega) h2
  rw [← t.pow (by omega) (core_arithmetic_eq_lem_728 v H hT h0 h2 G h_eq_hyp_7516 t), ← t.mvpoly_poly_eq_lem_14]
  apply le_antisymm
  · obtain ⟨m, hm⟩ := t.ex (-((L : ℤ) • (4 : ℤ) • primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o)))
    obtain ⟨c', n, n0, e⟩ := core_arithmetic_exists_lem_1336 H hT h0 hM h_eq_hyp_7516 linear_recurrence_eq_lem_476 o ((2 : ℤ) • m)
    rw [← hm]
    refine le_trans (le_of_eq ?_) ((core_arithmetic_eq_lem_7088 v n0 e).trans_le (hc c'))
    congr 2; (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module
  · rw [← core_arithmetic_eq_lem_7450 hM h_eq_hyp_7516 o c linear_recurrence_eq_lem_476]
    refine (t'.witt_subspace_le_of_fin_place_ideal_lem_2 ((4 * (k * L) : ℤ) • -primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o) + matrix_det_eq_lem ((L : ℤ) • fun i => ((c i : ℕ) : ℤ))) _ 0 (by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module)).trans ?_
    rw [t'.shift (by omega) (core_arithmetic_eq_lem_728 v H hT h0 h2 G h_eq_hyp_4270 t')]
    obtain ⟨m, hm⟩ := t'.ex ((4 * (k * L) : ℤ) • -primeSpectrumIdealPrimeSpectrumDef_10 g (coeffDef_70 o))
    rw [← hm]
    refine le_trans (le_of_eq ?_) (t.le _ m)
    beta_reduce
    rw [← core_arithmetic_ne_zero_lem_324 linear_recurrence_eq_lem_476 L]
    congr 2; push_cast; module
lemma core_arithmetic_exists_lem_1108 (H : IsArtinGaloisLtPred8) (hT : T ∈ absDef_574 g r) (h0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (linear_recurrence_eq_lem_476 : k ≠ 0)
    (h2 : v 2 = 1) (G : MatrixLinearNs60 v c₀ T) (h1 : ∀ o c, (∀ c', v (coreArithmeticDef_1706 c₀ T (o, c')) ≤ v (coreArithmeticDef_1706 c₀ T (o, c))) →
      v (coreArithmeticDef_1706 c₀ T (o, c)) ≠ 0 → v (coreArithmeticDef_1706 c₀ T (o, c)) = 1) {L : ℕ} (h_eq_hyp_7516 : L ≠ 0) (a : ArtinGaloisFramesNs (g + r)) :
    v (matrix_linear_le_lem_562 L c₀ T a) ≤ 1 ∧ ∃ m, v (matrix_linear_le_lem_562 L c₀ T (a + (2 * L : ℤ) • matrix_det_eq_lem m)) = 1 := by
  obtain ⟨S, N⟩ := core_arithmetic_prop_lem_3806 H h_eq_hyp_7516 hT h0
  obtain ⟨ψ, t⟩ := S.polynomial_rings_eq_lem_48 v N (by omega) h2
  have p := core_arithmetic_eq_lem_728 v H hT h0 h2 G h_eq_hyp_7516 t
  have := t.all (by omega) p (fun o => by
    have : Nonempty (MatrixLinearNs1568 g M) := ⟨c₀⟩
    obtain ⟨c, hc⟩ := Finite.exists_max fun c => v (coreArithmeticDef_1706 c₀ T (o, c))
    have e := core_arithmetic_eq_lem_17370 v H hT h0 hM linear_recurrence_eq_lem_476 h2 G h_eq_hyp_7516 t o c hc
    rw [h1 o c hc (e ▸ pow_ne_zero _ (t.ne _)), show (4 : ℤ) = (4 : ℕ) from rfl, t.pow (by omega) p, ← pow_mul] at e
    exact (pow_eq_one_iff_of_nonneg zero_le' (by positivity)).1 e) a
  exact ⟨this ▸ t.witt_subspace_le_of_fin_place_ideal_lem_2 a a 0 (by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module), this ▸ t.ex a⟩
lemma core_arithmetic_prop_lem_800 (H : IsArtinGaloisLtPred8) (hT : T ∈ absDef_574 g r) (h0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (linear_recurrence_eq_lem_476 : k ≠ 0)
    (ha : ∀ c, IsAlgebraic ℚ (coreArithmeticDef_1706 c₀ T c)) {L : ℕ} (h_eq_hyp_7516 : L ≠ 0) (a : ArtinGaloisFramesNs (g + r)) : IsAlgebraic ℚ (matrix_linear_le_lem_562 L c₀ T a) := by
  have : IsIntegral (algebraicClosure ℚ ℂ) (matrix_linear_le_lem_562 L c₀ T a) :=
    (CurveReduction.artin_galois_iff_lem_806 (algebraMap (algebraicClosure ℚ ℂ) ℂ)).2 fun O hO => by
      have le : ∀ x, IsAlgebraic ℚ x → O.valuation x ≤ 1 := fun x hx =>
        (O.valuation_le_one_iff x).2 (hO ⟨x, mem_algebraicClosure_iff.2 hx⟩)
      have one : ∀ x, IsAlgebraic ℚ x → O.valuation x ≠ 0 → O.valuation x = 1 := fun x hx x0 =>
        le_antisymm (le x hx) ((inv_le_one₀ (zero_lt_iff.2 x0)).1 (map_inv₀ O.valuation x ▸ le _ hx.inv))
      refine (O.valuation_le_one_iff _).1 (core_arithmetic_exists_lem_1108 O.valuation H hT h0 hM linear_recurrence_eq_lem_476 (one 2 (isAlgebraic_nat 2) (by simp))
        (fun L h_eq_hyp_7516 c => ⟨?_, ?_⟩) (fun o c _ => one _ (ha _)) h_eq_hyp_7516 a).1
      · obtain ⟨c', e⟩ := core_arithmetic_exists_lem_1078 O.valuation H hT h0 hM h_eq_hyp_7516 linear_recurrence_eq_lem_476 c
        exact e.trans_le (le _ (ha _))
      · obtain ⟨m, hm⟩ := (core_arithmetic_prop_lem_3806 H h_eq_hyp_7516 hT h0).2.convex_measure_le_lem_18 ((L : ℤ) • c)
        obtain ⟨c', e⟩ := core_arithmetic_exists_lem_1078 O.valuation H hT h0 hM h_eq_hyp_7516 linear_recurrence_eq_lem_476 (c + (2 : ℤ) • m)
        rw [show (L : ℤ) • (c + (2 : ℤ) • m) = (L : ℤ) • c + (2 * L : ℤ) • m by module] at e
        exact ⟨m, e.trans (one _ (ha _) (by rw [← e]; exact (Valuation.ne_zero_iff _).2 hm))⟩
  exact this.isAlgebraic.restrictScalars ℚ
lemma core_arithmetic_ne_zero_lem_686 {O : ValuationSubring ℂ} (G : ArtinGaloisNs636 c₀ T O) : OptimalSubvarieties.co M T (none, c₀) ≠ 0 := fun e => by
  obtain ⟨-, U, hU, h⟩ := G
  obtain ⟨c, hc⟩ := hU.2 none
  simpa [F.linear_recurrence_le_lem, e] using h _ hc
lemma val_exists_lem_16 (H : IsArtinGaloisLtPred8) (hT : T ∈ absDef_574 g r) {k : ℕ} (hM : M = 4 * k) (linear_recurrence_eq_lem_476 : k ≠ 0) {O : ValuationSubring ℂ}
    (h2 : O.valuation 2 = 1) (G : ArtinGaloisNs636 c₀ T O) {L : ℕ} (h_eq_hyp_7516 : L ≠ 0) (a : ArtinGaloisFramesNs (g + r)) :
    O.valuation (matrix_linear_le_lem_562 L c₀ T a) ≤ 1 ∧ ∃ m, O.valuation (matrix_linear_le_lem_562 L c₀ T (a + (2 * L : ℤ) • matrix_det_eq_lem m)) = 1 := by
  have h0 := core_arithmetic_ne_zero_lem_686 G
  obtain ⟨h1, U, ⟨⟨U₀, q, hq⟩, hU⟩, h⟩ := G
  have le := fun c => (O.valuation_le_one_iff _).2 (h1 c)
  refine core_arithmetic_exists_lem_1108 _ H hT h0 hM linear_recurrence_eq_lem_476 h2 (core_arithmetic_prop_lem_292 _ H hT h0 hM linear_recurrence_eq_lem_476 (fun c => le _) fun a => ?_) (fun o c hc _ => ?_) h_eq_hyp_7516 a
  · obtain ⟨c, h1, h2⟩ := q.2 a
    exact ⟨c, h2, h _ (hq c h1)⟩
  · obtain ⟨c', h1⟩ := hU o
    exact le_antisymm (le _) ((h _ h1).symm.le.trans (hc c'))
end core_arithmetic_le_lem_5394

section inj
variable {F : Type} [Field F] {l : ℤ} {ζ : ℤ → F} {u : ArtinGaloisFramesNs (g + r) → F}
def ArtinGaloisNs1126 (ζ : ℤ → F) (u : ArtinGaloisFramesNs (g + r) → F) (x : ArtinGaloisFramesNs (g + r)) (c : ArtinGaloisFramesNs g) : F := ζ (coreArithmeticDef_62 x (matrix_det_eq_lem c)) * u (matrix_det_eq_lem c + x)
lemma core_arithmetic_prop_of_sum_lem_116 (S : CoreArithmeticNs3798 (2 * l) ζ u) (x y : ArtinGaloisFramesNs (g + r)) (a b c s : ArtinGaloisFramesNs g) :
    2 ^ g * (ArtinGaloisNs1126 ζ u (x + y) (l • a) * ArtinGaloisNs1126 ζ u (x - y) (l • b) * u (matrix_det_eq_lem (l • c)) *
      u (matrix_det_eq_lem (l • ((2 : ℤ) • s - a - b - c)))) =
      ∑ m : artinGaloisDef_1040 g → Fin 2, ζ (16 * l ^ 2 * S.core_arithmetic_prop_of_sum_lem_62.choose m - 4 * l ^ 2 * coreArithmeticDef_62 (matrix_det_eq_lem s : ArtinGaloisFramesNs (g + r)) (matrix_det_eq_lem (coreArithmeticDef_20 m))) *
        (ArtinGaloisNs1126 ζ u y (l • (a - s + (2 : ℤ) • coreArithmeticDef_20 m)) * ArtinGaloisNs1126 ζ u y (l • (s - b - (2 : ℤ) • coreArithmeticDef_20 m)) *
          ArtinGaloisNs1126 ζ u x (l • (s - c - (2 : ℤ) • coreArithmeticDef_20 m)) * ArtinGaloisNs1126 ζ u x (l • (a + b + c - s - (2 : ℤ) • coreArithmeticDef_20 m))) := by
  have R := S.core_arithmetic_prop_of_sum_lem_62.choose_spec (matrix_det_eq_lem (l • a) + (x + y)) (matrix_det_eq_lem (l • b) + (x - y)) (matrix_det_eq_lem (l • c))
    (matrix_det_eq_lem (l • ((2 : ℤ) • s - a - b - c))) (-(l • matrix_det_eq_lem s) - x) (by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module)
  have R' := congrArg (fun t => ζ (coreArithmeticDef_62 (x + y) (matrix_det_eq_lem (l • a))) * ζ (coreArithmeticDef_62 (x - y) (matrix_det_eq_lem (l • b))) * t) R
  simp only [Finset.mul_sum] at R'
  refine Eq.trans (by simp only [ArtinGaloisNs1126]; ring) (R'.trans (Finset.sum_congr rfl fun m _ => ?_))
  have e1 : matrix_det_eq_lem (l • a) + (x + y) + (-(l • matrix_det_eq_lem s) - x) + (2 * l) • matrix_det_eq_lem (coreArithmeticDef_20 m) =
    matrix_det_eq_lem (l • (a - s + (2 : ℤ) • coreArithmeticDef_20 m)) + y := by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module
  have e2 : matrix_det_eq_lem (l • b) + (x - y) + (-(l • matrix_det_eq_lem s) - x) + (2 * l) • matrix_det_eq_lem (coreArithmeticDef_20 m) =
    -(matrix_det_eq_lem (l • (s - b - (2 : ℤ) • coreArithmeticDef_20 m)) + y) := by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module
  have matrix_linear_eq_lem_9940 : matrix_det_eq_lem (l • c) + (-(l • matrix_det_eq_lem s) - x) + (2 * l) • matrix_det_eq_lem (coreArithmeticDef_20 m) = -(matrix_det_eq_lem (l • (s - c - (2 : ℤ) • coreArithmeticDef_20 m)) + x) := by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module
  have matrix_linear_eq_lem_662 : matrix_det_eq_lem (l • ((2 : ℤ) • s - a - b - c)) + (-(l • matrix_det_eq_lem s) - x) + (2 * l) • matrix_det_eq_lem (coreArithmeticDef_20 m) =
    -(matrix_det_eq_lem (l • (a + b + c - s - (2 : ℤ) • coreArithmeticDef_20 m)) + x) := by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module
  rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, S.even, S.even, S.even]
  have z : ζ (coreArithmeticDef_62 (x + y) (matrix_det_eq_lem (l • a))) * ζ (coreArithmeticDef_62 (x - y) (matrix_det_eq_lem (l • b))) *
      ζ (4 * (2 * l) ^ 2 * S.core_arithmetic_prop_of_sum_lem_62.choose m + 2 * (2 * l) * coreArithmeticDef_62 (-(l • matrix_det_eq_lem s) - x) (matrix_det_eq_lem (coreArithmeticDef_20 m))) =
      ζ (16 * l ^ 2 * S.core_arithmetic_prop_of_sum_lem_62.choose m - 4 * l ^ 2 * coreArithmeticDef_62 (matrix_det_eq_lem s : ArtinGaloisFramesNs (g + r)) (matrix_det_eq_lem (coreArithmeticDef_20 m))) *
        ζ (coreArithmeticDef_62 y (matrix_det_eq_lem (l • (a - s + (2 : ℤ) • coreArithmeticDef_20 m)))) * ζ (coreArithmeticDef_62 y (matrix_det_eq_lem (l • (s - b - (2 : ℤ) • coreArithmeticDef_20 m)))) *
          ζ (coreArithmeticDef_62 x (matrix_det_eq_lem (l • (s - c - (2 : ℤ) • coreArithmeticDef_20 m)))) * ζ (coreArithmeticDef_62 x (matrix_det_eq_lem (l • (a + b + c - s - (2 : ℤ) • coreArithmeticDef_20 m)))) := by
    simp only [← S.pure.core_arithmetic_le_lem_4540]; congr 1
    simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_lem_2944, matrix_linear_eq_lem_7984, matrix_linear_eq_lem_2212, matrix_linear_eq_lem_2928, matrix_linear_eq_zero_lem_1376, matrix_linear_eq_lem_7912, matrix_linear_eq_lem_5892, matrix_linear_eq_lem_10496]; ring
  simp only [ArtinGaloisNs1126]
  linear_combination (u (matrix_det_eq_lem (l • (a - s + (2 : ℤ) • coreArithmeticDef_20 m)) + y) * u (matrix_det_eq_lem (l • (s - b - (2 : ℤ) • coreArithmeticDef_20 m)) + y) *
    u (matrix_det_eq_lem (l • (s - c - (2 : ℤ) • coreArithmeticDef_20 m)) + x) * u (matrix_det_eq_lem (l • (a + b + c - s - (2 : ℤ) • coreArithmeticDef_20 m)) + x)) * z
lemma core_arithmetic_dvd_lem_148 (L : ℕ) (hL : Odd L) (S : CoreArithmeticNs3798 (2 * L) ζ u) (H : ArtinGaloisMemNs (2 * L) u) (h2 : (2 : F) ≠ 0) (hP : MatrixLinearNs120 L ζ)
    {x x' : ArtinGaloisFramesNs (g + r)} (hw : wt (x - x') = 0) {κ : F} (hx : ∀ c, ArtinGaloisNs1126 ζ u x ((L : ℤ) • c) = κ * ArtinGaloisNs1126 ζ u x' ((L : ℤ) • c))
    (i : artinGaloisDef_1040 g) : (L : ℤ) ∣ pp (x - x') i := by
  obtain ⟨a, ha⟩ : ∃ a, ArtinGaloisNs1126 ζ u (x + x') ((L : ℤ) • a) ≠ 0 := by
    obtain ⟨m, hm⟩ := H (x + x')
    refine ⟨(2 : ℤ) • m, mul_ne_zero (matrix_linear_eq_lem_2342 S.pure _).ne_zero ?_⟩
    rwa [show matrix_det_eq_lem ((L : ℤ) • (2 : ℤ) • m) + (x + x') = x + x' + (2 * L : ℤ) • matrix_det_eq_lem m by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module]
  have w : ∀ d : ArtinGaloisFramesNs (g + r), wt d = 0 → ∀ c, W ζ (fun a => u (matrix_det_eq_lem a)) (pp d) c = ArtinGaloisNs1126 ζ u d c := fun d hd c => by
    have := S.low (matrix_det_eq_lem (c + pp d)) (d - matrix_det_eq_lem (pp d)) (by simp) (by simp [hd])
    rw [core_arithmetic_eq_lem_18960, map_sub, core_arithmetic_eq_zero_lem_592, sub_self, matrix_linear_eq_zero_lem_992, S.pure.z0, one_mul,
      show matrix_det_eq_lem (c + pp d) + (d - matrix_det_eq_lem (pp d)) = matrix_det_eq_lem c + d by (try simp only [matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_25742, core_arithmetic_eq_zero_lem_286, core_arithmetic_eq_lem_2944, bij_eq_lem]); module] at this
    rw [W, ArtinGaloisNs1126, core_arithmetic_eq_lem_18960, this]
  have := inj L hL S.pure H.convex_measure_le_lem_18 h2 hP (x := pp (x - x')) (x' := pp (x' - x'))
    (κ := κ ^ 2 * ArtinGaloisNs1126 ζ u (x' + x') ((L : ℤ) • a) / ArtinGaloisNs1126 ζ u (x + x') ((L : ℤ) • a)) (fun b => by
      rw [w _ hw, w _ (by simp)]
      obtain ⟨m, hm⟩ := H.convex_measure_le_lem_18 ((L : ℤ) • (a + b))
      obtain ⟨m', hm'⟩ := H.convex_measure_le_lem_18 0
      rw [show (L : ℤ) • (a + b) + (2 * L : ℤ) • m = (L : ℤ) • (a + b + (2 : ℤ) • m) by module] at hm
      rw [show (0 : ArtinGaloisFramesNs g) + (2 * L : ℤ) • m' = (L : ℤ) • ((2 : ℤ) • (a + b + m + m') - a - b - (a + b + (2 : ℤ) • m)) by
        module] at hm'
      have R := core_arithmetic_prop_of_sum_lem_116 S x x' a b (a + b + (2 : ℤ) • m) (a + b + m + m')
      have R' := congrArg (fun t => κ ^ 2 * t) (core_arithmetic_prop_of_sum_lem_116 S x' x' a b (a + b + (2 : ℤ) • m) (a + b + m + m'))
      simp only [Finset.mul_sum] at R'
      have E := R.trans ((Finset.sum_congr rfl fun m _ => by rw [hx, hx]; ring).trans R'.symm)
      rw [div_mul_eq_mul_div, eq_div_iff ha]
      refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero g h2) (mul_ne_zero hm hm')) ?_
      linear_combination E) i
  simpa only [sub_self, map_zero, sub_zero] using this
end inj

end OptimalSubvarieties.CoreArithmeticInjNs
