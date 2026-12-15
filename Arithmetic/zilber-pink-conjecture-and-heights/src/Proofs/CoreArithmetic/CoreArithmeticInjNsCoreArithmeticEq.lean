import Proofs.CoreArithmetic.CoreArithmeticInjNsMatrixZmodIff
import Proofs.LinearRecurrence.CoreArithmeticNs1376LinearRecurrenceDvd

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.CoreArithmeticInjNs
open Matrix MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticInjNs OptimalSubvarieties.MatrixLinearNs1842
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 sumDef_8 coreArithmeticDef_20 WittSubspaceNs1120 coreArithmeticDef_2886 MatrixLinearNs120 CoreArithmeticNs1746)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma core_arithmetic_eq_of_val_lem_4 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : ArtinGaloisNs1728 O σ) {ω : ℂ} {n : ℕ} (normDef_18 : O.valuation (n : ℂ) = 1)
    (e : ω ^ n = 1) : σ ω = ω := CoreArithmeticNs1376.core_arithmetic_eq_of_val_lem_6 h normDef_18 e
lemma core_arithmetic_eq_lem_7898 {M : ℕ} (M0 : M ≠ 0) : MatrixLinearNs1842.hasDerivDef_8 M ^ (8 * M ^ 2) = 1 := by
  have := (artin_galois_eq_lem_9808 (n := 8 * M ^ 2) (by positivity)).pow_eq_one
  rw [← this, MatrixLinearNs1842.hasDerivDef_8]; push_cast; rfl
lemma core_arithmetic_eq_of_matrix_lem_476 {M L : ℕ} (hM : 64 ∣ M) {O : ValuationSubring ℂ} (v1 : O.valuation (M * L : ℂ) = 1) : ∃ k, k ≠ 0 ∧ M = 4 * k ∧
    O.valuation 2 = 1 ∧ O.valuation (M : ℂ) = 1 ∧ O.valuation (L : ℂ) = 1 := by
  obtain ⟨h_eq_hyp_8952, zmodDef_206⟩ := artin_galois_le_lem_2382 O.valuation (abs_ne_zero_lem_220 _ M) (abs_ne_zero_lem_220 _ L) v1
  obtain ⟨k, hk⟩ : ∃ k, M = 4 * k := dvd_trans (by norm_num) hM
  exact ⟨k, by rintro rfl; simp [hk] at h_eq_hyp_8952, hk, (artin_galois_le_lem_2382 O.valuation (by simpa using abs_ne_zero_lem_220 O.valuation 2)
    (abs_ne_zero_lem_220 _ (2 * k)) (by rw [← h_eq_hyp_8952, hk]; congr 1; push_cast; ring)).1, h_eq_hyp_8952, zmodDef_206⟩
lemma core_arithmetic_eq_of_val_lem_12 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : ArtinGaloisNs1728 O σ) {L : ℕ} (v2 : O.valuation 2 = 1)
    (zmodDef_206 : O.valuation (L : ℂ) = 1) : σ (MatrixLinearNs1842.hasDerivDef_8 L) = MatrixLinearNs1842.hasDerivDef_8 L ∧ σ (coreArithmeticDef_2886 (2 * L) 1) = coreArithmeticDef_2886 (2 * L) 1 := by
  have k : ∀ L : ℕ, O.valuation (L : ℂ) = 1 → σ (MatrixLinearNs1842.hasDerivDef_8 L) = MatrixLinearNs1842.hasDerivDef_8 L := fun L zmodDef_206 =>
    core_arithmetic_eq_of_val_lem_4 h (by push_cast; rw [show (8 : ℂ) = 2 ^ 3 by norm_num, map_mul, map_pow, map_pow, v2, zmodDef_206]; simp)
      (core_arithmetic_eq_lem_7898 (by rintro rfl; simp at zmodDef_206))
  refine ⟨k L zmodDef_206, ?_⟩
  have := k (2 * L) (by push_cast; rw [map_mul, v2, zmodDef_206, one_mul])
  simpa only [MatrixLinearNs1842.hasDerivDef_8, coreArithmeticDef_2886, Int.cast_one] using this
lemma core_arithmetic_eq_lem_21370 {G L : ℕ} {𝔥 h_step_hyp_41076 : Lie G} {u u' : AbelianHeightsNs14 G ℤ} (c : TensorLiouvilleNs68 L u u') (h : CombinatoricsGraphAlgNs L 𝔥 h_step_hyp_41076 u) : CombinatoricsGraphAlgNs L 𝔥 h_step_hyp_41076 u' := by
  simp only [CombinatoricsGraphAlgNs, matrix_zmod_iff_lem_24, map_mul] at *
  rwa [← c]
lemma abs_eq_lem_820 {G L : ℕ} {𝔥 : Lie G} {u : AbelianHeightsNs14 G ℤ} (h : CombinatoricsGraphAlgNs L 𝔥 𝔥 u) (n : ℕ) : CombinatoricsGraphAlgNs L 𝔥 𝔥 (u ^ n) := by
  induction n with
  | zero => exact fun A hA => ⟨A, hA, by simp [matrix_zmod_iff_lem_24]⟩
  | succ n ih =>
    intro A hA
    obtain ⟨B, hB, e⟩ := h A hA
    obtain ⟨C, hC, e'⟩ := ih B hB
    refine ⟨C, hC, ?_⟩
    simp only [matrix_zmod_iff_lem_24, map_mul, pow_succ] at *
    rw [mul_assoc, e, ← mul_assoc, e', mul_assoc]
lemma abs_eq_lem_1508 {M : ℕ} {c₀ : MatrixLinearNs1568 g M} {T : ArtinGaloisNs1088 (g + r)} {O : ValuationSubring ℂ} {U : Finset (tensorLiouvilleDef_74 g r M)} (hU : IsAbsProdExistsPred U)
    {x : tensorLiouvilleDef_74 g r M → ℂ} {χ : ℂ} (e : χ * ∏ c ∈ U, x c = 1) (hχ : χ ∈ O) (hx : ∀ c, x c ∈ O)
    (ex : ∀ c, x c = coreArithmeticDef_1706 c₀ T c) : ArtinGaloisNs636 c₀ T O := by
  classical
  refine ⟨fun c => by have := hx c; rwa [ex] at this, U, hU, fun c hc => ?_⟩
  rw [← Finset.mul_prod_erase U x hc, mul_left_comm] at e
  have := (artin_galois_le_lem_2382 O.valuation ((O.valuation_le_one_iff _).2 (hx c)) ((O.valuation_le_one_iff _).2
    (mul_mem hχ (prod_mem fun c _ => hx c))) (by rw [e, map_one])).1
  rwa [ex] at this

theorem core_arithmetic_eq_lem_23396 (sys : IsArtinGaloisLtPred8) (artin_galois_eq_lem_6502 : IsArtinGaloisExistsPred458) (act : IsArtinGaloisExistsPred200) (matrix_linear_le_lem_378 : IsFinrankLtPred2) : IsValMemPred2 := by
  rintro g r M m lw I c₀ ⟨U, c₁⟩ T T' S C X 𝔲 L O σ ⟨hT, hT', n0, -, h_step_hyp_7094, rat⟩ ⟨combinatorics_graph_exists_lem_98, h_cont_hyp_200, h_ne_zero_hyp_962, -⟩ alg IsMatrixSumEqPred2 hL v1 hS polynomial_rings_eq_lem_5384 hσ
    γ st ⟨k', hk'⟩
  obtain ⟨k, linear_recurrence_eq_lem_476, hk, v2, h_eq_hyp_8952, zmodDef_206⟩ := core_arithmetic_eq_of_matrix_lem_476 lw.1 v1
  have h_eq_hyp_7516 := hL.pos
  have G := abs_eq_lem_1508 combinatorics_graph_exists_lem_98 h_cont_hyp_200 (hS _) (fun c => hS _) fun c => (rat c).1
  have G' := abs_eq_lem_1508 combinatorics_graph_exists_lem_98 h_ne_zero_hyp_962 (hS _) (fun c => hS _) fun c => (rat c).2
  obtain ⟨u, mk, e, he⟩ := artin_galois_eq_lem_6502 g r M lw σ c₀ T hT T' hT' n0 (core_arithmetic_eq_of_val_lem_12 polynomial_rings_eq_lem_5384 v2 h_eq_hyp_8952).1 fun c => by
    rw [← (rat c).1, ← (rat c).2, hσ]
  have contDef_4 : 0 < 32 * L ^ 2 := by positivity
  obtain ⟨pm, hu⟩ := he L _ contDef_4 dvd_rfl
  have coeffDef_70 : O.valuation (MatrixLinearNs1842.hasDerivDef_8 M) = 1 := core_arithmetic_eq_lem_18904 _ (by rw [hk]; positivity) (core_arithmetic_eq_lem_7898 (by omega))
  have z0 : MatrixLinearNs1842.hasDerivDef_8 M ≠ 0 := fun c => by simp [c] at coeffDef_70
  have := (core_arithmetic_eq_lem_20790 sys g r M L c₀ lw.1 hL T' hT' (MatrixLinearNs1842.hasDerivDef_8 M ^ e / MatrixLinearNs1842.hasDerivDef_8 M ^ k') O γ.1 _ v1 (by simp [coeffDef_70]) G'
    ((act g r M lw c₀ γ st.1 fun i j => dvd_trans (by norm_num) (st.2 i j)).2.1 L) (pm (core_arithmetic_eq_of_val_lem_12 polynomial_rings_eq_lem_5384 v2 zmodDef_206).2)
    fun x hx => by
      have h1 := hk' x hx
      have h2 := polynomial_rings_eq_lem_5384 _ (core_arithmetic_prop_lem_800 sys hT n0 hk linear_recurrence_eq_lem_476 (fun c => by have := alg (I.u c); rwa [(rat c).1] at this) h_eq_hyp_7516.ne' x)
        ((O.valuation_le_one_iff _).1 (val_exists_lem_16 sys hT hk linear_recurrence_eq_lem_476 v2 G h_eq_hyp_7516.ne' x).1)
      have h3 := O.valuation.map_add_lt h2 h1
      rw [hu, h_step_hyp_7094, sub_add_sub_cancel] at h3
      rwa [Valuation.map_sub_swap, show MatrixLinearNs1842.hasDerivDef_8 M ^ e / MatrixLinearNs1842.hasDerivDef_8 M ^ k' * matrix_linear_le_lem_562 L c₀ T' (u (32 * L ^ 2) *ᵥ x) -
        matrix_linear_le_lem_562 L c₀ T' (γ.1 *ᵥ x) = (MatrixLinearNs1842.hasDerivDef_8 M ^ e * matrix_linear_le_lem_562 L c₀ T' (u (32 * L ^ 2) *ᵥ x) -
          MatrixLinearNs1842.hasDerivDef_8 M ^ k' * matrix_linear_le_lem_562 L c₀ T' (γ.1 *ᵥ x)) / MatrixLinearNs1842.hasDerivDef_8 M ^ k' by field_simp, map_div₀, map_pow, coeffDef_70, one_pow, div_one]).1
  exact core_arithmetic_eq_lem_21370 (matrix_zmod_iff_lem_24.2 ((matrix_zmod_iff_lem_24.1 (mk.core_arithmetic_ne_zero_lem_468 L _ contDef_4 ⟨32 * L, by ring⟩)).trans (matrix_zmod_iff_lem_24.1 this).symm))
    ((matrix_linear_le_lem_378 g r σ T T' u 𝔲 mk IsMatrixSumEqPred2).2 L h_eq_hyp_7516)

lemma core_arithmetic_dvd_of_prime_val_lem {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : ArtinGaloisNs1728 O σ) {l : ℕ} (lp : l.Prime)
    (polynomial_rings_eq_lem_1228 : O.valuation (l : ℂ) = 1) {t U ω : ℂ} {i n D f : ℕ} {q c : ℤ} (t0 : t ≠ 0) (ta : IsAlgebraic ℚ t)
    (MatrixLinearNs1944 : IsAlgebraic ℚ U) (hω : ω ^ l ^ (f + 1) = 1) (hi : (ω ^ i) ^ l ^ f ≠ 1) (ht : σ t = ω ^ i * t)
    (hU : σ^[n] U = ω ^ q * U) (CoreArithmeticNs646 : 0 < D) (core_arithmetic_eq_lem_15176 : O.valuation U ^ D = O.valuation t ^ c) :
    ∃ b s : ℤ, ¬ (l : ℤ) ∣ s ∧ s * (i * n * c - D * q) = D * l ^ (f + 1) * b := by
  have := Fact.mk lp
  obtain ⟨e, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd CoreArithmeticNs646.ne' l lp.ne_one
  have combinatorics_graph_eq_lem_5482 : 0 < l ^ e := pow_pos lp.pos e
  obtain ⟨ρ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t combinatorics_graph_eq_lem_5482
  have abelianHeightsDef_526 : ρ ≠ 0 := by rintro rfl; exact t0 (zero_pow combinatorics_graph_eq_lem_5482.ne')
  obtain ⟨μ, hμ⟩ : ∃ μ, σ ρ = μ * ρ := ⟨σ ρ / ρ, (div_mul_cancel₀ _ abelianHeightsDef_526).symm⟩
  have m1 : μ ^ l ^ e = ω ^ i := mul_right_cancel₀ t0 (by rw [← ht, map_pow, hμ, mul_pow])
  have log_sum_prod_exists_lem : μ ^ l ^ (e + f + 1) = 1 := by rw [add_assoc, pow_add, pow_mul, m1, pow_right_comm, hω, one_pow]
  have abelian_heights_eq_lem_2914 : ω ^ l ^ (e + f + 1) = 1 := by rw [add_assoc, pow_add, pow_mul', hω, one_pow]
  have core_arithmetic_ne_zero_lem_264 : μ ≠ 0 := by rintro rfl; simp [lp.ne_zero] at log_sum_prod_exists_lem
  have abs_ne_zero_lem_124 : O.valuation ((l ^ (e + f + 1) : ℕ) : ℂ) = 1 := by rw [Nat.cast_pow, map_pow, polynomial_rings_eq_lem_1228, one_pow]
  have v1 : O.valuation (U ^ s / ρ ^ c) = 1 := by
    rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 (zpow_ne_zero _ abelianHeightsDef_526)),
      ← pow_left_inj₀ zero_le' zero_le' combinatorics_graph_eq_lem_5482.ne', map_pow, map_zpow₀, ← pow_mul, mul_comm, core_arithmetic_eq_lem_15176, map_pow,
      ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]
  have al : IsAlgebraic ℚ (U ^ s / ρ ^ c) := mem_algebraicClosure_iff.1 (div_mem
    (mem_algebraicClosure_iff.2 (MatrixLinearNs1944.pow s)) (zpow_mem (mem_algebraicClosure_iff.2 (ta.of_pow combinatorics_graph_eq_lem_5482)) c))
  have core_arithmetic_le_lem_4728 := (CoreArithmeticNs1376.val_lt_lem_238 h al ((O.valuation_le_one_iff _).1 v1.le) n).2
  have hm : σ^[n] (U ^ s / ρ ^ c) = σ^[n] U ^ s / σ^[n] ρ ^ c := by
    clear hU core_arithmetic_le_lem_4728
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_div₀, map_zpow₀, map_pow]
  rw [hm, hU, CoreArithmeticNs1376.prime_val_abs_ne_zero_lem (core_arithmetic_eq_of_val_lem_4 h abs_ne_zero_lem_124 log_sum_prod_exists_lem) hμ, mul_pow, mul_zpow, mul_div_mul_comm, ← sub_one_mul, map_mul, v1,
    mul_one] at core_arithmetic_le_lem_4728
  have zp : ∀ (x : ℂ) (N : ℕ) (a : ℤ), x ^ N = 1 → (x ^ a) ^ N = 1 := fun x N a e => by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, e, _root_.one_zpow]
  have core_arithmetic_le_lem_2850 := core_arithmetic_ne_zero_lem_206 O.valuation abs_ne_zero_lem_124 (by
    rw [div_pow, pow_right_comm, zp _ _ q abelian_heights_eq_lem_2914, zp _ _ c (by rw [pow_right_comm, log_sum_prod_exists_lem, one_pow]), one_pow, div_one]) core_arithmetic_le_lem_4728
  rw [div_eq_one_iff_eq (zpow_ne_zero _ (pow_ne_zero _ core_arithmetic_ne_zero_lem_264))] at core_arithmetic_le_lem_2850
  have pr : IsPrimitiveRoot μ (l ^ (e + f + 1)) :=
    orderOf_eq_prime_pow (by rwa [pow_add, pow_mul, m1]) log_sum_prod_exists_lem ▸ IsPrimitiveRoot.orderOf μ
  obtain ⟨b, hb⟩ := (pr.zpow_eq_one_iff_dvd (i * n * c - (l ^ e * s : ℕ) * q)).1 (by
    rw [zpow_sub₀ core_arithmetic_ne_zero_lem_264, div_eq_one_iff_eq (zpow_ne_zero _ core_arithmetic_ne_zero_lem_264)]
    calc _ = ((μ ^ n) ^ c) ^ i := by simp only [← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
      _ = (ω ^ i) ^ (s * q) := by rw [← core_arithmetic_le_lem_2850]; simp only [← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
      _ = _ := by rw [← m1, ← zpow_natCast, ← _root_.zpow_mul]; congr 1; push_cast; ring)
  exact ⟨b, s, fun d => hs (Int.natCast_dvd_natCast.1 d), by rw [hb]; push_cast; ring⟩

lemma core_arithmetic_exists_lem_1118 {G l m : ℕ} {h : AbelianHeightsNs14 G ℤ} (c : TensorLiouvilleNs68 l (h ^ (m * l)) 1) (n : ℕ) : TensorLiouvilleNs68 (l ^ n) (h ^ (m * l ^ n)) 1 := by
  have TensorLiouvilleStruct38 : ∀ (q : ℤ) (X : AbelianHeightsNs14 G ℤ) (k : ℕ), ∃ Y : AbelianHeightsNs14 G ℤ, (1 + q • X) ^ k = 1 + (k * q) • X + (q * q) • Y :=
    fun q X k => by
      induction k with
      | zero => exact ⟨0, by rw [pow_zero]; module⟩
      | succ k ih =>
        obtain ⟨Y, hY⟩ := ih
        refine ⟨Y + (k : ℤ) • (X * X) + q • (Y * X), ?_⟩
        simp only [pow_succ, hY, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
        module
  rcases n with _ | n
  · exact fun i j => by simp
  induction n with
  | zero => simpa using c
  | succ n ih =>
    obtain ⟨X, hX⟩ := matrix_eq_lem_1104.1 ih
    obtain ⟨Y, hY⟩ := TensorLiouvilleStruct38 ((l ^ (n + 1) : ℕ) : ℤ) X l
    refine matrix_eq_lem_1104.2 ⟨X + ((l : ℤ) ^ n) • Y, ?_⟩
    rw [pow_succ l (n + 1), ← mul_assoc, pow_mul, hX, hY]
    module
lemma core_arithmetic_eq_lem_24132 {L : ℕ} {a : AbelianHeightsNs14 (g + r) ℤ} (h : MatrixLinearNs16 L a) (n : ℕ) : (∀ x, wt (a ^ n *ᵥ x) = wt x) ∧
    (∀ x i, (16 : ℤ) ∣ pp (a ^ n *ᵥ x - x) i) ∧
    ∀ j, ∃ z : ArtinGaloisFramesNs (g + r), a ^ n *ᵥ low ℤ g j - low ℤ g j = ((32 * L ^ 2 : ℕ) : ℤ) • z := by
  induction n with
  | zero => exact ⟨by simp, by simp, fun j => ⟨0, by simp⟩⟩
  | succ n ih =>
    simp only [pow_succ' a, ← mulVec_mulVec]
    refine ⟨fun x => by rw [core_arithmetic_dvd_lem_10 h, ih.1], fun x i => ?_, fun j => ?_⟩
    · have := dvd_add (core_arithmetic_dvd_lem_34 h (a ^ n *ᵥ x) i) (ih.2.1 x i)
      rwa [← Pi.add_apply, ← map_add, sub_add_sub_cancel] at this
    · obtain ⟨z, hz⟩ := ih.2.2 j
      obtain ⟨z', hz'⟩ := finrank_exists_lem_42 (core_arithmetic_dvd_lem_2 h j)
      exact ⟨a *ᵥ z + z', by rw [eq_add_of_sub_eq hz, mulVec_add, mulVec_smul, add_sub_assoc, hz', smul_add]⟩
lemma matrix_eq_lem_1510 {G : ℕ} (k : ℤ) (A : AbelianHeightsNs14 G ℤ) : combinatoricsGraphDef_32 (k • A) = (k : ℚ) • combinatoricsGraphDef_32 A := by
  ext i j; simp only [combinatoricsGraphDef_32, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
lemma matrix_linear_eq_lem_6060 {G : ℕ} (A B : AbelianHeightsNs14 G ℤ) : combinatoricsGraphDef_32 (A + B) = combinatoricsGraphDef_32 A + combinatoricsGraphDef_32 B := by
  ext i j; simp only [combinatoricsGraphDef_32, map_apply, Matrix.add_apply, Int.cast_add]
lemma core_arithmetic_prop_lem_2886 {G L : ℕ} (h_eq_hyp_7516 : L ≠ 0) {𝔥 : Lie G} {N : AbelianHeightsNs14 G ℤ} (h : CombinatoricsGraphAlgNs (L ^ 2) 𝔥 𝔥 (1 + (L : ℤ) • N)) (k : ℤ) :
    ArtinGaloisNs2462 L 𝔥 (k • N) := fun A hA => by
  obtain ⟨B, hB, e⟩ := h A hA
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := matrix_eq_lem_1104.1 e
  obtain ⟨C, hC⟩ : ∃ C, C = N * A - B * N - (L : ℤ) • Z := ⟨_, rfl⟩
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm] at IsConvexMeasureExistsPred82
  have eB : B = A + (L : ℤ) • C := by rw [hC]; linear_combination (norm := module) (-1 : ℤ) • IsConvexMeasureExistsPred82
  have polynomialRingsDef_1172 : combinatoricsGraphDef_32 C ∈ 𝔥 := by
    have := 𝔥.smul_mem (L : ℚ)⁻¹ (sub_mem hB hA)
    rwa [eB, matrix_linear_eq_lem_6060, matrix_eq_lem_1510, add_sub_cancel_left, Int.cast_natCast, inv_smul_smul₀ (by exact_mod_cast h_eq_hyp_7516)] at this
  refine ⟨k • C, matrix_eq_lem_1510 k C ▸ 𝔥.smul_mem _ polynomialRingsDef_1172, matrix_eq_lem_1104.2 ⟨k • (C * N + Z), ?_⟩⟩
  have : B * N = A * N + (L : ℤ) • (C * N) := by rw [← smul_mul_assoc, ← add_mul, ← eB]
  rw [this] at hC
  rw [smul_mul_assoc, mul_smul_comm]
  linear_combination (norm := module) (-k) • hC

theorem core_arithmetic_eq_lem_17778 (sys : IsArtinGaloisLtPred8) (artin_galois_eq_lem_6502 : IsArtinGaloisExistsPred458) (matrix_linear_le_lem_378 : IsFinrankLtPred2) (aut : F.IsArtinGaloisExistsPred448) : IsPrimeCoprimeValExistsPred := by
  rintro g r M lw c₀ T k _ y 𝔲 l n a₁ O z π ⟨hT, h_step_hyp_41874, hy⟩ n0 IsMatrixSumEqPred2 lp lt v1 h_step_hyp_20790 h_eq_hyp_8246 h_val_lt_hyp_20 IsMatrixLinearLePred76 coeffDef_70 la
  obtain ⟨κ, h_ne_zero_hyp_520, hκ, v2, h_eq_hyp_8952, polynomial_rings_eq_lem_1228⟩ := core_arithmetic_eq_of_matrix_lem_476 lw.1 v1
  have convexMeasureDef_642 := lp.pos
  have rk : ∀ c, coreArithmeticDef_1706 c₀ T c ∈ k := fun c => by have := (y (c, (none, c₀))).2; rwa [hy] at this
  have lo : Odd (l ^ n) := (lp.odd_of_ne_two (by omega)).pow
  have zmodDef_206 : O.valuation ((l ^ n : ℕ) : ℂ) = 1 := by rw [Nat.cast_pow, map_pow, polynomial_rings_eq_lem_1228, one_pow]
  have core_arithmetic_eq_of_prime_lem_4 : ∀ s : ℤ, ¬ (l : ℤ) ∣ s → IsCoprime s ((l ^ n : ℕ) : ℤ) := fun s hs => by
    rw [Nat.cast_pow]; exact ((Nat.prime_iff_prime_int.1 lp).irreducible.coprime_iff_not_dvd.2 hs).symm.pow_right
  have p1 : 0 < l ^ (n + 1) := pow_pos convexMeasureDef_642 _
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq π p1
  have t0 : t ≠ 0 := by rintro rfl; exact h_eq_hyp_8246 (zero_pow p1.ne')
  have ta := (artin_galois_exists_lem_354 k h_step_hyp_20790).of_pow p1
  obtain ⟨q, q0, polynomialRingsDef_1212⟩ := val_ne_zero_lem_76 O (artin_galois_exists_lem_354 k h_step_hyp_20790) h_eq_hyp_8246 h_val_lt_hyp_20
  obtain ⟨σ, fx, polynomial_rings_eq_lem_5384, ne⟩ := polynomial_rings_eq_zero_of_inj_lem_4 k (artin_galois_eq_lem_3544 aut) O q0 polynomialRingsDef_1212 (ta.pow (l ^ n)) fun b hb e => by
    rw [pow_succ, pow_mul, map_pow] at h_val_lt_hyp_20 IsMatrixLinearLePred76
    have witt_subspace_prop_lem_328 := (pow_lt_one_iff_of_nonneg zero_le' convexMeasureDef_642.ne').1 h_val_lt_hyp_20
    exact (pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ t0))) witt_subspace_prop_lem_328
      lp.one_lt).not_ge (e.symm.le.trans (IsMatrixLinearLePred76 b hb (e.trans_lt witt_subspace_prop_lem_328)))
  have pr := artin_galois_eq_lem_9808 p1.ne'
  have : NeZero (l ^ (n + 1)) := ⟨p1.ne'⟩
  obtain ⟨i, -, hi⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ t / t) (by rw [div_pow, ← map_pow, fx _ h_step_hyp_20790, div_self h_eq_hyp_8246])
  have hi1 : (ex (1 / (l ^ (n + 1) : ℕ)) ^ i) ^ l ^ n ≠ 1 := fun e => ne (by
    rwa [hi, div_pow, ← map_pow, div_eq_one_iff_eq (pow_ne_zero _ t0)] at e)
  have li : ¬ l ∣ i := by
    rintro ⟨j, rfl⟩
    exact hi1 (by rw [← pow_mul, mul_right_comm, ← pow_succ', pow_mul, pr.pow_eq_one, one_pow])
  have om : ex (1 / (l ^ n : ℕ)) = ex (1 / (l ^ (n + 1) : ℕ)) ^ (l : ℤ) := by
    have : (l : ℂ) ≠ 0 := by exact_mod_cast convexMeasureDef_642.ne'
    rw [← artin_galois_ne_zero_lem_124]; congr 1; push_cast; field_simp; ring
  obtain ⟨u, mk, e, he⟩ := artin_galois_eq_lem_6502 g r M lw σ c₀ T hT T hT n0 (fx _ h_step_hyp_41874) fun c => fx _ (rk c)
  have tot_deg_le_lem_164 : ∀ N : ℕ, 0 < N → 32 * l ^ 2 ∣ N → ∃ m, ¬ l ∣ m ∧ TensorLiouvilleNs68 (l ^ n) (u N ^ (m * l ^ n)) 1 := fun N MatrixLinearNs996 d => by
    obtain ⟨h', core_arithmetic_le_lem_2850⟩ := core_arithmetic_exists_lem_1292 (N := l) fun i j => dvd_trans ⟨32 * l, by push_cast; ring⟩
      (((he l N MatrixLinearNs996 d).1 (core_arithmetic_eq_of_val_lem_12 polynomial_rings_eq_lem_5384 v2 polynomial_rings_eq_lem_1228).2).2.1 i j)
    rw [matrix_zmod_iff_lem_24, map_mul, map_one] at core_arithmetic_le_lem_2850
    obtain ⟨m, lm, hm⟩ := CoreArithmeticNs1376.linear_recurrence_dvd_of_matrix_prime_lem lp (by simp; omega) (IsUnit.of_mul_eq_one _ core_arithmetic_le_lem_2850)
    exact ⟨m, lm, core_arithmetic_exists_lem_1118 (by rw [matrix_zmod_iff_lem_24, map_pow, hm, map_one]) n⟩
  have eL : (l : ℤ) ^ (n + 1) = (l ^ n : ℕ) * l := by push_cast; ring
  have ha := fun x => core_arithmetic_prop_lem_800 sys hT n0 hκ h_ne_zero_hyp_520 (fun c => artin_galois_exists_lem_354 k (rk c)) lo.pos.ne' x
  have tm := fun (U : ℂ) (ν D : ℕ) (q c : ℤ) MatrixLinearNs1944 => core_arithmetic_dvd_of_prime_val_lem (U := U) (n := ν) (D := D) (q := q) (c := c) polynomial_rings_eq_lem_5384 lp polynomial_rings_eq_lem_1228 t0 ta MatrixLinearNs1944
    pr.pow_eq_one hi1 (by rw [hi, div_mul_cancel₀ _ t0])
  rw [map_pow, ← pow_mul, ← zpow_natCast, Nat.cast_mul, Nat.cast_pow, eL] at coeffDef_70
  rw [eL] at tm
  generalize ex (1 / (l ^ (n + 1) : ℕ)) = ω at tm om
  generalize l ^ n = L at lo zmodDef_206 core_arithmetic_eq_of_prime_lem_4 om tot_deg_le_lem_164 ha tm coeffDef_70 ⊢
  have h_eq_hyp_7516 := lo.pos
  have h_ne_zero_hyp_1540 : (L : ℤ) ≠ 0 := by omega
  have contDef_4 : 0 < 32 * L ^ 2 * l ^ 2 := by positivity
  obtain ⟨m, lm, hm⟩ := tot_deg_le_lem_164 _ contDef_4 ⟨L ^ 2, by ring⟩
  obtain ⟨pm, hu⟩ := he L _ contDef_4 (Dvd.intro _ rfl)
  replace pm := pm (core_arithmetic_eq_of_val_lem_12 polynomial_rings_eq_lem_5384 v2 zmodDef_206).2
  have cr := abs_eq_lem_820 (core_arithmetic_eq_lem_21370 (mk.core_arithmetic_ne_zero_lem_468 (L ^ 2) _ contDef_4 ⟨32 * l ^ 2, by ring⟩)
    ((matrix_linear_le_lem_378 g r σ T T u 𝔲 mk IsMatrixSumEqPred2).2 _ (by positivity))) (m * L)
  generalize u (32 * L ^ 2 * l ^ 2) = h at hm pm hu cr
  obtain ⟨N, hN⟩ := matrix_eq_lem_1104.1 hm
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := core_arithmetic_eq_lem_24132 pm (m * L)
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := matrix_eq_lem_1104.1 (CoreArithmeticNs1376.abs_eq_lem_894 pm.2.1 (m * L))
  have it : ∀ ν x, σ^[ν] (matrix_linear_le_lem_562 L c₀ T x ^ (8 * M ^ 2)) = matrix_linear_le_lem_562 L c₀ T (h ^ ν *ᵥ x) ^ (8 * M ^ 2) := fun ν x => by
    induction ν with
    | zero => simp
    | succ ν ih =>
      rw [Function.iterate_succ_apply', ih, map_pow, hu, mul_pow, pow_right_comm, core_arithmetic_eq_lem_7898 (by omega), one_pow, one_mul,
        mulVec_mulVec, ← pow_succ']
  have e1 : ∀ x, h ^ (m * L) *ᵥ x = x + (L : ℤ) • N *ᵥ x := fun x => by rw [hN, add_mulVec, one_mulVec, smul_mulVec]
  simp only [e1, add_sub_cancel_left] at abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128
  rw [hN] at cr IsConvexMeasureExistsPred82
  refine ⟨(64 * κ ^ 2 : ℤ) • N, (i * m * (8 * M ^ 2) * a₁ : ℕ), core_arithmetic_eq_of_prime_lem_4 _ fun c => ?_, ⟨fun a b => ?_, fun j a => ?_⟩,
    core_arithmetic_prop_lem_2886 h_eq_hyp_7516.ne' cr _, fun a η D j ⟨CoreArithmeticNs646, core_arithmetic_eq_lem_15176⟩ => ?_⟩
  · have MvpolyPolyCardStruct14 : ¬ l ∣ M := fun e => by have := Nat.le_of_dvd (by omega) e; omega
    have h_dvd_hyp_108 : ¬ l ∣ 8 := fun e => MvpolyPolyCardStruct14 (e.trans (Dvd.dvd.trans (by norm_num) lw.1))
    exact lp.not_dvd_mul (lp.not_dvd_mul   (lp.not_dvd_mul li lm)
      (lp.not_dvd_mul h_dvd_hyp_108 fun e => MvpolyPolyCardStruct14 (lp.dvd_of_dvd_pow e))) la (Int.natCast_dvd_natCast.1 c)
  · simp only [transpose_add, transpose_one, transpose_smul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm] at IsConvexMeasureExistsPred82
    have : Nᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N = (L : ℤ) • ((32 : ℤ) • Z - Nᵀ * J (Fin (g + r)) ℤ * N) :=
      smul_right_injective _ h_ne_zero_hyp_1540 (by beta_reduce; linear_combination (norm := module) IsConvexMeasureExistsPred82)
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, this, smul_comm]
    exact Dvd.intro _ rfl
  · obtain ⟨w, hw⟩ := complexAnalyticDef_128 j
    have : N *ᵥ low ℤ g j = (L : ℤ) • (32 : ℤ) • w :=
      smul_right_injective _ h_ne_zero_hyp_1540 (by beta_reduce; linear_combination (norm := module) hw)
    rw [smul_mulVec, this, smul_comm]
    exact Dvd.intro _ rfl
  · obtain ⟨x, hx⟩ : ∃ x, x = (4 : ℤ) • a + (2 * L : ℤ) • matrix_det_eq_lem η := ⟨_, rfl⟩
    rw [← hx] at core_arithmetic_eq_lem_15176
    have S := (core_arithmetic_prop_lem_3806 sys h_eq_hyp_7516.ne' hT n0).1
    have h_step_hyp_22272 : IsCoprime (16 : ℤ) L := by
      obtain ⟨k, hk⟩ := lo
      simpa using (show IsCoprime (2 : ℤ) L from ⟨-k, 1, by rw [hk]; push_cast; ring⟩).pow_left (m := 4)
    obtain ⟨w, hw⟩ : ∃ w, pp (N *ᵥ x) = (16 : ℤ) • w := finrank_exists_lem_42 fun i => h_step_hyp_22272.dvd_of_dvd_mul_left (by
      have := complexAnalyticDef_38 x i
      rwa [map_smul] at this)
    obtain ⟨b, s, hs, e⟩ := tm (matrix_linear_le_lem_562 L c₀ T x ^ (8 * M ^ 2)) (m * L) D (l * (4 * κ ^ 2 * coreArithmeticDef_62 (N *ᵥ x) x))
      (L * l * a₁ * j * (8 * M ^ 2 : ℕ)) ((ha x).pow _) (by
        rw [it, e1, S.sum_eq_lem_20 x ((2 : ℤ) • w) (by rw [map_smul, hw]; module) (by simpa only [map_add, add_eq_left] using abelianHeightsDef_260 x),
          mul_pow, _root_.zpow_mul, ← om, ← artin_galois_ne_zero_lem_366 h_eq_hyp_7516.ne', ← abs_eq_lem_578 S.pure, matrix_linear_eq_lem_5892]
        congr 2; rw [hκ]; push_cast; ring) CoreArithmeticNs646 (by
        rw [map_pow, pow_right_comm, core_arithmetic_eq_lem_15176, coeffDef_70, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_assoc _ j])
    refine ⟨b + s * (4 * κ ^ 2 * (8 * coreArithmeticDef_62 (N *ᵥ a) (matrix_det_eq_lem η) + 8 * coreArithmeticDef_62 (N *ᵥ matrix_det_eq_lem η) a + 4 * L * coreArithmeticDef_62 (N *ᵥ matrix_det_eq_lem η) (matrix_det_eq_lem η))), s,
      core_arithmetic_eq_of_prime_lem_4 s hs, mul_left_cancel₀ (by omega : (l : ℤ) ≠ 0) ?_⟩
    simp only [hx, mulVec_add, mulVec_smul, smul_mulVec, matrix_linear_eq_lem_7984, matrix_linear_eq_lem_2212, matrix_linear_eq_lem_5892, matrix_linear_eq_lem_10496] at e ⊢
    push_cast at e ⊢
    linear_combination e

end OptimalSubvarieties.CoreArithmeticInjNs
