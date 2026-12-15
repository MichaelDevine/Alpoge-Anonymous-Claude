module
public import Proofs.MatrixLinear.MatrixLinearNs2264SubmoduleExistsPred32
public import Proofs.WittSubspace.ArtinGaloisNs1686Prime14
public import Proofs.MatrixLinear.CoreArithmeticNs1714ValPolynomialRingsEq
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
open AbcStatement Module Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12 Arithmetic2.V.CoreArithmeticNs144
open Arithmetic2.V.MatrixLinearNs1664.ArtinGaloisNs1686.Local2 (prime_ne_zero_lem_26 witt_subspace_le_of_prime_lem primeDef_14 prime_le_lem_14)
open Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714 (artin_galois_mem_lem_24 artin_galois_eq_zero_lem_8)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

private theorem polynomial_rings_le_lem_1326 {X : ComplexAnalyticNs64} {g g' : ℕ} (h : g ≤ g') (hX : X.PolynomialRingsNs10 g) : X.PolynomialRingsNs10 g' where
  indep := hX.indep
  base := hX.base
  top := hX.top
  card_le := hX.card_le.trans h
  size := ⟨fun j => artin_galois_prop_lem_3028 h (hX.size.1 j), fun l => artin_galois_prop_lem_3028 h (hX.size.2.1 l),
    fun i => artin_galois_prop_lem_3028 h (hX.size.2.2 i)⟩

private theorem combinatorics_graph_prop_lem_842 {X : ComplexAnalyticNs64} {g g' : ℕ} {κ : Type} {u : κ → Derivation ℚ X.K X.K}
    (h : g ≤ g') (hu : X.MatrixLinearNs220 g u) : X.MatrixLinearNs220 g' u :=
  ⟨hu.1, hu.2.1, fun a i => artin_galois_prop_lem_3028 h (hu.2.2 a i)⟩

private theorem matrix_linear_le_lem_1844 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem matrix_linear_prop_lem_1478 {X : ComplexAnalyticNs64} {g g' e e' : ℕ} {J : ℝ} (hg : g ≤ g') (he : e' ≤ e)
    (hX : X.SchemesCurvesNs180 g e J) : X.SchemesCurvesNs180 g' e' J := by
  obtain ⟨hS, hT, h_step_hyp_18126, h_step_hyp_20206⟩ := hX
  have matrix_eq_zero_lem_168 : 0 ≤ J := le_trans (Nat.cast_nonneg _) h_step_hyp_18126.1
  have hg' : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have matrix_linear_eq_zero_lem_1192 : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨polynomial_rings_le_lem_1326 hg hS, ⟨fun l => ?_, fun i => ?_⟩, ⟨?_, fun k => ?_⟩,
    fun f hf => h_step_hyp_20206 f (artin_galois_prop_lem_3028 he hf)⟩
  · exact (hT.1 l).trans (mul_le_mul_of_nonneg_right hg' matrix_eq_zero_lem_168)
  · exact (hT.2 i).trans (mul_le_mul_of_nonneg_right hg' matrix_eq_zero_lem_168)
  · exact le_trans matrix_linear_eq_zero_lem_1192 h_step_hyp_18126.1
  · exact le_trans (mul_le_mul_of_nonneg_right matrix_linear_eq_zero_lem_1192 (matrix_linear_le_lem_1844 _)) (h_step_hyp_18126.2 k)

private def artinGaloisDef_576 (X : ComplexAnalyticNs64) {g : ℕ} (hX : X.PolynomialRingsNs10 g) : ArtinGaloisNs758 where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hX.indep

private theorem combinatorics_graph_prop_lem_1498 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) (deriv_sum_eq_of_coeff_lem : IsSumExistsPred128 G)
    {X : ComplexAnalyticNs64} {g n : ℕ} (hX : X.PolynomialRingsNs10 g) (u : Fin n → Derivation ℚ X.K X.K) (hu : X.MatrixLinearNs220 g u)
    (f : Fin n → X.K) (hn : n ≤ g) (hf : ∀ i, AlgOfSize g X.y (f i)) :
    AlgOfSize (G (G (G g))) X.y (abelianHeightsDef_608 u f) := by
  obtain ⟨-, diff_deriv_eq_lem_12, -⟩ := deriv_sum_eq_of_coeff_lem X g (Fin n) u hX hu
  have hmul := witt_subspace_eq_of_mvpoly_poly_lem_350.1 (artinGaloisDef_576 X hX)
  have hentry : ∀ a i, AlgOfSize (G (G g)) X.y (u a (f i) / f i) := by
    intro a i
    have h1 : AlgOfSize (G g) X.y (u a (f i)) := diff_deriv_eq_lem_12 a (f i) (hf i)
    have h2 : AlgOfSize (G g) X.y (f i)⁻¹ := (hmul g (f i) (f i) (hf i) (hf i)).2.2.2.1
    rw [div_eq_mul_inv]
    exact (hmul (G g) (u a (f i)) (f i)⁻¹ h1 h2).2.1
  have hcard : Fintype.card (Fin n) ≤ G (G g) := by
    rw [Fintype.card_fin]
    exact hn.trans (hG.core_arithmetic_le_lem_262 2 g)
  exact (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 (artinGaloisDef_576 X hX) (G (G g)) (Fin n)).2 (Matrix.of fun a i => u a (f i) / f i) hcard
    fun a i => hentry a i

private theorem abelian_heights_le_lem_194 {X : ComplexAnalyticNs64} {g g' : ℕ} {Φ : Finset X.K} (h : g ≤ g')
    (hΦ : X.CombinatoricsGraphNs372 g Φ) :
    X.CombinatoricsGraphNs372 g' Φ :=
  ⟨⟨hΦ.1.1.trans h, fun x hx => artin_galois_prop_lem_3028 h (hΦ.1.2 x hx)⟩, hΦ.2.1, hΦ.2.2⟩

private theorem sum_mem_lem_276 {G : ℕ → ℕ} (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) (X : ComplexAnalyticNs64) {g : ℕ} (hX : X.PolynomialRingsNs10 g) :
    X.MatrixLinearNs220 (G g) X.D := by
  refine ⟨X.vertical, ?_, fun a i => ?_⟩
  · rw [linearIndependent_iff']
    intro s c hc j hj
    have key : ∀ u : Finset (Fin X.s),
        (∑ i ∈ u, c i • X.D i) (X.T j) = ∑ i ∈ u, c i * X.D i (X.T j) := by
      intro u
      refine Finset.induction_on u (by simp) ?_
      intro a u ha ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
        Derivation.smul_apply, smul_eq_mul]
    have h := key s
    rw [hc, Finset.sum_eq_single j] at h
    · simpa [X.dual] using h.symm
    · intro i _ hij
      simp [X.dual, hij]
    · intro hjs
      exact absurd hj hjs
  · have hT := hX.size.2.2 i
    have hc := (witt_subspace_eq_of_mvpoly_poly_lem_350.1 (artinGaloisDef_576 X hX) g (X.T i) (X.T i) hT hT).2.2.2.2.2
    rw [X.dual]
    split_ifs
    · have h1 := hc 1 (by simpa using Nat.one_le_two_pow)
      simp only [Int.cast_one] at h1
      exact h1
    · have h0 := hc 0 (by simp)
      simp only [Int.cast_zero] at h0
      exact h0

private theorem abelian_heights_ne_zero_of_prime_lem_6 {K : Type} [Field K] {z : CoreArithmeticNs62 K ℚ} {w : Option Nat.Primes}
    {x : K} (hx : 0 < padicNormAbsPrimeDef w (z.val x)) : x ∈ z.A ∧ x ≠ 0 := by
  have h0 : padicNormAbsPrimeDef w (0 : ℚ) = 0 := by
    rw [← prime_le_lem_14]
    exact map_zero _
  refine ⟨?_, ?_⟩
  · by_contra h
    rw [Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.polynomial_rings_eq_zero_lem_18 z h, h0] at hx
    exact lt_irrefl 0 hx
  · rintro rfl
    rw [Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.artin_galois_eq_zero_lem_6 z, h0] at hx
    exact lt_irrefl 0 hx

private theorem log_le_lem_1338 {h_step_hyp_33508 h_step_hyp_45224 h_step_hyp_49574 a matrix_det_ne_zero_of_lin_indep_lem_4 c mvpoly_poly_det_exists_lem_2 : ℝ} (hc : h_step_hyp_33508 = c) (hcpos : 0 < c) (hΔ : 0 < h_step_hyp_49574)
    (hd : 0 < mvpoly_poly_det_exists_lem_2) (ha : 0 ≤ a) (hb : 0 ≤ matrix_det_ne_zero_of_lin_indep_lem_4) (hR : a * matrix_det_ne_zero_of_lin_indep_lem_4 = h_step_hyp_49574 * c * mvpoly_poly_det_exists_lem_2) (hle : matrix_det_ne_zero_of_lin_indep_lem_4 ≤ h_step_hyp_45224) :
    Real.log h_step_hyp_33508 + Real.log h_step_hyp_49574 ≤ Real.log h_step_hyp_45224 + Real.log a - Real.log mvpoly_poly_det_exists_lem_2 := by
  subst hc
  have hpos : 0 < a * matrix_det_ne_zero_of_lin_indep_lem_4 := by rw [hR]; positivity
  have ha' : 0 < a := lt_of_le_of_ne ha fun h => by
    rw [← h, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hb' : 0 < matrix_det_ne_zero_of_lin_indep_lem_4 := lt_of_le_of_ne hb fun h => by
    rw [← h, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have h1 := congrArg Real.log hR
  rw [Real.log_mul ha'.ne' hb'.ne', Real.log_mul (by positivity) hd.ne',
    Real.log_mul hΔ.ne' hcpos.ne'] at h1
  have h2 := Real.log_le_log hb' hle
  linarith

theorem abelian_heights_eq_lem_2232 : IsMatrixLinearEqPred1842 := by
  classical
  intro G G' hGG' witt_subspace_eq_of_mvpoly_poly_lem_350 values deriv_sum_eq_of_coeff_lem volume core_arithmetic_eq_lem_14346 split contDef_14 X E Φ b r g t D v J h_le_hyp_4028 hΦ h_step_hyp_47926 ht
    h_step_hyp_58028 hD h_step_hyp_45240 h_step_hyp_61902 hvt
  have hG : CoreArithmeticNs3170 G := hGG'.1
  have hle : ∀ k ≤ 99, G^[k] g ≤ G' g := fun k hk => (hG.core_arithmetic_le_lem_2330 hk le_rfl).trans (hGG'.2 g)
  have hX : X.PolynomialRingsNs10 g := h_le_hyp_4028.1
  have h_le_hyp_13138 : g ≤ G g := hG.core_arithmetic_le_lem_262 1 g
  have hg2 : g ≤ G (G g) := hG.core_arithmetic_le_lem_262 2 g
  have h_step_hyp_50556 : X.SchemesCurvesNs180 (G g) (G (G g)) J := matrix_linear_prop_lem_1478 h_le_hyp_13138 (hle 2 (by norm_num)) h_le_hyp_4028
  have hs : X.s ≤ g := (Nat.le_add_left _ _).trans hX.card_le
  have hb : b ≤ g := by omega
  have hr : r ≤ g := by omega
  obtain ⟨Δ, hΔ, h_step_hyp_6508, hsplit⟩ := split X b r g t D v hX h_step_hyp_47926 hD h_step_hyp_45240 h_step_hyp_61902 hvt
  have h_le_hyp_10234 : X.z.val Δ ≠ 0 := ((values X (G g) J).2 h_step_hyp_50556 Δ h_step_hyp_6508).1 hΔ
  refine ⟨X.z.val Δ, h_le_hyp_10234, fun w => ?_⟩
  have h_eq_hyp_5178 : X.CombinatoricsGraphNs372 (G g) Φ := abelian_heights_le_lem_194 h_le_hyp_13138 hΦ
  obtain ⟨h_step_hyp_15562, -⟩ := volume X E Φ (G g) (Fin X.s) X.D J h_step_hyp_50556 h_eq_hyp_5178 (sum_mem_lem_276 witt_subspace_eq_of_mvpoly_poly_lem_350 X hX)
  obtain ⟨h_step_hyp_25692, ⟨f, hf, hfne, h_nat_deg_hyp_6⟩, -⟩ := h_step_hyp_15562 w
  obtain ⟨h_step_hyp_18780, -⟩ := volume X E Φ (G g) (Fin r) v J h_step_hyp_50556 h_eq_hyp_5178 (combinatorics_graph_prop_lem_842 h_le_hyp_13138 h_step_hyp_61902)
  obtain ⟨-, -, h_step_hyp_24042⟩ := h_step_hyp_18780 w
  have h_step_hyp_27514 : ∀ k, AlgOfSize g X.y (f k) := fun k => hΦ.1.2 _ (hf k).1
  obtain ⟨D', h_step_hyp_21312, h_step_hyp_3956⟩ := (core_arithmetic_eq_lem_14346 X g hX).1 f h_step_hyp_27514 hfne
  obtain ⟨τ, B, hτ, core_arithmetic_eq_lem_3242, h_diff_hyp_96⟩ := contDef_14 X (G g) b J f D' t h_step_hyp_50556 h_step_hyp_21312 h_step_hyp_3956
    (fun i => artin_galois_prop_lem_3028 h_le_hyp_13138 (h_step_hyp_27514 i)) ht (fun k => artin_galois_prop_lem_3028 h_le_hyp_13138 (h_step_hyp_58028 k)) w
  have h_le_hyp_12850 : 2 ≤ G (G g) := by have := hG.witt_subspace_le_lem_236 (G g); omega
  have h_lt_hyp_1764 : (0 : ℝ) < G (G g) := by exact_mod_cast (show 0 < G (G g) by omega)
  have h_lt_hyp_842 : 0 < padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 (D' ∘ B) τ)) := by
    rcases (prime_ne_zero_lem_26 w (X.z.val (abelianHeightsDef_608 (D' ∘ B) τ))).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at core_arithmetic_eq_lem_3242
      norm_num at core_arithmetic_eq_lem_3242
  have hdmem := abelian_heights_ne_zero_of_prime_lem_6 h_lt_hyp_842
  have hcpos : 0 < padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 X.D f)) := h_nat_deg_hyp_6 ▸ h_step_hyp_25692
  have h_mem_hyp_1790 := abelian_heights_ne_zero_of_prime_lem_6 hcpos
  have h_inj_hyp_308 : Function.Injective B := by
    intro a a' prop_fld_1970
    by_contra coeff_ne_zero_of_val_lem
    apply hdmem.2
    unfold abelianHeightsDef_608
    exact Matrix.det_zero_of_row_eq coeff_ne_zero_of_val_lem
      (funext fun k => by simp only [Matrix.of_apply, Function.comp_apply, prop_fld_1970])
  obtain ⟨B', hB'⟩ := hsplit f D' h_step_hyp_21312 B h_inj_hyp_308
  have coreArithmeticDef_2274 := hB' τ (fun a => (hτ a).1)
  have h_step_hyp_32778 : abelianHeightsDef_608 D τ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_pow two_ne_zero] at coreArithmeticDef_2274
    exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hΔ hfne) hdmem.2) coreArithmeticDef_2274.symm
  have h_step_hyp_54718 : AlgOfSize (G (G (G (G (G g))))) X.y (abelianHeightsDef_608 D τ) :=
    combinatorics_graph_prop_lem_1498 hG witt_subspace_eq_of_mvpoly_poly_lem_350 deriv_sum_eq_of_coeff_lem (polynomial_rings_le_lem_1326 hg2 hX) D (combinatorics_graph_prop_lem_842 hg2 h_step_hyp_45240) τ (hb.trans hg2)
      fun k => (hτ k).2
  have h_step_hyp_46886 : AlgOfSize (G (G (G g))) X.y (abelianHeightsDef_608 v (f ∘ B')) :=
    combinatorics_graph_prop_lem_1498 hG witt_subspace_eq_of_mvpoly_poly_lem_350 deriv_sum_eq_of_coeff_lem hX v h_step_hyp_61902 (f ∘ B') hr fun k => h_step_hyp_27514 (B' k)
  have h_mem_hyp_2806 : abelianHeightsDef_608 D τ ∈ X.z.A := h_le_hyp_4028.2.2.2 _ (artin_galois_prop_lem_3028 (hle 5 (by norm_num)) h_step_hyp_54718)
  have h_exists_hyp_286 : abelianHeightsDef_608 v (f ∘ B') ∈ X.z.A :=
    h_le_hyp_4028.2.2.2 _ (artin_galois_prop_lem_3028 (hle 3 (by norm_num)) h_step_hyp_46886)
  have h_mem_hyp_2352 : Δ ∈ X.z.A := h_le_hyp_4028.2.2.2 _ (artin_galois_prop_lem_3028 (hle 1 (by norm_num)) h_step_hyp_6508)
  have zmodDef_48 := congrArg X.z.val coreArithmeticDef_2274
  have h_eq_hyp_666 := X.z.A.mul_mem h_mem_hyp_2352 h_mem_hyp_1790.1
  rw [artin_galois_eq_zero_lem_8 X.z (X.z.A.mul_mem h_mem_hyp_2806 h_exists_hyp_286), artin_galois_eq_zero_lem_8 X.z (X.z.A.mul_mem h_eq_hyp_666 hdmem.1),
    artin_galois_mem_lem_24 X.z h_mem_hyp_2806 h_exists_hyp_286, artin_galois_mem_lem_24 X.z h_eq_hyp_666 hdmem.1, artin_galois_mem_lem_24 X.z h_mem_hyp_2352 h_mem_hyp_1790.1] at zmodDef_48
  have hR := congrArg (primeDef_14 w) zmodDef_48
  simp only [map_pow, map_mul, prime_le_lem_14] at hR
  have hR' := (sq_eq_sq₀ (mul_nonneg (prime_ne_zero_lem_26 _ _) (prime_ne_zero_lem_26 _ _))
    (mul_nonneg (mul_nonneg (prime_ne_zero_lem_26 _ _) (prime_ne_zero_lem_26 _ _)) (prime_ne_zero_lem_26 _ _))).1 hR
  have h_lt_hyp_2000 : 0 < padicNormAbsPrimeDef w (X.z.val Δ) := by simpa using (primeDef_14 w).pos h_le_hyp_10234
  have h_eq_hyp_1326 := log_le_lem_1338 h_nat_deg_hyp_6 hcpos h_lt_hyp_2000 h_lt_hyp_842 (prime_ne_zero_lem_26 _ _) (prime_ne_zero_lem_26 _ _) hR'
    (h_step_hyp_24042 (f ∘ B') fun k => hf (B' k))
  refine ⟨τ, h_step_hyp_32778, fun k => ⟨(hτ k).1, artin_galois_prop_lem_3028 (hle 2 (by norm_num)) (hτ k).2⟩, ?_⟩
  have h_log_le_hyp_836 : -Real.log (padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 (D' ∘ B) τ))) ≤ Real.log (G (G g) : ℝ) := by
    have h := Real.log_nonneg core_arithmetic_eq_lem_3242
    rw [Real.log_mul h_lt_hyp_1764.ne' h_lt_hyp_842.ne'] at h
    linarith
  have h_log_hyp_578 : Real.log (G (G g) : ℝ) ≤ G (G g) :=
    (Real.log_le_sub_one_of_pos h_lt_hyp_1764).trans (by linarith)
  have h_le_hyp_9860 : (G (G g) : ℝ) + G (G g) ≤ G' g := by
    exact_mod_cast (hG.log_le_lem_14 (i := 2) (b := g) le_rfl le_rfl).trans (hle 3 (by norm_num))
  unfold IsLogPrimeExistsPred2
  rcases w with _ | q
  · simp only [Option.elim]
    linarith
  · simp only [Option.elim]
    have polynomial_rings_eq_lem_774 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hI : (if ∃ k, padicNormAbsPrimeDef (some q) (X.z.val (τ k)) ≠ 1 then Real.log (q : ℕ) else 0) ≤
        Real.log (q : ℕ) := by
      split_ifs <;> linarith
    have h_step_hyp_4904 : 0 ≤ (if q ∈ E then Real.log (q : ℕ) else 0) := by split_ifs <;> linarith
    have h_ne_zero_hyp_1506 : 0 ≤ (if (q : ℕ) ≤ G' g then (G' g : ℝ) else 0) := by split_ifs <;> positivity
    by_cases hqs : (q : ℕ) ≤ G (G g)
    · simp only [hqs.trans (hle 2 (by norm_num)), ↓reduceIte]
      have : Real.log (q : ℕ) ≤ Real.log (G (G g) : ℝ) :=
        Real.log_le_log (by exact_mod_cast q.2.pos) (by exact_mod_cast hqs)
      linarith
    · obtain ⟨h_step_hyp_38614, hunit⟩ := h_diff_hyp_96 q rfl (by omega)
      have h_diff_hyp_84 : 0 ≤ Real.log (padicNormAbsPrimeDef (some q) (X.z.val (abelianHeightsDef_608 (D' ∘ B) τ))) := Real.log_nonneg h_step_hyp_38614
      by_cases h_ne_zero_hyp_1862 : q ∈ E
      · have : (if q ∈ E then Real.log (q : ℕ) else 0) = Real.log (q : ℕ) := by simp [h_ne_zero_hyp_1862]
        linarith
      · have hfu : ∀ i, padicNormAbsPrimeDef (some q) (X.z.val (f i)) = 1 := fun i => (hf i).2 q rfl h_ne_zero_hyp_1862
        rcases hunit hfu with h | h
        · have h' := Real.log_le_log (by exact_mod_cast q.2.pos) (witt_subspace_le_of_prime_lem h)
          linarith
        · have : (if ∃ k, padicNormAbsPrimeDef (some q) (X.z.val (τ k)) ≠ 1 then Real.log (q : ℕ) else 0) = 0 :=
            by simp [h]
          linarith

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
