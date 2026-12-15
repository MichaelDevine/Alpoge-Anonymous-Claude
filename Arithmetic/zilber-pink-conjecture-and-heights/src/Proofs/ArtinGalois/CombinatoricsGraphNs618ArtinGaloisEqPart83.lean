module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbelianHeights2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart54
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixProdMatrix
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart63
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLe990

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

namespace ArtinGaloisNs1634

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem artin_galois_eq_lem_9220 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (ConvexMeasureNs2026.matrixDef_770 x e).map φ = ConvexMeasureNs2026.matrixDef_770 (φ x.1, φ x.2) e := by
  ext i j
  simp [ConvexMeasureNs2026.matrixDef_770, map_mul, map_pow]

theorem artin_galois_le_of_matrix_lem_4 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (A B : M.Sub ι) : ConvexMeasureNs2062.rel (A.map t) (B.map t) ≤ ConvexMeasureNs2062.rel A B := by
  rw [← ConvexMeasureNs826.core_arithmetic_eq_lem_10086, ← ConvexMeasureNs826.core_arithmetic_eq_lem_10086]
  exact ENNReal.toReal_mono (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _) (CoreArithmeticNs3730.convex_measure_le_of_mono_lem _ t A B)

theorem convex_measure_eq_lem_1596 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (p : CoreArithmeticNs226 L) {E₁ E₂ : ConvexMeasureNs2026.Data2 (h.A.res p.1.P).M k}
    (h₁ : E.ArtinGaloisNs1788 p E₁) (h₂ : E.ArtinGaloisNs1788 p E₂) : E₁ = E₂ := by
  rcases E₁ with ⟨g, dt, ap, z, R, it⟩
  rcases E₂ with ⟨g', h_step_hyp_5832, ap', z', R', it'⟩
  obtain ⟨hg1, matrix_linear_eq_lem_13028, hR1⟩ := h₁
  obtain ⟨hg2, hz2, h_le_hyp_668⟩ := h₂
  have e1 : g = g' := funext fun v => (hg1 v).trans (hg2 v).symm
  have e2 : z = z' := funext fun v => (matrix_linear_eq_lem_13028 v).trans (hz2 v).symm
  have matrix_linear_eq_lem_9940 : R = R' := hR1.trans h_le_hyp_668.symm
  subst e1 e2 matrix_linear_eq_lem_9940
  rfl

theorem artin_galois_le_lem_1646 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (q : CoreArithmeticNs226 L) (E' : ConvexMeasureNs2026.Data2 (h.A.res q.1.P).M k) (hE : E.ArtinGaloisNs1788 q E')
    (e : ℕ) : 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e) := by
  have h1 := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (h.core_arithmetic_le_of_prime_lem_86 E q E' hE e)
  rw [(h.res q).convex_measure_eq_lem_6836] at h1
  linarith

theorem artin_galois_le_lem_150 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (p : 𝓞 L × 𝓞 L) (q : CoreArithmeticNs226 L) (e : ℕ) :
    ((h.res q).red (E.matrix_linear_le_lem_2438 e e)).map (ConvexMeasureNs2026.matrixDef_770 (q.1.ι p.1, q.1.ι p.2) e) ≤
      (h.res q).red ((E.matrix_linear_le_lem_2438 e e).map (ConvexMeasureNs2026.matrixDef_770 ((p.1 : L), (p.2 : L)) e)) := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : toF (ConvexMeasureNs2026.matrixDef_770 p e) = ConvexMeasureNs2026.matrixDef_770 ((p.1 : L), (p.2 : L)) e := artin_galois_eq_lem_9220 _ p e
  have h_step_hyp_38134 : (ConvexMeasureNs2026.matrixDef_770 p e).map q.1.ι = ConvexMeasureNs2026.matrixDef_770 (q.1.ι p.1, q.1.ι p.2) e := artin_galois_eq_lem_9220 _ p e
  rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, ← h_step_hyp_38134]
  exact (h.res q).convex_measure_le_of_matrix_lem_34 _ _

theorem artin_galois_le_lem_1620 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (p : 𝓞 L × 𝓞 L) (q : CoreArithmeticNs226 L) (e : ℕ) :
    0 ≤ ConvexMeasureNs826.matrixLinearDef_900 ((E.matrix_linear_le_lem_2438 e e).map (ConvexMeasureNs2026.matrixDef_770 ((p.1 : L), (p.2 : L)) e)) -
      ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res q.1.P).M) (((h.res q).red (E.matrix_linear_le_lem_2438 e e)).map (ConvexMeasureNs2026.matrixDef_770 (q.1.ι p.1, q.1.ι p.2) e)) := by
  have h1 := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (artin_galois_le_lem_150 h E p q e)
  rw [(h.res q).convex_measure_eq_lem_6836] at h1
  linarith

theorem cont_le_lem_22 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (p : 𝓞 L × 𝓞 L) (hp : p ≠ 0) (q : CoreArithmeticNs226 L)
    (E' : ConvexMeasureNs2026.Data2 (h.A.res q.1.P).M k) (hE : E.ArtinGaloisNs1788 q E') (hq : (q.1.ι p.1, q.1.ι p.2) ≠ 0) (e : ℕ) :
    ConvexMeasureNs2062.convexMeasureDef_34 ((h.res q).red ((E.matrix_linear_le_lem_2438 e e).map (ConvexMeasureNs2026.matrixDef_770 ((p.1 : L), (p.2 : L)) e)))
        ((E'.matrix_linear_le_lem_2438 e e).map (ConvexMeasureNs2026.matrixDef_770 (q.1.ι p.1, q.1.ι p.2) e)) ≤
      2 * ((ConvexMeasureNs826.matrixLinearDef_900 ((E.matrix_linear_le_lem_2438 e e).map (ConvexMeasureNs2026.matrixDef_770 ((p.1 : L), (p.2 : L)) e)) -
        ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res q.1.P).M) (((h.res q).red (E.matrix_linear_le_lem_2438 e e)).map (ConvexMeasureNs2026.matrixDef_770 (q.1.ι p.1, q.1.ι p.2) e))) +
        ConvexMeasureNs2062.rel ((h.res q).red (E.matrix_linear_le_lem_2438 e e)) (E'.matrix_linear_le_lem_2438 e e)) +
      (ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e)) := by
  have hxa := artin_galois_le_lem_150 h E p q e
  set a := (h.res q).red ((E.matrix_linear_le_lem_2438 e e).map (ConvexMeasureNs2026.matrixDef_770 ((p.1 : L), (p.2 : L)) e)) with ha
  set b := (E'.matrix_linear_le_lem_2438 e e).map (ConvexMeasureNs2026.matrixDef_770 (q.1.ι p.1, q.1.ι p.2) e) with hb
  set x := ((h.res q).red (E.matrix_linear_le_lem_2438 e e)).map (ConvexMeasureNs2026.matrixDef_770 (q.1.ι p.1, q.1.ι p.2) e) with hx
  have hla : ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res q.1.P).M) a =
      ConvexMeasureNs826.matrixLinearDef_900 ((E.matrix_linear_le_lem_2438 e e).map (ConvexMeasureNs2026.matrixDef_770 ((p.1 : L), (p.2 : L)) e)) := (h.res q).convex_measure_eq_lem_6836 _
  have hp' : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have h1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have h2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    have h_eq_hyp_8490 : p.1 = 0 := by exact_mod_cast h1
    have h2' : p.2 = 0 := by exact_mod_cast h2
    exact Prod.ext h_eq_hyp_8490 h2'
  have h_step_hyp_28514 : ConvexMeasureNs826.matrixLinearDef_900 ((E.matrix_linear_le_lem_2438 e e).map (ConvexMeasureNs2026.matrixDef_770 ((p.1 : L), (p.2 : L)) e)) = E.rho e := by
    rw [← E.matrix_linear_eq_lem_7538 e hp', ConvexMeasureNs2026.MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp', E.matrix_linear_eq_lem_7864]
  have h_step_hyp_7640 : ConvexMeasureNs826.matrixLinearDef_900 b = E'.rho e := by
    rw [hb, ← E'.matrix_linear_eq_lem_7538 e hq, ConvexMeasureNs2026.MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hq, E'.matrix_linear_eq_lem_7864]
  have h_prime_hyp_2 : ConvexMeasureNs2062.rel a b ≤ ConvexMeasureNs2062.rel a x + ConvexMeasureNs2062.rel x b := ConvexMeasureNs2062.convex_measure_le_lem_2974 _ _ _
  have hax : ConvexMeasureNs2062.rel a x = ConvexMeasureNs826.matrixLinearDef_900 a - ConvexMeasureNs826.matrixLinearDef_900 x := by
    rw [ConvexMeasureNs2062.convex_measure_eq_zero_lem_872, sup_eq_left.2 hxa, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920]
  have hxb : ConvexMeasureNs2062.rel x b ≤ ConvexMeasureNs2062.rel ((h.res q).red (E.matrix_linear_le_lem_2438 e e)) (E'.matrix_linear_le_lem_2438 e e) :=
    artin_galois_le_of_matrix_lem_4 _ _ _
  have hd : ConvexMeasureNs2062.convexMeasureDef_34 a b = 2 * ConvexMeasureNs2062.rel a b + (ConvexMeasureNs826.matrixLinearDef_900 b - ConvexMeasureNs826.matrixLinearDef_900 a) := by
    have core_arithmetic_eq_lem_15176 := ConvexMeasureNs2062.abs_le_lem_1380 a b
    rw [ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920] at core_arithmetic_eq_lem_15176
    rw [ConvexMeasureNs2062.convex_measure_le_lem_906]
    linarith
  have hg1 := artin_galois_le_lem_1646 h E q E' hE (e - 1)
  have h_step_hyp_45502 : E'.rho e - E.rho e ≤ ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e) := by
    unfold ConvexMeasureNs2026.Data2.rho
    linarith
  rw [hd]
  linarith

end ArtinGaloisNs1634

namespace ArtinGaloisNs1634

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem log_sum_le_lem_174 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (c : ℝ) :
    2 * (E.PolynomialRingsNs1248 : ℝ) * (∑ v, h.height_2 (E.z v) + c * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) ≤
      logSumDef_24 h (2 + 2 * max c 0) E 1 := by
  have hS := log_sum_le_lem_48 h E
  have hΛ := log_le_lem_1036 h E
  have hm : 0 ≤ max c 0 := le_max_right _ _
  have abs_eq_lem_1044 : c ≤ max c 0 := le_max_left _ _
  have hr : (0 : ℝ) ≤ E.PolynomialRingsNs1248 := Nat.cast_nonneg _
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  rw [artin_galois_eq_lem_10340]
  unfold abelianHeightsDef_2
  simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
  set S := ∑ v, h.height_2 (E.z v)
  set r : ℝ := (E.PolynomialRingsNs1248 : ℝ)
  set Λ := Real.log (2 * E.H * (r + 1))
  rcases eq_or_lt_of_le hr with h0 | hpos
  · have hR : 0 ≤ (2 + 2 * max c 0) * (r + 1) * (S + (r + 1) ^ 2 * Λ) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (add_nonneg hS (mul_nonneg (sq_nonneg _) hΛ))
    have hL : 2 * r * (S + c * r ^ 2 * Real.log (2 * E.H * r)) = 0 := by rw [← h0]; ring
    rw [hL]
    exact hR
  · have h1 : (1 : ℝ) ≤ r := by
      have h3 : (1 : ℕ) ≤ E.PolynomialRingsNs1248 := by
        rcases Nat.eq_zero_or_pos E.PolynomialRingsNs1248 with h' | h'
        · exfalso
          have h4 : r = 0 := by simp only [r, h', Nat.cast_zero]
          linarith
        · exact h'
      have h2 : ((1 : ℕ) : ℝ) ≤ (E.PolynomialRingsNs1248 : ℝ) := Nat.cast_le.2 h3
      simpa [r] using h2
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (2 * E.H * r) := Real.log_nonneg (by nlinarith)
    have hl : Real.log (2 * E.H * r) ≤ Λ := Real.log_le_log (by positivity) (by nlinarith)
    have hA : c * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * ((r + 1) ^ 2 * Λ) := by
      have e1 : c * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * r ^ 2 * Real.log (2 * E.H * r) := by
        have : 0 ≤ r ^ 2 * Real.log (2 * E.H * r) := mul_nonneg (sq_nonneg _) h_ne_zero_hyp_608
        nlinarith
      have e2 : r ^ 2 * Real.log (2 * E.H * r) ≤ (r + 1) ^ 2 * Λ := by
        have : r ^ 2 ≤ (r + 1) ^ 2 := by nlinarith
        exact mul_le_mul this hl h_ne_zero_hyp_608 (by positivity)
      have matrix_linear_eq_lem_9940 : max c 0 * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * ((r + 1) ^ 2 * Λ) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left e2 hm
      linarith
    have hB : S + c * r ^ 2 * Real.log (2 * E.H * r) ≤ (1 + max c 0) * (S + (r + 1) ^ 2 * Λ) := by
      have : 0 ≤ (r + 1) ^ 2 * Λ := mul_nonneg (sq_nonneg _) hΛ
      nlinarith
    have hB0 : 0 ≤ (1 + max c 0) * (S + (r + 1) ^ 2 * Λ) :=
      mul_nonneg (by linarith) (add_nonneg hS (mul_nonneg (sq_nonneg _) hΛ))
    calc 2 * r * (S + c * r ^ 2 * Real.log (2 * E.H * r))
        ≤ 2 * r * ((1 + max c 0) * (S + (r + 1) ^ 2 * Λ)) := by
          apply mul_le_mul_of_nonneg_left hB; positivity
      _ ≤ 2 * (r + 1) * ((1 + max c 0) * (S + (r + 1) ^ 2 * Λ)) := by nlinarith
      _ = (2 + 2 * max c 0) * (r + 1) * (S + (r + 1) ^ 2 * Λ) := by ring

end ArtinGaloisNs1634

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

open ArtinGaloisNs1634 in
theorem core_arithmetic_le_lem_4212 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ArtinGaloisNs1830 k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∃ ε : ℕ → CoreArithmeticNs226 L → ℝ, ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.PolynomialRingsNs1248 → (∀ q, 0 ≤ ε e q) ∧
      (∀ s : Finset (CoreArithmeticNs226 L), ∑ q ∈ s, ε e q * h.galoisLogCardDef q ≤ logSumDef_24 h c E Hp) ∧
      ∀ (q : CoreArithmeticNs226 L) (E' : ConvexMeasureNs2026.Data2 (h.A.res q.1.P).M k), E.ArtinGaloisNs1788 q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        ConvexMeasureNs2062.convexMeasureDef_34 ((h.res q).red ((E.matrix_linear_le_lem_2438 e e).map (ConvexMeasureNs2026.matrixDef_770 ((p.1 : L), (p.2 : L)) e)))
          ((E'.matrix_linear_le_lem_2438 e e).map (ConvexMeasureNs2026.matrixDef_770 (q.1.ι p.1, q.1.ι p.2) e)) ≤ ε e q := by
  classical
  obtain ⟨c1, hc1, H1⟩ := sum_mem_lem_122 h
  obtain ⟨c2, norm_le_lem_26, H2⟩ := sum_le_lem_622 h
  obtain ⟨matrix_linear_eq_lem_12938, MatrixLinearNs1458⟩ := ArtinGaloisNs1710.sum_le_of_coprime_lem h
  have hc3 : 0 ≤ 2 + 2 * max matrix_linear_eq_lem_12938 0 := by have := le_max_right matrix_linear_eq_lem_12938 0; linarith
  refine ⟨2 * c1 + 2 * c2 + (2 + 2 * max matrix_linear_eq_lem_12938 0), by positivity, ?_⟩
  intro k E p Hp hp hHp hp1 hp2
  let ev : ℕ → CoreArithmeticNs226 L → ℝ := fun e q =>
    ConvexMeasureNs826.matrixLinearDef_900 ((E.matrix_linear_le_lem_2438 e e).map (ConvexMeasureNs2026.matrixDef_770 ((p.1 : L), (p.2 : L)) e)) -
      ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res q.1.P).M) (((h.res q).red (E.matrix_linear_le_lem_2438 e e)).map (ConvexMeasureNs2026.matrixDef_770 (q.1.ι p.1, q.1.ι p.2) e))
  let G : ℕ → CoreArithmeticNs226 L → ℝ := fun e =>
    if he : 1 ≤ e ∧ e ≤ 2 * E.PolynomialRingsNs1248 then Classical.choose (H2 E e he.1 he.2) else fun _ => 0
  let X : CoreArithmeticNs226 L → ℝ := fun q =>
    if hx : ∃ E' : ConvexMeasureNs2026.Data2 (h.A.res q.1.P).M k, E.ArtinGaloisNs1788 q E' then
      ∑ e ∈ Finset.Icc 1 (2 * E.PolynomialRingsNs1248), (ConvexMeasureNs826.matrixLinearDef_900 (hx.choose.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e)) else 0
  have h_step_hyp_61424 : ∀ q, 0 ≤ X q := fun q => by
    simp only [X]
    split_ifs with hx
    · exact Finset.sum_nonneg fun e _ => artin_galois_le_lem_1646 h E q _ hx.choose_spec e
    · exact le_rfl
  have h_step_hyp_50022 : ∀ s : Finset (CoreArithmeticNs226 L), ∑ q ∈ s, X q * h.galoisLogCardDef q ≤ logSumDef_24 h (2 + 2 * max matrix_linear_eq_lem_12938 0) E 1 := fun s => by
    have hs : ∑ q ∈ s, X q * h.galoisLogCardDef q =
        ∑ q ∈ s.filter (fun q => ∃ E' : ConvexMeasureNs2026.Data2 (h.A.res q.1.P).M k, E.ArtinGaloisNs1788 q E'), X q * h.galoisLogCardDef q := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with hx
      · rfl
      · simp [X, hx]
    rw [hs]
    refine (MatrixLinearNs1458 E _ X fun q hq => ?_).trans (log_sum_le_lem_174 h E matrix_linear_eq_lem_12938)
    have hx := (Finset.mem_filter.1 hq).2
    exact ⟨hx.choose, hx.choose_spec, by simp only [X, dif_pos hx]⟩
  refine ⟨fun e q => 2 * (ev e q + G e q) + X q, ?_⟩
  intro e he1 matrix_linear_eq_lem_6442
  have hG : G e = Classical.choose (H2 E e he1 matrix_linear_eq_lem_6442) := by simp only [G, dif_pos (And.intro he1 matrix_linear_eq_lem_6442)]
  have h_le_hyp_6126 := Classical.choose_spec (H2 E e he1 matrix_linear_eq_lem_6442)
  rw [← hG] at h_le_hyp_6126
  obtain ⟨h_ne_zero_hyp_1506, h_step_hyp_29896, h_le_hyp_14222⟩ := h_le_hyp_6126
  refine ⟨fun q => ?_, fun s => ?_, fun q E' hE hq => ?_⟩
  · have := artin_galois_le_lem_1620 h E p q e
    have := h_ne_zero_hyp_1506 q
    have := h_step_hyp_61424 q
    simp only [ev] at *
    linarith
  · have h1 := H1 E p Hp hp hHp hp1 hp2 e he1 matrix_linear_eq_lem_6442 s
    have h2 := h_step_hyp_29896 s
    have h3 := h_step_hyp_50022 s
    have hb1 := artin_galois_le_lem_254 h norm_le_lem_26 E hHp
    have h_mem_hyp_4052 := artin_galois_le_lem_254 h hc3 E hHp
    have hsplit : ∑ q ∈ s, (2 * (ev e q + G e q) + X q) * h.galoisLogCardDef q =
        2 * ∑ q ∈ s, ev e q * h.galoisLogCardDef q + 2 * ∑ q ∈ s, G e q * h.galoisLogCardDef q + ∑ q ∈ s, X q * h.galoisLogCardDef q := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]
    have h_eq_hyp_4688 : logSumDef_24 h (2 * c1 + 2 * c2 + (2 + 2 * max matrix_linear_eq_lem_12938 0)) E Hp =
        2 * logSumDef_24 h c1 E Hp + 2 * logSumDef_24 h c2 E Hp + logSumDef_24 h (2 + 2 * max matrix_linear_eq_lem_12938 0) E Hp := by
      simp only [artin_galois_eq_lem_10340]; ring
    rw [h_eq_hyp_4688]
    simp only [ev] at h1 ⊢
    linarith
  · have hd := cont_le_lem_22 h E p hp q E' hE hq e
    have hrel := h_le_hyp_14222 q E' hE
    have h_step_hyp_62548 : ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e) ≤ X q := by
      have hx : ∃ E'' : ConvexMeasureNs2026.Data2 (h.A.res q.1.P).M k, E.ArtinGaloisNs1788 q E'' := ⟨E', hE⟩
      have hu : hx.choose = E' := convex_measure_eq_lem_1596 h E q hx.choose_spec hE
      simp only [X, dif_pos hx, hu]
      exact Finset.single_le_sum (f := fun e => ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e))
        (fun e _ => artin_galois_le_lem_1646 h E q E' hE e) (Finset.mem_Icc.2 ⟨he1, matrix_linear_eq_lem_6442⟩)
    simp only [ev]
    linarith

end AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436
