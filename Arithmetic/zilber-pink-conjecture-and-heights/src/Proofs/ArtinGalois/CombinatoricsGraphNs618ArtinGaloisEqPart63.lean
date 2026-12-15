module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.CoreArithmetic.FieldMatrixMatrixLt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart86
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart95
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLe990
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370

namespace ConvexMeasureReductionNs
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem artin_galois_eq_lem_8422 (p : CoreArithmeticNs226 L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    (h.res p).red S = h.primeDef_242 p.1.ι S :=
  h.artin_galois_eq_lem_5446 p S

theorem prime_le_lem_18 (p : CoreArithmeticNs226 L) (y : h.W.M.F) (a : ℝ) : (h.primeDef_126 p y).step a = (h.res p).red (y.step a) := by
  simp only [ConvexMeasureReductionNs.primeDef_126, CoreArithmeticNs2216.primeDef_126, FilteredRingGrading.convex_measure_eq_lem_466]

theorem artin_galois_le_of_prime_lem_38 {J : Type} [Fintype J] [DecidableEq J] (P : Nat.Primes) (ι : 𝓞 L →+* PrimeZmodPrimeStruct P)
    (A : J → h.W.M.Sub Unit) : h.primeDef_242 ι (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem A) ≤ ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun j => h.primeDef_242 ι (A j) := by
  unfold ConvexMeasureNs2026.sum_eq_of_has_deriv_lem
  refine le_iInf fun j => (h.artin_galois_le_lem_974 ι (iInf_le _ j)).trans ?_
  have h4 := h.artin_galois_le_of_matrix_lem_2 ι (fun (_ : Unit) (i : J) => if i = j then (1 : 𝓞 L) else 0) (⊤ : h.W.M.Sub J) (A j)
  rw [top_inf_eq] at h4
  convert h4.trans inf_le_right using 3
  · congr 1
    ext a b
    by_cases hb : b = j <;> simp [hb, toF, Matrix.map, Matrix.of_apply]
  · congr 1
    ext a b
    by_cases hb : b = j <;> simp [hb, Matrix.map, Matrix.of_apply]

theorem artin_galois_eq_lem_3576 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (p : CoreArithmeticNs226 L) {E₁ E₂ : ConvexMeasureNs2026.Data2 (h.A.res p.1.P).M k}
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

theorem abs_sum_mem_lem_24 (n : ℕ) (f : ℕ → ℝ) : ∑ e ∈ Finset.Icc 1 n, f e = ∑ e ∈ Finset.range n, f (e + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih, Finset.sum_Icc_succ_top (by omega)]

def IsSumLePred72 {k : ℕ} {K : Type} [Field K] {M' : ConvexMeasureNs826.{0} K} (E : h.ArtinGaloisNs1830 k) (E' : ConvexMeasureNs2026.Data2 M' k) : ℝ :=
  ∑ e ∈ Finset.Icc 1 (2 * E.PolynomialRingsNs1248), (ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e))

variable {k : ℕ} (E : h.ArtinGaloisNs1830 k) (p : CoreArithmeticNs226 L) (E' : ConvexMeasureNs2026.Data2 (h.A.res p.1.P).M k)

theorem core_arithmetic_le_of_prime_lem_86 (hE : E.ArtinGaloisNs1788 p E') (e : ℕ) : (h.res p).red (E.polynomialRingsDef_1168 e) ≤ E'.polynomialRingsDef_1168 e := by
  obtain ⟨hg, hz, hR⟩ := hE
  have h1 : E.polynomialRingsDef_1168 e = (CoreArithmeticFieldNs48.lam E.z E.R).tensorLiouvilleDef_10 ((IsMatrixMatrixLtPred2 E.submoduleZmodDef_2 E.R e).map (algebraMap (𝓞 L) L)) :=
    core_arithmetic_eq_of_matrix_det_lem_38 (algebraMap (𝓞 L) L) E.toData2 E.submoduleZmodDef_2 E.cast E.one e
  have h2 : E'.polynomialRingsDef_1168 e = (CoreArithmeticFieldNs48.lam E'.z E'.R).tensorLiouvilleDef_10 ((IsMatrixMatrixLtPred2 E.submoduleZmodDef_2 E'.R e).map p.1.ι) :=
    core_arithmetic_eq_of_matrix_det_lem_38 p.1.ι E' E.submoduleZmodDef_2 hg E.one e
  rw [hR] at h2
  rw [h1, h2, h.artin_galois_eq_lem_8422]
  have h3 := h.artin_galois_le_of_matrix_lem_2 p.1.ι (IsMatrixMatrixLtPred2 E.submoduleZmodDef_2 E.R e) (⊤ : h.W.M.Sub (Fin e)) (CoreArithmeticFieldNs48.lam E.z E.R)
  rw [top_inf_eq] at h3
  refine h3.trans (inf_le_right.trans (CoreArithmeticNs170.Sub.matrix_le_lem_8 _ ?_))
  refine (h.artin_galois_le_of_prime_lem_38 p.1.P p.1.ι _).trans (le_of_eq ?_)
  unfold CoreArithmeticFieldNs48.lam
  congr 1
  funext i
  rw [← h.artin_galois_eq_lem_8422, ← h.prime_le_lem_18, hz]

theorem artin_galois_le_lem_2560 (hE : E.ArtinGaloisNs1788 p E') : 0 ≤ h.IsSumLePred72 E E' := by
  unfold IsSumLePred72
  refine Finset.sum_nonneg fun e _ => sub_nonneg.2 ?_
  have h1 := ConvexMeasureNs826.core_arithmetic_le_lem_1328 (h.core_arithmetic_le_of_prime_lem_86 E p E' hE e)
  rwa [(h.res p).convex_measure_eq_lem_6836] at h1

theorem artin_galois_eq_lem_1196 (hE : E.ArtinGaloisNs1788 p E') (q : L × L) (q' : PrimeZmodPrimeStruct p.1.P × PrimeZmodPrimeStruct p.1.P) (hq : q ≠ 0) (hq' : q' ≠ 0) :
    norm_integral_eq_of_measurable_lem ((E'.h (h.A.res p.1.P).mass).convex_measure_eq_lem_120 q') ^ 2 = norm_integral_eq_of_measurable_lem ((E.h h.W.mass).convex_measure_eq_lem_120 q) ^ 2 + 2 * h.IsSumLePred72 E E' := by
  obtain ⟨hg, hz, hR⟩ := hE
  have h_eq_hyp_1778 : E'.PolynomialRingsNs1248 = E.PolynomialRingsNs1248 := by unfold ConvexMeasureNs2026.Data2.PolynomialRingsNs1248; rw [hR]
  have s1 := ConvexMeasureNs2026.Data2.sum_mem_lem_1246 E' hq'
  have s2 := ConvexMeasureNs2026.Data2.sum_mem_lem_1246 E.toData2 hq
  have hm : ∀ v, (E'.z v).integrable_integral_eq_of_tendsto_lem = (E.z v).integrable_integral_eq_of_tendsto_lem := fun v => by rw [hz v]; exact (h.convex_measure_eq_lem_1674 p _).1
  have m1 : (h.A.res p.1.P).M.mass_2 = 1 := (h.A.res p.1.P).mass
  have log_sum_prod_exists_lem : h.W.M.mass_2 = 1 := h.W.mass
  simp only [hm, h_eq_hyp_1778, m1] at s1
  rw [log_sum_prod_exists_lem] at s2
  rw [IsSumLePred72, abs_sum_mem_lem_24, Finset.sum_sub_distrib, s1, s2]
  simp only [ConvexMeasureNs2026.Data2.h]
  ring

theorem artin_galois_eq_lem_3656 : ∃ c : ℝ, ∀ artinGaloisDef_1328 ≥ c, h.IsLogSumExistsPred2 artinGaloisDef_1328 := by
  classical
  obtain ⟨c, hc⟩ := ArtinGaloisNs1710.sum_le_of_coprime_lem h
  refine ⟨max c 0, fun artinGaloisDef_1328 prop_fld_2202 k E => ?_⟩
  let ex : CoreArithmeticNs226 L → ℝ := fun p =>
    if hx : ∃ E' : ConvexMeasureNs2026.Data2 (h.A.res p.1.P).M k, E.ArtinGaloisNs1788 p E' then h.IsSumLePred72 E hx.choose else 0
  have hex : ∀ p (E' : ConvexMeasureNs2026.Data2 (h.A.res p.1.P).M k), E.ArtinGaloisNs1788 p E' → ex p = h.IsSumLePred72 E E' := by
    intro p E' hE
    have hx : ∃ E'' : ConvexMeasureNs2026.Data2 (h.A.res p.1.P).M k, E.ArtinGaloisNs1788 p E'' := ⟨E', hE⟩
    simp only [ex, dif_pos hx]
    rw [h.artin_galois_eq_lem_3576 E p hx.choose_spec hE]
  refine ⟨ex, fun p => ?_, fun s => ?_, fun p E' hE => ⟨fun q q' hq hq' => ?_, fun q hq => ?_⟩⟩
  · simp only [ex]
    split_ifs with hx
    · exact h.artin_galois_le_lem_2560 E p _ hx.choose_spec
    · exact le_rfl
  · have hsub : ∑ p ∈ s, ex p * h.galoisLogCardDef p =
        ∑ p ∈ s.filter (fun p => ∃ E' : ConvexMeasureNs2026.Data2 (h.A.res p.1.P).M k, E.ArtinGaloisNs1788 p E'), ex p * h.galoisLogCardDef p := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hx
      · rfl
      · simp [ex, dif_neg hx]
    rw [hsub]
    refine (hc E _ ex fun p hp => ?_).trans ?_
    · have hx := (Finset.mem_filter.1 hp).2
      exact ⟨hx.choose, hx.choose_spec, by simp only [ex, dif_pos hx]; rfl⟩
    · have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (2 * E.H * E.PolynomialRingsNs1248) := by
        rcases Nat.eq_zero_or_pos E.PolynomialRingsNs1248 with h0 | h0
        · simp [h0]
        · apply Real.log_nonneg
          have e1 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
          have e2 : (1 : ℝ) ≤ E.PolynomialRingsNs1248 := by exact_mod_cast h0
          nlinarith
      have hcc : c ≤ artinGaloisDef_1328 := le_trans (le_max_left _ _) prop_fld_2202
      have key : c * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ artinGaloisDef_1328 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc (by positivity)) diff_on_diff_exists_lem_8
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [hex p E' hE]
    exact h.artin_galois_eq_lem_1196 E p E' hE q q' hq hq'
  · rw [hex p E' hE]
    exact ArtinGaloisNs2268.sum_le_lem_678 h E p E' hE q hq

end ConvexMeasureReductionNs

end AnalyticZeroFree.Field
