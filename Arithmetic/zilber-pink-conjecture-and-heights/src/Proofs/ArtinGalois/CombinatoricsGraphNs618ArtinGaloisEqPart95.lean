module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.CoreArithmetic.FieldMatrixMatrixLt
public import Proofs.CoreArithmetic.CoreArithmeticNs2216CoreArithmeticEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralEqIntegrablePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370

namespace ArtinGaloisNs2268
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem artin_galois_eq_lem_10482 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (ConvexMeasureNs2026.matrixDef_770 x e).map φ = ConvexMeasureNs2026.matrixDef_770 (φ x.1, φ x.2) e := by
  ext i j
  simp [ConvexMeasureNs2026.matrixDef_770, map_mul, map_pow]

theorem matrix_linear_prop_of_matrix_lem_112 {K : Type} [CommRing K] {M : ConvexMeasureNs826.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) {A B : M.Sub ι} (hAB : A ≤ B) :
    ConvexMeasureNs826.matrixLinearDef_900 (B.map t) - ConvexMeasureNs826.matrixLinearDef_900 (A.map t) ≤ ConvexMeasureNs826.matrixLinearDef_900 B - ConvexMeasureNs826.matrixLinearDef_900 A := by
  have hA := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 t A
  have hB := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 t B
  have hK : ConvexMeasureNs826.matrixLinearDef_900 (A ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) ≤ ConvexMeasureNs826.matrixLinearDef_900 (B ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) :=
    ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (inf_le_inf_right _ hAB)
  linarith

theorem convex_measure_eq_zero_lem_900 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (p : CoreArithmeticNs226 L) (E' : ConvexMeasureNs2026.Data2 (h.A.res p.1.P).M k)
    (hE : E.ArtinGaloisNs1788 p E') (q : 𝓞 L × 𝓞 L) (hq : E'.MatrixLinearNs2764 (p.1.ι q.1, p.1.ι q.2)) :
    E.MatrixLinearNs2764 ((q.1 : L), (q.2 : L)) := by
  obtain ⟨h0, core_arithmetic_eq_lem_15176⟩ := hq
  refine ⟨fun h' => h0 ?_, fun v abs_sum_le_lem_246 => core_arithmetic_eq_lem_15176 v ?_⟩
  · have h1 : (q.1 : L) = 0 := congrArg Prod.fst h'
    have h2 : (q.2 : L) = 0 := congrArg Prod.snd h'
    have h_eq_hyp_8490 : q.1 = 0 := by exact_mod_cast h1
    have h2' : q.2 = 0 := by exact_mod_cast h2
    simp [h_eq_hyp_8490, h2']
  · have hc : (((E.submoduleZmodDef_2 v 0 0 * q.1 + E.submoduleZmodDef_2 v 0 1 * q.2 : 𝓞 L)) : L) = 0 := by
      have := abs_sum_le_lem_246
      simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, E.cast v, toF, Matrix.map_apply] at this
      push_cast
      exact this
    have hz : E.submoduleZmodDef_2 v 0 0 * q.1 + E.submoduleZmodDef_2 v 0 1 * q.2 = 0 := by exact_mod_cast hc
    have := congrArg p.1.ι hz
    simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, hE.1 v, Matrix.map_apply]
    simpa [map_add, map_mul] using this

theorem convex_measure_le_lem_842 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (p : CoreArithmeticNs226 L) (E' : ConvexMeasureNs2026.Data2 (h.A.res p.1.P).M k)
    (hE : E.ArtinGaloisNs1788 p E') (q : 𝓞 L × 𝓞 L) (n : ℕ) :
    ConvexMeasureNs2062.rel ((E'.polynomialRingsDef_1168 n).map (ConvexMeasureNs2026.matrixDef_770 (p.1.ι q.1, p.1.ι q.2) n))
        ((h.res p).red ((E.polynomialRingsDef_1168 n).map (ConvexMeasureNs2026.matrixDef_770 ((q.1 : L), (q.2 : L)) n))) ≤
      ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 n) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 n) := by
  have val_fld_4140 : (h.res p).red (CoreArithmeticFieldNs48.lam E.z E.R) = CoreArithmeticFieldNs48.lam E'.z E.R := by
    simp only [CoreArithmeticFieldNs48.lam, CoreArithmeticNs2216.witt_subspace_eq_lem_1636]
    congr 1
    funext i
    rw [hE.2.1]
    simp only [ConvexMeasureReductionNs.primeDef_126, CoreArithmeticNs2216.primeDef_126, FilteredRingGrading.convex_measure_eq_lem_466]
  have hΓ := core_arithmetic_eq_of_matrix_det_lem_38 (algebraMap (𝓞 L) L) E.toData2 E.submoduleZmodDef_2 (fun v => E.cast v) E.one n
  have h_step_hyp_63162 := core_arithmetic_eq_of_matrix_det_lem_38 p.1.ι E' E.submoduleZmodDef_2 hE.1 E.one n
  rw [hE.2.2] at h_step_hyp_63162
  have h_step_hyp_26672 : (h.res p).red (E.polynomialRingsDef_1168 n) ≤ E'.polynomialRingsDef_1168 n := by
    rw [hΓ, h_step_hyp_63162, ← val_fld_4140]
    exact CoreArithmeticNs2216.witt_subspace_le_of_matrix_lem_26 (h.res p) _ _
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : toF (ConvexMeasureNs2026.matrixDef_770 q n) = ConvexMeasureNs2026.matrixDef_770 ((q.1 : L), (q.2 : L)) n := artin_galois_eq_lem_10482 _ q n
  have h_step_hyp_38134 : (ConvexMeasureNs2026.matrixDef_770 q n).map p.1.ι = ConvexMeasureNs2026.matrixDef_770 (p.1.ι q.1, p.1.ι q.2) n := artin_galois_eq_lem_10482 _ q n
  have hJX : ((h.res p).red (E.polynomialRingsDef_1168 n)).map (ConvexMeasureNs2026.matrixDef_770 (p.1.ι q.1, p.1.ι q.2) n) ≤
      (h.res p).red ((E.polynomialRingsDef_1168 n).map (ConvexMeasureNs2026.matrixDef_770 ((q.1 : L), (q.2 : L)) n)) := by
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, ← h_step_hyp_38134]
    exact (h.res p).convex_measure_le_of_matrix_lem_34 _ _
  have hJY : ((h.res p).red (E.polynomialRingsDef_1168 n)).map (ConvexMeasureNs2026.matrixDef_770 (p.1.ι q.1, p.1.ι q.2) n) ≤
      (E'.polynomialRingsDef_1168 n).map (ConvexMeasureNs2026.matrixDef_770 (p.1.ι q.1, p.1.ι q.2) n) := CoreArithmeticNs170.Sub.matrix_le_lem_6 _ h_step_hyp_26672
  have hlen := matrix_linear_prop_of_matrix_lem_112 (ConvexMeasureNs2026.matrixDef_770 (p.1.ι q.1, p.1.ι q.2) n) h_step_hyp_26672
  rw [(h.res p).convex_measure_eq_lem_6836] at hlen
  have hmono := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (le_inf hJY hJX)
  simp only [ConvexMeasureNs2062.rel, ConvexMeasureNs826.convex_measure_eq_lem_1920]
  linarith

theorem sum_le_lem_678 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (p : CoreArithmeticNs226 L) (E' : ConvexMeasureNs2026.Data2 (h.A.res p.1.P).M k)
    (hE : E.ArtinGaloisNs1788 p E') (q : 𝓞 L × 𝓞 L) (hq : E'.MatrixLinearNs2764 (p.1.ι q.1, p.1.ι q.2)) :
    dist (h.primeDef_126 p (E.convex_measure_eq_lem_120 ((q.1 : L), (q.2 : L)))) (E'.convex_measure_eq_lem_120 (p.1.ι q.1, p.1.ι q.2)) ^ 2 ≤
      4 * E.PolynomialRingsNs1248 * ∑ e ∈ Finset.Icc 1 (2 * E.PolynomialRingsNs1248), (ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e)) := by
  have hoff := convex_measure_eq_zero_lem_900 h E p E' hE q hq
  have h_eq_hyp_1778 : E'.PolynomialRingsNs1248 = E.PolynomialRingsNs1248 := by
    unfold ConvexMeasureNs2026.Data2.PolynomialRingsNs1248
    rw [hE.2.2]
  have hidx : ∀ a, E'.IsArtinGaloisLtPred2 a = E.IsArtinGaloisLtPred2 a := fun a => by
    unfold ConvexMeasureNs2026.Data2.IsArtinGaloisLtPred2
    rw [h_eq_hyp_1778]
  have hXs : ∀ a, (h.primeDef_126 p (E.convex_measure_eq_lem_120 ((q.1 : L), (q.2 : L)))).step a =
      (h.res p).red ((E.polynomialRingsDef_1168 (E.IsArtinGaloisLtPred2 a)).map (ConvexMeasureNs2026.matrixDef_770 ((q.1 : L), (q.2 : L)) (E.IsArtinGaloisLtPred2 a))) := fun a => by
    simp only [ConvexMeasureReductionNs.primeDef_126, CoreArithmeticNs2216.primeDef_126, FilteredRingGrading.convex_measure_eq_lem_466]
    rw [E.matrix_linear_eq_lem_7882 hoff a]
  have h_step_hyp_32108 : ∀ a, (E'.convex_measure_eq_lem_120 (p.1.ι q.1, p.1.ι q.2)).step a =
      (E'.polynomialRingsDef_1168 (E.IsArtinGaloisLtPred2 a)).map (ConvexMeasureNs2026.matrixDef_770 (p.1.ι q.1, p.1.ι q.2) (E.IsArtinGaloisLtPred2 a)) := fun a => by
    rw [E'.matrix_linear_eq_lem_7882 hq a, hidx a]
  have h_le_hyp_7008 : FilteredRingGrading.ConvexMeasureNs78 (E.convex_measure_eq_lem_120 ((q.1 : L), (q.2 : L))) E.PolynomialRingsNs1248 := by
    rw [← E.convex_measure_ne_zero_lem_170 hoff]
    exact ConvexMeasureNs2026.convex_measure_prop_lem_190 (E.convex_measure_eq_lem_882 hoff.1)
  have hWY : FilteredRingGrading.ConvexMeasureNs78 (E'.convex_measure_eq_lem_120 (p.1.ι q.1, p.1.ι q.2)) E.PolynomialRingsNs1248 := by
    rw [← h_eq_hyp_1778, ← E'.convex_measure_ne_zero_lem_170 hq]
    exact ConvexMeasureNs2026.convex_measure_prop_lem_190 (E'.convex_measure_eq_lem_882 hq.1)
  have h_step_hyp_1812 : ∀ a, (h.primeDef_126 p (E.convex_measure_eq_lem_120 ((q.1 : L), (q.2 : L)))).step a =
      (h.res p).red ((E.convex_measure_eq_lem_120 ((q.1 : L), (q.2 : L))).step a) := fun a => by
    simp only [ConvexMeasureReductionNs.primeDef_126, CoreArithmeticNs2216.primeDef_126, FilteredRingGrading.convex_measure_eq_lem_466]
  have h_eq_hyp_8822 : FilteredRingGrading.ConvexMeasureNs78 (h.primeDef_126 p (E.convex_measure_eq_lem_120 ((q.1 : L), (q.2 : L)))) E.PolynomialRingsNs1248 := by
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [h_step_hyp_1812, h_le_hyp_7008.low a ha, CoreArithmeticNs2216.core_arithmetic_eq_lem_9696]
    · rw [h_step_hyp_1812, h_le_hyp_7008.high a ha, CoreArithmeticNs2216.matrix_le_lem_114]
  have h_eq_hyp_8354 : (E'.convex_measure_eq_lem_120 (p.1.ι q.1, p.1.ι q.2)).integrable_integral_eq_of_tendsto_lem = (h.primeDef_126 p (E.convex_measure_eq_lem_120 ((q.1 : L), (q.2 : L)))).integrable_integral_eq_of_tendsto_lem := by
    rw [← E'.convex_measure_ne_zero_lem_170 hq, E'.sum_eq_lem_2154 hq.1]
    simp only [ConvexMeasureReductionNs.primeDef_126, CoreArithmeticNs2216.primeDef_126, FilteredRingGrading.convex_measure_eq_lem_2214]
    rw [← E.convex_measure_ne_zero_lem_170 hoff, E.sum_eq_lem_2154 hoff.1]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hE.2.1 v]
    simp only [ConvexMeasureReductionNs.primeDef_126, CoreArithmeticNs2216.primeDef_126, FilteredRingGrading.convex_measure_eq_lem_2214]
  set G : ℕ → ℝ := fun n => ConvexMeasureNs2062.rel ((E'.polynomialRingsDef_1168 n).map (ConvexMeasureNs2026.matrixDef_770 (p.1.ι q.1, p.1.ι q.2) n))
    ((h.res p).red ((E.polynomialRingsDef_1168 n).map (ConvexMeasureNs2026.matrixDef_770 ((q.1 : L), (q.2 : L)) n))) with h_step_hyp_17858
  have hG : ∀ a, ConvexMeasureNs2062.rel ((E'.convex_measure_eq_lem_120 (p.1.ι q.1, p.1.ι q.2)).step a)
      ((h.primeDef_126 p (E.convex_measure_eq_lem_120 ((q.1 : L), (q.2 : L)))).step a) = G (E.IsArtinGaloisLtPred2 a) := fun a => by
    rw [hXs, h_step_hyp_32108]
  have hint : ∫ a, ConvexMeasureNs2062.rel ((E'.convex_measure_eq_lem_120 (p.1.ι q.1, p.1.ι q.2)).step a)
      ((h.primeDef_126 p (E.convex_measure_eq_lem_120 ((q.1 : L), (q.2 : L)))).step a) =
      1 * ∑ i ∈ Finset.Ioc (-(E.PolynomialRingsNs1248 : ℤ)) E.PolynomialRingsNs1248, G (E.IsArtinGaloisLtPred2 ((i : ℝ) * 1)) := by
    rw [sum_integral_mem_lem_2 one_pos (r := E.PolynomialRingsNs1248)]
    · simp only [hG]
    · intro a
      rw [hG, hG]
      congr 1
      unfold ConvexMeasureNs2026.Data2.IsArtinGaloisLtPred2
      simp [Int.ceil_intCast]
    · intro a ha
      have ha' : a ≤ -(E.PolynomialRingsNs1248 : ℝ) := by linarith
      rw [hWY.low a ha', h_eq_hyp_8822.low a ha']
      simp [ConvexMeasureNs2062.rel]
    · intro a ha
      have ha' : a > (E.PolynomialRingsNs1248 : ℝ) := by linarith
      rw [hWY.high a ha']
      simp [ConvexMeasureNs2062.rel]
  have h_step_hyp_28158 : ∀ i : ℤ, E.IsArtinGaloisLtPred2 ((i : ℝ) * 1) = ((E.PolynomialRingsNs1248 : ℤ) - i + 1).toNat := fun i => by
    unfold ConvexMeasureNs2026.Data2.IsArtinGaloisLtPred2
    simp [Int.ceil_intCast]
  have hsum : ∑ i ∈ Finset.Ioc (-(E.PolynomialRingsNs1248 : ℤ)) E.PolynomialRingsNs1248, G (E.IsArtinGaloisLtPred2 ((i : ℝ) * 1)) ≤
      ∑ e ∈ Finset.Icc 1 (2 * E.PolynomialRingsNs1248), (ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e)) := by
    calc ∑ i ∈ Finset.Ioc (-(E.PolynomialRingsNs1248 : ℤ)) E.PolynomialRingsNs1248, G (E.IsArtinGaloisLtPred2 ((i : ℝ) * 1))
        ≤ ∑ i ∈ Finset.Ioc (-(E.PolynomialRingsNs1248 : ℤ)) E.PolynomialRingsNs1248, (ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 ((E.PolynomialRingsNs1248 : ℤ) - i + 1).toNat) -
            ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 ((E.PolynomialRingsNs1248 : ℤ) - i + 1).toNat)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [h_step_hyp_28158]
          exact convex_measure_le_lem_842 h E p E' hE q _
      _ = ∑ e ∈ Finset.Icc 1 (2 * E.PolynomialRingsNs1248), (ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e)) := by
          refine Finset.sum_nbij' (fun i => ((E.PolynomialRingsNs1248 : ℤ) - i + 1).toNat) (fun e => (E.PolynomialRingsNs1248 : ℤ) + 1 - e)
            ?_ ?_ ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_coe] at hi ⊢
            omega
          · intro e he
            simp only [Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_coe] at he ⊢
            omega
          · intro i hi
            simp only [Finset.mem_Ioc, Finset.mem_coe] at hi
            omega
          · intro e he
            simp only [Finset.mem_Icc, Finset.mem_coe] at he
            omega
          · intro i _
            rfl
  have h_step_hyp_53190 : (0 : ℝ) ≤ E.PolynomialRingsNs1248 := Nat.cast_nonneg _
  rw [dist_comm]
  calc dist (E'.convex_measure_eq_lem_120 (p.1.ι q.1, p.1.ι q.2)) (h.primeDef_126 p (E.convex_measure_eq_lem_120 ((q.1 : L), (q.2 : L)))) ^ 2
      ≤ 2 * E.PolynomialRingsNs1248 * ∫ x, |x.1 - x.2| ∂FilteredRingGrading.complex_analytic_eq_lem_698 (E'.convex_measure_eq_lem_120 (p.1.ι q.1, p.1.ι q.2))
          (h.primeDef_126 p (E.convex_measure_eq_lem_120 ((q.1 : L), (q.2 : L)))) := (FilteredRingGrading.abs_integral_le_lem_4 hWY h_eq_hyp_8822).1
    _ = 2 * E.PolynomialRingsNs1248 * (2 * (1 * ∑ i ∈ Finset.Ioc (-(E.PolynomialRingsNs1248 : ℤ)) E.PolynomialRingsNs1248, G (E.IsArtinGaloisLtPred2 ((i : ℝ) * 1)))) := by
      rw [FilteredRingGrading.abs_integral_eq_lem_4 h_eq_hyp_8354, hint]
    _ ≤ 2 * E.PolynomialRingsNs1248 * (2 * (1 * ∑ e ∈ Finset.Icc 1 (2 * E.PolynomialRingsNs1248), (ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e)))) := by
      gcongr
    _ = 4 * E.PolynomialRingsNs1248 * ∑ e ∈ Finset.Icc 1 (2 * E.PolynomialRingsNs1248), (ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e)) := by ring

end ArtinGaloisNs2268

end AnalyticZeroFree.Field
