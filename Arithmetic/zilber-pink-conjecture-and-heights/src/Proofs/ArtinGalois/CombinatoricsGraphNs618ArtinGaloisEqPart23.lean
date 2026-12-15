module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.CoreArithmetic.FieldMatrixMatrixLt
public import Proofs.MatrixLinear.PlacedTensorLiouvilleGraphCoreArithmeticMatrix
public import Proofs.CoreArithmetic.CoreArithmeticNs2216CoreArithmeticEqPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticEqPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace ArtinGaloisNs614

theorem artin_galois_eq_of_matrix_lem_62 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι R) :
    (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t).map f = CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (t.map f) := by
  ext i j
  rcases j with j | j
  · simp [CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem]
  · by_cases hij : i = j <;> simp [CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem, Matrix.one_apply, hij]

theorem matrix_linear_eq_of_matrix_lem_1190 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι K) (Λ : M.Sub κ) :
    ConvexMeasureNs826.matrixLinearDef_900 (Λ.tensorLiouvilleDef_10 t) = ConvexMeasureNs826.matrixLinearDef_900 ((⊤ : M.Sub ι).convex_measure_eq_lem_4092 Λ) -
      ConvexMeasureNs826.matrixLinearDef_900 (((⊤ : M.Sub ι).convex_measure_eq_lem_4092 Λ).map (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t)) := by
  have h1 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t) ((⊤ : M.Sub ι).convex_measure_eq_lem_4092 Λ)
  have h2 := CoreArithmeticFieldNs48.core_arithmetic_eq_lem_23932 t Λ
  unfold CoreArithmeticFieldNs48.matrix_linear_prop_lem_2 at h2
  linarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem abelian_heights_le_lem_226 (p : CoreArithmeticNs226 L) {k : ℕ} (E : h.ArtinGaloisNs1830 k) (E' : ConvexMeasureNs2026.Data2 (h.A.res p.1.P).M k) (hE : E.ArtinGaloisNs1788 p E')
    (e : ℕ) (hfin : (h.core_arithmetic_eq_lem_17920 p).tau_2 (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (IsMatrixMatrixLtPred2 E.submoduleZmodDef_2 E.R e))
      ((⊤ : h.W.M.Sub (Fin e)).convex_measure_eq_lem_4092 (CoreArithmeticFieldNs48.lam E.z E.R)) ≠ ∞) :
    ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e) ≤
      ((h.core_arithmetic_eq_lem_17920 p).tau_2 (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (IsMatrixMatrixLtPred2 E.submoduleZmodDef_2 E.R e))
        ((⊤ : h.W.M.Sub (Fin e)).convex_measure_eq_lem_4092 (CoreArithmeticFieldNs48.lam E.z E.R))).toReal := by
  obtain ⟨hg, hz, hR⟩ := hE
  have h1 : E.polynomialRingsDef_1168 e = (CoreArithmeticFieldNs48.lam E.z E.R).tensorLiouvilleDef_10 ((IsMatrixMatrixLtPred2 E.submoduleZmodDef_2 E.R e).map (algebraMap (𝓞 L) L)) :=
    core_arithmetic_eq_of_matrix_det_lem_38 (algebraMap (𝓞 L) L) E.toData2 E.submoduleZmodDef_2 E.cast E.one e
  have h2 : E'.polynomialRingsDef_1168 e = (CoreArithmeticFieldNs48.lam E'.z E'.R).tensorLiouvilleDef_10 ((IsMatrixMatrixLtPred2 E.submoduleZmodDef_2 E'.R e).map p.1.ι) :=
    core_arithmetic_eq_of_matrix_det_lem_38 p.1.ι E' E.submoduleZmodDef_2 hg E.one e
  have hΛ : CoreArithmeticFieldNs48.lam E'.z E.R = (h.res p).red (CoreArithmeticFieldNs48.lam E.z E.R) := by
    unfold CoreArithmeticFieldNs48.lam
    rw [CoreArithmeticNs2216.witt_subspace_eq_lem_1636]
    congr 1
    funext i
    rw [hz]
    simp only [ConvexMeasureReductionNs.primeDef_126, CoreArithmeticNs2216.primeDef_126, FilteredRingGrading.convex_measure_eq_lem_466]
  rw [hR] at h2
  rw [hΛ] at h2
  set t := IsMatrixMatrixLtPred2 E.submoduleZmodDef_2 E.R e
  set Λ := CoreArithmeticFieldNs48.lam E.z E.R
  set S := (⊤ : h.W.M.Sub (Fin e)).convex_measure_eq_lem_4092 Λ
  have hS : (⊤ : (h.A.res p.1.P).M.Sub (Fin e)).convex_measure_eq_lem_4092 ((h.res p).red Λ) = (h.res p).red S := by
    rw [(h.res p).matrix_linear_eq_of_finrank_lem_2, CoreArithmeticNs2216.core_arithmetic_eq_lem_9696]
  have mvpoly_poly_coeff_eq_lem_106 : ((h.res p).red S).map ((CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t).map p.1.ι) ≤
      (h.res p).red (S.map ((CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t).map (algebraMap (𝓞 L) L))) :=
    (h.res p).convex_measure_le_of_matrix_lem_34 _ S
  have hrel : (h.A.res p.1.P).M.rel ((h.res p).red (S.map ((CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t).map (algebraMap (𝓞 L) L))))
      (((h.res p).red S).map ((CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t).map p.1.ι)) ≤ (h.core_arithmetic_eq_lem_17920 p).tau_2 (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t) S :=
    (h.res p).prop_fld_1956 _ S
  have a1 := matrix_linear_eq_of_matrix_lem_1190 (t.map p.1.ι) ((h.res p).red Λ)
  have a2 := matrix_linear_eq_of_matrix_lem_1190 (t.map (algebraMap (𝓞 L) L)) Λ
  rw [hS, ← artin_galois_eq_of_matrix_lem_62] at a1
  rw [← artin_galois_eq_of_matrix_lem_62] at a2
  have a3 := (h.res p).convex_measure_eq_lem_6836 S
  have polynomial_rings_le_lem_1128 := (h.res p).convex_measure_eq_lem_6836 (S.map ((CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t).map (algebraMap (𝓞 L) L)))
  have polynomial_rings_le_lem_1056 := ConvexMeasureNs826.core_arithmetic_le_lem_3296 mvpoly_poly_coeff_eq_lem_106
  have polynomial_rings_exists_lem_148 := ENNReal.toReal_mono hfin hrel
  rw [h1, h2]
  linarith

theorem sum_le_of_prime_lem_36 (P : Nat.Primes) {k : ℕ} (E : h.ArtinGaloisNs1830 k) (h_le_hyp_5712 : h.W.ConvexMeasureNs104 (CoreArithmeticFieldNs48.lam E.z E.R))
    (s : Finset (CoreArithmeticNs226 L)) (hs : ∀ p ∈ s, p.1.P = P) (e : ℕ) (g : CoreArithmeticNs226 L → ℝ)
    (hg : ∀ p ∈ s, ∃ E' : ConvexMeasureNs2026.Data2 (h.A.res p.1.P).M k, E.ArtinGaloisNs1788 p E' ∧
      g p = ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e)) :
    ∑ p ∈ s, g p ≤
      h.A.matrixMatrixPrimeDef_2 P (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (matrixDef_8 h.ω (IsMatrixMatrixLtPred2 E.submoduleZmodDef_2 E.R e)))
        (CoreArithmeticNs170.Sub.convex_measure_eq_lem_4092 ⊤ (h.e (CoreArithmeticFieldNs48.ConvexMeasureNs1754 E.R) (CoreArithmeticFieldNs48.lam E.z E.R))) := by
  set t := IsMatrixMatrixLtPred2 E.submoduleZmodDef_2 E.R e
  set Λ := CoreArithmeticFieldNs48.lam E.z E.R
  set S := (⊤ : h.W.M.Sub (Fin e)).convex_measure_eq_lem_4092 Λ
  have hW : h.A.ConvexMeasureNs104 (CoreArithmeticNs170.Sub.convex_measure_eq_lem_4092 (⊤ : h.A.M.Sub (Fin e × h.D)) (h.e (CoreArithmeticFieldNs48.ConvexMeasureNs1754 E.R) Λ)) :=
    MatrixLinearNs110.convex_measure_eq_lem_7706 MatrixLinearNs110.convex_measure_eq_lem_3958 (h.finrank_prop_lem_20 _ h_le_hyp_5712)
  have hfin : h.A.matrixMatrixPrimeDef P (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (matrixDef_8 h.ω t))
      (CoreArithmeticNs170.Sub.convex_measure_eq_lem_4092 ⊤ (h.e (CoreArithmeticFieldNs48.ConvexMeasureNs1754 E.R) Λ)) ≠ ∞ :=
    MatrixLinearNs110.log_ne_zero_of_matrix_lem P (h.deg.summable _ _ hW)
  have hA : h.A.matrixMatrixPrimeDef P (matrixDef_8 h.ω (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t)) (h.e _ S) =
      h.A.matrixMatrixPrimeDef P (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (matrixDef_8 h.ω t)) (CoreArithmeticNs170.Sub.convex_measure_eq_lem_4092 ⊤ (h.e (CoreArithmeticFieldNs48.ConvexMeasureNs1754 E.R) Λ)) := by
    rw [ArtinGaloisNs1142.artin_galois_eq_lem_2414 h.toExt Λ, ArtinGaloisNs1142.artin_galois_eq_of_matrix_lem_30]
    exact MatrixLinearNs110.witt_subspace_eq_of_matrix_lem_4 P (Equiv.sumProdDistrib (Fin e) (CoreArithmeticFieldNs48.ConvexMeasureNs1754 E.R) h.D).symm
      (Equiv.refl _) _ _
  have hsum := h.matrix_sum_eq_lem_206 P s hs (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t) S
  rw [hA] at hsum
  have coeff_ne_zero_of_val_lem : ∀ p ∈ s, (h.core_arithmetic_eq_lem_17920 p).tau_2 (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t) S ≠ ∞ := fun p hp =>
    ne_top_of_le_ne_top hfin ((Finset.single_le_sum (fun _ _ => zero_le) hp).trans hsum)
  rw [MatrixLinearNs110.matrix_ne_lem_22]
  calc ∑ p ∈ s, g p ≤ ∑ p ∈ s, ((h.core_arithmetic_eq_lem_17920 p).tau_2 (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t) S).toReal := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨E', h_exp_le_hyp_114, hgp⟩ := hg p hp
        rw [hgp]
        exact abelian_heights_le_lem_226 h p E E' h_exp_le_hyp_114 e (coeff_ne_zero_of_val_lem p hp)
    _ = (∑ p ∈ s, (h.core_arithmetic_eq_lem_17920 p).tau_2 (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t) S).toReal := (ENNReal.toReal_sum coeff_ne_zero_of_val_lem).symm
    _ ≤ _ := ENNReal.toReal_mono hfin hsum

end ArtinGaloisNs614

end AnalyticZeroFree.Field
