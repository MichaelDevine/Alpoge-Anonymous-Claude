module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbelianHeights2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart63
public import Proofs.CoreArithmetic.CoreArithmeticNs2216CoreArithmeticEqPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois650
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLe182
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleFieldMatrix46
public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart8
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMapsMatrixLinearEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart9

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436.ArtinGaloisNs1634
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

namespace ArtinGaloisNs1458

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

def matrixProdMatrixDef {k : ℕ} (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) : (𝓞 L)[X] :=
  ∏ v, ConvexMeasureNs2026.matrixMatrixDef_274 (submoduleZmodDef_2 v) 0 ^ (2 * R v)

theorem artin_galois_eq_of_matrix_lem_84 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) :
    (ConvexMeasureNs2026.matrixMatrixDef_274 g 0).map φ = ConvexMeasureNs2026.matrixMatrixDef_274 (g.map φ) 0 := by
  simp [ConvexMeasureNs2026.matrixMatrixDef_274, Matrix.map_apply]

theorem artin_galois_eq_lem_4974 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (e e' : ℕ) :
    ConvexMeasureNs2026.matrixCoeffDef_6 E.matrix_linear_le_lem_1336 e e' = toF (ConvexMeasureNs2026.matrixCoeffDef_6 (matrixProdMatrixDef E.submoduleZmodDef_2 E.R) e e') := by
  show _ = (ConvexMeasureNs2026.matrixCoeffDef_6 (matrixProdMatrixDef E.submoduleZmodDef_2 E.R) e e').map (algebraMap (𝓞 L) L)
  rw [ConvexMeasureNs2026.poly_matrix_coeff_eq_lem]
  congr 1
  simp only [ConvexMeasureNs2026.Data2.matrix_linear_le_lem_1336, matrixProdMatrixDef, Polynomial.map_prod, Polynomial.map_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [E.cast v, artin_galois_eq_of_matrix_lem_84]

theorem artin_galois_eq_lem_2302 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (q : CoreArithmeticNs226 L) (E' : ConvexMeasureNs2026.Data2 (h.A.res q.1.P).M k)
    (hE : E.ArtinGaloisNs1788 q E') (e e' : ℕ) :
    (ConvexMeasureNs2026.matrixCoeffDef_6 (matrixProdMatrixDef E.submoduleZmodDef_2 E.R) e e').map q.1.ι = ConvexMeasureNs2026.matrixCoeffDef_6 E'.matrix_linear_le_lem_1336 e e' := by
  obtain ⟨hg, -, hR⟩ := hE
  rw [ConvexMeasureNs2026.poly_matrix_coeff_eq_lem]
  congr 1
  simp only [ConvexMeasureNs2026.Data2.matrix_linear_le_lem_1336, matrixProdMatrixDef, Polynomial.map_prod, Polynomial.map_pow, hR]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [hg v, artin_galois_eq_of_matrix_lem_84]

theorem matrix_eq_lem_212 {κ κ' : Type} (t : Matrix κ' κ ℤ) :
    (toF (toCoreArithmeticNs16 t : Matrix κ' κ (𝓞 L)) : Matrix κ' κ L) = matrixMatrixDef_262 L t := by
  ext i j
  simp [toF, toCoreArithmeticNs16, matrixMatrixDef_262]

theorem matrix_eq_of_prime_lem_16 {P : Nat.Primes} (ι : 𝓞 L →+* PrimeZmodPrimeStruct P) {κ κ' : Type} (t : Matrix κ' κ ℤ) :
    (toCoreArithmeticNs16 t : Matrix κ' κ (𝓞 L)).map ι = matrixMatrixDef_262 (PrimeZmodPrimeStruct P) t := by
  ext i j
  simp [toCoreArithmeticNs16, matrixMatrixDef_262]

theorem core_arithmetic_le_lem_4676 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (q : CoreArithmeticNs226 L) (E' : ConvexMeasureNs2026.Data2 (h.A.res q.1.P).M k)
    (hE : E.ArtinGaloisNs1788 q E') (e : ℕ) (J : Type) [Fintype J] [DecidableEq J] :
    (h.res q).red (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : J => E.polynomialRingsDef_1168 e) ≤ CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : J => E'.polynomialRingsDef_1168 e := by
  rw [CoreArithmeticNs170.Sub.submodule_eq_lem_2, CoreArithmeticNs170.Sub.submodule_eq_lem_2]
  refine Finset.le_inf fun j _ => ?_
  have h1 : (h.res q).red (Finset.univ.inf fun j : J => (E.polynomialRingsDef_1168 e).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 L fun i : Fin e => (i, j))) ≤
      (h.res q).red ((E.polynomialRingsDef_1168 e).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 L fun i : Fin e => (i, j))) :=
    (h.res q).red.monotone (Finset.inf_le (Finset.mem_univ j))
  have h2 : (IsCoreArithmeticExistsPred526 L fun i : Fin e => (i, j)) = toF (IsCoreArithmeticExistsPred526 (𝓞 L) fun i : Fin e => (i, j)) := by
    rw [toF, submodule_iff_lem_204]
  rw [h2] at h1
  refine h1.trans (((h.res q).witt_subspace_le_of_matrix_lem_26 _ _).trans ?_)
  rw [submodule_iff_lem_204]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_8 _ (h.core_arithmetic_le_of_prime_lem_86 E q E' hE e)

theorem witt_subspace_le_lem_1076 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (e : ℕ) : h.W.ConvexMeasureNs104 (E.polynomialRingsDef_1168 e) := by
  unfold ConvexMeasureNs2026.Data2.polynomialRingsDef_1168
  exact ConvexMeasureNs2026.MatrixLinearNs1020.matrix_linear_eq_lem_3860 fun v =>
    CoreArithmeticNs170.ConvexMeasureNs104.map _ (ConvexMeasureNs2026.CoreArithmeticNs2876.matrix_linear_prop_lem_1896 fun _ => (E.fin v).2 _)

theorem matrix_le_lem_84 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (e : ℕ) (he : e ≤ 2 * E.PolynomialRingsNs1248) (q : CoreArithmeticNs226 L)
    (E' : ConvexMeasureNs2026.Data2 (h.A.res q.1.P).M k) (hE : E.ArtinGaloisNs1788 q E')
    (hfin : (h.core_arithmetic_eq_lem_17920 q).tau_2 (toCoreArithmeticNs16 (CombinatoricsGraphSumsNs.matrixDef_46 e (e + 2 * E.PolynomialRingsNs1248)) : Matrix _ _ (𝓞 L))
      (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : Fin (e + 2 * E.PolynomialRingsNs1248 - e + 1) => E.polynomialRingsDef_1168 e) ≠ ∞) :
    ConvexMeasureNs2062.rel ((h.res q).red (E.matrix_linear_le_lem_2438 e e)) (E'.matrix_linear_le_lem_2438 e e) ≤
      ((h.core_arithmetic_eq_lem_17920 q).tau_2 (toCoreArithmeticNs16 (CombinatoricsGraphSumsNs.matrixDef_46 e (e + 2 * E.PolynomialRingsNs1248)) : Matrix _ _ (𝓞 L))
        (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : Fin (e + 2 * E.PolynomialRingsNs1248 - e + 1) => E.polynomialRingsDef_1168 e)).toReal := by
  have h_eq_hyp_1778 : E'.PolynomialRingsNs1248 = E.PolynomialRingsNs1248 := by
    show ∑ v, E'.R v = ∑ v, E.R v
    rw [hE.2.2]
  have hm : min e (2 * E.PolynomialRingsNs1248 + 1) = e := by omega
  have hF : E.matrix_linear_le_lem_2438 e e = (E.matrix_linear_le_lem_1634 e (e + 2 * E.PolynomialRingsNs1248)).tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixCoeffDef_6 E.matrix_linear_le_lem_1336 e (e + 2 * E.PolynomialRingsNs1248)) := by
    unfold ConvexMeasureNs2026.Data2.matrix_linear_le_lem_2438
    rw [hm]
  have hF' : E'.matrix_linear_le_lem_2438 e e = (E'.matrix_linear_le_lem_1634 e (e + 2 * E.PolynomialRingsNs1248)).tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixCoeffDef_6 E'.matrix_linear_le_lem_1336 e (e + 2 * E.PolynomialRingsNs1248)) := by
    unfold ConvexMeasureNs2026.Data2.matrix_linear_le_lem_2438
    rw [h_eq_hyp_1778, hm]
  have matrix_eq_zero_lem_168 : E.matrix_linear_le_lem_1634 e (e + 2 * E.PolynomialRingsNs1248) = (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : Fin (e + 2 * E.PolynomialRingsNs1248 - e + 1) => E.polynomialRingsDef_1168 e).map
      (toF (toCoreArithmeticNs16 (CombinatoricsGraphSumsNs.matrixDef_46 e (e + 2 * E.PolynomialRingsNs1248)) : Matrix _ _ (𝓞 L))) := by
    rw [CombinatoricsGraphSumsNs.matrix_linear_eq_lem_2670, matrix_eq_lem_212]
  have s1 : (h.res q).red (E.matrix_linear_le_lem_2438 e e) ≤
      ((h.res q).red (E.matrix_linear_le_lem_1634 e (e + 2 * E.PolynomialRingsNs1248))).tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixCoeffDef_6 E'.matrix_linear_le_lem_1336 e (e + 2 * E.PolynomialRingsNs1248)) := by
    rw [hF, artin_galois_eq_lem_4974, ← artin_galois_eq_lem_2302 h E q E' hE]
    exact (h.res q).witt_subspace_le_of_matrix_lem_26 _ _
  have s2 : ConvexMeasureNs2062.rel ((h.res q).red (E.matrix_linear_le_lem_2438 e e)) (E'.matrix_linear_le_lem_2438 e e) ≤
      ConvexMeasureNs2062.rel ((h.res q).red (E.matrix_linear_le_lem_1634 e (e + 2 * E.PolynomialRingsNs1248))) (E'.matrix_linear_le_lem_1634 e (e + 2 * E.PolynomialRingsNs1248)) := by
    rw [hF']
    refine (ConvexMeasureNs2062.convex_measure_le_lem_2076 s1 _).trans ?_
    have := CoreArithmeticNs3730.matrix_linear_le_of_matrix_lem_42 _ (ConvexMeasureNs2026.matrixCoeffDef_6 E'.matrix_linear_le_lem_1336 e (e + 2 * E.PolynomialRingsNs1248))
      ((h.res q).red (E.matrix_linear_le_lem_1634 e (e + 2 * E.PolynomialRingsNs1248))) (E'.matrix_linear_le_lem_1634 e (e + 2 * E.PolynomialRingsNs1248))
    rw [← ConvexMeasureNs826.core_arithmetic_eq_lem_10086, ← ConvexMeasureNs826.core_arithmetic_eq_lem_10086]
    exact ENNReal.toReal_mono (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _) this
  have witt_subspace_eq_lem_2272 : ((h.res q).red (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : Fin (e + 2 * E.PolynomialRingsNs1248 - e + 1) => E.polynomialRingsDef_1168 e)).map
      ((toCoreArithmeticNs16 (CombinatoricsGraphSumsNs.matrixDef_46 e (e + 2 * E.PolynomialRingsNs1248)) : Matrix _ _ (𝓞 L)).map q.1.ι) ≤ E'.matrix_linear_le_lem_1634 e (e + 2 * E.PolynomialRingsNs1248) := by
    rw [CombinatoricsGraphSumsNs.matrix_linear_eq_lem_2670, matrix_eq_of_prime_lem_16]
    exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (core_arithmetic_le_lem_4676 h E q E' hE e _)
  have witt_subspace_eq_lem_3180 := (h.res q).prop_fld_1956 (toCoreArithmeticNs16 (CombinatoricsGraphSumsNs.matrixDef_46 e (e + 2 * E.PolynomialRingsNs1248)) : Matrix _ _ (𝓞 L))
    (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : Fin (e + 2 * E.PolynomialRingsNs1248 - e + 1) => E.polynomialRingsDef_1168 e)
  refine s2.trans ((ConvexMeasureNs2062.convex_measure_le_lem_3936 _ witt_subspace_eq_lem_2272).trans ?_)
  rw [← ConvexMeasureNs826.core_arithmetic_eq_lem_10086, matrix_eq_zero_lem_168]
  exact ENNReal.toReal_mono hfin witt_subspace_eq_lem_3180

end ArtinGaloisNs1458

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

open ArtinGaloisNs1458 in
theorem sum_le_lem_622 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ArtinGaloisNs1830 k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.PolynomialRingsNs1248 →
    ∃ g : CoreArithmeticNs226 L → ℝ, (∀ q, 0 ≤ g q) ∧ (∀ s : Finset (CoreArithmeticNs226 L), ∑ q ∈ s, g q * h.galoisLogCardDef q ≤ logSumDef_24 h c E 1) ∧
      ∀ (q : CoreArithmeticNs226 L) (E' : ConvexMeasureNs2026.Data2 (h.A.res q.1.P).M k), E.ArtinGaloisNs1788 q E' →
        ConvexMeasureNs2062.rel ((h.res q).red (E.matrix_linear_le_lem_2438 e e)) (E'.matrix_linear_le_lem_2438 e e) ≤ g q := by
  obtain ⟨c, hc, core_arithmetic_eq_lem_15176⟩ := matrix_card_le_lem_10 h
  refine ⟨c, hc, fun {k} E e he1 matrix_linear_eq_lem_6442 => ?_⟩
  have hX : h.W.ConvexMeasureNs104 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : Fin (e + 2 * E.PolynomialRingsNs1248 - e + 1) => E.polynomialRingsDef_1168 e) :=
    convex_measure_prop_lem_1702 h _ fun _ => witt_subspace_le_lem_1076 h E e
  obtain ⟨hfin, hsum⟩ := log_sum_le_of_prime_lem_18 h (toCoreArithmeticNs16 (CombinatoricsGraphSumsNs.matrixDef_46 e (e + 2 * E.PolynomialRingsNs1248)) : Matrix _ _ (𝓞 L)) _ hX
  exact ⟨fun q => _, fun q => ENNReal.toReal_nonneg, fun s => (hsum s).trans (core_arithmetic_eq_lem_15176 E e he1 matrix_linear_eq_lem_6442),
    fun q E' hE => matrix_le_lem_84 h E e matrix_linear_eq_lem_6442 q E' hE (hfin q)⟩

end AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436.ArtinGaloisNs1634
