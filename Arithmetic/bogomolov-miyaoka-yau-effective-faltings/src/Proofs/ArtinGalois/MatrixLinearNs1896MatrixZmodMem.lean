import Proofs.ArtinGalois.MatrixLinearNs1896ArtinGaloisPred58
import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq
import Proofs.ArtinGalois.InterArtinGaloisNs282

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

namespace ConvexMeasureNs34

variable {L Ω F ι : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] {t : Ω}

theorem matrix_zmod_mem_lem (b : ArtinGaloisDefsNs6 L t) {s : ι → F} (hs : s ≠ 0) (l : ι → L) : ∃ c : Ω, c ≠ 0 ∧ b.1 c = 1 ∧
    ∀ V : ValuationSubring F, (∀ a, b.1 a ≤ 1 → algebraMap Ω F a ∈ V) →
      ∃ i, ∃ a ∈ V, ∑ i, IsAbelianHeightsLePred24 Ω (l i) * s i = c • (a * s i ^ 1) := by
  refine ⟨1, one_ne_zero, map_one _, fun V hV => ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (s i)) ⟨i₀, Finset.mem_univ _⟩
  have hp : s i ≠ 0 :=
    (map_ne_zero _).1 (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero _).2 hi₀)) (hi i₀ (Finset.mem_univ _))).ne'
  refine ⟨i, ∑ e, IsAbelianHeightsLePred24 Ω (l e) * (s e / s i), sum_mem fun e _ => mul_mem (hV _ (b.artin_galois_exists_lem_4 _))
    ((V.valuation_le_one_iff _).1 ?_), by simp [Finset.sum_mul, mul_assoc, hp]⟩
  rw [map_div₀]
  exact div_le_one_of_le₀ (hi e (Finset.mem_univ _)) zero_le'

theorem sum_mem_lem_1654 (Z : Finset (Place Ω F)) (g : Place Ω F → ℝ) :
    (∑ P ∈ Z, Finsupp.single P 1 : SchemesCurvesNs8 Ω F).sum (fun P k => (k : ℝ) * g P) = ∑ P ∈ Z, g P := by
  rw [← Finsupp.sum_finset_sum_index (by simp) (by simp [add_mul])]
  simp

end ConvexMeasureNs34

theorem artin_galois_eq_lem_10020 : IsMatrixLinearEqPred2012 := by
  intro ⟨hC, hA⟩ h_step_hyp_41426 hK hG L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL S hS hd J _ R hR
  have := hx.closed
  have hm := hA.mean L Ω t ht
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using fun j => (hB.polynomial_rings_mem_of_has_deriv_deriv_lem F y hy _ _ hS.matrix_linear_ne_zero_of_matrix_lem_2).convexMeasureDef_638 _ _ (hR j).matrix_linear_ne_zero_of_matrix_lem_2
  obtain ⟨c, a, Z, c1, rfl, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := hG L Ω K t x ht hx F S hS hd (Finset.univ.biUnion Q) (by simp [witt_subspace_eq_lem_336])
  obtain ⟨s1, -, s2⟩ := (h_step_hyp_41426 Ω F).1 S hS
  have h1 : ∀ b : ArtinGaloisDefsNs6 L t, IsAbsExistsPred84 (fun s : S => (s : F)) 1 b.1 (∑ s : S, IsAbelianHeightsLePred24 Ω (c s) * (s : F)) = 1 := fun b => by
    refine IsLeast.csInf_eq ⟨ConvexMeasureNs34.matrix_zmod_mem_lem b hS.matrix_linear_ne_zero_of_matrix_lem_2 c, ?_⟩
    rintro _ ⟨e, -, rfl, he⟩
    obtain ⟨P, hP⟩ := combinatoricsGraphDef_634 b
    obtain ⟨V, v1, v2⟩ := hK L Ω K t x ht hx F P b
    obtain ⟨i, u, hu, e1⟩ := he (V.comap (algebraMap F K)) fun a ha => by
      have := v1 a ha
      rwa [IsScalarTower.algebraMap_apply Ω F K] at this
    obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := (v2 u).1 hu
    have wittMvpolyPolyDef_84 := artin_galois_eq_lem_2166 hC (s1 i i.2) P
    have u4 : b.1 (P.val (i * P.polynomial_rings_exists_lem_18 ^ val_iff_lem_160 Ω S P)) ≤ core_arithmetic_eq_lem_236 (fun s : S => (s : F)) P b.1 := by
      rw [(s2 P).1, zpow_neg, ← div_eq_mul_inv]
      exact Finset.le_sup (f := fun s : S => b.1 (P.val (s / P.polynomial_rings_exists_lem_18 ^ low (fun s : S => (s : F)) P)))
        (Finset.mem_univ i)
    rw [e1, pow_one, smul_mul_assoc, mul_assoc, P.val_eq_of_prime_spectrum_ideal_lem hC e (by simpa using P.matrix_linear_le_lem_176 hC.val_eq_lem_308 u1 wittMvpolyPolyDef_84),
      P.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 u1 wittMvpolyPolyDef_84, map_mul, map_mul] at hP
    have h0 := (hL.size _ (artin_galois_eq_lem_7160 hS) P).nat_deg_exists_lem_2 b
    rw [(hL.cl S hS).2] at h0
    refine le_of_mul_le_mul_right ?_ h0
    rw [one_mul]
    exact hP.symm.trans_le (mul_le_mul_right ((mul_le_of_le_one_left' core_arithmetic_eq_lem_20322).trans u4) _)
  have h2 : ∀ j, sum_eq_lem_42 Ω y B (core_arithmetic_eq_lem_154 K (R j)) (core_arithmetic_eq_lem_154 K S) = -∑ P ∈ Z, integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (l (core_arithmetic_eq_lem_154 K (R j)) P b) := fun j => by
    have := (core_arithmetic_exists_lem_182 j c (fun z hz => c1 z (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hz⟩)) _ rfl).2.2
    rw [show matrix_eq_of_mvpoly_poly_lem_14 Ω (fun s : S => (s : F)) = val_iff_lem_160 Ω S from rfl, matrix_linear_eq_lem_12938.2.2, ConvexMeasureNs34.sum_mem_lem_1654] at this
    simp only [submoduleDef_186, h1, matrix_linear_eq_zero_lem_146, convex_measure_eq_zero_lem_854 hA ht, zero_mul, add_zero, affineHeight, ← (hL.cl _ (hR j)).2,
      Finset.sum_neg_distrib] at this
    exact this
  refine ⟨_, Z, matrix_linear_eq_lem_12938, fun α => ?_⟩
  have h3 : ∀ P, (integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (l (core_arithmetic_eq_lem_154 K (∏ j, R j ^ α j)) P b)) =
      ∑ j, α j * integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (l (core_arithmetic_eq_lem_154 K (R j)) P b) := fun P => by
    have mul : ∀ T T' : Finset F, ArtinGaloisMemNs T → ArtinGaloisMemNs T' → (integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (l (core_arithmetic_eq_lem_154 K (T * T')) P b)) =
        (integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (l (core_arithmetic_eq_lem_154 K T) P b)) + integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (l (core_arithmetic_eq_lem_154 K T') P b) := fun T T' h h' => by
      have z := hL.size _ (artin_galois_eq_lem_7160 h) P
      have z' := hL.size _ (artin_galois_eq_lem_7160 h') P
      rw [(hL.add _ _ _ (artin_galois_eq_lem_7160 h) (artin_galois_eq_lem_7160 h') fun V _ => by rw [artin_galois_eq_lem_6750 h h', core_arithmetic_le_lem_6606]).2,
        ← hm.val_fld_2324.add _ _ z.2 z'.2]
      exact congrArg _ (funext fun b => artin_galois_le_lem_1172 (z.nat_deg_exists_lem_2 b).ne' (z'.nat_deg_exists_lem_2 b).ne')
    have one : (integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (l (core_arithmetic_eq_lem_154 K (1 : Finset F)) P b)) = 0 := by simpa using mul 1 1 artin_galois_eq_lem_6482 artin_galois_eq_lem_6482
    have pow : ∀ T : Finset F, ArtinGaloisMemNs T → ∀ n : ℕ, (integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (l (core_arithmetic_eq_lem_154 K (T ^ n)) P b)) =
        n * integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (l (core_arithmetic_eq_lem_154 K T) P b) := fun T h n => by
      induction n with
      | zero => simpa using one
      | succ n ih => rw [pow_succ, mul _ _ (h.pow n) h, ih]; push_cast; ring
    induction (Finset.univ : Finset J) using Finset.induction_on with
    | empty => simpa using one
    | insert j A hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, mul _ _ ((hR j).pow _) (ArtinGaloisMemNs.sum_prod_mem_of_mvpoly_poly_lem _ fun i _ => (hR i).pow _),
        ih, pow _ (hR j)]
  simp only [h3]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib, sum_eq_lem_42, mono, map_sum, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← mul_neg, ← h2, sum_eq_lem_42, map_smul, LinearMap.smul_apply, Rat.smul_def, Rat.cast_natCast]
  ring

end Arithmetic2.Parshin.MatrixLinearNs1896
