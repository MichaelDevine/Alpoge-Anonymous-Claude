import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearIff

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical

theorem core_arithmetic_eq_lem_15406 : IsMatrixLinearEqPred1770 := by
  intro ad matrix_linear_le_lem_2338 bu artin_galois_iff_lem_86 re L Ω F _ _ _ _ _ _ t ht hg C
  have artin_galois_le_lem_818 := ad.mean L Ω t ht
  have dl := ad.degree L Ω t ht F F F
  obtain ⟨a2, -, ⟨r', e', s2, core_arithmetic_le_lem_2850, -⟩, -⟩ := bu L Ω F t ht hg C 2 le_rfl
  obtain ⟨v2, d2, -⟩ := dl.basis (C.ν 2) r' e' (s2 ▸ a2) core_arithmetic_le_lem_2850
  choose S M hM hB _ using matrix_linear_le_lem_2338 L Ω F t ht hg C
  have key : ∀ n ≥ (2 : ℤ), ∃ ψ : ArtinGaloisDefsNs6 L t → ℝ, ConvexMeasureNs18 ψ ∧
      integrable_integral_eq_of_tendsto_lem ψ = matrixLinearDef_210 n * submoduleDef_78 (C.ν 2) (C.X.R 2 0) - 13 * submoduleDef_78 (C.ν n) (C.X.R n 0) ∧
      ∀ (b : ArtinGaloisDefsNs6 L t) (S' : MatrixLinearNs2202 L) (M' : ComplexAnalyticNs64 Ω F S'), IsModel C.X b.1 M' → S'.IsMatrixLinearIffPred42 →
        ψ b = (13 * (n * (n - 1) / 2 : ℝ) - matrixLinearDef_210 n) * M'.matrix_linear_eq_lem_60 := by
    intro n hn
    obtain ⟨matrix_linear_eq_lem_6810, -, ⟨r, e, linear_recurrence_exists_of_matrix_lem_4, li, -⟩, -⟩ := bu L Ω F t ht hg C n hn
    obtain ⟨normDef_18, deriv_norm_integral_le_lem_2, -⟩ := dl.basis (C.ν n) r e (linear_recurrence_exists_of_matrix_lem_4 ▸ matrix_linear_eq_lem_6810) li
    obtain ⟨τ, hτ⟩ := re L Ω F t ht hg C n hn r r' e e' ⟨li, linear_recurrence_exists_of_matrix_lem_4⟩ ⟨core_arithmetic_le_lem_2850, s2⟩
    choose φ hφ _ using fun b => hτ b (S b) (M b) (hM b) (hB b)
    obtain ⟨un, sum_eq_lem_636, polynomial_rings_mem_lem_312⟩ := artin_galois_iff_lem_86 L Ω t ht τ φ hφ
    have sc : ∀ (c : ℝ) (χ : ArtinGaloisDefsNs6 L t → ℝ), ConvexMeasureNs18 χ → ConvexMeasureNs18 (c • χ) := fun c χ h =>
      artin_galois_le_lem_818.map₂ (fun x _ => c * x) χ χ (by simp) h h
    have polynomialRingsDef_692 : ∀ χ χ' : ArtinGaloisDefsNs6 L t → ℝ, ConvexMeasureNs18 χ → ConvexMeasureNs18 χ' → ConvexMeasureNs18 (χ + χ') := fun χ χ' h h' =>
      artin_galois_le_lem_818.map₂ (fun x y => x + y) χ χ' (by simp) h h'
    refine ⟨(fun b => (φ b : ℝ)) + ((-13 : ℝ) • (fun b => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (C.ν n b) e)) +
      (matrixLinearDef_210 n : ℝ) • fun b => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (C.ν 2 b) e')), polynomialRingsDef_692 _ _ sum_eq_lem_636 (polynomialRingsDef_692 _ _ (sc _ _ normDef_18) (sc _ _ v2)), ?_, ?_⟩
    · rw [artin_galois_le_lem_818.val_fld_2324.add _ _ sum_eq_lem_636 (polynomialRingsDef_692 _ _ (sc _ _ normDef_18) (sc _ _ v2)), artin_galois_le_lem_818.val_fld_2324.add _ _ (sc _ _ normDef_18) (sc _ _ v2),
        artin_galois_le_lem_818.val_fld_2324.smul _ _ normDef_18, artin_galois_le_lem_818.val_fld_2324.smul _ _ v2, polynomial_rings_mem_lem_312, ← deriv_norm_integral_le_lem_2, ← d2, linear_recurrence_exists_of_matrix_lem_4, s2]
      ring
    · intro b S' M' h h'
      obtain ⟨ρ, h1, h2⟩ := hτ b S' M' h h'
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← un b ρ h1, h2]
      ring
  obtain ⟨ψ, witt_subspace_eq_lem_2272, -, h3⟩ := key 3 (by norm_num)
  have tot : ∀ (b : ArtinGaloisDefsNs6 L t) (S' : MatrixLinearNs2202 L) (M' : ComplexAnalyticNs64 Ω F S'), IsModel C.X b.1 M' → S'.IsMatrixLinearIffPred42 →
      M'.matrix_linear_eq_lem_60 = ψ b / 2 := fun b S' M' h h' => by
    rw [h3 b S' M' h h']
    norm_num [matrixLinearDef_210]
  have del : ∀ b : ArtinGaloisDefsNs6 L t, delta L C.X b.1 = ψ b / 2 := fun b => by
    have : {s | ∃ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S), IsModel C.X b.1 M ∧ S.IsMatrixLinearIffPred42 ∧ s = M.matrix_linear_eq_lem_60} = {ψ b / 2} := by
      ext s
      refine ⟨fun ⟨S', M', h, h', hs⟩ => hs.trans (tot b S' M' h h'), fun hs => ⟨S b, M b, hM b, hB b, ?_⟩⟩
      rw [tot b _ _ (hM b) (hB b)]
      exact hs
    rw [delta, this, csInf_singleton]
  have sd : ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L t => delta L C.X b.1 := by
    simpa only [del] using artin_galois_le_lem_818.map₂ (fun x _ => x / 2) ψ ψ (by simp) witt_subspace_eq_lem_2272 witt_subspace_eq_lem_2272
  refine ⟨sd, fun b S' M' h h' => (del b).trans (tot b S' M' h h').symm, fun n hn => ?_⟩
  obtain ⟨χ, -, m1, h1⟩ := key n hn
  have : χ = (13 * (n * (n - 1) / 2 : ℝ) - matrixLinearDef_210 n) • fun b : ArtinGaloisDefsNs6 L t => delta L C.X b.1 := by
    funext b
    rw [h1 b _ _ (hM b) (hB b), tot b _ _ (hM b) (hB b), Pi.smul_apply, del, smul_eq_mul]
  rw [this, artin_galois_le_lem_818.val_fld_2324.smul _ _ sd] at m1
  simp only [AbelianHeightsStateNs.matrixLinearDef_800, AbelianHeightsStateNs.la, AbelianHeightsStateNs.deriv_eq_zero_lem, matrixLinearDef_210] at m1 ⊢
  push_cast at m1
  linear_combination m1 / 13

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
