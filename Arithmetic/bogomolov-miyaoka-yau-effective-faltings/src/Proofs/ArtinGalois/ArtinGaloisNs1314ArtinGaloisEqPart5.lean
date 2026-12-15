import Proofs.ArtinGalois.ArtinGaloisNs1314SuppIff4
import Proofs.ArtinGalois.MatrixLinearNs1896MemOver
import Proofs.ArtinGalois.CoreArithmeticNs144MapIdealMemMvpoly
import Proofs.MatrixLinear.ArtinGaloisNs2MapsSubmoduleMem406

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

open ArtinGaloisNs2.CoreArithmeticNs144 MatrixLinearNs1896 in
theorem artin_galois_eq_lem_8686 : IsArtinGaloisEqPred1388 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE K _ _ _ _ hx B hBI A A' n N d d' hN hA hF s π κ' ν' hν hle hκ diff_on_diff_exists_lem_8
  have : IsAlgClosed K := hx.closed
  obtain ⟨b₀⟩ := o.k.artin_galois_eq_lem_5900 hB
  have hd : ConvexMeasureNs1540 E n d := (hF b₀).adm
  obtain ⟨⟨h_ne_zero_hyp_608, -⟩, hH⟩ := o.matrix_eq_of_mvpoly_poly_lem_14 L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := hH n d hd
  have hc : ∀ (b : ArtinGaloisDefsNs6 L t) (V : ValuationSubring K), Parshin.MatrixLinearNs622 b.1 V →
      Parshin.MatrixLinearNs622 b.1 (V.comap (algebraMap F K)) := fun b V hV a ha => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hV a ha
  have tensorPower : ∀ V, matrix_linear_le_lem_4 ((1 / N : ℚ) • artinGaloisDef_34 t K E d) V ^ N = matrix_linear_le_lem_4 (artinGaloisDef_34 t K E d) V := fun V => by
    rw [← abs_sum_prod_mem_lem_12, smul_smul, mul_one_div_cancel (by exact_mod_cast hN.ne'), one_smul]
  have top : ∀ V : ValuationSubring K, matrix_linear_le_lem_4 (IsSubmoduleIffPred (algebraMap F K ∘ fun i : d => i.1.g.2)) V =
      d.sup fun i => V.valuation (algebraMap F K i.g.2) := fun V => by
    obtain ⟨σ, -, h1, h2⟩ := val_exists_lem_154 V (algebraMap F K) d fun i => i.g.2
    rw [h2, prime_iff_lem_2.1 (artin_galois_eq_of_val_lem_20 o.gen V d (fun i => i.g.2) hg0 h1.symm)]
  have key : ∀ (V : ValuationSubring K) (u x : F), (V.comap (algebraMap F K)).valuation u = mvpoly_poly_ideal_mem_lem_34 d _ →
      sumDef_8 d _ ^ 3 * absDef_436 t E _ = (V.comap (algebraMap F K)).valuation (x * u) ^ 3 *
        E.l.sup (V.comap (algebraMap F K)).valuation →
      matrix_linear_le_lem_4 (artinGaloisDef_34 t K E d) V * V.valuation (algebraMap F K x) = 1 := by
    intro V u x hu heq
    obtain ⟨σ, -, h1, h2⟩ := val_exists_lem_154 V (algebraMap F K) d fun i => i.g.2
    obtain ⟨a, -, h3, -⟩ := val_exists_lem_154 V (algebraMap F K) E.l fun q => q
    obtain ⟨τ, -, h5, core_arithmetic_eq_lem_23628⟩ := val_exists_lem_154 V (algebraMap F K) {1, algebraMap Ω F t} fun q => q
    simp only [Finset.sup_insert, Finset.sup_singleton, map_one, ← IsScalarTower.algebraMap_apply] at h5 core_arithmetic_eq_lem_23628
    rw [sumDef_8, absDef_436, h1, h5, show E.l.sup _ = _ from h3, ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
      val_iff_lem_466] at heq
    have contDef_50 : matrix_linear_le_lem_4 (artinGaloisDef_1328 t K E) V ^ 3 = V.valuation (algebraMap F K a) / V.valuation (algebraMap F K τ) ^ E.k := by
      rw [← abs_sum_prod_mem_lem_12, artinGaloisDef_1328, smul_smul, prime_iff_lem_2.1 (artin_galois_eq_of_val_lem_20 o.gen V E.l (fun q => q) h_ne_zero_hyp_608 h3.symm), ← core_arithmetic_eq_lem_23628, ← val_ne_zero_lem_74,
        ← abs_sum_prod_mem_lem_12, ← artin_galois_eq_lem_2674]
      norm_num
    have n1 := artin_galois_ne_zero_lem_692 (IsSubmoduleIffPred (algebraMap F K ∘ fun i : d => i.1.g.2)) V
    have polynomial_rings_not_lem_24 := artin_galois_ne_zero_lem_692 (convex_measure_eq_lem_120 K t) V
    rw [top, h2] at n1
    rw [val_ne_zero_lem_74, core_arithmetic_eq_lem_23628] at polynomial_rings_not_lem_24
    refine artin_galois_iff_lem_14 three_ne_zero ?_
    rw [artinGaloisDef_34, artin_galois_eq_lem_2674, core_arithmetic_le_lem_6606, top, h2, cont_deriv_norm_eq_lem_4, ← prime_iff_lem_2.1 (artin_galois_eq_of_val_lem_20 o.gen V d (fun i => i.s) hs0 hu), mul_pow, div_pow,
      mul_pow, contDef_50]
    simp only [map_mul, map_pow, mul_pow] at heq
    field_simp
    rw [mul_comm (_ ^ E.k), heq]
    ac_rfl
  let T : IsMultiplicativeSpectrumPoint F ρ →+ IsMultiplicativeSpectrumPoint K s := (MatrixLinearMapsNs2.coreArithmeticDef_294 π).toAddMonoidHom.comp (artinGaloisDef_578 F K ρ)
  have hu : ∀ e, T (up F e) = up K (π *ᵥ e) := fun e => by
    have := artin_galois_eq_lem_640 (K := K) (1 : F) e
    rw [one_smul, map_one, one_smul] at this
    exact (congrArg (MatrixLinearMapsNs2.coreArithmeticDef_294 π) this).trans (MatrixLinearMapsNs2.matrix_linear_eq_of_matrix_lem_402 π e)
  refine ⟨val_ne_zero_lem_58.2 ⟨1, one_ne_zero, fun V hV => ?_⟩, (sum_eq_lem_1098 d).image (π *ᵥ ·), (subsetLogPrice d).image T, (subsetLogPrice d').image T,
    d.image fun i => algebraMap F K i.φ, hν, diff_on_diff_exists_lem_8, hN, fun b V hV => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := (o.abs_exists_lem_148.under L Ω t hB K V).1.1 hV
    obtain ⟨u, x, z, m, p, l, -, -, h1, h2, -, -, hl⟩ := (hF b).coreArithmeticDef_826 _ (hc b V hb)
    rw [map_one, ← key V u x h1 h2]
    exact mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 hl.IsMvpolyPolyMvpolyLePred2)
  · obtain ⟨u, x, z, m, p, l, -, -, h1, h2, hp, ⟨c, p₀, hp₀, e1⟩, hl⟩ := (hF b).coreArithmeticDef_826 _ (hc b V hV)
    obtain ⟨X, hX⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F K x) hN
    obtain ⟨θ, hθ⟩ := prod_eq_zero_of_coeff_lem (artinGaloisDef_1328 t K E) V
    have linear_recurrence_eq_lem_486 := key V u x h1 h2
    have coreArithmeticDef_2922 : GeneralPosition (cont_deriv_norm_eq_lem_4 K d) V (algebraMap F K u) := artin_galois_eq_of_val_lem_20 o.gen V d (fun i => i.s) hs0 h1
    refine ⟨1 * algebraMap F K u, θ, X, algebraMap F K z, algebraMap F K m, π *ᵥ p, T l, by rwa [one_mul], hθ,
      prime_iff_lem_2.2 (artin_galois_iff_lem_14 hN.ne' ?_), hle b p hp, ⟨c, _, Finset.mem_image_of_mem _ hp₀, by rw [e1, Matrix.mulVec_smul]⟩,
      ?_, ?_⟩
    · rw [← map_pow, hX, artin_galois_eq_lem_1982, inv_pow, tensorPower]
      exact eq_inv_of_mul_eq_one_right linear_recurrence_eq_lem_486
    · rw [artinGaloisDef_34, artin_galois_eq_lem_2674, core_arithmetic_le_lem_6606, div_mul_eq_mul_div, div_eq_one_iff_eq (artin_galois_ne_zero_lem_692 _ _), top] at linear_recurrence_eq_lem_486
      rw [subsetLogPrice, Finset.image_image, Finset.sup_image, hX, one_mul, map_mul, map_mul, prime_iff_lem_2.1 coreArithmeticDef_2922, prime_iff_lem_2.1 hθ, linear_recurrence_eq_lem_486]
      rfl
    · rw [hX, ← hu]
      refine hl.map (algebraMap F K) (fun _ h => h) T (fun a w => by simp [T, artin_galois_eq_lem_834]) (fun _ => rfl)
        (fun g => (MatrixLinearMapsNs2.matrix_linear_eq_of_matrix_lem_48 π hκ _).trans (mvpoly_poly_eq_lem_1212 E.κ g)) 1 ?_ ?_
        (fun g hg => by rw [abelian_heights_ne_zero_lem_190]; exact Submodule.subset_span (by simpa using hg)) (by rw [abelian_heights_ne_zero_lem_190, Finset.coe_image])
      · rintro _ ⟨e, he, rfl⟩
        exact ⟨_, hle b e he, (hu e).symm⟩
      · rintro _ ⟨i, hi, rfl⟩
        exact ⟨_, Finset.mem_image_of_mem _ hi, by ext <;> simp [matrixDef_2, hA]⟩
  · refine matrix_linear_eq_lem_9138 (o.val_fld_1836 L Ω F t hB hg ρ r E η ξ hE n d hd) fun b hb V hV => ?_
    obtain ⟨u, hu⟩ := (V.comap (algebraMap F K)).valuation_surjective (mvpoly_poly_ideal_mem_lem_34 d _)
    have := key V u 1 hu (by rw [one_mul, hu]; exact (hb.2.2.2.2 _ (hc b V hV)).2.2)
    exact prime_iff_lem_2.2 (artin_galois_iff_lem_14 hN.ne' (by rw [tensorPower]; simpa using this.symm))

end Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314
